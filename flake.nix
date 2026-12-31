{
  # The toolchain of formosa-libjade, at the commit that the code and proofs
  # come from (scripts/sync-libjade.py reads it here):
  #
  #     default     EasyCrypt, the SMT provers, the Jasmin library of EasyCrypt
  #     extraction  jasminc, jasmin2ec-main, jasmin2ec-safety, jasmin2ec-release
  #     bench       jasminc, jasmin-ct, clang, and xsltproc for XKCP
  #
  # with two changes: EasyCrypt is pinned (input easycrypt) to a version with
  # the operator kinds that proofs/fips202-barray needs, and
  # jasmin2ec-release, for the models of proofs/fips202-barray, is that of
  # the input jasmin-release. The evaluation of formosa-libjade's flake needs
  # --impure:
  #
  #     nix develop --impure -c make -C proofs JOBS=10
  #
  description = "Jasmin implementations and EasyCrypt proofs of Keccak";

  inputs.libjade.url = "github:formosa-crypto/formosa-libjade/6446919bd12b2c280ff3c0ec7cb5ca8f219ed1e8";
  inputs.easycrypt = {
    url = "github:EasyCrypt/easycrypt/2d0a39058ef49a2daec129736d31c6b7cb276484";
    flake = false;
  };
  inputs.jasmin-release = {
    url = "https://github.com/jasmin-lang/jasmin/releases/download/v2026.09.1/jasmin-compiler-v2026.09.1.tar.bz2";
    flake = false;
  };

  outputs = { self, libjade, easycrypt, jasmin-release }: {
    devShells = builtins.mapAttrs (system: shells:
      let
        pkgs = libjade.inputs.nixpkgs.legacyPackages.${system};
        isPkg = name: p: (p.pname or "") == name;
        pinned = map (p:
          if isPkg "easycrypt" p then p.overrideAttrs (_: { src = easycrypt; }) else p);
        jasmin = (pkgs.lib.findFirst (isPkg "jasmin")
          (throw "no jasmin in the shell bench") shells.bench.nativeBuildInputs
        ).overrideAttrs (_: { src = jasmin-release; });
      in
      shells // {
        default = shells.default.overrideAttrs (o: {
          buildInputs = pinned (o.buildInputs or [ ]);
          nativeBuildInputs = pinned (o.nativeBuildInputs or [ ]);
          propagatedBuildInputs = pinned (o.propagatedBuildInputs or [ ]);
          EASYCRYPT_REV = easycrypt.rev;
        });
        extraction = shells.extraction.overrideAttrs (o: {
          nativeBuildInputs = (o.nativeBuildInputs or [ ]) ++ [
            (pkgs.writeShellScriptBin "jasmin2ec-release" ''
              exec ${jasmin}/bin/jasmin2ec "$@"
            '')
          ];
        });
        bench = shells.bench.overrideAttrs (o: {
          nativeBuildInputs = (o.nativeBuildInputs or [ ]) ++ [ pkgs.libxslt ];
        });
      }) libjade.devShells;
  };
}
