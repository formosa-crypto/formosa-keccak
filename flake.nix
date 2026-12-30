{
  # The toolchain of formosa-libjade, at the commit that the code and proofs
  # come from (scripts/sync-libjade.py reads it here):
  #
  #     default     EasyCrypt, the SMT provers, the Jasmin library of EasyCrypt
  #     extraction  jasminc, jasmin2ec-main, jasmin2ec-safety
  #     bench       jasminc, jasmin-ct, clang, and xsltproc for XKCP
  #
  # EasyCrypt follows its main branch, so evaluation needs --impure:
  #
  #     nix develop --impure -c make -C proofs JOBS=10
  #
  description = "Jasmin implementations and EasyCrypt proofs of Keccak";

  inputs.libjade.url = "github:formosa-crypto/formosa-libjade/6446919bd12b2c280ff3c0ec7cb5ca8f219ed1e8";

  outputs = { self, libjade }: {
    devShells = builtins.mapAttrs (system: shells: shells // {
      bench = shells.bench.overrideAttrs (o: {
        nativeBuildInputs = (o.nativeBuildInputs or [ ])
          ++ [ libjade.inputs.nixpkgs.legacyPackages.${system}.libxslt ];
      });
    }) libjade.devShells;
  };
}
