module

public import QuantumImmanantPetz.CensusCharacters

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Certificate witnesses. Masks use one bit per permutation.
A product inside an extension is encoded as 128 times the left index
plus the right index. A row uses a 39-bit header followed by fields
of widths 10, 12 and 24 for residues, real coordinates and spectra. -/

def ccBook (i : ℕ) : ℕ :=
  if i < 60 then
    if i < 30 then
      if i < 15 then
        if i < 7 then
          if i < 3 then
            if i < 1 then
              0x404688
            else
              if i < 2 then
                0x3080b888
              else
                0x188144c8
          else
            if i < 5 then
              if i < 4 then
                0x38c228c8
              else
                0x38c1b508
            else
              if i < 6 then
                0x2882a708
              else
                0xc834650
        else
          if i < 11 then
            if i < 9 then
              if i < 8 then
                0x3c83b850
              else
                0x1cc642d0
            else
              if i < 10 then
                0x3d0918d0
              else
                0x3d06b310
          else
            if i < 13 then
              if i < 12 then
                0x2cc99710
              else
                0x1cc44458
            else
              if i < 14 then
                0x3d052858
              else
                0x14874298
      else
        if i < 22 then
          if i < 18 then
            if i < 16 then
              0x34ca1898
            else
              if i < 17 then
                0x3c882318
              else
                0x3d0b1518
          else
            if i < 20 then
              if i < 19 then
                0x3d04b460
              else
                0x2cc5a660
            else
              if i < 21 then
                0x34c7b2a0
              else
                0x248a96a0
        else
          if i < 26 then
            if i < 24 then
              if i < 23 then
                0x3d08a2e0
              else
                0x3c8b94e0
            else
              if i < 25 then
                0x68c4681
              else
                0x368cb881
          else
            if i < 28 then
              if i < 27 then
                0x1e8d44c1
              else
                0x3f8e28c1
            else
              if i < 29 then
                0x3f8db501
              else
                0x2e8ea701
    else
      if i < 45 then
        if i < 37 then
          if i < 33 then
            if i < 31 then
              0xed84611
            else
              if i < 32 then
                0x3f98b811
              else
                0x1f2440d1
          else
            if i < 35 then
              if i < 34 then
                0x3f7008d1
              else
                0x3f64b111
            else
              if i < 36 then
                0x2f308711
              else
                0x1f194419
        else
          if i < 41 then
            if i < 39 then
              if i < 38 then
                0x3f5a2819
              else
                0x16e54099
            else
              if i < 40 then
                0x37310899
              else
                0x3fa62119
          else
            if i < 43 then
              if i < 42 then
                0x3f720519
              else
                0x3f59b421
            else
              if i < 44 then
                0x2f1aa621
              else
                0x3725b0a1
      else
        if i < 52 then
          if i < 48 then
            if i < 46 then
              0x26f186a1
            else
              if i < 47 then
                0x3f66a0e1
              else
                0x3fb284e1
          else
            if i < 50 then
              if i < 49 then
                0xecf4642
              else
                0x3f8fb842
            else
              if i < 51 then
                0x1f1242c2
              else
                0x3f5518c2
        else
          if i < 56 then
            if i < 54 then
              if i < 53 then
                0x3f52b302
              else
                0x2f159702
            else
              if i < 55 then
                0xa9b460a
              else
                0x3a9bb80a
          else
            if i < 58 then
              if i < 57 then
                0x1ae740ca
              else
                0x3b3308ca
            else
              if i < 59 then
                0x3b27b10a
              else
                0x2af3870a
  else
    if i < 90 then
      if i < 75 then
        if i < 67 then
          if i < 63 then
            if i < 61 then
              0x1e9e421a
            else
              if i < 62 then
                0x3fa1181a
              else
                0x1f2a405a
          else
            if i < 65 then
              if i < 64 then
                0x3f76085a
              else
                0x3f6d111a
            else
              if i < 66 then
                0x3fb9031a
              else
                0x3f9eb222
        else
          if i < 71 then
            if i < 69 then
              if i < 68 then
                0x2ea19622
              else
                0x3f6ab062
            else
              if i < 70 then
                0x2f368662
              else
                0x3fad90e2
          else
            if i < 73 then
              if i < 72 then
                0x3f7982e2
              else
                0x1f104443
            else
              if i < 74 then
                0x3f512843
              else
                0x16d34283
      else
        if i < 82 then
          if i < 78 then
            if i < 76 then
              0x37161883
            else
              if i < 77 then
                0x3f942303
              else
                0x3f571503
          else
            if i < 80 then
              if i < 79 then
                0x1adc440b
              else
                0x3b1d280b
            else
              if i < 81 then
                0x12a8408b
              else
                0x32f4088b
        else
          if i < 86 then
            if i < 84 then
              if i < 83 then
                0x3aa9210b
              else
                0x3b35050b
            else
              if i < 85 then
                0x1f1f4213
              else
                0x3f621813
          else
            if i < 88 then
              if i < 87 then
                0x1eab4053
              else
                0x3fb70853
            else
              if i < 89 then
                0x3fae1113
              else
                0x3f7a0313
    else
      if i < 105 then
        if i < 97 then
          if i < 93 then
            if i < 91 then
              0x3f602223
            else
              if i < 92 then
                0x3fa31423
              else
                0x3fac2063
          else
            if i < 95 then
              if i < 94 then
                0x3f780463
              else
                0x36af10a3
            else
              if i < 96 then
                0x373b02a3
              else
                0x3f50b444
        else
          if i < 101 then
            if i < 99 then
              if i < 98 then
                0x2f11a644
              else
                0x3713b284
            else
              if i < 100 then
                0x26d69684
              else
                0x3f54a2c4
          else
            if i < 103 then
              if i < 102 then
                0x3f9794c4
              else
                0x3b1cb40c
            else
              if i < 104 then
                0x2adda60c
              else
                0x32e8b08c
      else
        if i < 112 then
          if i < 108 then
            if i < 106 then
              0x22b4868c
            else
              if i < 107 then
                0x3b29a0cc
              else
                0x3ab584cc
          else
            if i < 110 then
              if i < 109 then
                0x3f5fb214
              else
                0x2f229614
            else
              if i < 111 then
                0x3fabb054
              else
                0x2eb78654
        else
          if i < 116 then
            if i < 114 then
              if i < 113 then
                0x3f6e90d4
              else
                0x3fba82d4
            else
              if i < 115 then
                0x3fa0a21c
              else
                0x3f63941c
          else
            if i < 118 then
              if i < 117 then
                0x3f6ca05c
              else
                0x3fb8845c
            else
              if i < 119 then
                0x372f909c
              else
                0x36bb829c

def ccTable (i : ℕ) : ℕ :=
  if i < 60 then
    if i < 30 then
      if i < 15 then
        if i < 7 then
          if i < 3 then
            if i < 1 then
              0xefdbaf4e7cb8f0dfbb6ecd7ab4e8cf9b2e4c78b0e0bf7aedcb76acd8af5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080
            else
              if i < 2 then
                0xbf7aedcb76acd8af5aad4a74a8d09f3a6cc972a4c8efdbaf4e7cb8f0dfbb6ecd7ab4e8cf9b2e4c78b0e08301fbe7af23c68b121c272e1dba6cdd9b26ad183152a13a64a917ae5ab15aa42811a23c7cd9a3a70c19224078e1a30b962a50992122058a0c1c1820a10001
              else
                0xe3c37eedbb3bf6ebd39f2d3a35eacd9f1e2cb930618f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b0bf7aedcb76acd8af5aad4a74a8d09f3a6cc972a4c85ab17ae54ad1a24280f9e52a13a64a90e1d3260d9a2a50b96244c58a1220386224078e1a302050200182
          else
            if i < 5 then
              if i < 4 then
                0x8f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b0e3c37eedbb3bf6ebd39f2d3a35eacd9f1e2cb93061b362bd6ab52fdebb72ddaa3429d29d3e5ca9b3244946890a03e796ac5eb952b4e994a84894c983874d1b16284880e18a942e589131e3889018340800814103
              else
                0xb362bd6ab52fdebb72ddaa3429d29d3e5ca9b324498301fbe7af23c68b121c272e1dba6cdd9b26ad1831efdbaf4e7cb8f0dfbb6ecd7ab4e8cf9b2e4c78b0e04e994a848950a04688f1f5eb96ac56a8d1b3064e9c1e38890183448816283072e58a9426481030004284
            else
              if i < 6 then
                0x8301fbe7af23c68b121c272e1dba6cdd9b26ad1831b362bd6ab52fdebb72ddaa3429d29d3e5ca9b32449e3c37eedbb3bf6ebd39f2d3a35eacd9f1e2cb9306142811a23c7d3a652a12255ab17ae54acc19346ce1d122058a0c1c78e224060d2a50b96244c001040c205
              else
                0xebd3bf6e5cf5ead3a33e6e3c37eedbb3265c3831e2bb72fdeb56e9d2a3427ceb362bd6ab5264d93225ca5eb96ac56a94a84e992a446890a03e78e9c3668c988f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b02c5c9922a508111a3078e0a10182020058a1220386
        else
          if i < 11 then
            if i < 9 then
              if i < 8 then
                0xbb72fdeb56e9d2a3427ceb362bd6ab5264d93225caebd3bf6e5cf5ead3a33e6e3c37eedbb3265c3831e252a13a64a917ae5ab15aa42811a23c7cd9a3a70c198301fbe7af23c68b121c272e1dba6cdd9b26ad1831204468c1e38b172648a94060828400044881628307
              else
                0xd7ab4e8cf9baf4efdb973dfbb8f0d9b70e0c9971635eb96ac56a94a84e992a446890a03e78e9c3668c98bb72fdeb56e9d2a3427ceb362bd6ab5264d93225ca8b123c6850ddba72e1bb68301fbe7af1a3562c19b22648b1728542840608080204468c1e3850b0e18488
            else
              if i < 10 then
                0x5eb96ac56a94a84e992a446890a03e78e9c3668c98d7ab4e8cf9baf4efdb973dfbb8f0d9b70e0c997163a74a8d09f3aedcbf7ad5baf5acd8a9564c8993654b76e9cb86eda2c48f1a1437efa0c078f58b068d59330a1018202009922c5ca151a308111c3c386142c409
              else
                0xa74a8d09f3aedcbf7ad5baf5acd8a9564c8993654b52a13a64a917ae5ab15aa42811a23c7cd9a3a70c19ebd3bf6e5cf5ead3a33e6e3c37eedbb3265c3831e27efa0c078f5cb876e9b378f1a2c4870993360c5ab41a308111c3c1820a100012c5c9922a504090c1c58a
          else
            if i < 13 then
              if i < 12 then
                0x52a13a64a917ae5ab15aa42811a23c7cd9a3a70c19a74a8d09f3aedcbf7ad5baf5acd8a9564c8993654bd7ab4e8cf9baf4efdb973dfbb8f0d9b70e0c99716372e1dba6cddfbe8301e3d8b123c6850d83164cda350608284000468c204470f2648b172854307102450b
              else
                0xdfbb8f0d9b74e8d7ab367efdbaf4e7cb163c1872e48b123c6850ddba72e1bb68301fbe7af1a3562c19b25ab17ae54ad1a24280f9e52a13a64a90e1d3260d9abf7aedcb76acd8af5aad4a74a8d09f3a6cc972a4c828549132e5850b0e18488081408006088901e3868c
            else
              if i < 14 then
                0x8b123c6850ddba72e1bb68301fbe7af1a3562c19b2dfbb8f0d9b74e8d7ab367efdbaf4e7cb163c1872e446890a03e796ac5eb952b4e994a84894c983874d1bb362bd6ab52fdebb72ddaa3429d29d3e5ca9b32449142c3861220a15244cb960200205040c78e224060d
              else
                0xd3a35eacd9f7eee3c366debd3bf6e5cf061c58f2655ab17ae54ad1a24280f9e52a13a64a90e1d3260d9a8b123c6850ddba72e1bb68301fbe7af1a3562c19b2bb72fdeb56e9d2a3427ceb362bd6ab5264d93225ca244ca152c5c2050200182142c38612208111a3078e
      else
        if i < 22 then
          if i < 18 then
            if i < 16 then
              0x5ab17ae54ad1a24280f9e52a13a64a90e1d3260d9ad3a35eacd9f7eee3c366debd3bf6e5cf061c58f26576e9cb86eda2c48f1a1437efa0c078f58b068d5933a74a8d09f3aedcbf7ad5baf5acd8a9564c8993654b081408006089132854b170e1850b102468c204470f
            else
              if i < 17 then
                0x76e9cb86eda2c48f1a1437efa0c078f58b068d593346890a03e796ac5eb952b4e994a84894c983874d1bdfbb8f0d9b74e8d7ab367efdbaf4e7cb163c1872e4af5acd8a9568d0a74a74fbf7aedcb76a54b91266cc0e1850b1024080081410328549132e5870f1834890
              else
                0x46890a03e796ac5eb952b4e994a84894c983874d1b76e9cb86eda2c48f1a1437efa0c078f58b068d5933d3a35eacd9f7eee3c366debd3bf6e5cf061c58f265a3429d29d3ebd6b362a55bb72fdeb56e449952e64d0200205040c386142c409244ca152c5c60d1c3c811
          else
            if i < 20 then
              if i < 19 then
                0xaf5acd8a9568d0a74a74fbf7aedcb76a54b91266cc7efa0c078f5cb876e9b378f1a2c4870993360c5ab44e994a848950a04688f1f5eb96ac56a8d1b3064e9cefdbaf4e7cb8f0dfbb6ecd7ab4e8cf9b2e4c78b0e01c3c60d22404090c1c58a040c0010a10b962a50992
              else
                0x7efa0c078f5cb876e9b378f1a2c4870993360c5ab4af5acd8a9568d0a74a74fbf7aedcb76a54b91266cc42811a23c7d3a652a12255ab17ae54acc19346ce1de3c37eedbb3bf6ebd39f2d3a35eacd9f1e2cb930611024307162870f183489000041030814a942e58913
            else
              if i < 21 then
                0xa3429d29d3ebd6b362a55bb72fdeb56e449952e64d4e994a848950a04688f1f5eb96ac56a8d1b3064e9c7efa0c078f5cb876e9b378f1a2c4870993360c5ab4ebd3bf6e5cf5ead3a33e6e3c37eedbb3265c3831e2183470f2044103000428410243071628b172648a94
              else
                0x4e994a848950a04688f1f5eb96ac56a8d1b3064e9ca3429d29d3ebd6b362a55bb72fdeb56e449952e64d72e1dba6cddfbe8301e3d8b123c6850d83164cda35d7ab4e8cf9baf4efdb973dfbb8f0d9b70e0c997163040c0010a1060d1c3c8110c1c409142c9922c5ca15
        else
          if i < 26 then
            if i < 24 then
              if i < 23 then
                0x72e1dba6cddfbe8301e3d8b123c6850d83164cda3542811a23c7d3a652a12255ab17ae54acc19346ce1daf5acd8a9568d0a74a74fbf7aedcb76a54b91266ccdfbb8f0d9b74e8d7ab367efdbaf4e7cb163c1872e40c1c409142c001040c2051c3c60d2240a15244cb96
              else
                0x42811a23c7d3a652a12255ab17ae54acc19346ce1d72e1dba6cddfbe8301e3d8b123c6850d83164cda35a3429d29d3ebd6b362a55bb72fdeb56e449952e64dd3a35eacd9f7eee3c366debd3bf6e5cf061c58f26500041030814307102450b183470f20449132854b17
            else
              if i < 25 then
                0xeddf9f2ebd3871dbb37eecb931e2c3835ead3a33e6bd7eddabb72c59ab52bd69b325ca93229d2a3427ce8d1e1c28b120417af1fbe6ad19b262c1dba72e1bb62e58a9426488901e3868c16284880e1828406080805eb96ac56a94a84e992a446890a03e78e9c3668c98
              else
                0xbd7eddabb72c59ab52bd69b325ca93229d2a3427ceeddf9f2ebd3871dbb37eecb931e2c3835ead3a33e68105ebc7efa347870a2c466c9ab460c5cb876e9b37224078e1a30b962a50992122058a0c1c1820a1000152a13a64a917ae5ab15aa42811a23c7cd9a3a70c19
          else
            if i < 28 then
              if i < 27 then
                0xe1c76ecdfbbb77e7cbaf4c78b2e4c1874e8d7ab3678d1e1c28b120417af1fbe6ad19b262c1dba72e1bb6bd7eddabb72c59ab52bd69b325ca93229d2a3427ce2a50b96244c58a1220386224078e1a3020502001825ab17ae54ad1a24280f9e52a13a64a90e1d3260d9a
              else
                0x8d1e1c28b120417af1fbe6ad19b262c1dba72e1bb6e1c76ecdfbbb77e7cbaf4c78b2e4c1874e8d7ab367b166ad4af5af5fb76aedc972a6cc91268d0a74a74f16284880e18a942e589131e388901834080081410346890a03e796ac5eb952b4e994a84894c983874d1b
            else
              if i < 29 then
                0xb166ad4af5af5fb76aedc972a6cc91268d0a74a74f8105ebc7efa347870a2c466c9ab460c5cb876e9b37eddf9f2ebd3871dbb37eecb931e2c3835ead3a33e61e38890183448816283072e58a94264810300042844e994a848950a04688f1f5eb96ac56a8d1b3064e9c
              else
                0x8105ebc7efa347870a2c466c9ab460c5cb876e9b37b166ad4af5af5fb76aedc972a6cc91268d0a74a74fe1c76ecdfbbb77e7cbaf4c78b2e4c1874e8d7ab367122058a0c1c78e224060d2a50b96244c001040c20542811a23c7d3a652a12255ab17ae54acc19346ce1d
    else
      if i < 45 then
        if i < 37 then
          if i < 33 then
            if i < 31 then
              0xe7cbb77e9d72e4c78b0e0e1c76ecdfbb56bcf9b4e8b76af5fb9766cc972a4c8b166ad4af5a9539f3a8d02e58a9426488901e3868c16284880e1828406080808d1e1c28b120417af1fbe6ad19b262c1dba72e1bb65cbd5aa5ab14294a913a63a70d9a32611a24280f9e
            else
              if i < 32 then
                0xb76af5fb9766cc972a4c8b166ad4af5a9539f3a8d0e7cbb77e9d72e4c78b0e0e1c76ecdfbb56bcf9b4e8224078e1a30b962a50992122058a0c1c1820a100018105ebc7efa347870a2c466c9ab460c5cb876e9b3750a52a44e9972f56a96ac3668e9c30650a04688f1f
              else
                0xcb931e2c3839f2eddfa75dbb3871ddbf3e6d5af4692e58a9426488901e3868c16284880e182840608080b76af5fb9766cc972a4c8b166ad4af5a9539f3a8d0870a3478915ab466c98b08105ebc7ef9d3b6ed9cb856a972f58b4e9c3668c9850a52a44e991233e790a0
          else
            if i < 35 then
              if i < 34 then
                0x2e58a9426488901e3868c16284880e182840608080cb931e2c3839f2eddfa75dbb3871ddbf3e6d5af4699b325ca9322ddabd7ee5dab52c59ad5e7cea54e8516ad19b262c21c28d1e2457af20417cfdbb674edc393a70d9a32615aa5cbd62d4a914294c9cf9e448d021
              else
                0x9b325ca9322ddabd7ee5dab52c59ad5e7cea54e851224078e1a30b962a50992122058a0c1c1820a10001e7cbb77e9d72e4c78b0e0e1c76ecdfbb56bcf9b4e87af20417cfd9b26ad18318d1e1c28b11c396cdddba4a914294c9cd9a3a70c195cbd5aa5ab10213c7d1a2
            else
              if i < 36 then
                0x224078e1a30b962a50992122058a0c1c1820a100019b325ca9322ddabd7ee5dab52c59ad5e7cea54e851cb931e2c3839f2eddfa75dbb3871ddbf3e6d5af46966c9ab460c5ebc8105f3f870a3478915b3770e5d3b3668e9c30652a450a532756a972f58b4f1f4085123
              else
                0xdbb3871ddbf1e2cb93061eddf9f2ebd3469cd9f5ea870a3478915ab466c98b08105ebc7ef9d3b6ed9cb82a50b96244c58a1220386224078e1a302050200182bd7eddabb72c59ab52bd69b325ca93229d2a3427ce58b552b5eb91233e790a03874c9836694a84e992a4
        else
          if i < 41 then
            if i < 39 then
              if i < 38 then
                0x870a3478915ab466c98b08105ebc7ef9d3b6ed9cb8dbb3871ddbf1e2cb93061eddf9f2ebd3469cd9f5ea16284880e18a942e589131e3889018340800814103b166ad4af5af5fb76aedc972a6cc91268d0a74a74f448cf9e428162d54ad7ae3260e1d346d3a652a1225
              else
                0xc78b2e4c1876ece1c776fe7cbb77e9d7367d1a756b2a50b96244c58a1220386224078e1a302050200182870a3478915ab466c98b08105ebc7ef9d3b6ed9cb8b76af5fb9766cc972a4c8b166ad4af5a9539f3a8d054ad62d5cbce1d3260d9a448cf9e42814294a913a6
            else
              if i < 40 then
                0x2a50b96244c58a1220386224078e1a302050200182c78b2e4c1876ece1c776fe7cbb77e9d7367d1a756b6ad19b262c21c28d1e2457af20417cfdbb674edc399b325ca9322ddabd7ee5dab52c59ad5e7cea54e8513874c98366952b58b572f3e7912340852a450a5327
              else
                0x6ad19b262c21c28d1e2457af20417cfdbb674edc3916284880e18a942e589131e3889018340800814103dbb3871ddbf1e2cb93061eddf9f2ebd3469cd9f5eaab52c59ad5e5ca9b32449bd7eddabb728519d3e9d23e791234084c983874d1b58b552b5eb932748954a8
          else
            if i < 43 then
              if i < 42 then
                0x16284880e18a942e589131e38890183408008141036ad19b262c21c28d1e2457af20417cfdbb674edc39c78b2e4c1876ece1c776fe7cbb77e9d7367d1a756b972a6cc9126ad4b166b57b76af5fb97674fa1469533260e1d346cf9e448d02154ad62d5cbd2254c9d429
              else
                0xab52c59ad5e5ca9b32449bd7eddabb728519d3e9d27af20417cfd9b26ad18318d1e1c28b11c396cdddba1e38890183448816283072e58a9426481030004284eddf9f2ebd3871dbb37eecb931e2c3835ead3a33e64c9d22552a10213c7d1a2346cc193a717ae5ab15aa
            else
              if i < 44 then
                0x7af20417cfd9b26ad18318d1e1c28b11c396cdddbaab52c59ad5e5ca9b32449bd7eddabb728519d3e9d2122058a0c1c78e224060d2a50b96244c001040c205e1c76ecdfbbb77e7cbaf4c78b2e4c1874e8d7ab3674084f1f468932748954a83064d1b38756ac5eb952b
              else
                0x972a6cc9126ad4b166b57b76af5fb97674fa1469531e38890183448816283072e58a94264810300042847af20417cfd9b26ad18318d1e1c28b11c396cdddbae7cbb77e9d72e4c78b0e0e1c76ecdfbb56bcf9b4e8489532750a4d1b3064e9c4084f1f468972f56a96ac
      else
        if i < 52 then
          if i < 48 then
            if i < 46 then
              0x1e38890183448816283072e58a9426481030004284972a6cc9126ad4b166b57b76af5fb97674fa14695366c9ab460c5ebc8105f3f870a3478915b3770e5d3bcb931e2c3839f2eddfa75dbb3871ddbf3e6d5af469346cc193a712254c9d4293c7d021448d5aa5cbd62d
            else
              if i < 47 then
                0x66c9ab460c5ebc8105f3f870a3478915b3770e5d3b122058a0c1c78e224060d2a50b96244c001040c205ab52c59ad5e5ca9b32449bd7eddabb728519d3e9d2dbb3871ddbf1e2cb93061eddf9f2ebd3469cd9f5ea3c7d021448cc19346ce1d4c9d22552a162d54ad7ae
              else
                0x122058a0c1c78e224060d2a50b96244c001040c20566c9ab460c5ebc8105f3f870a3478915b3770e5d3b972a6cc9126ad4b166b57b76af5fb97674fa146953c78b2e4c1876ece1c776fe7cbb77e9d7367d1a756b3064d1b3874f1f4085123489532750a552b58b572f
          else
            if i < 50 then
              if i < 49 then
                0xe9d7973efdb56bcf9b4e8c9970e0c78b8f0dfbb6ecb976d5bbf7a9539f3a8d099364c8972acd8af5aad45cbd5aa5ab14294a913a63a70d9a32611a24280f9e2c5c9922a508111a3078e0a10182020058a12203868f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b0
              else
                0xb976d5bbf7a9539f3a8d099364c8972acd8af5aad4e9d7973efdb56bcf9b4e8c9970e0c78b8f0dfbb6ec50a52a44e9972f56a96ac3668e9c30650a04688f1f204468c1e38b172648a940608284000448816283078301fbe7af23c68b121c272e1dba6cdd9b26ad1831
            else
              if i < 51 then
                0xd5af3e6d3a3a75e5cfbf6c383265c58f7eee3c366d5cbd5aa5ab14294a913a63a70d9a32611a24280f9eb976d5bbf7a9539f3a8d099364c8972acd8af5aad42648b1728542840608080204468c1e3850b0e184888b123c6850ddba72e1bb68301fbe7af1a3562c19b2
              else
                0x5cbd5aa5ab14294a913a63a70d9a32611a24280f9ed5af3e6d3a3a75e5cfbf6c383265c58f7eee3c366da54e7cea342e5db56efde932264d952ebd6b362a550a1018202009922c5ca151a308111c3c386142c40976e9cb86eda2c48f1a1437efa0c078f58b068d5933
        else
          if i < 56 then
            if i < 54 then
              if i < 53 then
                0xa54e7cea342e5db56efde932264d952ebd6b362a5550a52a44e9972f56a96ac3668e9c30650a04688f1fe9d7973efdb56bcf9b4e8c9970e0c78b8f0dfbb6ec1a308111c3c1820a100012c5c9922a504090c1c58a7efa0c078f5cb876e9b378f1a2c4870993360c5ab4
              else
                0x50a52a44e9972f56a96ac3668e9c30650a04688f1fa54e7cea342e5db56efde932264d952ebd6b362a55d5af3e6d3a3a75e5cfbf6c383265c58f7eee3c366d0608284000468c204470f2648b172854307102450b72e1dba6cddfbe8301e3d8b123c6850d83164cda35
            else
              if i < 55 then
                0xe5cfa75eddf265c3831e2d5af3e6d3a3871dbb37eeb56ee5dbd7e64d93225caa54e7cea342c59ab52bd62c5c9922a508111a3078e0a10182020058a12203865cbd5aa5ab14294a913a63a70d9a32611a24280f9e8d1e1c28b120417af1fbe6ad19b262c1dba72e1bb6
              else
                0xb56ee5dbd7e64d93225caa54e7cea342c59ab52bd6e5cfa75eddf265c3831e2d5af3e6d3a3871dbb37ee204468c1e38b172648a9406082840004488162830750a52a44e9972f56a96ac3668e9c30650a04688f1f8105ebc7efa347870a2c466c9ab460c5cb876e9b37
          else
            if i < 58 then
              if i < 57 then
                0xc9970e0c78b973e9d7b77cf9b56bd1a76ece1c776f2c5c9922a508111a3078e0a10182020058a1220386b56ee5dbd7e64d93225caa54e7cea342c59ab52bd656a972f58b4e9c3668c9850a52a44e991233e790a0870a3478915ab466c98b08105ebc7ef9d3b6ed9cb8
              else
                0x2c5c9922a508111a3078e0a10182020058a1220386c9970e0c78b973e9d7b77cf9b56bd1a76ece1c776f99364c8972ad5bb976f5f9f3a953a146ad4b166b573a70d9a32615aa5cbd62d4a914294c9cf9e448d0216ad19b262c21c28d1e2457af20417cfdbb674edc39
            else
              if i < 59 then
                0x99364c8972ad5bb976f5f9f3a953a146ad4b166b57204468c1e38b172648a94060828400044881628307e5cfa75eddf265c3831e2d5af3e6d3a3871dbb37ee4a914294c9cd9a3a70c195cbd5aa5ab10213c7d1a27af20417cfd9b26ad18318d1e1c28b11c396cdddba
              else
                0x204468c1e38b172648a9406082840004488162830799364c8972ad5bb976f5f9f3a953a146ad4b166b57c9970e0c78b973e9d7b77cf9b56bd1a76ece1c776f3668e9c30652a450a532756a972f58b4f1f408512366c9ab460c5ebc8105f3f870a3478915b3770e5d3b
  else
    if i < 90 then
      if i < 75 then
        if i < 67 then
          if i < 63 then
            if i < 61 then
              0xcf9b56bd1a70e0c997163e9d7973efdb76fd9b78f056a972f58b4e9c3668c9850a52a44e991233e790a02648b1728542840608080204468c1e3850b0e18488b976d5bbf7a9539f3a8d099364c8972acd8af5aad489161438f19d3b6ed9cb868d58b066ca0c07ef9ebc
            else
              if i < 62 then
                0x56a972f58b4e9c3668c9850a52a44e991233e790a0cf9b56bd1a70e0c997163e9d7973efdb76fd9b78f00a1018202009922c5ca151a308111c3c386142c409a54e7cea342e5db56efde932264d952ebd6b362a5574edbb672e2245850e3c662c1a3564cdfbe8301e3d
              else
                0xc383265c58f3e6d5af469e5cfa75eddf66dddbf8712648b1728542840608080204468c1e3850b0e1848856a972f58b4e9c3668c9850a52a44e991233e790a0b56ee5dbd7e64d93225caa54e7cea342c59ab52bd6850e2458d1da3562c19b274edbb672e20417af1fbe
          else
            if i < 65 then
              if i < 64 then
                0x2648b1728542840608080204468c1e3850b0e18488c383265c58f3e6d5af469e5cfa75eddf66dddbf8713a70d9a32615aa5cbd62d4a914294c9cf9e448d02199364c8972ad5bb976f5f9f3a953a146ad4b166b5768d58b066ca14389163476ed9d3b70e5ebc8105f3f
              else
                0x3a70d9a32615aa5cbd62d4a914294c9cf9e448d0210a1018202009922c5ca151a308111c3c386142c409cf9b56bd1a70e0c997163e9d7973efdb76fd9b78f09f3a953a1464c8993654bb976d5bbf7ab57a956cd86ed9d3b70e58b068d593389161438f19f3f78f60c0
            else
              if i < 66 then
                0xa1018202009922c5ca151a308111c3c386142c4093a70d9a32615aa5cbd62d4a914294c9cf9e448d021c383265c58f3e6d5af469e5cfa75eddf66dddbf871932264d952e7cea54e851b56ee5dbd7ea55ad5ec5962c1a3564cdbb674edc39850e2458d1de3d7cfe041
              else
                0x9f3a953a1464c8993654bb976d5bbf7ab57a956cd84a914294c9cd9a3a70c195cbd5aa5ab10213c7d1a21a308111c3c1820a100012c5c9922a504090c1c58ae9d7973efdb56bcf9b4e8c9970e0c78b8f0dfbb6ec7cfde3d8301c396cdddba64cd8316ad23c68b121c2
        else
          if i < 71 then
            if i < 69 then
              if i < 68 then
                0x4a914294c9cd9a3a70c195cbd5aa5ab10213c7d1a29f3a953a1464c8993654bb976d5bbf7ab57a956cd80608284000468c204470f2648b172854307102450bd5af3e6d3a3a75e5cfbf6c383265c58f7eee3c366d70e5b3776e9f3f78f60c060c593368d62c48f1a143
              else
                0x932264d952e7cea54e851b56ee5dbd7ea55ad5ec591a308111c3c1820a100012c5c9922a504090c1c58a4a914294c9cd9a3a70c195cbd5aa5ab10213c7d1a2e5cfa75eddf265c3831e2d5af3e6d3a3871dbb37ee78f5f3f810593360c5ab470e5b3776ea347870a2c4
            else
              if i < 70 then
                0x1a308111c3c1820a100012c5c9922a504090c1c58a932264d952e7cea54e851b56ee5dbd7ea55ad5ec593668e9c30652a450a532756a972f58b4f1f4085123c9970e0c78b973e9d7b77cf9b56bd1a76ece1c776f64cd8316ad1e3d7cfe0416cddc3974ee1c28d1e245
              else
                0x3668e9c30652a450a532756a972f58b4f1f40851230608284000468c204470f2648b172854307102450b9f3a953a1464c8993654bb976d5bbf7ab57a956cd8cf9b56bd1a70e0c997163e9d7973efdb76fd9b78f06cddc3974ed83164cda357cfde3d8302245850e3c6
          else
            if i < 73 then
              if i < 72 then
                0x608284000468c204470f2648b172854307102450b3668e9c30652a450a532756a972f58b4f1f4085123932264d952e7cea54e851b56ee5dbd7ea55ad5ec59c383265c58f3e6d5af469e5cfa75eddf66dddbf87160c593368d5b3770e5d3b78f5f3f81061438916347
              else
                0xddbf66de3c3469cd9f5eac58f061cb93bf6ebd39f289161438f19d3b6ed9cb868d58b066ca0c07ef9ebc58b552b5eb91233e790a03874c9836694a84e992a428549132e5850b0e18488081408006088901e3868cbf7aedcb76acd8af5aad4a74a8d09f3a6cc972a4c8
            else
              if i < 74 then
                0x89161438f19d3b6ed9cb868d58b066ca0c07ef9ebcddbf66de3c3469cd9f5eac58f061cb93bf6ebd39f2448cf9e428162d54ad7ae3260e1d346d3a652a1225142c3861220a15244cb960200205040c78e224060db362bd6ab52fdebb72ddaa3429d29d3e5ca9b32449
              else
                0xd1a7367d7ab76fd9b78f0c187163c997af4efdb97358b552b5eb91233e790a03874c9836694a84e992a489161438f19d3b6ed9cb868d58b066ca0c07ef9ebc244ca152c5c2050200182142c38612208111a3078ebb72fdeb56e9d2a3427ceb362bd6ab5264d93225ca
      else
        if i < 82 then
          if i < 78 then
            if i < 76 then
              0x58b552b5eb91233e790a03874c9836694a84e992a4d1a7367d7ab76fd9b78f0c187163c997af4efdb97374edbb672e2245850e3c662c1a3564cdfbe8301e3d081408006089132854b170e1850b102468c204470fa74a8d09f3aedcbf7ad5baf5acd8a9564c8993654b
            else
              if i < 77 then
                0x74edbb672e2245850e3c662c1a3564cdfbe8301e3d448cf9e428162d54ad7ae3260e1d346d3a652a1225ddbf66de3c3469cd9f5eac58f061cb93bf6ebd39f20e1850b1024080081410328549132e5870f1834890af5acd8a9568d0a74a74fbf7aedcb76a54b91266cc
              else
                0x448cf9e428162d54ad7ae3260e1d346d3a652a122574edbb672e2245850e3c662c1a3564cdfbe8301e3dd1a7367d7ab76fd9b78f0c187163c997af4efdb9730200205040c386142c409244ca152c5c60d1c3c811a3429d29d3ebd6b362a55bb72fdeb56e449952e64d
          else
            if i < 80 then
              if i < 79 then
                0xd9b776fe1c7163c1872e4d1a7367d7abb77e7cbaf4850e2458d1da3562c19b274edbb672e20417af1fbe28549132e5850b0e18488081408006088901e3868c58b552b5eb91233e790a03874c9836694a84e992a4bd7eddabb72c59ab52bd69b325ca93229d2a3427ce
              else
                0x850e2458d1da3562c19b274edbb672e20417af1fbed9b776fe1c7163c1872e4d1a7367d7abb77e7cbaf4142c3861220a15244cb960200205040c78e224060d448cf9e428162d54ad7ae3260e1d346d3a652a1225b166ad4af5af5fb76aedc972a6cc91268d0a74a74f
            else
              if i < 81 then
                0xc58f061cb9366dddbf871cd9f469d5af9f2eddfa7528549132e5850b0e18488081408006088901e3868c850e2458d1da3562c19b274edbb672e20417af1fbe54ad62d5cbce1d3260d9a448cf9e42814294a913a6b76af5fb9766cc972a4c8b166ad4af5a9539f3a8d0
              else
                0x28549132e5850b0e18488081408006088901e3868cc58f061cb9366dddbf871cd9f469d5af9f2eddfa7568d58b066ca14389163476ed9d3b70e5ebc8105f3f3874c98366952b58b572f3e7912340852a450a53279b325ca9322ddabd7ee5dab52c59ad5e7cea54e851
        else
          if i < 86 then
            if i < 84 then
              if i < 83 then
                0x68d58b066ca14389163476ed9d3b70e5ebc8105f3f142c3861220a15244cb960200205040c78e224060dd9b776fe1c7163c1872e4d1a7367d7abb77e7cbaf43e791234084c983874d1b58b552b5eb932748954a8ab52c59ad5e5ca9b32449bd7eddabb728519d3e9d2
              else
                0x142c3861220a15244cb960200205040c78e224060d68d58b066ca14389163476ed9d3b70e5ebc8105f3fc58f061cb9366dddbf871cd9f469d5af9f2eddfa753260e1d346cf9e448d02154ad62d5cbd2254c9d429972a6cc9126ad4b166b57b76af5fb97674fa146953
            else
              if i < 85 then
                0xcd9f469d5af061c58f265ddbf66de3c3a75e5cfbf654ad62d5cbce1d3260d9a448cf9e42814294a913a6244ca152c5c2050200182142c38612208111a3078e89161438f19d3b6ed9cb868d58b066ca0c07ef9ebcb976d5bbf7a9539f3a8d099364c8972acd8af5aad4
              else
                0x54ad62d5cbce1d3260d9a448cf9e42814294a913a6cd9f469d5af061c58f265ddbf66de3c3a75e5cfbf6081408006089132854b170e1850b102468c204470f74edbb672e2245850e3c662c1a3564cdfbe8301e3da54e7cea342e5db56efde932264d952ebd6b362a55
          else
            if i < 88 then
              if i < 87 then
                0xc187163c997367d1a756bd9b776fe1c7973e9d7b77244ca152c5c2050200182142c38612208111a3078e54ad62d5cbce1d3260d9a448cf9e42814294a913a6850e2458d1da3562c19b274edbb672e20417af1fbeb56ee5dbd7e64d93225caa54e7cea342c59ab52bd6
              else
                0x244ca152c5c2050200182142c38612208111a3078ec187163c997367d1a756bd9b776fe1c7973e9d7b773874c98366952b58b572f3e7912340852a450a532768d58b066ca14389163476ed9d3b70e5ebc8105f3f99364c8972ad5bb976f5f9f3a953a146ad4b166b57
            else
              if i < 89 then
                0x3874c98366952b58b572f3e7912340852a450a5327081408006089132854b170e1850b102468c204470fcd9f469d5af061c58f265ddbf66de3c3a75e5cfbf66ed9d3b70e58b068d593389161438f19f3f78f60c09f3a953a1464c8993654bb976d5bbf7ab57a956cd8
              else
                0x81408006089132854b170e1850b102468c204470f3874c98366952b58b572f3e7912340852a450a5327c187163c997367d1a756bd9b776fe1c7973e9d7b7762c1a3564cdbb674edc39850e2458d1de3d7cfe041932264d952e7cea54e851b56ee5dbd7ea55ad5ec59
    else
      if i < 105 then
        if i < 97 then
          if i < 93 then
            if i < 91 then
              0x6ed9d3b70e58b068d593389161438f19f3f78f60c03e791234084c983874d1b58b552b5eb932748954a80e1850b1024080081410328549132e5870f1834890ddbf66de3c3469cd9f5eac58f061cb93bf6ebd39f2ad5ea55b3628519d3e9d2952e4499b32fdebb72dda
            else
              if i < 92 then
                0x3e791234084c983874d1b58b552b5eb932748954a86ed9d3b70e58b068d593389161438f19f3f78f60c00200205040c386142c409244ca152c5c60d1c3c811d1a7367d7ab76fd9b78f0c187163c997af4efdb973a14674fa74ab57a956cd8912654b9936edcbf7ad5b
              else
                0x62c1a3564cdbb674edc39850e2458d1de3d7cfe0410e1850b1024080081410328549132e5870f18348903e791234084c983874d1b58b552b5eb932748954a8d9b776fe1c7163c1872e4d1a7367d7abb77e7cbaf4a956b57b16654b91266cca14674fa74af5fb76aedc
          else
            if i < 95 then
              if i < 94 then
                0xe1850b1024080081410328549132e5870f183489062c1a3564cdbb674edc39850e2458d1de3d7cfe0413260e1d346cf9e448d02154ad62d5cbd2254c9d429c58f061cb9366dddbf871cd9f469d5af9f2eddfa75952e4499b32a55ad5ec599d3e851a54eddabd7ee5d
              else
                0x3260e1d346cf9e448d02154ad62d5cbd2254c9d4290200205040c386142c409244ca152c5c60d1c3c8116ed9d3b70e58b068d593389161438f19f3f78f60c0cd9f469d5af061c58f265ddbf66de3c3a75e5cfbf69d3e851a54e449952e64dad5ea55b362e5db56efde
            else
              if i < 96 then
                0x200205040c386142c409244ca152c5c60d1c3c8113260e1d346cf9e448d02154ad62d5cbd2254c9d42962c1a3564cdbb674edc39850e2458d1de3d7cfe041c187163c997367d1a756bd9b776fe1c7973e9d7b77912654b993674fa146953a956b57b166d5bb976f5f
              else
                0xad5ea55b3628519d3e9d2952e4499b32fdebb72dda7cfde3d8301c396cdddba64cd8316ad23c68b121c24c9d22552a10213c7d1a2346cc193a717ae5ab15aa1c3c60d22404090c1c58a040c0010a10b962a50992efdbaf4e7cb8f0dfbb6ecd7ab4e8cf9b2e4c78b0e0
        else
          if i < 101 then
            if i < 99 then
              if i < 98 then
                0x7cfde3d8301c396cdddba64cd8316ad23c68b121c2ad5ea55b3628519d3e9d2952e4499b32fdebb72dda4084f1f468932748954a83064d1b38756ac5eb952b1024307162870f183489000041030814a942e58913e3c37eedbb3bf6ebd39f2d3a35eacd9f1e2cb93061
              else
                0xa14674fa74ab57a956cd8912654b9936edcbf7ad5b4c9d22552a10213c7d1a2346cc193a717ae5ab15aa7cfde3d8301c396cdddba64cd8316ad23c68b121c2183470f2044103000428410243071628b172648a94ebd3bf6e5cf5ead3a33e6e3c37eedbb3265c3831e2
            else
              if i < 100 then
                0x4c9d22552a10213c7d1a2346cc193a717ae5ab15aaa14674fa74ab57a956cd8912654b9936edcbf7ad5b70e5b3776e9f3f78f60c060c593368d62c48f1a143040c0010a1060d1c3c8110c1c409142c9922c5ca15d7ab4e8cf9baf4efdb973dfbb8f0d9b70e0c997163
              else
                0x70e5b3776e9f3f78f60c060c593368d62c48f1a1434084f1f468932748954a83064d1b38756ac5eb952bad5ea55b3628519d3e9d2952e4499b32fdebb72dda0c1c409142c001040c2051c3c60d2240a15244cb96dfbb8f0d9b74e8d7ab367efdbaf4e7cb163c1872e4
          else
            if i < 103 then
              if i < 102 then
                0x4084f1f468932748954a83064d1b38756ac5eb952b70e5b3776e9f3f78f60c060c593368d62c48f1a143a14674fa74ab57a956cd8912654b9936edcbf7ad5b00041030814307102450b183470f20449132854b17d3a35eacd9f7eee3c366debd3bf6e5cf061c58f265
              else
                0xa956b57b16654b91266cca14674fa74af5fb76aedc78f5f3f810593360c5ab470e5b3776ea347870a2c41c3c60d22404090c1c58a040c0010a10b962a509924c9d22552a10213c7d1a2346cc193a717ae5ab15aaeddf9f2ebd3871dbb37eecb931e2c3835ead3a33e6
            else
              if i < 104 then
                0x78f5f3f810593360c5ab470e5b3776ea347870a2c4a956b57b16654b91266cca14674fa74af5fb76aedc1024307162870f183489000041030814a942e589134084f1f468932748954a83064d1b38756ac5eb952be1c76ecdfbbb77e7cbaf4c78b2e4c1874e8d7ab367
              else
                0x952e4499b32a55ad5ec599d3e851a54eddabd7ee5d1c3c60d22404090c1c58a040c0010a10b962a5099278f5f3f810593360c5ab470e5b3776ea347870a2c4489532750a4d1b3064e9c4084f1f468972f56a96ace7cbb77e9d72e4c78b0e0e1c76ecdfbb56bcf9b4e8
      else
        if i < 112 then
          if i < 108 then
            if i < 106 then
              0x1c3c60d22404090c1c58a040c0010a10b962a50992952e4499b32a55ad5ec599d3e851a54eddabd7ee5d64cd8316ad1e3d7cfe0416cddc3974ee1c28d1e245346cc193a712254c9d4293c7d021448d5aa5cbd62dcb931e2c3839f2eddfa75dbb3871ddbf3e6d5af469
            else
              if i < 107 then
                0x64cd8316ad1e3d7cfe0416cddc3974ee1c28d1e2451024307162870f183489000041030814a942e58913a956b57b16654b91266cca14674fa74af5fb76aedc3c7d021448cc19346ce1d4c9d22552a162d54ad7aedbb3871ddbf1e2cb93061eddf9f2ebd3469cd9f5ea
              else
                0x1024307162870f183489000041030814a942e5891364cd8316ad1e3d7cfe0416cddc3974ee1c28d1e245952e4499b32a55ad5ec599d3e851a54eddabd7ee5d3064d1b3874f1f4085123489532750a552b58b572fc78b2e4c1876ece1c776fe7cbb77e9d7367d1a756b
          else
            if i < 110 then
              if i < 109 then
                0x9d3e851a54e449952e64dad5ea55b362e5db56efde489532750a4d1b3064e9c4084f1f468972f56a96ac183470f2044103000428410243071628b172648a947cfde3d8301c396cdddba64cd8316ad23c68b121c2e9d7973efdb56bcf9b4e8c9970e0c78b8f0dfbb6ec
              else
                0x489532750a4d1b3064e9c4084f1f468972f56a96ac9d3e851a54e449952e64dad5ea55b362e5db56efde040c0010a1060d1c3c8110c1c409142c9922c5ca1570e5b3776e9f3f78f60c060c593368d62c48f1a143d5af3e6d3a3a75e5cfbf6c383265c58f7eee3c366d
            else
              if i < 111 then
                0x912654b993674fa146953a956b57b166d5bb976f5f183470f2044103000428410243071628b172648a94489532750a4d1b3064e9c4084f1f468972f56a96ac78f5f3f810593360c5ab470e5b3776ea347870a2c4e5cfa75eddf265c3831e2d5af3e6d3a3871dbb37ee
              else
                0x183470f2044103000428410243071628b172648a94912654b993674fa146953a956b57b166d5bb976f5f346cc193a712254c9d4293c7d021448d5aa5cbd62d64cd8316ad1e3d7cfe0416cddc3974ee1c28d1e245c9970e0c78b973e9d7b77cf9b56bd1a76ece1c776f
        else
          if i < 116 then
            if i < 114 then
              if i < 113 then
                0x346cc193a712254c9d4293c7d021448d5aa5cbd62d040c0010a1060d1c3c8110c1c409142c9922c5ca159d3e851a54e449952e64dad5ea55b362e5db56efde6cddc3974ed83164cda357cfde3d8302245850e3c6cf9b56bd1a70e0c997163e9d7973efdb76fd9b78f0
              else
                0x40c0010a1060d1c3c8110c1c409142c9922c5ca15346cc193a712254c9d4293c7d021448d5aa5cbd62d912654b993674fa146953a956b57b166d5bb976f5f60c593368d5b3770e5d3b78f5f3f81061438916347c383265c58f3e6d5af469e5cfa75eddf66dddbf871
            else
              if i < 115 then
                0x6cddc3974ed83164cda357cfde3d8302245850e3c63c7d021448cc19346ce1d4c9d22552a162d54ad7ae0c1c409142c001040c2051c3c60d2240a15244cb96ad5ea55b3628519d3e9d2952e4499b32fdebb72ddaddbf66de3c3469cd9f5eac58f061cb93bf6ebd39f2
              else
                0x3c7d021448cc19346ce1d4c9d22552a162d54ad7ae6cddc3974ed83164cda357cfde3d8302245850e3c600041030814307102450b183470f20449132854b17a14674fa74ab57a956cd8912654b9936edcbf7ad5bd1a7367d7ab76fd9b78f0c187163c997af4efdb973
          else
            if i < 118 then
              if i < 117 then
                0x60c593368d5b3770e5d3b78f5f3f810614389163470c1c409142c001040c2051c3c60d2240a15244cb963c7d021448cc19346ce1d4c9d22552a162d54ad7aea956b57b16654b91266cca14674fa74af5fb76aedcd9b776fe1c7163c1872e4d1a7367d7abb77e7cbaf4
              else
                0xc1c409142c001040c2051c3c60d2240a15244cb9660c593368d5b3770e5d3b78f5f3f810614389163473064d1b3874f1f4085123489532750a552b58b572f952e4499b32a55ad5ec599d3e851a54eddabd7ee5dc58f061cb9366dddbf871cd9f469d5af9f2eddfa75
            else
              if i < 119 then
                0x3064d1b3874f1f4085123489532750a552b58b572f00041030814307102450b183470f20449132854b176cddc3974ed83164cda357cfde3d8302245850e3c69d3e851a54e449952e64dad5ea55b362e5db56efdecd9f469d5af061c58f265ddbf66de3c3a75e5cfbf6
              else
                0x41030814307102450b183470f20449132854b173064d1b3874f1f4085123489532750a552b58b572f60c593368d5b3770e5d3b78f5f3f81061438916347912654b993674fa146953a956b57b166d5bb976f5fc187163c997367d1a756bd9b776fe1c7973e9d7b77

def ccInventory : List ℕ :=
  [0x1,
   0x3,
   0x19,
   0x3f,
   0x81,
   0xc3,
   0x50201,
   0x810081,
   0x8542a1,
   0x999999,
   0xffffff,
   0x19000019,
   0x26000019,
   0x3f00003f,
   0x1040000010000000200000001,
   0x1800004020088000400002010001,
   0x884044018028040a0088404050201,
   0x999999666666999999666666999999,
   0xffffffffffffffffffffffffffffff]

def ccJoins (i : ℕ) : List (ℕ × ℕ × ℕ × List ℕ) :=
  if i < 0x999999 then
    if i < 0x81 then
      if i < 0x19 then
        if i < 0x3 then
          [(1,0x3,0,[]),
           (2,0x3,4,[]),
           (3,0x19,0,[387]),
           (5,0x3,2,[]),
           (6,0x3,16,[]),
           (7,0x81,0,[]),
           (8,0x19,18,[1032]),
           (9,0x81,2,[1161]),
           (10,0x81,4,[1290]),
           (11,0x19,12,[1419]),
           (14,0x3,10,[]),
           (15,0x19,6,[1935]),
           (16,0x81,2,[]),
           (17,0x81,0,[2193]),
           (21,0x3,8,[]),
           (23,0x81,4,[]),
           (24,0x3,64,[]),
           (25,0x81,48,[]),
           (26,0x81,96,[]),
           (27,0x3,64,[3483,539]),
           (29,0x81,72,[]),
           (30,0x19,90,[3870]),
           (31,0x3,0,[3999,6175]),
           (32,0x81,98,[4128]),
           (33,0x1040000010000000200000001,0,[4257,8225,8256]),
           (34,0x1040000010000000200000001,1,[4386,9122,9159]),
           (35,0x81,74,[4515]),
           (36,0x81,100,[4644]),
           (37,0x1040000010000000200000001,3,[4773,11941,11997]),
           (38,0x19,66,[4902]),
           (39,0x81,50,[5031]),
           (40,0x3,2,[5160,9512]),
           (41,0x1040000010000000200000001,2,[5289,10921,10965]),
           (42,0x1040000010000000200000001,5,[5418,14890,14964]),
           (43,0x81,76,[5547]),
           (44,0x81,52,[5676]),
           (45,0x19,60,[5805]),
           (46,0x1040000010000000200000001,4,[5934,13870,13932]),
           (47,0x3,4,[6063,12719]),
           (54,0x3,40,[]),
           (55,0x81,24,[]),
           (56,0x19,42,[7224]),
           (57,0x81,26,[7353]),
           (58,0x81,28,[7482]),
           (59,0x19,36,[7611]),
           (60,0x81,98,[]),
           (61,0x3,40,[7869,2621]),
           (62,0x81,96,[7998]),
           (63,0x1040000010000000200000001,4,[8127,5951,5934]),
           (64,0x1040000010000000200000001,0,[8256,12352,12384]),
           (65,0x3,10,[8385,13249]),
           (67,0x81,74,[]),
           (68,0x1040000010000000200000001,2,[8772,5316,5289]),
           (69,0x81,72,[8901]),
           (70,0x3,8,[9030,10054]),
           (71,0x1040000010000000200000001,1,[9159,9415,9417]),
           (80,0x3,34,[]),
           (81,0x19,30,[10449]),
           (82,0x81,26,[]),
           (83,0x81,24,[10707]),
           (86,0x81,100,[]),
           (87,0x3,16,[11223,13399]),
           (88,0x3,34,[11352,2520]),
           (89,0x1040000010000000200000001,5,[11481,5465,5418]),
           (93,0x1040000010000000200000001,3,[11997,6749,6708]),
           (94,0x81,50,[]),
           (95,0x81,48,[12255]),
           (105,0x3,32,[]),
           (107,0x81,28,[]),
           (111,0x81,76,[]),
           (113,0x3,32,[14577,1649]),
           (119,0x81,52,[])]
        else
          [(2,0x3f,0,[257,130,131]),
           (6,0xc3,0,[769]),
           (8,0xc3,0,[1025,1160,1161,2193,2192]),
           (14,0x3f,6,[1793,142,143]),
           (16,0xc3,0,[2049,2192,2193]),
           (24,0xc3,48,[3073]),
           (26,0xc3,48,[3329,155,3482,3461,669]),
           (30,0x19000019,90,[3841,3870,3998]),
           (32,0xc3,0,[4097,160,4128,161,4257,7714,4513,8269,9037]),
           (36,0xc3,0,[4609,164,4644,4772,4822,11050,11813,9188,9189]),
           (38,0xc3,48,[4865,5030,5031,12255,12254]),
           (40,0xc3,24,[5121,5160,9512,9513,5322,7557,7556]),
           (54,0xc3,24,[6913]),
           (56,0xc3,24,[7169,7352,7353,10707,10706]),
           (60,0xc3,24,[7681,189,7868,7829,2755]),
           (62,0xc3,0,[7937,190,7998,191,8127,3396,8895,5978,5210]),
           (64,0xc3,0,[8193,8256,8384,8385,12352,4326,4327]),
           (80,0x3f,30,[10241,208,209]),
           (82,0xc3,24,[10497,10706,10707]),
           (86,0xc3,0,[11009,215,11222,11241,13551]),
           (88,0xc3,48,[11265,11352,2520,2521,11411,9552,9553]),
           (94,0xc3,48,[12033,12254,12255])]
      else
        if i < 0x3f then
          [(1,0x3f,0,[131,385]),
           (6,0x3f,0,[771,772,518,521,1158,1295,1938,1941]),
           (7,0x999999,0,[899,391,900,519,395,523,1415,1540]),
           (24,0x19000019,0,[3075,3076]),
           (25,0x26000019,0,[3203,409]),
           (30,0x26000019,0,[3843,414,3844,4254,4261,4385,8767,8132,8131]),
           (31,0x3f,0,[3971,415,3999,6175,6179,4656]),
           (54,0x3f,0,[6915,6916,566,569,7350,7505,10470,10473]),
           (55,0x999999,24,[7043,439,7044,567,443,571,7607,9988]),
           (60,0x26000019,0,[7683,7684,572,447,8124,8255,13917,11997,8237,12882,10534,6738]),
           (61,0x26000019,0,[7811,445,7812,8411,8001,7998]),
           (67,0x26000019,0,[8579,8580,579,455,9155,8775,14809,11481,8778,4743,944,5383])]
        else
          [(6,0xffffff,0,[769,770,262,771,390,772,518,773,646,264,392,520,648,1031,1541,521,649]),
           (24,0x3f00003f,0,[3073,3074,3075,3076,3077]),
           (30,0x3f00003f,0,[3841,3842,286,4126,4127,4128,4004,7998,7999,7996,8766,8767,8764]),
           (54,0xffffff,24,[6913,6914,310,6915,438,6916,566,6917,694,312,440,568,696,7223,9989,569,697]),
           (60,0x3f00003f,0,[7681,7682,7683,7684,7685,7996,7997,7998,7999,8000,8001])]
    else
      if i < 0x50201 then
        if i < 0xc3 then
          [(1,0xc3,0,[135]),
           (2,0x810081,0,[263,1666,1677]),
           (3,0x810081,0,[391,899,387,1540,523]),
           (5,0x810081,0,[647,2309,2322]),
           (16,0x810081,0,[2055]),
           (17,0x50201,2,[2183]),
           (24,0xc3,0,[3079,927,3992,4023,7094]),
           (25,0x26000019,90,[3207,921,926]),
           (26,0x1800004020088000400002010001,4,[3335,922,933,4762,4773,6708,8613]),
           (27,0x50201,2,[3463,3483,4635,4644,4612,5201,5206]),
           (29,0x1800004020088000400002010001,2,[3719,925,938,5405,5418,6579,7722]),
           (32,0x50201,2,[4103,928,4128,935,7738,7749]),
           (33,0x810081,0,[4231,4257,4897,4262,10918,10944,8277,9152,2579,10051]),
           (34,0x810081,0,[4359,4386,5794,4397,13869,13895,9196,8263,1932,13244]),
           (35,0x50201,2,[4487,931,4515,940,8633,8638]),
           (40,0x810081,0,[5127,5160,9512,9519,2309,2322]),
           (41,0x810081,0,[5255,937,5289,942,5973,10951,8277,1540,2564]),
           (80,0xc3,0,[10247,983,11216,11247,14313]),
           (81,0x26000019,30,[10375,977,10449]),
           (82,0x1800004020088000400002010001,4,[10503,978,989,11986,11997,14448,15325]),
           (83,0x26000019,90,[10631,979,10707,10716,14547,14556]),
           (89,0x1800004020088000400002010001,2,[11399,985,11481,990,11486,13785,13790])]
        else
          [(2,0x8542a1,2,[257,130,262,263,1540,1667,1676,1677]),
           (16,0x8542a1,2,[2049,144,2055]),
           (24,0x3f00003f,90,[3073,3078,792,3079,920,798,926]),
           (26,0x8542a1,2,[3329,154,3334,3335,3483,3612,3492,3493,2435,2308,2323,2322]),
           (32,0x8542a1,2,[4097,160,928,4128,929,4384,7738,7739,8506,8507]),
           (40,0x8542a1,2,[5121,168,5127,5160,9513,9518,5962,9519,2435,2308,2323,2322]),
           (80,0x3f00003f,30,[10241,208,10246,10247,976,209,977]),
           (82,0x8542a1,2,[10497,210,10502,850,10503,11859,11868,13656,11869,1423,1300,1291,1290])]
      else
        if i < 0x810081 then
          [(1,0x8542a1,0,[137,1153,144,2049,1416,2827,2838,1041]),
           (5,0x8542a1,0,[649,1157,656]),
           (24,0x8542a1,0,[3081,1176,3088,2081,6544,4275,2088,5202,10589,8786,10322]),
           (25,0x884044018028040a0088404050201,5,[3209,1177,3216,2073,3218,2329,1187,2083,2339,4505,4515,6450,2350,5938,5934]),
           (26,0x884044018028040a0088404050201,0,[3337,1178,3344,2074,3346,2330,1191,2087,2343,5031,6800,6802,2338,5026,9417]),
           (27,0x8542a1,0,[3465,1179,3472,6683,6697,3500,6700,1030,1027,2182,1041]),
           (29,0x8542a1,0,[3721,3730,2333,1199,2095,6045,4015,12987,7639,11223,4070,8278,11080,11862,13398])]
        else
          if i < 0x8542a1 then
            [(1,0x8542a1,2,[135,144,2049]),
             (2,0x8542a1,1,[263,898,279]),
             (3,0x999999,0,[391,899,400,387,1539,396,1548]),
             (5,0x8542a1,0,[647,901,656]),
             (24,0x8542a1,2,[3079,927,2079,2975,3992,4023,7094,11703,14647]),
             (25,0x999999,0,[3207,921,3216,3223,2969,2974,6160,6167,2990,5913,5918,5936,5355,13796,13811,9195,13800,5364,9204,8274]),
             (26,0x999999,0,[3335,922,3344,2074,2085,4762,4773,6672,6708,4434,10569,10574,4445,7250,7261,14409,14414]),
             (27,0x8542a1,0,[3463,923,2971,2980,4635,6837,10466,10477,14306,14317]),
             (29,0x999999,0,[3719,925,3735,2973,2986,5405,5418,6551,6579,4331,13792,13799,4340,7659,7668,11488,11495])]
          else
            [(1,0xffffff,0,[133,641,135,137,1153,142,1793,144,2049,146,2305,643,1155,1795,2307]),
             (24,0xffffff,0,[3077,3079,1176,3090,927,1183,1823,2079,2335,2975,3992,3997,4023,7091,5431,7094,7100,7735,10935,11703,13239,14647,5433,6969,7737,10937,13241,14649]),
             (25,0xffffff,0,[3205,665,3207,921,3209,1177,3214,1817,3218,2329,3223,667,3481,3483,3612,3486,6172,3491,6428,3500,9628,3492,12444,3497,3355,3363,6426,3372])]
  else
    if i < 0x1040000010000000200000001 then
      if i < 0x19000019 then
        if i < 0xffffff then
          [(1,0xffffff,0,[131,385,135,136,1025,140,1537,143,1921,144,2049]),
           (24,0xffffff,0,[3079,1048,1432,3084,3091,927,1055,1567,2079,2463,2975,3992,4023,7090,7093,4663,5559,7094,7101,7863,10167,11703,13111,14647]),
           (25,0x999999666666999999666666999999,0,[3203,409,3207,921,3208,1049,3211,1433,3212,1561,3215,1945,3216,2073,3219,2457,3220,2585,3223,2969,926,1054,1438,1566,1950,2078,2462,2590,2974,3869,3866,6159,6160,6164,6167,1570,1954,2082,2466,2594,2978,3763,3379,6579,2081,2593,2977])]
        else
          [(24,0xffffffffffffffffffffffffffffff,0,[3073,3074,3075,3076,3077,3078,792,3079,920,3080,1048,3081,1176,3082,1304,3083,1432,3084,1560,3085,1688,3086,1816,3087,1944,3088,2072,3089,2200,3090,2328,3091,2456,3092,2584,3093,2712,3094,2840,3095,2968,798,926,1054,1182,1310,1438,1566,1694,1822,1950,2078,2206,2334,2462,2590,2718,2846,2974,3866,3867,3868,3869,6158,6159,6160,6161,6164,6165,6166,6167,1568,1696,1824,1952,2080,2208,2336,2464,2592,2720,2848,2976,4145,1697,1825,1953,2081,2209,2337,2465,2593,2721,2849,2977])]
      else
        if i < 0x26000019 then
          [(1,0x3f00003f,0,[131,385,152,155,3457]),
           (6,0x3f00003f,0,[771,390,772,518,521,1158,1161,1688,1691,1692,1295,1938,1941,2121,2125,2122]),
           (7,0x3f00003f,0,[899,391,920,3083,1560,3121,3505,3633,6279,6326,6947,9270,6967,10038,13238]),
           (60,0x3f00003f,0,[7683,7684,7704,3132,7707,3516,10812,10815,10816,10836,10839,11838])]
        else
          if i < 0x3f00003f then
            [(1,0x3f00003f,0,[131,385,153,154,3329]),
             (6,0x3f00003f,0,[771,390,772,518,521,1158,1161,1689,1690,1693,1295,1938,1941,2120,2124,2123]),
             (7,0x999999666666999999666666999999,0,[899,391,900,519,921,3207,922,3335,925,3719,395,523,3211,3339,3723,1415,1540,1561,1562,1565,3208,3336,3720,2457,2458,2461,3248,3376,3760,6155,6156,6152,6163,3380,3764,6667,6664,6704,6708,4765,1573,2469,3877,4773,3763,6536,6580,6707,6579,1578,5418,2977,4777]),
             (60,0x999999666666999999666666999999,0,[7683,444,7684,572,7705,3260,7706,7709,3772,447,575,3263,3775,8124,8127,11524,11549,8154,11610,576,3264,8255,8128,8256,13914,11628,13932,10940,10943,8149,10970,10944,8794,11588,8812,8153,11636,11967,11968,13917,11989,8797,11993,14941,11997,14272,13935,14293,14297,8640,8665,14784,14809]),
             (61,0x3f00003f,0,[7811,445,573,7834,3773,7869,8385,11739,7896,11736,14040,15064,2621,13238,6968,12342,6198,9398,6967])]
          else
            [(6,0xffffffffffffffffffffffffffffff,0,[769,770,262,771,390,772,518,773,646,792,3078,793,3206,794,3334,795,3462,796,3590,797,3718,264,392,520,648,3080,3208,3336,3464,3592,3720,1031,1541,1560,1561,1562,1563,1564,1565,521,649,3081,3209,3337,3465,3593,3721,2328,2329,2330,2331,2332,2333,3120,3248,3376,3504,3632,3760,6152,6156,6153,6157,6154,6162,6155,6163,3378,3506,3634,3762,6408,6409,6410,6411,6448,6449,6450,4635,4637,1700,2340,2468,4004,3635,3763,6578,6451,6579,1701,2341,2469,4005,4772,4773,6666,6667,6706,6707,6708,5418,6835,5541,2082,2850,4776,5544]),
             (60,0xffffffffffffffffffffffffffffff,0,[7681,188,7682,316,7683,444,7684,572,7685,700,7705,3260,7706,7707,3516,7708,3644,7709,3772,189,445,573,701,3261,3517,3645,3773,7868,7869,8452,8453,8476,8477,8514,7870,8002,7892,8125,7871,8126,8148,8127,11524,11525,11548,11549,11586,8538,11610,8253,7872,8254,8255,8128,8256,13890,8556,13914,11628,13932,8381,7873,8382,8383,8129,8384,8257,8385,14658,8562,14682,11634,14700,13938,14706,8637,8639,11587,8640,8641,14659,8661,8771,8663,11843,8664,14147,8665,14915,11712,11713,11733,11735,11736,11737,8667,11739,14189,14957,8896,8897,8920,8921,11968,11969,11992,11993])]
    else
      if i < 0x884044018028040a0088404050201 then
        if i < 0x1800004020088000400002010001 then
          [(1,0x1800004020088000400002010001,3,[161,4225,192,4515,4512,4128,8995,4550,9030,14908,12871,12916,10051,10084]),
           (3,0x1800004020088000400002010001,3,[417,474,11523,387,11561,5251,5289,13862,4957,4968,13909,10884]),
           (5,0x1800004020088000400002010001,3,[673,4229,704,8197,730,6063,3999,6134,15135,15222,4030,10799,6100,12761,11440,3248,1044,8767]),
           (7,0x1800004020088000400002010001,3,[929,4231,960,986,11527,11579,4954,7590,11566,14761,5325,5268,2473,5359]),
           (10,0x1800004020088000400002010001,3,[1313,4234,1290,8842,1349,8901,4644]),
           (23,0x1800004020088000400002010001,3,[2977,4247,3008,8215])]
        else
          [(1,0x884044018028040a0088404050201,5,[144,2049,153,191,195,8577,13825,8598,13846,2817,2838,2239,2840,8855,7831,3010,3053,3001,3061,14487,14471,8932,14564]),
           (3,0x999999666666999999666666999999,0,[400,2051,409,3203,430,5891,447,8067,451,8579,461,9859,470,491,13699,492,13827,387,2068,3220,5908,8084,8596,9876,13716,13844,2563,404,2580,1561,1582,1613,1622,1643,1644,8090,8602,13722,13850,2586,3340,3789,3798,3819,3724,8098,4372,3754,8278]),
           (9,0x884044018028040a0088404050201,5,[1168,1177,3209,1198,5897,1215,1219,1229,1238])]
      else
        if i < 0x999999666666999999666666999999 then
          [(1,0xffffffffffffffffffffffffffffff,0,[137,1153,144,2049,146,2305,154,3329,162,4353,167,4993,171,5505,181,6785,183,190,7937,199,9089,201,9345,211,10625,212,10753,222,12033,226,12545,239,14209,243,14721,1163,2059,2315,3339,4363,5003,5515,6795,7947,9099,9355,10763,12043,12555,14219,14731,1409,1040,1042,1050,1058,1063,1067,1086,1095,1097,1108,1122,1135,1416,2070,2326,3350,5014,5526,6806,7958,9110,9366,12054,12566,14742,2827,2838,2194,2202,2210,2215,2219,2238,2249,2287,1041,3340,5516,6796,9100,9356,12044,12556,2458,2466,2471,2475])]
        else
          if i < 0xffffffffffffffffffffffffffffff then
            [(1,0xffffffffffffffffffffffffffffff,0,[131,385,135,136,1025,140,1537,143,1921,144,2049,153,154,3329,158,161,4225,165,4737,166,4865,169,5249,176,179,6529,183,184,7169,188,7681,191,8065,192,8193,201,9345,202,9473,205,9857,206,9985,209,10369,210,10497,213,10881,214,11009,217,11393,218,11521,221,11905,222,12033])]
          else
            []

def ccSizes (i : ℕ) : ℕ :=
  if i < 0x999999 then
    if i < 0x81 then
      if i < 0x19 then
        if i < 0x3 then
          0x101010101
        else
          0xa06030100
      else
        if i < 0x3f then
          0xa04010000
        else
          0xa04010000
    else
      if i < 0x50201 then
        if i < 0xc3 then
          0xf03000000
        else
          0xf03000000
      else
        if i < 0x810081 then
          0xf03000000
        else
          if i < 0x8542a1 then
            0x501000000
          else
            0xf03000000
  else
    if i < 0x1040000010000000200000001 then
      if i < 0x19000019 then
        if i < 0xffffff then
          0x501000000
        else
          0x501000000
      else
        if i < 0x26000019 then
          0xa00000000
        else
          if i < 0x3f00003f then
            0xa00000000
          else
            0xa00000000
    else
      if i < 0x884044018028040a0088404050201 then
        if i < 0x1800004020088000400002010001 then
          0x600000000
        else
          0x600000000
      else
        if i < 0x999999666666999999666666999999 then
          0x600000000
        else
          if i < 0xffffffffffffffffffffffffffffff then
            0x100000000
          else
            0x100000000

def ccClist (i : ℕ) : List ℕ :=
  if i < 0x999999 then
    if i < 0x81 then
      if i < 0x19 then
        if i < 0x3 then
          [0]
        else
          [0,1]
      else
        if i < 0x3f then
          [0,3,4]
        else
          [0,1,3]
    else
      if i < 0x50201 then
        if i < 0xc3 then
          [0,7]
        else
          [0,1,6,7]
      else
        if i < 0x810081 then
          [0,9,16,18]
        else
          if i < 0x8542a1 then
            [0,7,16,23]
          else
            [0,5,7,9,16]
  else
    if i < 0x1040000010000000200000001 then
      if i < 0x19000019 then
        if i < 0xffffff then
          [0,3,4,7]
        else
          [0,1,3,7,9]
      else
        if i < 0x26000019 then
          [0,3,4,24,27,28]
        else
          if i < 0x3f00003f then
            [0,3,25]
          else
            [0,1,3,24,25,27]
    else
      if i < 0x884044018028040a0088404050201 then
        if i < 0x1800004020088000400002010001 then
          [0,33,64,90,96]
        else
          [0,16,46,63]
      else
        if i < 0x999999666666999999666666999999 then
          [0,9,16,18,34]
        else
          if i < 0xffffffffffffffffffffffffffffff then
            [0,3,7,33,34]
          else
            [0,1,3,7,9,27,33]

def ccColour (i : ℕ) : ℕ :=
  if i < 0x999999 then
    if i < 0x81 then
      if i < 0x19 then
        if i < 0x3 then
          0x0
        else
          0x8
      else
        if i < 0x3f then
          0x2200
        else
          0xa448
    else
      if i < 0x50201 then
        if i < 0xc3 then
          0x200000
        else
          0x680008
      else
        if i < 0x810081 then
          0xc2000008000000
        else
          if i < 0x8542a1 then
            0x600002000000200000
          else
            0x4000c4040018408000
  else
    if i < 0x1040000010000000200000001 then
      if i < 0x19000019 then
        if i < 0xffffff then
          0x601403401202602200
        else
          0x70a52346252264a448
      else
        if i < 0x26000019 then
          0x5803000000000000002200
        else
          if i < 0x3f00003f then
            0x10090000000000000001200
          else
            0x25b2300000000000000a448
    else
      if i < 0x884044018028040a0088404050201 then
        if i < 0x1800004020088000400002010001 then
          0x40000c0000000000000000002000000000000000000000008000000000000000000000000
        else
          0x3200000000000000040000010000000200600000000000080000000000000008000001000000000000
      else
        if i < 0x999999666666999999666666999999 then
          0x8004000c00000400800000032000000208000000400004180000002006001000000800000c2000008000000
        else
          if i < 0xffffffffffffffffffffffffffffff then
            0x4036044044012042030a01180980880580606034048022014038010c8120058118050090401202201201401200
          else
            0x72ed6e76670a52e5268f5bb5af48d18b58b4d6676ed2b522666d2ab949b58b49b4a9dad970a52346252264a448

def ccCtable (i : ℕ) : List ℕ :=
  if i < 0x999999 then
    if i < 0x81 then
      if i < 0x19 then
        if i < 0x3 then
          [0xc104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008020000011]
        else
          [0x800000c104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104124120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002008060000171,
           0x8000000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e41200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b000cb00000031]
      else
        if i < 0x3f then
          [0x800000800000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041241241041041200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000802000000080e0000371,
           0x80000008000000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040f40f4104104120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c480000000085e0000021,
           0x8000080000000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040f40f410410412000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200300000000c4c0000021]
        else
          [0x800008000000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e41241240e40e4120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b0008032c4b0008060000371,
           0x800000800000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041241241241241241200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200802008020081e0000171,
           0x8800000880000141041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e40e4104104140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c4b000000014ac0000032]
    else
      if i < 0x50201 then
        if i < 0xc3 then
          [0x800000c104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104124104104104104104104120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000008060000a91,
           0x8000000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e41041041041041041041200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b000000000000000000cb00000031]
        else
          [0x800008000008000000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041240e41041041041040e41200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032c00000000004b0008060000651,
           0x800000800000800000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041241241041041041041241200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020080000000000020081e0000171,
           0x8000008000000800000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e40e41041041041041241200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b12c000000000000200ca00000171,
           0x8000000800008000000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e41241041041041040e41200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b00080000000004b000ca80000671]
      else
        if i < 0x810081 then
          [0x800000800000800000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041241041241041041041041041041241041041041041041041041041200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000800000000000000002000000000000000000000081e0000971,
           0x800000008000008000000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e41041041041041041041041041041041041041041041041200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e8012c0000000000000003b800000000000000000000009240000021,
           0x8000008000800000000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e4104104104104104104104104104104104104104104104120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ee0012c0000000000000000fa0000000000000000000000b820000021,
           0x80000000800080000000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e41041241041041041041041040e41041041041041041041041041200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c000008000000000000004b00000000000000000000000ca80000b91]
        else
          if i < 0x8542a1 then
            [0x800008000008000000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041241041041041041041040e41041041041041041041041040e4104104104104104104120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000012c000000000000000000004b0000000000000000008060000c91,
             0x800000800000800000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041241041041041041041041241041041041041041041041041241041041041041041041200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000800000000000000000000020000000000000000081e0000a91,
             0x8000008000000800000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e41041041041041041040e4104104104104104104104104124104104104104104104120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b00000000000000012c0000000000000000000000200000000000000000ca00000a91,
             0x8000000800008000000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e41041041041041041041241041041041041041041041040e4104104104104104104120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b000000000000000000800000000000000000004b000000000000000000ca80000b91]
          else
            [0x800080000000800008000000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041241041041041040e41041241040e41041041041040e41041241040e41041041041041200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000012c000008012c00000000004b000002004b000000000000080a0120a91,
             0x800000800008000008000000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e41041041041041241041241040e41041041041041241040e41040e4104104104104120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b0000000000000800008012c0000000000002004b0004b000000000000082a0000971,
             0x800000800000800000800000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041241041041041041241041241041241041041041041241041241041241041041041041200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000080000800008000000000002000020000200000000000085a0000571,
             0x1000080800000880000880000141041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040c4104104104104104104104104104104104104104104104140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012b80000000000000000000000000000000000000014940000032,
             0x800080000008000000800000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e41041041041040e41041241041241041041041040e41040e4104124104104104104120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b000000000012c000008000080000000004b0004b000002000000000000cac0000571]
  else
    if i < 0x1040000010000000200000001 then
      if i < 0x19000019 then
        if i < 0xffffff then
          [0x800000800000800000c104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104124104104124124104104124124104104124124104104124124104104124124104104120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000802000000080200000008020000000802000000080200000008620000371,
           0x800080000008000000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041241041040f40f41041041240f41041040f40f41041040f41241041040f40f410410412000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000012003000000008300000120480000000c002000000c48000000009a20120a81,
           0x800008000080000000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041241041040f40f41041041240f41041040f40f41041040f41241041040f40f410410412000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000c4800000000c80000000c030000012000200001200300000000b440120a81,
           0x10800088800088800001c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e41041041041041041040e41041041041041041041041040e4104104104104104104160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b00000000000000012c000000000000000000004b000000000000000001ca40000033]
        else
          [0x8080000100008800000880000141041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041441041040e40e41041041440e41041040e40e41041040e41441041040e40e410410414000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000012c4b000000014b0000012c4b0000012c004000012c4b000000010120120a92,
           0x808800010800088800010800001c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e41240e41041041241240e41040e41241041041241241040e40e40e41041040e40e4160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b000cb000000008032c0012c0020000000802004b12c4b0000012c4b00182a0000973,
           0x800000800000800000800000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041241241241241241241241241241241241241241241241241241241241241241241241200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200802008020080200802008020080200802008020080200802008020094a0000171,
           0x80000000800000800008000000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041240e40e41241240e40e41241240e40e41241240e40e41241240e40e41241240e40e4120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032c4b0008032c4b0008032c4b0008032c4b0008032c4b0008032c4b000c4c0000371,
           0x888000010800088800009000001c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e40e41241041040e40e40e41041240e41041040e40e41040e4124124104104124124160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b12c002000012c4b12c00000cb0000012c4b0004b000802000000080201c6c0000173]
      else
        if i < 0x26000019 then
          [0x800000800000800000800000800000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041241241041041241041041041041041041041041041041041041041041041041041041041241241041041200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000802000000080000000000000000000000000000000000000000000000000802000000087e0000371,
           0x80008000000000800008000080000000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040f40f41041041241041041041041041041041041041041041041041041041041041041040f40f41041041200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120030000000080000000000000000000000000000000000000000000000120030000000091c0001861,
           0x8080000000008000080000008000000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041141141041040e41041041041041041041041041041041041041041041041041041041040f40f41041041200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120832000012c0000000000000000000000000000000000000000000000000c4800000000a200000341,
           0x80000000008000008000008000080000000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041141141041040e41041041041041041041041041041041041041041041041041041041040f40f4104104120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc82000012c000000000000000000000000000000000000000000000001200300000000aca0000341,
           0x8000000080000000800080000008000000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040f40f41041041241041041041041041041041041041041041041041041041041041041040f40f4104104120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c48000000008000000000000000000000000000000000000000000000000c4800000000b4e0001861,
           0x800000800000008000000800000800000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e40e41041040e4104104104104104104104104104104104104104104104104104104104124124104104120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c4b0000012c000000000000000000000000000000000000000000000000008020000000c500000371]
        else
          if i < 0x3f00003f then
            [0x800000800000c104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104124104104124124104104104104104104104104104104104104104104104104104104104104124124104104120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000802000000000000000000000000000000000000000000000000000080200000008220000371,
             0x8000000800000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e41041040e40e4104104104104104104104104104104104104104104104104104104104104124124104104120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b0000012c4b000000000000000000000000000000000000000000000000000008020000000ca40000371,
             0x880008800000141041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e40e4104104140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c4b000000014b00000032]
          else
            [0x8000800000880001000008800000880000141041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041241241041040c41041041041041041041041041041041041041041041041041041041040e40e41041041400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000802000012b8000000000000000000000000000000000000000000000012c4b0000000102a0000352,
             0x800008000000800000800008000000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e41241240e40e41241041041041041041041041041041041041041041041041041041040e41241240e40e4120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b0008032c4b0008000000000000000000000000000000000000000000004b0008032c4b0008360000371,
             0x800000800000800000800000800000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041241241241241241241041041041041041041041041041041041041041041041041041041241241241241241200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200802008020080000000000000000000000000000000000000000000000200802008020090e0000171,
             0x800000008000008000000800000800000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e40e40e40e40e40e4104104104104104104104104104104104104104104104104104104124124124124124120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b12c4b12c4b12c000000000000000000000000000000000000000000000002008020080200be00000171,
             0x808000000880000100008800000880000141041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e40e41041041441041041041041041041041041041041041041041041041041041041040e40e4104104140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c4b000000010000000000000000000000000000000000000000000000012c4b0000000147c0001872,
             0x800000000800008000000800008000000c1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041240e40e41241240e41041041041041041041041041041041041041041041041041041040e41241240e40e4120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032c4b0008032c0000000000000000000000000000000000000000000004b0008032c4b000c880000371]
    else
      if i < 0x884044018028040a0088404050201 then
        if i < 0x1800004020088000400002010001 then
          [0x800000008008000000080000000c104104104104104104104104104104104104104104104104104104104104104104103efc1041041041041042fc1041041041041041041041041041041041041041041041041041041041041041041041041042fc104104104104104104104104104104104104104104104104104104104104104104104104104104104104104103efc104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104120000000000000000000000000000000000000000000000000000000000100000000000000d38000000000000000000000000000000000000000000000000000000000000009d000000000000000000000000000000000000000000000000000000000000000000000000000360000000000000000000000000000000000000000000000000000000000000000000000000000000000080e0004061,
           0x800000800000800000800000c1041041041041041041041041041041041041041041041041041041041041041041041241041041041041041241041041041041041041041041041041041041041041041041041041041041041041041041041241041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041241041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041200000000000000000000000000000000000000000000000000000000000080000000000000080000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000083e0002171,
           0x8000000800000080000008000000c1041041041041041041041041041041041041041041041041041041041041041041042fc104104104104103efc104104104104104104104104104104104104104104104104104104104104104104104104103efc1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041042fc1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041200000000000000000000000000000000000000000000000000000000009d000000000000010000000000000000000000000000000000000000000000000000000000000000d800000000000000000000000000000000000000000000000000000000000000000000000000034e00000000000000000000000000000000000000000000000000000000000000000000000000000000008540002161,
           0x8000080000800008000000000c1041041041041041041041041041041041041041041041041041041041041041041042fc104104104104103efc104104104104104104104104104104104104104104104104104104104104104104104104103efc1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041042fc104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104120000000000000000000000000000000000000000000000000000000000d38000000000000d80000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000027400000000000000000000000000000000000000000000000000000000000000000000000000000000009460002161,
           0x80008000000008000800000000c104104104104104104104104104104104104104104104104104104104104104104103efc1041041041041042fc1041041041041041041041041041041041041041041041041041041041041041041041041042fc104104104104104104104104104104104104104104104104104104104104104104104104104104104104104103efc104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104120000000000000000000000000000000000000000000000000000000000d800000000000009d000000000000000000000000000000000000000000000000000000000000000d38000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000ad60004061]
        else
          [0x800000800008000000c1041041041041041041041041041041041240e41041041041041041041041041041041041041041041041041041041041040e41041041041041041041041041241041041041041041041041041040e41041041041241041041041041041041041041041041041041041041041041241041041041041041041041041041041041041041041041041041041041040e41041041041041041041041040e410410410410410410410410410410410410410410410412000000000000000000000000000000cb0000000000000000000000000000000000000000000000000012c0000000000000000000000200000000000000000000004b00000000002000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000004b0000000000000000000012c000000000000000000000000000000000000000081e0002e71,
           0x800000800000800000c104104104104104104104104104104104124124104104104104104104104104104104104104104104104104104104104104124104104104104104104104104124104104104104104104104104104124104104104124104104104104104104104104104104104104104104104104124104104104104104104104104104104104104104104104104104104104104124104104104104104104104104124104104104104104104104104104104104104104104104120000000000000000000000000000008020000000000000000000000000000000000000000000000000000800000000000000000000020000000000000000000000002000000000200000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000002000000000000000000000080000000000000000000000000000000000000008460002e71,
           0x8800080080000088000014104104104104104104104104104104103cf41041041041041041041041041041041041041041041041041041041041041041041041041041041041041041044f4104104104104104104104104104104104104103cf41041041041041041041041041041041041041041041041044f4104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104140000000000000000000000000000e8000000000000000000000000000000000000000000000000000000000000000000000000000110000000000000000000000000000000003a000000000000000000000000000000000000000004400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010640002e72,
           0x800800088000000880000141041041041041041041041041041041044f4104104104104104104104104104104104104104104104104104104104104104104104104104104104104104103cf41041041041041041041041041041041041041044f4104104104104104104104104104104104104104104104103cf4104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104140000000000000000000000000000440000000000000000000000000000000000000000000000000000000000000000000000000003a0000000000000000000000000000000001100000000000000000000000000000000000000000e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000143a0003f72]
      else
        if i < 0x999999666666999999666666999999 then
          [0x800080000000800080000000c1041041041041241041041041241041041041040e41041041041041041041040e41041041041241041041041041041041041041040e40e41041041041041041041041041041241041241041041041041041041041040e41041041041041041041241040e41041041041041041041041041040e41041041040e41041041041041241041041041041041041041241041041041041041041040e41041241041041041041041040e4104104104104104104104104120000000000002000000000200000000012c0000000000000000012c0000000000800000000000000000000012c4b0000000000000000000000000200002000000000000000000012c000000000000000002004b000000000000000000000004b000000004b0000000000000800000000000000000008000000000000000012c000008000000000000004b000000000000000000000008460002271,
           0x800000800000800000800000c1041041041041241041041041241041041041041241041041041041041041041241041041041241041041041041041041041041041241241041041041041041041041041041241041241041041041041041041041041241041041041041041041241041241041041041041041041041041041241041041041241041041041041241041041041041041041041241041041041041041041041241041241041041041041041041241041041041041041041041041200000000000020000000002000000000000800000000000000000008000000000800000000000000000000000080200000000000000000000000020000200000000000000000000008000000000000000020000200000000000000000000000020000000002000000000000800000000000000000008000000000000000000080000800000000000000002000000000000000000000090e0000971,
           0x800800000008000008000000c1041041041041241041041040e41041041041041041041041041041041041041041041041040e41041041041041041041041041041041041041041041041041041041041041241041241041041041041041041041041041041041041041041040e41041041041041041041041041041041041041041041041041041041041041241041041041041041041040e41041041041041041041041041040e410410410410410410410410410410410410410410410412000000000000200000004b000000000003e800000000000000000ee000000012c000000000000000000000003ebb800000000000000000000000020000200000000000000000000ee0000000000000004b0000fa00000000000000000000003b800000000fa0000000000008000000000000000012c0000000000000000003e8012c0000000000000003b8000000000000000000000097a0002261,
           0x800008000008000800000000c1041041041041241041041040e41041041041041041041041041041041041041041041041040e41041041041041041041041041041041041041041041041041041041041041241041241041041041041041041041041041041041041041041040e41041041041041041041041041041041041041041041041041041041041041241041041041041041041040e41041041041041041041041041040e410410410410410410410410410410410410410410410412000000000000200000004b00000000000ee0000000000000000003e800000012c00000000000000000000000ee0fa000000000000000000000000200002000000000000000000003e8000000000000004b0003b800000000000000000000000fa00000003b80000000000008000000000000000012c000000000000000000ee0012c0000000000000000fa0000000000000000000000bec0002261,
           0x888800088880001100088880000241041041041040e41041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e41040e41041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040e41041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041800000000004b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b0004b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c00000000000000000000000000000000000000000000000000000000000000000000000000000000000024940000034]
        else
          if i < 0xffffffffffffffffffffffffffffff then
            [0x8888808888800011800110800002c1241041041041041041041041241041041041241041040e40e41041041040e41041041041041241041041041041041041041241041041041240e41041040e41041041040e41041041041041041041241041041041041041041240e41041040e41241041041041041041040e41041040e41041041041041041040e41041041041041041041040e41241041041241241041241041040e40e41041041240e41041040e40e41041040e41241041040e40e41041041a002000000000000000000020000000002000012c4b000000004b0000000000000800000000000000000008000000000cb0000012c000000012c00000000000000000200000000000000000cb0000012c0020000000000000012c000004b00000000000000012c0000000000000000012c002000000080200002000012c4b00000000cb0000012c4b0000012c002000012c4b0000000280a0120a95,
             0x8008800880800010800088800001c0e4104103d13d141041045140e41041045140e4104104104104104104514104104103d141040e4514104104513d141041040e3d141041040e4104104104103d14104104104514103d14104103d140e41041045145141041040e41041041041040e4104103d14514104104104103d14104104104514514104104103d14104104513d141041041040e41041040e40e41040e41041041041041041040e41041041041041041041041040e4104104104104104104164b000000e8ba20000044cb00000044cb00000000000000004480000000e88012c1120000044ba2000012c3a2000012c00000000003a20000000112003a200000e8cb00000044912000012c00000000004b000000e89120000000000e8800000004491200000003a20000044ba200000004b0000012c4b0004b00000000000000012c000000000000000000004b00000000000000000197c0002273,
             0x800000800000800000800000c12410410412412410410412412410410412412410410412412410410412412410410412410412412410410412412410410412412410410412412410410412412410410412412410412410410412412410410412412410410412412410410412412410410412412410410412410412412410410412412410410412412410410412412410410412412410410412412410412410410412412410410412412410410412412410410412412410410412412410410412002000000080200000008020000000802000000080200000008020000000800008020000000802000000080200000008020000000802000000080200002000000080200000008020000000802000000080200000008020000000800008020000000802000000080200000008020000000802000000080200002000000080200000008020000000802000000080200000008020000000b0a0000371,
             0x880808008800010800088800001c0e4104104514514104103d140e4104103d140e4104104104104104103d141041041045141040e3d14104103d145141041040e45141041040e4104104104104514104104103d141045141041045140e4104103d13d141041040e41041041041040e4104104513d14104104104104514104104103d13d14104104104514104103d145141041041040e41041040e40e41040e41041041041041041040e41041041041041041041041040e4104104104104104104164b0000004491200000e8cb000000e8cb0000000000000000e880000000448012c3a200000e8912000012c112000012c000000000011200000003a2001120000044cb000000e8ba2000012c00000000004b00000044ba200000000004480000000e8ba2000000011200000e891200000004b0000012c4b0004b00000000000000012c000000000000000000004b000000000000000001baa0002173,
             0x888800888800001100008900000241041041040e40e41041040e41041041040e41041041041241241041040e41241041040e41041040e41041040e40e41041041040e41041041041241041041240e41041041240e41040e41041040e41041041040e40e41041041041241041041241041041040e40e41041041241040e41241041040e40e41041041240e41041040e40e410410412410410410410410410410410410412412410410410412410410412412410410412410410410412412410410418000000012c4b0000012c000000012c0000000000802000012c002000012c000004b0000012c4b000000004b000000000020000000cb00000000cb0004b0000012c000000012c4b000000000020000000800000012c4b000000008012c002000012c4b00000000cb0000012c4b000000008000000000000000000000000802000000000200000008020000000800000000080200000024380000374]
          else
            [0x8888888088800908800011800110800011800002c1240e41241041041241241041241240e41041240e41240e40e40e41241040e40e40e41040e41241041241241041041241241241040e40e41240e41240e40e41041240e40e41040e41041240e41041241241241041040e41241240e40e40e40e41241240e41041040e41240e41241040e40e40e41041041240e40e41040e40e41041040e41240e41241241241241241241240e41240e40e40e40e41240e41240e40e40e40e40e40e41241241240e40e41241241a0032c00200000008020000200cb0000032c0032c4b12c002004b12c4b0004b000800008020000000802008012c4b000cb000cb12c00000cb12c0012c00000cb00000200802000012c00200cb12c4b12c00200cb0000012c0032c002004b12c4b00000000cb12c0012c4b0000012c0032c0020080200802008032c0032c4b12c4b000cb000cb12c4b12c4b12c002008032c4b0008020285a0000175,
             0x888800888080088880001100008900000980000241041040e40e40e40e40e40e41040e41040e41041041441241241040e40e41241041040e41041040e40e40e40e40e40e40e41040e41041041041241441041240e40e41041240e41040e40e41040e41040e40e40e40e41040e41041241041041241041441040e40e41040e41240e40e41241041040e40e40e41041240e41041040e40e41040e41241040e40e410410414410410414412412410410410412414410412412410410412410414414412412414414418000004b12c4b12c4b12c0012c0012c0000000400802004b12c002000012c000004b12c4b12c4b12c4b0004b000000000020100000cb12c00000cb0004b12c0012c0012c4b12c4b0004b0000020000000800010012c4b0004b000cb12c002000012c4b12c00000cb0000012c4b0004b0008012c4b000000010000000400802000000000201000008020000000800010040080201004020b00000174,
             0x888908888880109080002100011100001980000340c41041041241241041041240c41041041240c41041041041041041041241041041041241040c41241041041241241041040c41241041040c41041041041041241041041041241041241041041240c41041041241241041040c41041041041040c41041041241241041041041041241041041041241241041041041241041041241241041041040c41041040c40c41040c41041041041041041040c41041041041041041041041040c41041041041041041041c4ae00000008020000000cae0000000cae0000000000000000080000000008012b8020000000802000012b802000012b80000000000020000000002000020000000cae0000000802000012b80000000004ae000000080200000000000080000000008020000000002000000080200000004ae000012bcae004ae0000000000000012b800000000000000000004ae000000000000000031b20002176,
             0x888808080880088880001100008900001880000241041041240e40e41241240e41041241040e41041040c41241241041240e41241041040e41041040e41241240e40e41241241040e41041041041240c41041240e41241041240e41040e41241040e41041241240e40e41041241041241041041241040c41040e40e41041241241240e41241041040e40e41241041240e41041040e40e41041241241041241241041040c41041040c41241241041041041240c41041241241041041241040c40c41241240c40c418000000032c4b0008032c000008012c000004ae00802000032c002000012c000004b0008032c4b000802004b000000000032b80000cb00080000cb0004b0008012c000008032c4b0000020000200000008012b8012c4b000002008032c002000012c4b00080000cb0000012c4b0000020080000802000012b800004ae0080200000000032b8000080200000008012bcae008032bcae023080000374,
             0x800000800000800000800000800000800000c12412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412412002008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200bb20000171,
             0x8888888888000889000011800110800019000002c1241240e41041040e40e41041240e41241041241240e40e40e41240e41040e41241241041241241040e40e41041040e40e41241041241241240e40e41240e41040e41240e41041241040e41241041240e40e41041041240e41240e41241240e41240e41241041041240e40e40e41040e41241241041040e41240e41041241241041041240e40e41240e40e41241240e41241240e40e40e41241241240e40e41240e40e41241240e41240e40e40e40e40e40e41a00200cb0000012c4b0000032c0020000200cb12c4b000cb0004b00080200002008012c4b0000012c4b0008000080200cb12c0032c0012c0032c000008012c002000032c4b00000000cb000cb0008032c0032c0020000000cb12c4b0004b000802000012c0032c000008020000000cb12c0032c4b0008032c00200cb12c4b00080200cb12c0032c4b0008032c0032c4b12c4b12c4b002c7c0000975,
             0x800800000080000000800000800008000000c1240e40e41241240e40e41241240e40e41241240e40e41241240e40e41241240e40e41240e41241240e40e41241240e40e41241240e40e41241240e40e41241240e40e41241240e41240e40e41241240e40e41241240e40e41241240e40e41241240e40e41241240e40e41240e41241240e40e41241240e40e41241240e40e41241240e40e41241240e40e41241240e41240e40e41241240e40e41241240e40e41241240e40e41241240e40e41241240e40e4120032c4b0008032c4b0008032c4b0008032c4b0008032c4b0008032c4b000cb0008032c4b0008032c4b0008032c4b0008032c4b0008032c4b0008032c0032c4b0008032c4b0008032c4b0008032c4b0008032c4b0008032c4b000cb0008032c4b0008032c4b0008032c4b0008032c4b0008032c4b0008032c0032c4b0008032c4b0008032c4b0008032c4b0008032c4b0008032c4b000caa0000371]

end QuantumImmanantPetz
