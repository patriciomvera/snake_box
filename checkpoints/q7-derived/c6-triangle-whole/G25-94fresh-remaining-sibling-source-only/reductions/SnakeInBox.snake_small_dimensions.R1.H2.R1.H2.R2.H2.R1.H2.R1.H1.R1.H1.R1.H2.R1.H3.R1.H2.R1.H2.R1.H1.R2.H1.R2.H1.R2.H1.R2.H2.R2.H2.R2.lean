import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefBank : ∃ b : Nat → Nat, b = (fun i : Nat => let page := i/64
  let v : Nat := (if page < 46 then (if page < 23 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x20808001f807c01e807801d007201c006e01b006a01a00660190062018005e017005a01600560150052014004e013004a01200460110042010003e00f003a00e003400c803000b802c00a802800980240088020007801c006801800580140048010003800c00280080018004000524c else 0x40810003f80fc03e80f803d80f403c80f003b80ec03a80e803980e403880e003780dc03680d803580d403480d003380cc03280c803180c403080c002f80bc02e80b802d80b402c80b002b80ac02a80a802980a402880a0027809c026809802580940248090023808c02280880218084) else (if page < 3 then 0x60818005f817c05e817805d817405c817005b816c05a816805981640588160057815c056815805581540548150053814c05281480518144050814004f813c04e813804d813404c813004b812c04a812804981240488120047811c046811804581140448110043810c04281080418104 else (if page < 4 then 0x81020208001fe07f01fa07e01f607d01f207c01ee07b01ea07a01e607901e207801de07701da07601d607501d207401ce07301ca07201c607101c207001be06f01ba06e01b606d01b206c01ae06b01aa06a01a606901a2068019e067019a06601960650192064018e063018a0618184 else 0xa102820a0027e09f027a09e027609d027209c026e09b026a09a0266000c262098025e097025a09602560950252094024e093024a09202460910242090023e08f023a08e023608d023208c022e08b022a08a02260890222088021e087021a08602160850212084020e083020a0820206))) else (if page < 8 then (if page < 6 then 0xc3830c0c283080c183040c083000bf82fc0be82f80bd82f40bc82f00ba80050ba02e40b802dc0b682d80b582d40b482d00b382cc0b282c80b182c40b082c00af82bc0ae82b80ad82b40ac82b00ab82ac0aa82a80a982a40a882a00a7829c0a682980a582940a482900a3028a0a20286 else (if page < 7 then 0xe483900e3838c0e283880e183840e083800df837c0de83780dd83740dc83700db836c0da83680d983640d883600d7835c0d683580d583540d483500d3834c0d283480d183420d0033c0ce83380cd83340cc83300cb832c0ca83280c983240c883200c7831c0c603160c500070c48310 else 0x1048410103840c1028408101840410084000ff83fc0fe83f80fd83f40fc83f00fb83ec0fa83e80f983e40f883e00f783dc0f683d80f583d40f483d00f383cc0f283c80f183c40f083c00ef83bc0ee83b80ed83b40ec83b00eb83ac0ea83a80e983a40e883a00e7839c0e683980e58394)) else (if page < 9 then 0x12584941248490123848c12284881218484120848011f847c11e847811d847411c847011b846a11a04661190462118045e117045a11584541148450113844c11284481118444110844010f843c10e843810d843410c843010b842c10a842810984241088420107841c10684181058414 else (if page < 10 then 0x14585141448510143850c14285081418504140850013f84fc13e84f813d84f413c84f013b84ec13a84e813984e413884e013784dc13684d813584d413484d013384cc13284c813184c413084c012f84bc12e84b812d84b412c84b012b84ac12a84a812984a412884a0127849c1268498 else 0x16585941648590163858c16285881618584160858015f857c15e857815d857415c857015b856c15a856815985641588560157855c156855815585541548550153854c15285481518544150854014f853c14e853814d853414c853014b852c14a852814985241488520147851c1468518)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x187061a18606161850612184060e183060a1820606181060218005fe17f05fa17e05f617d05f217c05ee17b05ea17a05e617905e217805de17705da17605d617505d217405ce17305ca17205c016f85bc16e85b616d000916c85b016b85ac16a85a816985a416885a0167859c1668598 else (if page < 13 then 0x1a7069a1a606961a506921a4068e1a3068a1a206861a106821a0067e19f067a19e067619d067219c066e19b066a19a06661990662198065e197065a19606561950652194064e193064a19206461910642190063e18f063a18e063618d063218c062e18b062a18a06261890622188061e else 0x1c7071a1c607161c507121c4070e1c3070a1c207061c107021c006fe1bf06fa1be06f61bd06f21bc06ee1bb06ea1ba06e61b906e21b806de1b706da1b606d61b506d21b406ce1b306ca1b206c61b106c21b006be1af06ba1ae06b61ad06b21ac06ae1ab06aa1aa06a61a906a21a8069e)) else (if page < 15 then 0x1e7079a1e607961e507921e4078e1e3078a1e207861e107821e0077e1df077a1de07761dd07721dc076e1db076a002c7681d987621d8075e1d7075a1d607561d507521d4074e1d3074a1d207461d107421d0073e1cf073a1ce07361cd07321cc072e1cb072a1ca07261c907221c8071e else (if page < 16 then 0x208081e207081a20608142048810203880c2028808201880420088001ff87fc1fe87f81fd87f41fc87f01fb87ec1fa87e81f907e21f807de1f707da1f607d61f507d21f407ce1f307ca1f207c61f107c21f007be1ef07ba1ee07b61ed07b21ec07ae1eb07aa1ea07a61e907a21e8079e else 0x228089e227089a22608962250892224088e223088a22208862210882220087e21f087a21e087621d087221c086e21b086a21a08662190862218085e217085a21608562150852214084e213084a21208462110842210083e20f083a20e083620d083220c082e20b082a20a08262090822))) else (if page < 20 then (if page < 18 then 0x24a892824989242488920247891c246891824589142448910243890c24289082418904240890023f88fc23e88f823d88f423c88f023b88ec23a88e823988e423888e023788dc23688d823588d423488d023388cc23288c022f88bc22e88b622d08b222c08ae22b08aa22a08a622908a2 else (if page < 19 then 0x26a89a826989a426889a0267899c266899826589942648990263898c26289882618984260898025f897c25e897825d897425c897025b896c25a896825989642588960257895c256895825589542548950253894c25289482518944250894024f893c24e893824d893424c893024b892c else 0x28c0a2e28b0a2a28a0a262888a202870a1a2850a122838a0c282800f0034a082818a042808a0027f89fc27e89f827d89f427c89f027b89ec27a89e827989e427889e027789dc27689d827589d427489d027389cc27289c827189c427089c026f89bc26e89b826d89b426c89b026b89ac)) else (if page < 21 then 0x2ac0aae2ab0aaa2aa0aa62a90aa22a80a9e2a70a9a2a60a962a50a922a40a8e2a30a8a2a20a862a10a822a00a7e29f0a7a29e0a7629d0a7229c0a6e29b0a6a29a0a662990a622980a5e2970a5a2960a562950a522940a4e2930a4a2920a462910a422900a3e28f0a3a28e0a3628d0a32 else (if page < 22 then 0x2cd8b342cc8b302cb8b2c2ca8b282c98b242c88b202c78b1c2c68b182c58b142c48b102c38b0c2c28b082c18b042c00afe2bf0afa2be0af62bd0af22bc0aee2bb0aea2ba0ae62b90ae22b80ade2b70ada2b60ad62b50ad22b40ace2b30aca2b20ac62b10abe2af0aba2ae0ab62ad0ab2 else 0x2ed8bb42ec8bb02eb8bac2ea8ba82e98ba42e88ba02e78b9c2e68b982e58b942e48b902e38b8c2e28b882e18b842e08b802df8b7c2de8b782dd8b742dc8b702db8b6c2da8b682d98b642d88b602d78b5c2d68b582d58b542d48b502d38b4c2d28b482d18b442d08b402cf8b3c2ce8b38))))) else (if page < 34 then (if page < 28 then (if page < 25 then (if page < 24 then 0x30d8c3430c8c3030b8c2c30a8c283098c243088c203078c1c3068c183058c143048c103038c0c3028c083018c043008c002ff8bfc2fe8bf82fd8bf42fc8bf02fb8bec2fa8be82f98be42f88be02f78bdc2f68bd82f58bd42f48bd02f38bcc2f28bc82f18bc42f08bc02ef8bbc2ee8bb8 else 0x3308cc032f8cbc32e8cb832d8cb432c8ca83298ca43288ca03278c9c3268c983258c943248c8e3230c8a3220c863210c823200c7e31f0c7a31e0c7631d0c7231c0c6e31b0c6a31a0c663190c623180c5e3170c5a3160c563150c523140c4e3130c4a3120c4631100113108c3e30f0c38) else (if page < 26 then 0x3508d4034f8d3c34e8d3834d8d3434c8d3034b8d2c34a8d283498d243488d203478d1c3468d183458d143448d103438d0c3428d083418d043408d0033f8cfc33e8cf833d8cf433c8cf033b8cec33a8ce83398ce43388ce03378cdc3368cd83358cd43348cd03338ccc3328cc83318cc4 else (if page < 27 then 0x3708dc036f8dbc36e8db836d8db436c8db036b8dac36a8da83698da43688da03678d9c3668d983658d943648d903638d8c3628d883618d843608d8035f8d7c35e8d7835d8d7435c8d7035b8d6c35a8d683598d643588d603578d5c3568d583558d543548d503538d4c3528d483518d44 else 0x39300170054e4a004ce463910e423900e3e38f0e3a38e0e3638c8e2c38a8e283898e243880e1e3870e1a3860e163850e123840e0e3830e0a3820e063810e023800df837d8df437c8df037b8dec37a8de83798de43788de03778ddc3768dd83758dd43748dd03738dcc3728dc83718dc4))) else (if page < 31 then (if page < 29 then 0x3b38ecc3b28ec83b18ec43b08ec03af8ebc3ae8eb83ad8eb43ac8eb03ab8eac3aa8ea83a98ea43a88ea03a78e9c3a68e983a58e943a48e903a38e8c3a28e863a10e823a00e7e39f0e7a39e0e7639d0e7239c0e6e39b0e6a39a0e663990e623980e5e3970e5a3960e563950e523940e4e else (if page < 30 then 0x3d40f4e3d30f4a3d20f463d10f423d00f3e3cf0f3a3ce0f363cd0f323cc0f2e3cb0f2a3ca0f263c90f223c80f1e3c70f1a3c60f163c50f123c40f0e3c30f0a3c20f063c10f023c00efe3bf0efa3be0ef63bd0ef23bc0eee3bb0eea3ba0ee63b90ee23b80edc3b68ed83b58ed43b48ed0 else 0x3f30fca3f20fc63f1001b3f08fc03ef80193ef0fba3ee0fb63ed0fb23ec0fae3eb0faa3ea0fa63e90fa23e80f9e3e70f9a3e60f963e50f923e40f8e3e30f8a3e20f863e10f823e00f7e3df0f7a3de0f763dd0f723dc0f6e3db0f6a3da0f663d90f623d80f5e3d70f5a3d60f563d50f52)) else (if page < 32 then 0x414104e41290484119044410904040f903c40e903840d903440c903040b902c40a902840990244089020407901c406901840590144049010403900c4029008401900440090003ff8ffc3fe8ff83fd8ff43fc8ff03fb8fec3fa8fe63f90fe23f80fde3f70fda3f60fd63f50fd23f40fce else (if page < 33 then 0x43810de43710da43610d643510d243410ce43310ca43110c242f90bc42e90b842d90b442c90b042b90ac42a90a442890a0427909c42690984259094424908e423108a4219084420908041f907c41e907841d907441c907041b906a41a10664191062418105e417105a41610564151052 else 0x4619184460918045f917c007517845d917445c917045b916c45a1166458115e45691584559152454114c45211464511142450113a44e113644d113244c112e44a912844991244489120447911c444110e44291084419104440910043f90fc43e10f643d10f243c10ee43b10e843990e2)))) else (if page < 40 then (if page < 37 then (if page < 35 then 0x481120248011fe47f11fa47e11f647d11f247c11ee47b11ea47a11e647911e247811de47711da47611d647511d247411ce47311ca47211c647111c247011be46f11ba46e11b646d11b246c11ae46b11aa46a11a646911a2468119e467119a007d19846591944649190463918c4629188 else (if page < 36 then 0x4a192844a0928049f927c49e927849d927449c927049b926c49a926849992644989260497925c496925849592544949250493924a49212464911242490123e48f123a48e123648d123248c122e48b122a48a12264891222488121e487121a48612164851212484120e483120a4821206 else 0x4c193044c093004bf92fc4be92f84bd92f44bc92f04bb92ec4ba92e84b992e44b892e04b792dc4b692d84b592d44b492d04b392cc4b292c84b192c44b092c04af92bc4ae92b84ad92b44ac92b04ab92ac4aa92a84a992a44a892a04a7929c4a692984a592944a492904a3928c4a29288)) else (if page < 38 then 0x4e193844e093804df937c4de93784dd93744dc93704db936c4da93684d993644d893604d7935c4d693584d593544d493504d3934c4d293484d193444d093404cf933c4ce93384cd93344cc93304cb932c4ca93284c993244c893204c7931c4c693184c593144c493104c3930c4c29308 else (if page < 39 then 0x501940450094004ff93fc4fe93f84fd93f44fc93f04fb93ec4fa93e84f993e44f893e04f793dc4f693d84f593d44f493d04f393cc4f293c84f193c44f093c04ef93bc4ee93b84ed93b44ec93b04eb93ac4ea93a84e993a44e893a04e7939c4e693984e593944e493904e3938c4e29388 else 0x5219484520948051f947c51e947851d947451c947051b946c51a946851994645189460517945c516945851594545149450513944c51294485119444510944050f943c50e943850d943450c943050b942c50a942850994245089420507941c506941850594145049410503940c5029408))) else (if page < 43 then (if page < 41 then 0x541150254014fe53f14fa53e14f653d14f253c14ee53b14ea53a14e653914e253814de53714da53614d653514d253414ce53314ca53214c653114c253014be52f14ba52e14b652d14b252c14ae52b14aa52a14a652914a2528149e527149a526149652500215249490523948c5229488 else (if page < 42 then 0x5611582560157e55f157a55e157655d157255c156e55b156a55a15665591562558155e557155a55615565551552554154e553154a55215465511542550153e54f153a54e153654d153254c152e54b152a54a15265491522548151e547151a54615165451512544150e543150a5421506 else 0x5819604580960057f95fc57e95f857d95f457c95f057b95ec57a95e857995e457895e057795dc57695d857595d457495d057395cc57295c657115c257015be56f15ba56e15b656d15b256c15ae56b15aa56a15a656915a2568159e567159a56615965651592564158e563158a5621586)) else (if page < 44 then 0x5a116825a0167e59f167a59e167659d167259c166e59b166a59a16665991662598165e597165a008d65859596545949650593964c59296485919644590964058f963c58e963858d963458c963058b962c58a962858996245889620587961c586961858596145849610583960c5829608 else (if page < 45 then 0x5c117025c016fe5bf16fa5be16f65bd16f25bc16ee5bb16ea5ba16e65b916e25b816de5b716da5b616d65b516d25b416ce5b316ca5b216c65b116c25b016be5af16ba5ae16b65ad16b25ac16ae5ab16aa5aa16a65a916a25a8169e5a7169a5a616965a516925a4168e5a3168a5a21686 else 0x5e117825e0177e5df177a5de17765dd17725dc176e5db176a5da17665d917625d8175e5d7175a5d617565d517525d4174e5d3174a5d217465d117425d0173e5cf173a5ce17365cd17325cc172e5cb172a5ca17265c917225c8171e5c7171a5c617165c517125c4170e5c3170a5c21706)))))) else (if page < 69 then (if page < 57 then (if page < 51 then (if page < 48 then (if page < 47 then 0x60017fe5ff17fa5fe17f65fd17f25fc17ee5fb17ea5fa17e65f917e25f817de5f700275f697d85f597d45f497d05f397cc5f297c85f197c45f097c05ef97bc5ee97b85ed97b45ec97b05eb97ac5ea97a85e997a45e897a0009579e5e7179a5e617965e517925e4178e5e3178a5e21786 else 0x620187e61f187a61e187661d187261c186e61b186a61a18666191862618185e617185a61618566151852614184e613184a61218466111842610183e60f183a60e183660d183260c182e60b182a60a18266091822608181e607181a60618166051812604180e603180a60218066011802) else (if page < 49 then 0x64018fe63f18fa63e18f663d18f263c18ee63b18ea63a18e663918e263818de63718da63618d663518d263418ce63318ca63218c663118c263018be62f18ba62e18b662d18b262c18ae62b18aa62a18a662918a2628189e627189a62618966251892624188e623188a62218866211882 else (if page < 50 then 0x660197e65f197a65e197665d197265c196e65b196a65a19666591962658195e657195a65619566551952654194e653194a65219466511942650193e64f193a64e193664d193264c192e64b192a64a19266491922648191e647191a64619166451912644190e643190a64219066411902 else 0x68019fe67f19fa67e19f667d19f267c19ee67b19ea67a19e667919e267819de67719da67619d667519d267419ce67319ca67219c667119c267019be66f19ba66e19b666d19b266c19ae66b19aa66a19a666919a2668199e667199a66619966651992664198e663198a66219866611982))) else (if page < 54 then (if page < 52 then 0x6a11a826a01a7e69f1a7a69d9a7469c1a6e69b1a6a69a1a666991a626981a5e6971a5a6961a566951a526941a4e6931a4a6921a466911a426901a3e68f1a3a68e1a3668d1a3268c1a2e68b1a2a68a1a266891a226881a1e6871a1a6861a166851a126841a0e6831a0a6821a066811a02 else (if page < 53 then 0x6c09b006bf9afc6be9af86bd9af46bc9af06bb9aec6ba9ae86b99ae46b89ae06b79adc6b69ad86b59ad46b49ad06b39acc6b29ac86b19ac46b09ac06af9abc6ae9ab86ad9ab46ac9ab06ab9aac6aa9aa86a99aa46a89aa06a79a9c6a69a986a59a946a49a906a380296a31a8a6a21a86 else 0x6e01b7e6df1b7a6de1b766dd1b726dc1b6e6db1b6a6da1b666d91b626d81b5e6d71b5a6d61b566d51b526d41b4e6d31b4a6d21b466d11b426d01b3e6cf1b3a6ce1b366cd1b326cc1b2e6cb1b2a6ca1b266c91b226c81b1e6c71b1a6c61b166c51b126c41b0e6c31b0a0009b086c19b04)) else (if page < 55 then 0x7009c006ff9bfc6fe9bf86fd9bf46fc9bf06fb9bec6fa9be86f99be46f89be06f79bdc6f69bd86f59bd46f49bd06f39bcc6f29bc86f19bc46f09bc06ef9bbc6ee9bb86ed9bb46ec9bb06eb9bac6ea9ba86e99ba46e89ba06e79b9c6e69b986e59b946e49b906e39b8c6e29b886e19b82 else (if page < 56 then 0x7209c8071f9c7c71e9c7871d9c7471c9c7071b9c6c71a9c687199c647189c607179c5c7169c587159c547149c507139c4c7129c487119c447109c4070f9c3c70e9c3870d9c3470c9c3070b9c2c70a9c287099c247089c207079c1c7069c187059c147049c107039c0c7029c087019c04 else 0x73f9cfc73e9cf873d1cf273c1cee73b1cea73a1ce67391ce27381cde7371cda7361cd67351cd27341cce7331cca7321cc67311cc27301cbe72f1cba72e1cb600bc02d72d1cb272c1cae72b1caa72a1ca67291ca27281c9e727002b7269c987259c947249c907239c8c7229c887219c84)))) else (if page < 63 then (if page < 60 then (if page < 58 then 0x75e9d7875d9d7475c9d7075b9d6c75a9d687599d647589d607579d5c7569d587558035755003375480317539d4c7529d487519d447509d4074f9d3c74e9d3874d9d3474c9d3074b9d2c74a9d287499d247489d207479d1c7469d187459d147449d107439d0c7429d087419d047409d00 else (if page < 59 then 0x77d1df277c1dee77b1dea77a1de67791de27781dde7771dda7761dd67751dd27741dce7731dca7721dc67711dc27701dbe76f1dba76e1db676d1db276c1dae76b1daa76a1da67691da27681d9e00edd9c7669d987659d947649d90763803900ddd8c7629d887619d847609d8075f9d7c else 0x79d1e7279c1e6e79b1e6a79a1e667991e627981e5e7971e5a7961e567951e527941e4e7931e4a7921e467911e427901e3e78f1e3a78e1e3678d1e3278c1e2e78b1e2a78a1e267891e227881e1e7871e1a7861e167851e127841e0e7831e0a7821e067811e027801dfe77f1dfa77e1df6)) else (if page < 61 then 0x7bd1ef27bc1eee7bb1eea7ba1ee67b91ee27b81ede7b71eda7b61ed67b51ed27b41ece7b31eca7b21ec67b11ec27b01ebe7af1eba7ae1eb67ad1eb27ac1eae7ab1eaa7aa1ea67a91ea27a81e9e7a71e9a7a61e967a51e927a41e8e7a31e8a7a21e867a11e827a01e7e79f1e7a79e1e76 else (if page < 62 then 0x7dd1f727dc1f6e7db1f6a7da1f667d91f627d81f5e7d71f5a7d61f567d51f527d41f4e7d31f4a7d21f467d11f427d01f3e7cf1f3a7ce1f367cd1f327cc1f2e7cb1f2a7ca1f267c91f227c81f1e7c71f1a7c61f167c51f127c41f0e7c31f0a7c21f067c11f027c01efe7bf1efa7be1ef6 else 0x7fc1fee7fb1fea7fa1fe67f91fe27f81fde7f71fda7f61fd67f51fd27f41fce7f31fca7f21fc67f1003f00f5fc27f01fbe7ef1fba7ee1fb67ed1fb27ec1fae7eb1faa7ea1fa67e91fa27e81f9e7e71f9a7e61f967e51f927e41f8e7e31f8a7e21f867e11f827e01f7e7df1f7a7de1f76))) else (if page < 66 then (if page < 64 then 0x81b206a81a20668192062818205e817205a81620568152052814204e813204a81220468112042810203e80f203a80e203680d203280c202e80b202a80a004380980418092022808201e807201a80620168052012804200e803200a802200680120028001ffe7ff1ffa7fe1ff67fd1ff2 else (if page < 65 then 0x83b20ea83a20e683920e283820de83720da83620d683520d283420ce83320ca83220c683120c283020be82f20ba82e20b682d20b282c20ae82b20aa82a20a682920a2828209e827209a82620968252092824208e823208a82220868212082820207e81f207a81e207681d207281c206e else 0x85ba16c85aa168859a164858a160857a15c856a158855a154854a150853a14c852a148851a144850a14084fa13c84ea13884d213284c212e84b212a84a21268492122848211e847211a84621168452112844210e843210a8422106841210284020fe83f20fa83e20f683d20f283c20ee)) else (if page < 67 then 0x87b21ea87a21e601161e4878a1e0877a1dc876a1d8875a1d4874a1d0873a1cc872a1c8871a1c4870a1c086fa1bc86ea1b886da1b486ca1b086ba1ac86aa1a8869a1a4868a1a0867a19c866a198865a194864a190863a18c862a188861a184860a18085fa17c85ea17885da17485ca170 else (if page < 68 then 0x89b226a89a22668992262898225e897225a89622568952252894224e893224a89222468912242890223e88f223a88e223688d223288c222e88b222a88a22268892222888221e887221a88622168852212884220e883220a8822206881220288021fe87f21fa87e21f687d21f287c21ee else 0x8bb22ea8ba22e68b922e28b822de8b722da8b622d68b522d28b422ce8b322ca8b222c68b122c28b022be8af22ba8ae22b68ad22b28ac22ae8ab22aa8aa22a68a922a28a8229e8a7229a8a622968a522928a4228e8a3228a8a222868a122828a0227e89f227a89e227689d227289c226e))))) else (if page < 80 then (if page < 74 then (if page < 71 then (if page < 70 then 0x8db236a8da23668d923628d8235e8d7235a8d623568d523528d4234e8d3234a8d223468d123428d0233e8cf233a8ce23368cd23328cc232e8cb232a8ca23268c923228c8231e8c7231a8c623168c523128c4230e8c3230a8c223068c123028c022fe8bf22fa8be22f68bd22f28bc22ee else 0x8fb23ea8fa23e68f923e28f823de8f723da8f623d68f523d28f423ce8f323ca8f223c68f123c28f023be8ef23ba8ee23b68ed23b28ec23ae8eb23aa8ea23a68e923a28e8239e8e7239a8e623968e523928e4238e8e3238a8e223868e123828e0237e8df237a8de23768dd23728dc236e) else (if page < 72 then 0x91b246a91a24669192462918245e917245a91624569152452914244e913244a91224469112442910243e90f243a90e243690d243290c242e90b242a90a24269092422908241e907241a90624169052412904240e903240a9022406901240290023fe8ff23fa8fe23f68fd23f28fc23ee else (if page < 73 then 0x93b24ea93a24e693924e293824de93724da93624d693524d293424ce93324ca93224c693124c293024be92f24ba92e24b692d24b292c24ae92b24aa92a24a692924a2928249e927249a92624969252492924248e923248a92224869212482920247e91f247a91e247691d247291c246e else 0x95b256a95a25669592562958255e957255a95625569552552954254e953254a95225469512542950253e94f253a94e253694d253294c252e94b252a94a25269492522948251e947251a94625169452512944250e943250a9422506941250294024fe93f24fa93e24f693d24f293c24ee))) else (if page < 77 then (if page < 75 then 0x97b25ea97a25e697925e297825de97725da97625d697525d297425ce97325ca97225c697125c297025be96f25ba96e25b696d25b296c25ae96b25aa96a25a696925a2968259e967259a96625969652592964258e963258a96225869612582960257e95f257a95e257695d257295c256e else (if page < 76 then 0x99b266a99a26669992662998265e997265a99626569952652994264e993264a99226469912642990263e98f263a98e263698d263298c262e98b262a98a26269892622988261e987261a98626169852612984260e983260a9822606981260298025fe97f25fa97e25f697d25f297c25ee else 0x9bb26ea9ba26e69b926e29b826de9b726da9b626d69b526d29b426ce9b326ca9b226c69b126c29b026be9af26ba9ae26b69ad26b29ac26ae9ab26aa9aa26a69a926a29a8269e9a7269a9a626969a526929a4268e9a3268a9a226869a126829a0267e99f267a99e267699d267299c266e)) else (if page < 78 then 0x9db276a9da27669d927629d8275e9d7275a9d627569d527529d4274e9d3274a9d227469d127429d0273e9cf273a9ce27369cd27329cc272e9cb272a9ca27269c927229c8271e9c7271a9c627169c527129c4270e9c3270a9c227069c127029c026fe9bf26fa9be26f69bd26f29bc26ee else (if page < 79 then 0x9fb27ea9fa27e69f927e29f827de9f727da9f627d69f527d29f427ce9f327ca9f227c69f127c29f027be9ef27ba9ee27b69ed27b29ec27ae9eb27aa9ea27a69e927a29e8279e9e7279a9e627969e527929e4278e9e3278a9e227869e127829e0277e9df277a9de27769dd27729dc276e else 0xa1b286aa1a2866a192862a18285ea17285aa162856a152852a14284ea13284aa122846a112842a10283ea0f283aa0e2836a0d2832a0c282ea0b282aa0a2826a092822a08281ea07281aa062816a052812a04280ea03280aa022806a012802a0027fe9ff27fa9fe27f69fd27f29fc27ee)))) else (if page < 86 then (if page < 83 then (if page < 81 then 0xa3b28eaa3a28e6a3928e2a3828dea3728daa3628d6a3528d2a3428cea3328caa3228c6a3128c2a3028bea2f28baa2e28b6a2d28b2a2c28aea2b28aaa2a28a6a2928a2a28289ea27289aa262896a252892a24288ea23288aa222886a212882a20287ea1f287aa1e2876a1d2872a1c286e else (if page < 82 then 0xa5b296aa5a2966a592962a58295ea57295aa562956a552952a54294ea53294aa522946a512942a50293ea4f293aa4e2936a4d2932a4c292ea4b292aa4a2926a492922a48291ea47291aa462916a452912a44290ea43290aa422906a412902a4028fea3f28faa3e28f6a3d28f2a3c28ee else 0xa7b29eaa7a29e6a7929e2a7829dea7729daa7629d6a7529d2a7429cea7329caa7229c6a7129c2a7029bea6f29baa6e29b6a6d29b2a6c29aea6b29aaa6a29a6a6929a2a68299ea67299aa662996a652992a64298ea63298aa622986a612982a60297ea5f297aa5e2976a5d2972a5c296e)) else (if page < 84 then 0xa9aaa68a99aa64a98aa60a97aa5ca96aa58a95aa54a94aa50a93aa4ca92aa48a91aa44a90aa40a8faa3ca8eaa38a8daa34a8caa30a8baa2c011ea2aa8a2a26a892a22a882a1ea872a1aa862a16a852a12a842a0ea832a0aa822a06a812a02a8029fea7f29faa7e29f6a7d29f2a7c29ee else (if page < 85 then 0xabaaae8ab9aae4ab8aae0ab7aadcab6aad8ab5aad4ab4aad0ab3aaccab2aac8ab1aac4ab0aac0aafaabcaaeaab8aadaab4aacaab0aabaaacaaaaaa8aa9aaa4aa8aaa0aa7aa9caa6aa98aa5aa94aa4aa90aa3aa8caa2aa88aa1aa84aa0aa80a9faa7ca9eaa78a9daa74a9caa70a9baa6c else 0xadaab68ad9ab64ad8ab60ad7ab5cad6ab58ad5ab54ad4ab50ad3ab4cad2ab48ad1ab44ad0ab40acfab3caceab38acdab34accab30acbab2cacaab28ac9ab24ac8ab20ac7ab1cac6ab18ac5ab14ac4ab10ac3ab0cac2ab08ac1ab04ac0ab00abfaafcabeaaf8abdaaf4abcaaf0abbaaec))) else (if page < 89 then (if page < 87 then 0xafaabe8af9abe4af8abe0af7abdcaf6abd8af5abd4af4abd0af3abccaf2abc8af1abc4af0abc0aefabbcaeeabb8aedabb4aecabb0aebabacaeaaba8ae9aba4ae8aba0ae7ab9cae6ab98ae5ab94ae4ab90ae3ab8cae2ab88ae1ab84ae0ab80adfab7cadeab78addab74adcab70adbab6c else (if page < 88 then 0xb1aac68b19ac64b18ac60b17ac5cb16ac58b15ac54b14ac50b13ac4cb12ac48b11ac44b10ac40b0fac3cb0eac38b0dac34b0cac30b0bac2cb0aac28b09ac24b08ac20b07ac1cb06ac18b05ac14b04ac10b03ac0cb02ac08b01ac04b00ac00affabfcafeabf8afdabf4afcabf0afbabec else 0xb3aace8b39ace4b38ace0b37acdcb36acd8b35acd4b34acd0b33acccb32acc8b31acc4b30acc0b2facbcb2eacb8b2dacb4b2cacb0b2bacacb2aaca8b29aca4b28aca0b27ac9cb26ac98b25ac94b24ac90b23ac8cb22ac88b21ac84b20ac80b1fac7cb1eac78b1dac74b1cac70b1bac6c)) else (if page < 90 then 0xb5aad68b59ad64b58ad60b57ad5cb56ad58b55ad54b54ad50b53ad4cb52ad48b51ad44b50ad40b4fad3cb4ead38b4dad34b4cad30b4bad2cb4aad28b49ad24b48ad20b47ad1cb46ad18b45ad14b44ad10b43ad0cb42ad08b41ad04b40ad00b3facfcb3eacf8b3dacf4b3cacf0b3bacec else (if page < 91 then 0xb7aade8b79ade4b78ade0b77addcb76add8b75add4b74add0b73adccb72adc8b71adc4b70adc0b6fadbcb6eadb8b6dadb4b6cadb0b6badacb6aada8b69ada4b68ada0b67ad9cb66ad98b65ad94b64ad90b63ad8cb62ad88b61ad84b60ad80b5fad7cb5ead78b5dad74b5cad70b5bad6c else 0x2df8b7dadf4b7cadf0b7badec)))))))
  (v >>> (14*(i%64))) &&& 16383) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6FreshBank : ∃ b : Nat → Nat, b = (fun j : Nat => if j=0 then 0x80000000000000000000000000000000000000000000011012010000024001510010000458045280000000000000010000200000000000 else if j=1 then 0x80000000000000000000000000000000000000000000000000000000000000000010000000000100001000000000020100a00000001000 else
    let page := (j-2)/64
    let k := (j-2)%64
    let pair : Nat × Nat := (if page < 1 then (0x603bb020001bb3f030e0b01a506003020100c04011c42020a01930500201f0a03020f100606020191060001ba0c0c2a0b010703121201810b0018202d12040201ba050403051b030e0203030c19050d027f110001b701020c421c06020303060e28030c0a12170a01030903153f0a03147c090003040821010a151d0802030c0d150a16021a23090103040803090426033c0408700c00021903120a260606444f0a0001be0814040803160c0415040e023e410f0001e9020c140e02040503113f400c000303060332042817423a0a00038433020001bb0803091711080c1912023e18290e00156b28030001b91e1420041005031226082c0c0101d0020803091711080c1912035505240f000180403f030420401f03020c0f030e0902401f03020c0f03060810200b0001803b241d020109151d090018290205201f06027918060001b70a1f01170705140800090910401d03020508050a010e110e00079601a80180055b18010608020f0b00090910401d0302050701050a01110e0f00,382) else (0,0))
    let words := ((List.range pair.2).foldl (fun (s : Nat × Nat × List Nat) i =>
      let (v,pow,rev) := s
      let x := (pair.1 >>> (8*i)) &&& 255
      if x<128 then (0,1,(v+pow*x)::rev) else (v+pow*(x%128),128*pow,rev)) (0,1,[])).2.2.reverse
    let st := words.foldl (fun (s : Nat × Nat × List Nat × List Nat × List Nat) x =>
      let (mode,left,prev,cur,out) := s
      if mode=0 then (1,0,prev,prev.take x,out)
      else if mode=1 then
        if x=0 then (0,0,cur,[],(cur.foldl (fun m k=>m ||| (1 <<< k)) 0)::out)
        else (2,x,prev,cur,out)
      else
        let cur := cur++[cur.getLastD 0+x]
        if left=1 then (0,0,cur,[],(cur.foldl (fun m k=>m ||| (1 <<< k)) 0)::out)
        else (2,left-1,prev,cur,out)) (0,0,[],[],[])
    st.2.2.2.2.reverse[k]?.getD 0) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6MidBank : ∃ b : Nat → Nat,
    b = (fun i : Nat => let r := (Classical.choose c6RefBank) i; if r%2=0 then (if (r/2)<5885 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank) (r/2) else 0x40000000000000008441004048000080804000408000004040850180004000) else (Classical.choose c6FreshBank) (r/2)) ∧ b 0=0x1000010000008000000000000000000010000100000000000 ∧ b 1=0x80000000000000000000000000000000000000000000011012010000024001510010000458045280000000000000010000200000000000 ∧ b 2=0x1000000000000000000000000000000010000000000000000000000010001010250 := by
  refine ⟨_,rfl,?_⟩
  rw [Classical.choose_spec c6RefBank,Classical.choose_spec c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg0 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (0+i.val)%2=0 then (Classical.choose c6RefBank) (0+i.val)/2<5886 else (Classical.choose c6RefBank) (0+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg1 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (64+i.val)%2=0 then (Classical.choose c6RefBank) (64+i.val)/2<5886 else (Classical.choose c6RefBank) (64+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg2 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (128+i.val)%2=0 then (Classical.choose c6RefBank) (128+i.val)/2<5886 else (Classical.choose c6RefBank) (128+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg3 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (192+i.val)%2=0 then (Classical.choose c6RefBank) (192+i.val)/2<5886 else (Classical.choose c6RefBank) (192+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg4 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (256+i.val)%2=0 then (Classical.choose c6RefBank) (256+i.val)/2<5886 else (Classical.choose c6RefBank) (256+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg5 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (320+i.val)%2=0 then (Classical.choose c6RefBank) (320+i.val)/2<5886 else (Classical.choose c6RefBank) (320+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg6 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (384+i.val)%2=0 then (Classical.choose c6RefBank) (384+i.val)/2<5886 else (Classical.choose c6RefBank) (384+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg7 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (448+i.val)%2=0 then (Classical.choose c6RefBank) (448+i.val)/2<5886 else (Classical.choose c6RefBank) (448+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg8 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (512+i.val)%2=0 then (Classical.choose c6RefBank) (512+i.val)/2<5886 else (Classical.choose c6RefBank) (512+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg9 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (576+i.val)%2=0 then (Classical.choose c6RefBank) (576+i.val)/2<5886 else (Classical.choose c6RefBank) (576+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg10 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (640+i.val)%2=0 then (Classical.choose c6RefBank) (640+i.val)/2<5886 else (Classical.choose c6RefBank) (640+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg11 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (704+i.val)%2=0 then (Classical.choose c6RefBank) (704+i.val)/2<5886 else (Classical.choose c6RefBank) (704+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg12 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (768+i.val)%2=0 then (Classical.choose c6RefBank) (768+i.val)/2<5886 else (Classical.choose c6RefBank) (768+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg13 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (832+i.val)%2=0 then (Classical.choose c6RefBank) (832+i.val)/2<5886 else (Classical.choose c6RefBank) (832+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg14 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (896+i.val)%2=0 then (Classical.choose c6RefBank) (896+i.val)/2<5886 else (Classical.choose c6RefBank) (896+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg15 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (960+i.val)%2=0 then (Classical.choose c6RefBank) (960+i.val)/2<5886 else (Classical.choose c6RefBank) (960+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg16 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (1024+i.val)%2=0 then (Classical.choose c6RefBank) (1024+i.val)/2<5886 else (Classical.choose c6RefBank) (1024+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg17 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (1088+i.val)%2=0 then (Classical.choose c6RefBank) (1088+i.val)/2<5886 else (Classical.choose c6RefBank) (1088+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg18 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (1152+i.val)%2=0 then (Classical.choose c6RefBank) (1152+i.val)/2<5886 else (Classical.choose c6RefBank) (1152+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg19 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (1216+i.val)%2=0 then (Classical.choose c6RefBank) (1216+i.val)/2<5886 else (Classical.choose c6RefBank) (1216+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg20 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (1280+i.val)%2=0 then (Classical.choose c6RefBank) (1280+i.val)/2<5886 else (Classical.choose c6RefBank) (1280+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg21 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (1344+i.val)%2=0 then (Classical.choose c6RefBank) (1344+i.val)/2<5886 else (Classical.choose c6RefBank) (1344+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg22 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (1408+i.val)%2=0 then (Classical.choose c6RefBank) (1408+i.val)/2<5886 else (Classical.choose c6RefBank) (1408+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg23 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (1472+i.val)%2=0 then (Classical.choose c6RefBank) (1472+i.val)/2<5886 else (Classical.choose c6RefBank) (1472+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg24 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (1536+i.val)%2=0 then (Classical.choose c6RefBank) (1536+i.val)/2<5886 else (Classical.choose c6RefBank) (1536+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg25 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (1600+i.val)%2=0 then (Classical.choose c6RefBank) (1600+i.val)/2<5886 else (Classical.choose c6RefBank) (1600+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg26 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (1664+i.val)%2=0 then (Classical.choose c6RefBank) (1664+i.val)/2<5886 else (Classical.choose c6RefBank) (1664+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg27 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (1728+i.val)%2=0 then (Classical.choose c6RefBank) (1728+i.val)/2<5886 else (Classical.choose c6RefBank) (1728+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg28 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (1792+i.val)%2=0 then (Classical.choose c6RefBank) (1792+i.val)/2<5886 else (Classical.choose c6RefBank) (1792+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg29 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (1856+i.val)%2=0 then (Classical.choose c6RefBank) (1856+i.val)/2<5886 else (Classical.choose c6RefBank) (1856+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg30 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (1920+i.val)%2=0 then (Classical.choose c6RefBank) (1920+i.val)/2<5886 else (Classical.choose c6RefBank) (1920+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg31 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (1984+i.val)%2=0 then (Classical.choose c6RefBank) (1984+i.val)/2<5886 else (Classical.choose c6RefBank) (1984+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg32 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (2048+i.val)%2=0 then (Classical.choose c6RefBank) (2048+i.val)/2<5886 else (Classical.choose c6RefBank) (2048+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg33 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (2112+i.val)%2=0 then (Classical.choose c6RefBank) (2112+i.val)/2<5886 else (Classical.choose c6RefBank) (2112+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg34 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (2176+i.val)%2=0 then (Classical.choose c6RefBank) (2176+i.val)/2<5886 else (Classical.choose c6RefBank) (2176+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg35 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (2240+i.val)%2=0 then (Classical.choose c6RefBank) (2240+i.val)/2<5886 else (Classical.choose c6RefBank) (2240+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg36 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (2304+i.val)%2=0 then (Classical.choose c6RefBank) (2304+i.val)/2<5886 else (Classical.choose c6RefBank) (2304+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg37 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (2368+i.val)%2=0 then (Classical.choose c6RefBank) (2368+i.val)/2<5886 else (Classical.choose c6RefBank) (2368+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg38 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (2432+i.val)%2=0 then (Classical.choose c6RefBank) (2432+i.val)/2<5886 else (Classical.choose c6RefBank) (2432+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg39 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (2496+i.val)%2=0 then (Classical.choose c6RefBank) (2496+i.val)/2<5886 else (Classical.choose c6RefBank) (2496+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg40 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (2560+i.val)%2=0 then (Classical.choose c6RefBank) (2560+i.val)/2<5886 else (Classical.choose c6RefBank) (2560+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg41 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (2624+i.val)%2=0 then (Classical.choose c6RefBank) (2624+i.val)/2<5886 else (Classical.choose c6RefBank) (2624+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg42 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (2688+i.val)%2=0 then (Classical.choose c6RefBank) (2688+i.val)/2<5886 else (Classical.choose c6RefBank) (2688+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg43 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (2752+i.val)%2=0 then (Classical.choose c6RefBank) (2752+i.val)/2<5886 else (Classical.choose c6RefBank) (2752+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg44 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (2816+i.val)%2=0 then (Classical.choose c6RefBank) (2816+i.val)/2<5886 else (Classical.choose c6RefBank) (2816+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg45 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (2880+i.val)%2=0 then (Classical.choose c6RefBank) (2880+i.val)/2<5886 else (Classical.choose c6RefBank) (2880+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg46 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (2944+i.val)%2=0 then (Classical.choose c6RefBank) (2944+i.val)/2<5886 else (Classical.choose c6RefBank) (2944+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg47 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (3008+i.val)%2=0 then (Classical.choose c6RefBank) (3008+i.val)/2<5886 else (Classical.choose c6RefBank) (3008+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg48 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (3072+i.val)%2=0 then (Classical.choose c6RefBank) (3072+i.val)/2<5886 else (Classical.choose c6RefBank) (3072+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg49 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (3136+i.val)%2=0 then (Classical.choose c6RefBank) (3136+i.val)/2<5886 else (Classical.choose c6RefBank) (3136+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg50 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (3200+i.val)%2=0 then (Classical.choose c6RefBank) (3200+i.val)/2<5886 else (Classical.choose c6RefBank) (3200+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg51 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (3264+i.val)%2=0 then (Classical.choose c6RefBank) (3264+i.val)/2<5886 else (Classical.choose c6RefBank) (3264+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg52 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (3328+i.val)%2=0 then (Classical.choose c6RefBank) (3328+i.val)/2<5886 else (Classical.choose c6RefBank) (3328+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg53 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (3392+i.val)%2=0 then (Classical.choose c6RefBank) (3392+i.val)/2<5886 else (Classical.choose c6RefBank) (3392+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg54 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (3456+i.val)%2=0 then (Classical.choose c6RefBank) (3456+i.val)/2<5886 else (Classical.choose c6RefBank) (3456+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg55 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (3520+i.val)%2=0 then (Classical.choose c6RefBank) (3520+i.val)/2<5886 else (Classical.choose c6RefBank) (3520+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg56 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (3584+i.val)%2=0 then (Classical.choose c6RefBank) (3584+i.val)/2<5886 else (Classical.choose c6RefBank) (3584+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg57 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (3648+i.val)%2=0 then (Classical.choose c6RefBank) (3648+i.val)/2<5886 else (Classical.choose c6RefBank) (3648+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg58 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (3712+i.val)%2=0 then (Classical.choose c6RefBank) (3712+i.val)/2<5886 else (Classical.choose c6RefBank) (3712+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg59 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (3776+i.val)%2=0 then (Classical.choose c6RefBank) (3776+i.val)/2<5886 else (Classical.choose c6RefBank) (3776+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg60 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (3840+i.val)%2=0 then (Classical.choose c6RefBank) (3840+i.val)/2<5886 else (Classical.choose c6RefBank) (3840+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg61 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (3904+i.val)%2=0 then (Classical.choose c6RefBank) (3904+i.val)/2<5886 else (Classical.choose c6RefBank) (3904+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg62 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (3968+i.val)%2=0 then (Classical.choose c6RefBank) (3968+i.val)/2<5886 else (Classical.choose c6RefBank) (3968+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg63 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (4032+i.val)%2=0 then (Classical.choose c6RefBank) (4032+i.val)/2<5886 else (Classical.choose c6RefBank) (4032+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg64 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (4096+i.val)%2=0 then (Classical.choose c6RefBank) (4096+i.val)/2<5886 else (Classical.choose c6RefBank) (4096+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg65 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (4160+i.val)%2=0 then (Classical.choose c6RefBank) (4160+i.val)/2<5886 else (Classical.choose c6RefBank) (4160+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg66 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (4224+i.val)%2=0 then (Classical.choose c6RefBank) (4224+i.val)/2<5886 else (Classical.choose c6RefBank) (4224+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg67 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (4288+i.val)%2=0 then (Classical.choose c6RefBank) (4288+i.val)/2<5886 else (Classical.choose c6RefBank) (4288+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg68 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (4352+i.val)%2=0 then (Classical.choose c6RefBank) (4352+i.val)/2<5886 else (Classical.choose c6RefBank) (4352+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg69 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (4416+i.val)%2=0 then (Classical.choose c6RefBank) (4416+i.val)/2<5886 else (Classical.choose c6RefBank) (4416+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg70 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (4480+i.val)%2=0 then (Classical.choose c6RefBank) (4480+i.val)/2<5886 else (Classical.choose c6RefBank) (4480+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg71 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (4544+i.val)%2=0 then (Classical.choose c6RefBank) (4544+i.val)/2<5886 else (Classical.choose c6RefBank) (4544+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg72 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (4608+i.val)%2=0 then (Classical.choose c6RefBank) (4608+i.val)/2<5886 else (Classical.choose c6RefBank) (4608+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg73 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (4672+i.val)%2=0 then (Classical.choose c6RefBank) (4672+i.val)/2<5886 else (Classical.choose c6RefBank) (4672+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg74 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (4736+i.val)%2=0 then (Classical.choose c6RefBank) (4736+i.val)/2<5886 else (Classical.choose c6RefBank) (4736+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg75 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (4800+i.val)%2=0 then (Classical.choose c6RefBank) (4800+i.val)/2<5886 else (Classical.choose c6RefBank) (4800+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg76 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (4864+i.val)%2=0 then (Classical.choose c6RefBank) (4864+i.val)/2<5886 else (Classical.choose c6RefBank) (4864+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg77 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (4928+i.val)%2=0 then (Classical.choose c6RefBank) (4928+i.val)/2<5886 else (Classical.choose c6RefBank) (4928+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg78 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (4992+i.val)%2=0 then (Classical.choose c6RefBank) (4992+i.val)/2<5886 else (Classical.choose c6RefBank) (4992+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg79 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (5056+i.val)%2=0 then (Classical.choose c6RefBank) (5056+i.val)/2<5886 else (Classical.choose c6RefBank) (5056+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg80 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (5120+i.val)%2=0 then (Classical.choose c6RefBank) (5120+i.val)/2<5886 else (Classical.choose c6RefBank) (5120+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg81 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (5184+i.val)%2=0 then (Classical.choose c6RefBank) (5184+i.val)/2<5886 else (Classical.choose c6RefBank) (5184+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg82 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (5248+i.val)%2=0 then (Classical.choose c6RefBank) (5248+i.val)/2<5886 else (Classical.choose c6RefBank) (5248+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg83 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (5312+i.val)%2=0 then (Classical.choose c6RefBank) (5312+i.val)/2<5886 else (Classical.choose c6RefBank) (5312+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg84 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (5376+i.val)%2=0 then (Classical.choose c6RefBank) (5376+i.val)/2<5886 else (Classical.choose c6RefBank) (5376+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg85 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (5440+i.val)%2=0 then (Classical.choose c6RefBank) (5440+i.val)/2<5886 else (Classical.choose c6RefBank) (5440+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg86 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (5504+i.val)%2=0 then (Classical.choose c6RefBank) (5504+i.val)/2<5886 else (Classical.choose c6RefBank) (5504+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg87 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (5568+i.val)%2=0 then (Classical.choose c6RefBank) (5568+i.val)/2<5886 else (Classical.choose c6RefBank) (5568+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg88 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (5632+i.val)%2=0 then (Classical.choose c6RefBank) (5632+i.val)/2<5886 else (Classical.choose c6RefBank) (5632+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg89 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (5696+i.val)%2=0 then (Classical.choose c6RefBank) (5696+i.val)/2<5886 else (Classical.choose c6RefBank) (5696+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg90 : ∀ i : Fin 64, if (Classical.choose c6RefBank) (5760+i.val)%2=0 then (Classical.choose c6RefBank) (5760+i.val)/2<5886 else (Classical.choose c6RefBank) (5760+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefPg91 : ∀ i : Fin 7, if (Classical.choose c6RefBank) (5824+i.val)%2=0 then (Classical.choose c6RefBank) (5824+i.val)/2<5886 else (Classical.choose c6RefBank) (5824+i.val)/2<36 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6RefBound (i : Nat) (hi : i<5831) : if (Classical.choose c6RefBank) (i)%2=0 then (Classical.choose c6RefBank) (i)/2<5886 else (Classical.choose c6RefBank) (i)/2<36 := by
  by_cases he0_46 : i<2944
  · by_cases he0_23 : i<1472
    · by_cases he0_11 : i<704
      · by_cases he0_5 : i<320
        · by_cases he0_2 : i<128
          · by_cases he0_1 : i<64
            · have h := c6RefPg0 ⟨i-0,by omega⟩
              rw [show 0+(i-0)=i by omega] at h
              exact h
            · have h := c6RefPg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
          · by_cases he2_3 : i<192
            · have h := c6RefPg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
            · by_cases he3_4 : i<256
              · have h := c6RefPg3 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
              · have h := c6RefPg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
        · by_cases he5_8 : i<512
          · by_cases he5_6 : i<384
            · have h := c6RefPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · by_cases he6_7 : i<448
              · have h := c6RefPg6 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
              · have h := c6RefPg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
          · by_cases he8_9 : i<576
            · have h := c6RefPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · by_cases he9_10 : i<640
              · have h := c6RefPg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := c6RefPg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
      · by_cases he11_17 : i<1088
        · by_cases he11_14 : i<896
          · by_cases he11_12 : i<768
            · have h := c6RefPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · by_cases he12_13 : i<832
              · have h := c6RefPg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
              · have h := c6RefPg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
          · by_cases he14_15 : i<960
            · have h := c6RefPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · by_cases he15_16 : i<1024
              · have h := c6RefPg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
              · have h := c6RefPg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
        · by_cases he17_20 : i<1280
          · by_cases he17_18 : i<1152
            · have h := c6RefPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · by_cases he18_19 : i<1216
              · have h := c6RefPg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
              · have h := c6RefPg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
          · by_cases he20_21 : i<1344
            · have h := c6RefPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · by_cases he21_22 : i<1408
              · have h := c6RefPg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
              · have h := c6RefPg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
    · by_cases he23_34 : i<2176
      · by_cases he23_28 : i<1792
        · by_cases he23_25 : i<1600
          · by_cases he23_24 : i<1536
            · have h := c6RefPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := c6RefPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
          · by_cases he25_26 : i<1664
            · have h := c6RefPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · by_cases he26_27 : i<1728
              · have h := c6RefPg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · have h := c6RefPg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
        · by_cases he28_31 : i<1984
          · by_cases he28_29 : i<1856
            · have h := c6RefPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · by_cases he29_30 : i<1920
              · have h := c6RefPg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · have h := c6RefPg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
          · by_cases he31_32 : i<2048
            · have h := c6RefPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · by_cases he32_33 : i<2112
              · have h := c6RefPg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
              · have h := c6RefPg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
      · by_cases he34_40 : i<2560
        · by_cases he34_37 : i<2368
          · by_cases he34_35 : i<2240
            · have h := c6RefPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · by_cases he35_36 : i<2304
              · have h := c6RefPg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · have h := c6RefPg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
          · by_cases he37_38 : i<2432
            · have h := c6RefPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · by_cases he38_39 : i<2496
              · have h := c6RefPg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
              · have h := c6RefPg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
        · by_cases he40_43 : i<2752
          · by_cases he40_41 : i<2624
            · have h := c6RefPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · by_cases he41_42 : i<2688
              · have h := c6RefPg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
              · have h := c6RefPg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
          · by_cases he43_44 : i<2816
            · have h := c6RefPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · by_cases he44_45 : i<2880
              · have h := c6RefPg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
              · have h := c6RefPg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
  · by_cases he46_69 : i<4416
    · by_cases he46_57 : i<3648
      · by_cases he46_51 : i<3264
        · by_cases he46_48 : i<3072
          · by_cases he46_47 : i<3008
            · have h := c6RefPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · have h := c6RefPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
          · by_cases he48_49 : i<3136
            · have h := c6RefPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
            · by_cases he49_50 : i<3200
              · have h := c6RefPg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
              · have h := c6RefPg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
        · by_cases he51_54 : i<3456
          · by_cases he51_52 : i<3328
            · have h := c6RefPg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
            · by_cases he52_53 : i<3392
              · have h := c6RefPg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := c6RefPg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
          · by_cases he54_55 : i<3520
            · have h := c6RefPg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · by_cases he55_56 : i<3584
              · have h := c6RefPg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := c6RefPg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
      · by_cases he57_63 : i<4032
        · by_cases he57_60 : i<3840
          · by_cases he57_58 : i<3712
            · have h := c6RefPg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
            · by_cases he58_59 : i<3776
              · have h := c6RefPg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
              · have h := c6RefPg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
          · by_cases he60_61 : i<3904
            · have h := c6RefPg60 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
            · by_cases he61_62 : i<3968
              · have h := c6RefPg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := c6RefPg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
        · by_cases he63_66 : i<4224
          · by_cases he63_64 : i<4096
            · have h := c6RefPg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
            · by_cases he64_65 : i<4160
              · have h := c6RefPg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
              · have h := c6RefPg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
          · by_cases he66_67 : i<4288
            · have h := c6RefPg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
            · by_cases he67_68 : i<4352
              · have h := c6RefPg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · have h := c6RefPg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
    · by_cases he69_80 : i<5120
      · by_cases he69_74 : i<4736
        · by_cases he69_71 : i<4544
          · by_cases he69_70 : i<4480
            · have h := c6RefPg69 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
            · have h := c6RefPg70 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
          · by_cases he71_72 : i<4608
            · have h := c6RefPg71 ⟨i-4544,by omega⟩
              rw [show 4544+(i-4544)=i by omega] at h
              exact h
            · by_cases he72_73 : i<4672
              · have h := c6RefPg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · have h := c6RefPg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
        · by_cases he74_77 : i<4928
          · by_cases he74_75 : i<4800
            · have h := c6RefPg74 ⟨i-4736,by omega⟩
              rw [show 4736+(i-4736)=i by omega] at h
              exact h
            · by_cases he75_76 : i<4864
              · have h := c6RefPg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := c6RefPg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
          · by_cases he77_78 : i<4992
            · have h := c6RefPg77 ⟨i-4928,by omega⟩
              rw [show 4928+(i-4928)=i by omega] at h
              exact h
            · by_cases he78_79 : i<5056
              · have h := c6RefPg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := c6RefPg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
      · by_cases he80_86 : i<5504
        · by_cases he80_83 : i<5312
          · by_cases he80_81 : i<5184
            · have h := c6RefPg80 ⟨i-5120,by omega⟩
              rw [show 5120+(i-5120)=i by omega] at h
              exact h
            · by_cases he81_82 : i<5248
              · have h := c6RefPg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
              · have h := c6RefPg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
          · by_cases he83_84 : i<5376
            · have h := c6RefPg83 ⟨i-5312,by omega⟩
              rw [show 5312+(i-5312)=i by omega] at h
              exact h
            · by_cases he84_85 : i<5440
              · have h := c6RefPg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · have h := c6RefPg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
        · by_cases he86_89 : i<5696
          · by_cases he86_87 : i<5568
            · have h := c6RefPg86 ⟨i-5504,by omega⟩
              rw [show 5504+(i-5504)=i by omega] at h
              exact h
            · by_cases he87_88 : i<5632
              · have h := c6RefPg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := c6RefPg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
          · by_cases he89_90 : i<5760
            · have h := c6RefPg89 ⟨i-5696,by omega⟩
              rw [show 5696+(i-5696)=i by omega] at h
              exact h
            · by_cases he90_91 : i<5824
              · have h := c6RefPg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · have h := c6RefPg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6MidValid (f : Nat → Bool) (old : ∀ i<5886, ∃ k, (if i<5885 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank) i else 0x40000000000000008441004048000080804000408000004040850180004000 : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) (new : ∀ i<36, ∃ k, ((Classical.choose c6FreshBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) : ∀ i<5831, ∃ k, ((Classical.choose c6MidBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0) := by
  intro i hi
  have rr := c6RefBound i hi
  rw [(Classical.choose_spec c6MidBank).1]
  dsimp only
  by_cases e : (Classical.choose c6RefBank) i%2=0
  · rw [if_pos e] at rr ⊢
    exact old _ rr
  · rw [if_neg e] at rr ⊢
    exact new _ rr
set_option maxHeartbeats 8000000 in
theorem c6Middle (f : Nat → Bool) (h : ∀ i<5831, ∃ k, ((Classical.choose c6MidBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) : ∀ i<5832, ∃ k, (if i<5831 then (Classical.choose c6MidBank) i else 0x80000000000000000000000000000000000000000000011012010000024001510010000458045280000000000000010000000000000000 : Nat).testBit k ∧ f (k/2) = (k%2 == 0) := by
  intro i hi
  split
  · exact h i (by assumption)
  · have a := h 0 (by decide)
    have b := h 1 (by decide)
    rw [(Classical.choose_spec c6MidBank).2.1] at a
    rw [(Classical.choose_spec c6MidBank).2.2.1] at b
    have z := OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6Resolve f 0x1000010000008000000000000000000010000100000000000 0x80000000000000000000000000000000000000000000011012010000024001510010000458045280000000000000010000200000000000 22 a b
    have eq : ((0x1000010000008000000000000000000010000100000000000 : Nat) ^^^ 2^(2*22)) ||| ((0x80000000000000000000000000000000000000000000011012010000024001510010000458045280000000000000010000200000000000 : Nat) ^^^ 2^(2*22+1)) = 0x80000000000000000000000000000000000000000000011012010000024001510010000458045280000000000000010000000000000000 := by decide +kernel
    rwa [eq] at z

def H1 : Prop := ∀ f : Nat → Bool, (∀ i<5886, ∃ k, (if i<5885 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank) i else 0x40000000000000008441004048000080804000408000004040850180004000 : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<36, ∃ k, ((Classical.choose c6FreshBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<5832, ∃ k, (if i<5831 then (Classical.choose c6MidBank) i else 0x80000000000000000000000000000000000000000000011012010000024001510010000458045280000000000000010000000000000000 : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<973, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.H2 := by
  intro h1 h2 f h
  exact h2 f (c6Middle f (c6MidValid f h (h1 f h)))
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2
