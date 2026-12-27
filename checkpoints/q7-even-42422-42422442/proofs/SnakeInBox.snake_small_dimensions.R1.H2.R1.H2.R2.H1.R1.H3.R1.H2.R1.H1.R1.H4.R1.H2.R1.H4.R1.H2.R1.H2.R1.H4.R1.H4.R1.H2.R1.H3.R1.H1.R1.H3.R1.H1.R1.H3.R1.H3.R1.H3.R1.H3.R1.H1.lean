import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit012347
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit012347
namespace Cert012347
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert012347
namespace Q7.Orbit012347
open Cert012347
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s38370 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 7010555471708161441828) (lf 57349)) (node (lf 1946378259) (lf 1008911876090257472) (lf 1946378259) (lf 1946378259)) (node (lf 21475369022) (lf 109963242962996) (lf 21475369022) (lf 21475369022)) (node (lf 1728715) (lf 97865930522636) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605869319544422404) (lf 3506497) (lf 828760199379959850) (lf 79791760605869319544422404)) (node (lf 26940786647049) (lf 8265006115321614434320) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874249) (lf 1004392885984198664) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693605) (lf 1153051256375050252) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828891648401540) (lf 3408249) (lf 140749837844530) (lf 918828891648401540)) (node (lf 130304007577741) (lf 810734797835190300) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465414) (lf 122607895969840) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307900154029) (lf 1098979474081218580) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013707411) (lf 139651063988252) (lf 1153052360450097232) (lf 12013707411)) (node (lf 1089970077883973778) (lf 94568603549726) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 134704738771093) (lf 12349145096) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523833459) (lf 12617924658) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 1597587) (lf 3375385) (lf 855787294299766820) (lf 1597587)) (node (lf 86441664369572064459407374) (lf 83572547584016) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1153027620231151800) (lf 7822338320538517733428) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843421) (lf 7231862344203410636812) (lf 1843421) (lf 1843421))) (node (node (lf 110512261177481) (lf 3391821) (lf 1071960076816597034) (lf 110512261177481)) (node (lf 128105521160357) (lf 918817891967795224) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443769540) (lf 14161182740) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274567) (lf 846767998940528654) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956871) (lf 89619861569552) (lf 1098982775032021054) (lf 9731956871)) (node (lf 11879637135) (lf 1008898681950502940) (lf 11879637135) (lf 11879637135)) (node (lf 44535523156041) (lf 14161510584) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911055) (lf 93469494558756) (lf 16040911055) (lf 16040911055))) (node (node (lf 99516071190675) (lf 954870334661230632) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 139648580960286) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023641) (lf 846767998537875464) (lf 2023641) (lf 2023641)) (node (lf 17248919773) (lf 12752224318) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 1153051257985663012) (lf 13221568645)) (node (lf 1351717) (lf 6346391609265000529936) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 113263388508236) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457348688) (lf 828759097855049740) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10403045515) (lf 3424599) (lf 103366442483760) (lf 10403045515)) (node (lf 1342130965958639626) (lf 94568200896536) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 42336231399437) (lf 14161428530) (lf 42336231399437) (lf 42336231399437)) (node (lf 860201) (lf 12349243412) (lf 860201) (lf 860201))) (node (node (lf 44531361898509) (lf 878294296514854936) (lf 1062953978281427006) (lf 44531361898509)) (node (lf 1071961176731369638) (lf 13825064988) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750363153) (lf 130856045215854) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657384043480219696) (lf 12349390886) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1677910023) (lf 12886237248) (lf 1677910023) (lf 1677910023)) (node (lf 9002857885867424645268) (lf 98967321215016) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385241) (lf 140749837500424) (lf 5973385241) (lf 5973385241)) (node (lf 14093884496544365527102) (lf 17181474884) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11208302727) (lf 3326251) (lf 1062952877293404198) (lf 11208302727)) (node (lf 8412526037914533249156) (lf 98965710602256) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302181895) (lf 7822338327135587500096) (lf 5302181895) (lf 5302181895)) (node (lf 1990887) (lf 1071957875780075532) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017446539126980612) (lf 3244397) (lf 8560145030894435418160) (lf 81000834017446539126980612)) (node (lf 11068532859376786243596) (lf 116558433779736) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912724033677) (lf 950356289404665892) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 828755799856988180) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059465) (lf 548892) (lf 1099008064067895404) (lf 114908697059465)) (node (lf 11215908654132547092496) (lf 954875276826345500) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1008921229322158224) (lf 6493884492663606050824) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16443662517) (lf 129753781469226) (lf 16443662517) (lf 16443662517))) (node (node (lf 10330573011789929414664) (lf 17046986878) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953559221) (lf 9371810772940340330536) (lf 12953559221) (lf 12953559221)) (node (lf 761883) (lf 78074720927756) (lf 761883) (lf 761883)) (node (lf 3227907) (lf 828753601907441700) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 1153018272636338212) (lf 1138821)) (node (lf 86871821664394) (lf 1144019866924638272) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115691421881) (lf 123157382692916) (lf 106115691421881) (lf 106115691421881)) (node (lf 1663131) (lf 107761535320076) (lf 1663131) (lf 1663131))) (node (node (lf 92918464454791) (lf 3195205) (lf 103366442434602) (lf 92918464454791)) (node (lf 97318121824421) (lf 7822320286348798918672) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485861384) (lf 116011094310920) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906709733) (lf 90169483231246) (lf 15906709733) (lf 15906709733))) (node (node (lf 17043571204103) (lf 3506553) (lf 7674701316454277955634) (lf 17043571204103)) (node (lf 130304812884109) (lf 918821190502694940) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644899552838074382) (lf 950373882396278832) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906480301) (lf 1044938477575929876) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 13087522846) (lf 1153052362329145452) (lf 1220629)) (node (lf 29140480991253) (lf 8264916051025648255006) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406036) (lf 129751499767816) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056427) (lf 129754318340146) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1409359877) (lf 3490073) (lf 1062952877159186468) (lf 1409359877)) (node (lf 999903581552459926) (lf 7600743184681767469072) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 9371954894725486215220) (lf 565315) (lf 565315)) (node (lf 794719) (lf 846767998806310924) (lf 794719) (lf 794719))) (node (node (lf 7379454313395251101828) (lf 3359055) (lf 8707746001783609655338) (lf 7379454313395251101828)) (node (lf 128104984289417) (lf 1143997876691763224) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443769480) (lf 116011094409236) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040927463) (lf 140749837549582) (lf 16040927463) (lf 16040927463))) (node (node (lf 13892722831) (lf 9664225296) (lf 1098992670636671056) (lf 13892722831)) (node (lf 16040468623) (lf 954857684640038940) (lf 16040468623) (lf 16040468623)) (node (lf 53331750412361) (lf 127557510299752) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449976913) (lf 12617809956) (lf 7449976913) (lf 7449976913))) (node (node (lf 117108257235077) (lf 13087637548) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702859493557) (lf 7822284265248361283614) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728663) (lf 1153012773199069192) (lf 1728663) (lf 1728663)) (node (lf 16443482301) (lf 15839232108) (lf 16443482301) (lf 16443482301)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 846773498109362214) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 7526983229984559317008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111478853765) (lf 116562057658446) (lf 117111478853765) (lf 117111478853765)) (node (lf 1013431976714764496) (lf 8560081960708442816524) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624500363) (lf 3391835) (lf 1062950678941237296) (lf 13624500363)) (node (lf 1417261) (lf 9371720692151699734552) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 1728700) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108474212521) (lf 129752305074196) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 26939175837705) (lf 878307490654584856) (lf 1044942878306795588) (lf 26939175837705)) (node (lf 1071961176328683662) (lf 900825483422728220) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 123709085573325) (lf 1044951124778221630) (lf 123709085573325) (lf 123709085573325)) (node (lf 16443662515) (lf 127554489745446) (lf 16443662515) (lf 16443662515))) (node (node (lf 253975) (lf 13423370312) (lf 253975) (lf 253975)) (node (lf 170428463366166) (lf 8264952085320225423400) (lf 170428463366166) (lf 170428463366166)) (node (lf 729161) (lf 1062952875280138248) (lf 729161) (lf 729161)) (node (lf 9445881521099734106334) (lf 134154378182736) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13355835527) (lf 3195187) (lf 1153035864956862502) (lf 13355835527)) (node (lf 11342766215) (lf 8264952072126085890064) (lf 11342766215) (lf 11342766215)) (node (lf 13490512007) (lf 8265069192104676802624) (lf 13490512007) (lf 13490512007)) (node (lf 1925315) (lf 882808890453426188) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743115) (lf 3285391) (lf 8560226095687728234544) (lf 95117487743115)) (node (lf 130304007577771) (lf 7527136356769936703512) (lf 130304007577771) (lf 130304007577771)) (node (lf 121509793800333) (lf 116011094540324) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 828759098391920660) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559501) (lf 105557613084700) (lf 8560226103384309628990) (lf 114910844559501)) (node (lf 12953460905) (lf 1144027563506122780) (lf 12953460905) (lf 12953460905)) (node (lf 679955) (lf 1152998479547695112) (lf 679955) (lf 679955)) (node (lf 134705544077493) (lf 97868346441776) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 101715094462601) (lf 900825489529700416) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564735) (lf 98967589650476) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 6051198665889813790732) (lf 1007691) (lf 1007691)) (node (lf 3293443) (lf 8781397866791225835556) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3375377) (lf 8707664933691781955620) (lf 1138823)) (node (lf 1279072873654468620) (lf 1144024269602144328) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 141300197744825) (lf 7600923348458071916596) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510321749) (lf 134149814779916) (lf 6510321749) (lf 6510321749))) (node (node (lf 110512261111943) (lf 3342661) (lf 1071957877793341482) (lf 110512261111943)) (node (lf 101716705222823) (lf 8265060158517142978576) (lf 101716705222823) (lf 101716705222823)) (node (lf 128106595147913) (lf 950357387305697292) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 97866064740366) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961376916589078724614) (lf 3416479) (lf 1153051258925187122) (lf 9961376916589078724614)) (node (lf 8707709976289488486540) (lf 1144001175226662940) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 113813078204559) (lf 140751649767472) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927759) (lf 140750106034196) (lf 7449927759) (lf 7449927759))) (node (node (lf 29139004497941) (lf 878307491057238046) (lf 29139004497941) (lf 29139004497941)) (node (lf 1387172460461588500) (lf 7379508364282998194206) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 729159) (lf 6493992579054663139336) (lf 729159) (lf 729159)) (node (lf 17249034477) (lf 12752191550) (lf 17249034477) (lf 17249034477)))) (node (node (node (lf 2483134469) (lf 3440925) (lf 7674701308757696561188) (lf 2483134469)) (node (lf 303139) (lf 810727101253779472) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 116561118134336) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 6567806579146423091212) (lf 1843423) (lf 1843423))) (node (node (lf 1138699) (lf 3539279) (lf 9003074050948594499626) (lf 1138699)) (node (lf 8560081976655523119240) (lf 7379409281792660979736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302214667) (lf 14966620196) (lf 5302214667) (lf 5302214667)) (node (lf 16040911047) (lf 1062952875682791438) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671480967) (lf 918841536031588368) (lf 1099005864776204392) (lf 10671480967)) (node (lf 12819193999) (lf 918833285130780700) (lf 12819193999) (lf 12819193999)) (node (lf 5436465169) (lf 134155385372788) (lf 5436465169) (lf 5436465169)) (node (lf 7449747505) (lf 127554355527716) (lf 7449747505) (lf 7449747505))) (node (node (lf 954846693886673028) (lf 13087703092) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996881045) (lf 9371846796239801221150) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023623) (lf 8560081958509419560968) (lf 2023623) (lf 2023623)) (node (lf 1153058959936684220) (lf 114361960628286) (lf 1153058959936684220) (lf 1153058959936684220)))) (node (node (node (lf 1105927) (lf 3162407) (lf 7674647266661679644710) (lf 1105927)) (node (lf 95119098552453) (lf 92368640737296) (lf 95119098552453) (lf 95119098552453)) (node (lf 7822338331541218279556) (lf 139652204838996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876647) (lf 828760197366693900) (lf 876647) (lf 876647))) (node (node (lf 42333143932939) (lf 3440993) (lf 882808892869345328) (lf 42333143932939)) (node (lf 24741897609229) (lf 7527082313574408159256) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 15571083368) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1049465172316979368) (lf 6272631656766815633428) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10035244958226898321416) (lf 89620801110044) (lf 1062963873886077008) (lf 10035244958226898321416)) (node (lf 3288703017) (lf 1008911876090232860) (lf 3288703017) (lf 3288703017)) (node (lf 123709085573265) (lf 1098994321514725456) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007157) (lf 17181229094) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 13826023502) (lf 10268893319) (lf 10268893319)) (node (lf 106115288604825) (lf 113260972589096) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564368585) (lf 8560145008904202862600) (lf 14564368585) (lf 14564368585)) (node (lf 9408965512754617893054) (lf 17181769832) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1122313) (lf 3359031) (lf 1153051258119880742) (lf 1122313)) (node (lf 1035920284480454790) (lf 112159850332176) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486430125394151096454) (lf 9371954901322555981888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1597603) (lf 1071960074803331084) (lf 1597603) (lf 1597603))) (node (node (lf 112709673787525) (lf 3457393) (lf 9003074054247129382960) (lf 112709673787525)) (node (lf 103915460059277) (lf 9371810764144247308312) (lf 103915460059277) (lf 103915460059277)) (node (lf 8117504253868195217548) (lf 140751649669156) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 1153018271562596372) (lf 1941613) (lf 1941613))) (node (node (lf 7674638247921714299016) (lf 112161125400604) (lf 1153055657777070142) (lf 7674638247921714299016)) (node (lf 97318390276241) (lf 6641584558137745408030) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728659) (lf 81372987424776) (lf 1728659) (lf 1728659)) (node (lf 139654554599654) (lf 107763951239216) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 828746454143238280) (lf 918841539252813888) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523341855) (lf 109962706092076) (lf 8523341855) (lf 8523341855)) (node (lf 1827037) (lf 846758103201513484) (lf 1827037) (lf 1827037)) (node (lf 3482023) (lf 828755800930730020) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 3522833) (lf 1044936279626416164) (lf 1204363)) (node (lf 10551960965571011592206) (lf 684626310076760080) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 141300197728433) (lf 7527172400960118521908) (lf 141300197728433) (lf 141300197728433)) (node (lf 6241820701) (lf 6567779557548658819084) (lf 6241820701) (lf 6241820701))) (node (node (lf 110511187370117) (lf 3424585) (lf 882808892466692138) (lf 110511187370117)) (node (lf 101716705222821) (lf 810731499300290584) (lf 101716705222821) (lf 101716705222821)) (node (lf 128106595131529) (lf 1098994316951322636) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 129751902421006) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365067) (lf 3441023) (lf 134153036562548) (lf 87420906365067)) (node (lf 12819243179) (lf 900812289282998300) (lf 12819243179) (lf 12819243179)) (node (lf 8781650092566125297806) (lf 116011094655026) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718443) (lf 1153049057888632852) (lf 17114718443) (lf 17114718443))) (node (node (lf 46732801187861) (lf 11275624488) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025331) (lf 112160789856286) (lf 134702591025331) (lf 134702591025331)) (node (lf 12617996333166321254422) (lf 8781388844198808289288) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 16846266557) (lf 15839199340) (lf 16846266557) (lf 16846266557)))) (node (node (node (lf 4630814725) (lf 3359007) (lf 8707908128071660404772) (lf 4630814725)) (node (lf 1351843) (lf 918813493921284112) (lf 1351843) (lf 1351843)) (node (lf 42336097181701) (lf 113263120072776) (lf 42336097181701) (lf 42336097181701)) (node (lf 1843297) (lf 7231889365801174908940) (lf 1843297) (lf 1843297))) (node (node (lf 9597722763) (lf 3473749) (lf 828760199782613040) (lf 9597722763)) (node (lf 1342096881098178570) (lf 7379454317788934766616) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 15772278987) (lf 14966669354) (lf 15772278987) (lf 15772278987)) (node (lf 9076870068535266164902) (lf 91269397528596) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600770206283894702214) (lf 1144021517400522768) (lf 140753327554668) (lf 7600770206283894702214)) (node (lf 16040583335) (lf 1144013269854748700) (lf 16040583335) (lf 16040583335)) (node (lf 6510223437) (lf 122609506680912) (lf 6510223437) (lf 6510223437)) (node (lf 7047094321) (lf 17181212708) (lf 7047094321) (lf 7047094321))) (node (node (lf 954862087250813060) (lf 1144013272338382900) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 6936804533563976614036) (lf 8265069173412979130398) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 103366442156040) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 114362363281476) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617368583) (lf 3162411) (lf 140749837746214) (lf 2617368583)) (node (lf 99517413499013) (lf 9371702673355143708688) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 7822320312737077985344) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 103366442188812) (lf 1990885) (lf 1990885))) (node (node (lf 42333143965709) (lf 3539297) (lf 1071960077219250224) (lf 42333143965709)) (node (lf 59926672416805) (lf 105563317338136) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871749) (lf 16376389748) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742763) (lf 8707601874500905631764) (lf 7315742763) (lf 7315742763))) (node (node (lf 79724190736521) (lf 107213658325020) (lf 1071984267280367720) (lf 79724190736521)) (node (lf 35737416572945) (lf 954873077803057180) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085524113) (lf 1099008065611399276) (lf 123709085524113) (lf 123709085524113)) (node (lf 7852564533) (lf 12617859114) (lf 7852564533) (lf 7852564533))) (node (node (lf 13745439023113) (lf 15033720928) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716906541208) (lf 7379562412976084877352) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564270233) (lf 8707908112678497615880) (lf 14564270233) (lf 14564270233)) (node (lf 17248821441) (lf 17181818990) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 40134926016521) (lf 3375425) (lf 7231916403891613597738) (lf 40134926016521)) (node (lf 57727112241189) (lf 139647641436176) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 8265069198701746569292) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 1153029266142167052) (lf 7047258181) (lf 7047258181))) (node (node (lf 918813498284261508) (lf 3277173) (lf 103366442500146) (lf 918813498284261508)) (node (lf 97318390243469) (lf 9371846792941266337816) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 116011094556710) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315497005) (lf 882806691967041556) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 116561319460892) (lf 1153049061109858372) (lf 1204243)) (node (lf 1466419) (lf 7527028273677414498334) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 90169080578056) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 206715971502168) (lf 130853695766576) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 972878684850667656) (lf 954868685058244672) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17114325151) (lf 123156845821996) (lf 17114325151) (lf 17114325151)) (node (lf 1810587) (lf 90169349013516) (lf 1810587) (lf 1810587)) (node (lf 3211529) (lf 9002776810074652622884) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3244301) (lf 8560081973902582349860) (lf 90117)) (node (lf 1946378251) (lf 1008913531800387648) (lf 1946378251) (lf 1946378251)) (node (lf 175926223028272) (lf 112162266251316) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056403) (lf 12349177868) (lf 2056403) (lf 2056403))) (node (node (lf 79791760605869320014209030) (lf 3522881) (lf 846774597889441834) (lf 79791760605869320014209030)) (node (lf 57727649128485) (lf 9371810759746200797200) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877828) (lf 1004393985495842824) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564549) (lf 1153052355886694412) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3424633) (lf 1044938479589195826) (lf 1171471)) (node (lf 103915460010125) (lf 10603446300) (lf 103915460010125) (lf 103915460010125)) (node (lf 100948774286038799349235726) (lf 116011094638640) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906676941) (lf 140749837598740) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013723795) (lf 756694358199435294) (lf 1153051262549065832) (lf 12013723795)) (node (lf 1089970077883973778) (lf 7379472335485979164702) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 134704470204565) (lf 12617580552) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523833451) (lf 104465550524466) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 7158066364012550996100) (lf 3408153) (lf 882808892064038948) (lf 7158066364012550996100)) (node (lf 87421577519247) (lf 7084234350616960499728) (lf 87421577519247) (lf 87421577519247)) (node (lf 1153027620231151792) (lf 9371864822732938641460) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 14832804045) (lf 8707601870102859120652) (lf 14832804045) (lf 14832804045))) (node (node (lf 110512261243017) (lf 3440973) (lf 1098981674580869162) (lf 110512261243017)) (node (lf 128104447385737) (lf 927825091356753944) (lf 128104447385737) (lf 128104447385737)) (node (lf 7969930299079227113608) (lf 14966489108) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274535) (lf 846770197963816974) (lf 7047274535) (lf 7047274535))) (node (node (lf 113809185431687) (lf 107212047613968) (lf 1098986073566904388) (lf 113809185431687)) (node (lf 16040468647) (lf 1144006672784883740) (lf 16040468647) (lf 16040468647)) (node (lf 53331750412365) (lf 116011228921918) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718415) (lf 96768029491236) (lf 17114718415) (lf 17114718415))) (node (node (lf 117108257235091) (lf 1008898686447255592) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573477) (lf 7379562407478526738462) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777815) (lf 8560036922513145774088) (lf 1777815) (lf 1777815)) (node (lf 17248919741) (lf 13154877508) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 10000375941) (lf 3522847) (lf 1153055656032239652) (lf 10000375941)) (node (lf 29140078370853) (lf 86871082516496) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840344261) (lf 116561923440716) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457315920) (lf 846773496364531724) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 11476787339) (lf 3473751) (lf 855785096081817648) (lf 11476787339)) (node (lf 11611234443) (lf 7527046284777389129752) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 1507411) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047028777) (lf 12617678868) (lf 7047028777) (lf 7047028777))) (node (node (lf 26939175854089) (lf 10939990040) (lf 1071961177536184382) (lf 26939175854089)) (node (lf 1071953479747289230) (lf 14227767324) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 5436416017) (lf 130856850522222) (lf 5436416017) (lf 5436416017)) (node (lf 1990771) (lf 12617826342) (lf 1990771) (lf 1990771))) (node (node (lf 204823) (lf 12885450816) (lf 204823) (lf 204823)) (node (lf 4228276263) (lf 7379508369780556333096) (lf 4228276263) (lf 4228276263)) (node (lf 6510288969) (lf 882808890184990728) (lf 6510288969) (lf 6510288969)) (node (lf 141304358953199) (lf 127557308317776) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13355786375) (lf 3391789) (lf 1071960076548161574) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 7084360451406527102992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 8265060184905422045248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 1098979473544347660) (lf 1892547) (lf 1892547))) (node (node (lf 81000834017453136398098442) (lf 3342701) (lf 1153025970023153712) (lf 81000834017453136398098442)) (node (lf 97318390292645) (lf 123155503644696) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301325) (lf 1004399484933111844) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726059) (lf 846770198366470164) (lf 15906726059) (lf 15906726059))) (node (node (lf 114910844559503) (lf 1597468) (lf 140753327587436) (lf 114910844559503)) (node (lf 11879686313) (lf 1008918473160097820) (lf 11879686313) (lf 11879686313)) (node (lf 1008921229187940496) (lf 846753704886501384) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443547861) (lf 130853293113386) (lf 16443547861) (lf 16443547861))) (node (node (lf 1261056275853262856) (lf 17046683715) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12953559213) (lf 7822320299542938452008) (lf 12953559213) (lf 12953559213)) (node (lf 778267) (lf 846754804666581004) (lf 778267) (lf 778267)) (node (lf 3252619) (lf 846768000416923684) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 828760198977306660) (lf 1204357)) (node (lf 1279038238836817932) (lf 1144021520621748288) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691421873) (lf 139650057355316) (lf 106115691421873) (lf 106115691421873)) (node (lf 2056347) (lf 114358605185036) (lf 2056347) (lf 2056347))) (node (node (lf 110510650499207) (lf 3227973) (lf 855785095679164458) (lf 110510650499207)) (node (lf 101716168335525) (lf 8265042144118633463824) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614661) (lf 950340894631034892) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 91268994875406) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789811215) (lf 3539321) (lf 1153025970157371442) (lf 43432789811215)) (node (lf 6936768500368374268044) (lf 927828389891653660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300559) (lf 1044951123838697520) (lf 114912858300559) (lf 114912858300559)) (node (lf 1067481769849749676) (lf 1062952876085444628) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 15944596496403) (lf 864777994168983582) (lf 1153055660864077932) (lf 15944596496403)) (node (lf 64324987412517) (lf 9371720695450234617886) (lf 64324987412517) (lf 64324987412517)) (node (lf 9002984002601856041108) (lf 134149546344456) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114816755) (lf 134152364916786) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2483101701) (lf 3522841) (lf 1071960076413943844) (lf 2483101701)) (node (lf 999903581552459918) (lf 7822104113566684741648) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 581699) (lf 109964048269376) (lf 581699) (lf 581699)) (node (lf 778319) (lf 8560036924712169029644) (lf 778319) (lf 778319))) (node (node (lf 7379454317793297612932) (lf 3440975) (lf 1153029268155433002) (lf 7379454317793297612932)) (node (lf 128105521160329) (lf 6346391613663047041048) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443753096) (lf 950367283447365652) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577798375) (lf 882808890587643918) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480971) (lf 13087408144) (lf 140751448506448) (lf 10671480971)) (node (lf 12819194023) (lf 12080021532) (lf 12819194023) (lf 12819194023)) (node (lf 5436465225) (lf 127558315606120) (lf 5436465225) (lf 5436465225)) (node (lf 7449976881) (lf 104464611000356) (lf 7449976881) (lf 7449976881))) (node (node (lf 117110136316053) (lf 1008900885470511148) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 8265006123018195828766) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827015) (lf 846770197561163784) (lf 1827015) (lf 1827015)) (node (lf 15906611389) (lf 15973449838) (lf 15906611389) (lf 15906611389)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 8560081975002093977638) (lf 13221666949)) (node (lf 88255274414891845003001860) (lf 7600770206279531741200) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377247941) (lf 123159127523406) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153045214564942040) (lf 8707655913298387664908) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1155085) (lf 3318163) (lf 1098979475960266800) (lf 1155085)) (node (lf 26941055131685) (lf 98966247473176) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947140) (lf 1827004) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108541542600) (lf 130851816718356) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 44531361882121) (lf 1008913529116033048) (lf 1071964476071067716) (lf 44531361882121)) (node (lf 1450033) (lf 918839882200645660) (lf 1450033) (lf 1450033)) (node (lf 114912858316945) (lf 1062965523690389572) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577880243) (lf 129753513033766) (lf 16577880243) (lf 16577880243))) (node (node (lf 188423) (lf 13691543628) (lf 188423) (lf 188423)) (node (lf 106115288703145) (lf 105564391079976) (lf 106115288703145) (lf 106115288703145)) (node (lf 5973286937) (lf 1071960074534895624) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099733975230) (lf 17181573200) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208417415) (lf 3227955) (lf 8707908129171172032550) (lf 11208417415)) (node (lf 15503532199) (lf 9371756716550672252944) (lf 15503532199) (lf 15503532199)) (node (lf 15503843527) (lf 9371873836529263165504) (lf 15503843527) (lf 15503843527)) (node (lf 1925283) (lf 936852085981970444) (lf 1925283) (lf 1925283))) (node (node (lf 112709673787531) (lf 3375473) (lf 1153035865627951152) (lf 112709673787531)) (node (lf 103915460059301) (lf 7600923333064909127704) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886822541) (lf 122608164306980) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846250155) (lf 846773496901402644) (lf 16846250155) (lf 16846250155))) (node (node (lf 114910844559497) (lf 107215269134364) (lf 9002947961154144174142) (lf 114910844559497)) (node (lf 11879653521) (lf 1008922871206674460) (lf 11879653521) (lf 11879653521)) (node (lf 1745107) (lf 78074452492296) (lf 1745107) (lf 1745107)) (node (lf 1103514964915290292) (lf 12349472816) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 101715094446217) (lf 900825483422752832) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592287) (lf 8264952087519248678956) (lf 4362592287) (lf 4362592287)) (node (lf 614427) (lf 6272559594774731063308) (lf 614427) (lf 614427)) (node (lf 3318163) (lf 1153012775078117412) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3440913) (lf 1153019372147982372) (lf 1204359)) (node (lf 10478164980977407000588) (lf 1008918479804039244) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197744817) (lf 7822284277342989189172) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510321741) (lf 17181016076) (lf 6510321741) (lf 6510321741))) (node (node (lf 84122371432581) (lf 3162439) (lf 1098979475557613610) (lf 84122371432581)) (node (lf 128104984289447) (lf 8265069165716397735952) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035269) (lf 116010825908236) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 12349194254) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961593089371192508422) (lf 3359103) (lf 107764757495876) (lf 9961593089371192508422)) (node (lf 8707709974640019669132) (lf 810740295393411100) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405532717199) (lf 140752455073840) (lf 131405532717199) (lf 131405532717199)) (node (lf 8523735119) (lf 1153025968144105492) (lf 8523735119) (lf 8523735119))) (node (node (lf 46731190542357) (lf 1008913529518686238) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447603) (lf 9371756724247253647390) (lf 103916265447603) (lf 103916265447603)) (node (lf 729111) (lf 846766899026231304) (lf 729111) (lf 729111)) (node (lf 17249034429) (lf 13154844740) (lf 17249034429) (lf 17249034429)))) (node (node (node (lf 4630618117) (lf 3473693) (lf 1153025969217847332) (lf 4630618117)) (node (lf 319523) (lf 9663905808) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 123158187999296) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 828755799320117260) (lf 1827023) (lf 1827023))) (node (node (lf 1006739467) (lf 3375445) (lf 1153051258388316202) (lf 1006739467)) (node (lf 8560118009301034123400) (lf 7600770210677578252312) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893214411) (lf 14161330214) (lf 13893214411) (lf 13893214411)) (node (lf 16040911015) (lf 1153049057485979662) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955783) (lf 927831143100301328) (lf 140753059119208) (lf 113810124955783)) (node (lf 16040583339) (lf 927840484519739420) (lf 16040583339) (lf 16040583339)) (node (lf 53331750395977) (lf 116011228954686) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315726417) (lf 129753378816036) (lf 7315726417) (lf 7315726417))) (node (node (lf 954862087250813074) (lf 864790095440904244) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702859460773) (lf 7600977379558972555294) (lf 134702859460773) (lf 134702859460773)) (node (lf 1630359) (lf 8781442887394336833544) (lf 1630359) (lf 1630359)) (node (lf 1153058959399813308) (lf 129755123646526) (lf 1153058959399813308) (lf 1153058959399813308)))) (node (node (node (lf 1006706695) (lf 3211559) (lf 103366442401830) (lf 1006706695)) (node (lf 125905692598437) (lf 7084306408210998558736) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412634141899923931268) (lf 139653010145376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 846774595876175884) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217674763) (lf 3473761) (lf 936852088397889584) (lf 42334217674763)) (node (lf 59926403964965) (lf 7600869289869380583448) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939107644646129676) (lf 15839420524) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108541313192) (lf 6493992585651732906004) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10035389090457605750796) (lf 86865915133980) (lf 1071971073140834384) (lf 10035389090457605750796)) (node (lf 35737416605713) (lf 1144019866924613660) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556937) (lf 140752455336016) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852679253) (lf 96768432144426) (lf 7852679253) (lf 7852679253))) (node (node (lf 10671546515) (lf 14228414548) (lf 10671546515) (lf 10671546515)) (node (lf 864792845361676440) (lf 116559507521576) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14564368537) (lf 1153025967338799112) (lf 14564368537) (lf 14564368537)) (node (lf 17249067233) (lf 130857722298476) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 40134925950983) (lf 3424567) (lf 828759099868315690) (lf 40134925950983)) (node (lf 1384489) (lf 113259361976336) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 7600977402648716738632) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 1098981672567603212) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552868493) (lf 3482023) (lf 1153051258790969392) (lf 112711552868493)) (node (lf 130304812884139) (lf 7527172385566955733016) (lf 130304812884139) (lf 130304812884139)) (node (lf 8707800064226900869260) (lf 140752454975524) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742797) (lf 828760197903564820) (lf 7315742797) (lf 7315742797))) (node (node (lf 936845489248256140) (lf 112163272884252) (lf 8560226106682844512324) (lf 936845489248256140)) (node (lf 106114751766673) (lf 92369580261406) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 828743704423596040) (lf 1744981) (lf 1744981)) (node (lf 206715971502168) (lf 114361021104176) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 972861642219094152) (lf 927847081589604387) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575583) (lf 112161729380396) (lf 12953575583) (lf 12953575583)) (node (lf 1810643) (lf 8707529812508821061644) (lf 1810643) (lf 1810643)) (node (lf 3514795) (lf 846770199440212004) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3178773) (lf 1062950678135930916) (lf 1335435)) (node (lf 10551960982613777399830) (lf 6198790635077291409424) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197695665) (lf 7822320306140008218676) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241755165) (lf 828752500785184780) (lf 6241755165) (lf 6241755165))) (node (node (lf 110512261111941) (lf 3457353) (lf 936852087995236394) (lf 110512261111941)) (node (lf 97318121808009) (lf 10200776728) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107668971721) (lf 140751649472524) (lf 128107668971721) (lf 128107668971721)) (node (lf 15369543845) (lf 134149948997646) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731956875) (lf 3473791) (lf 17181409464) (lf 9731956875)) (node (lf 11879669903) (lf 918826688060915740) (lf 11879669903) (lf 11879669903)) (node (lf 8781650092566125265038) (lf 950367285460631602) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 1153051256911921172) (lf 16040943823) (lf 16040943823))) (node (node (lf 83418980732527781374738436) (lf 13087604776) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103915996995749) (lf 113260301500446) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777875) (lf 1153011673687425032) (lf 1777875) (lf 1777875)) (node (lf 17248985325) (lf 15973417070) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 9463472261) (lf 3408159) (lf 8781695104366632828964) (lf 9463472261)) (node (lf 1368227) (lf 927820693310242832) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 116561655005256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 8707628891700623392780) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10403029131) (lf 3539285) (lf 846774598292095024) (lf 10403029131)) (node (lf 1342130966025822242) (lf 7527028270378879615000) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 13893197963) (lf 11811840048) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 93468420816916) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 89620398440472) (lf 140753461772398) (lf 1187857)) (node (lf 16040386703) (lf 12885426204) (lf 16040386703) (lf 16040386703)) (node (lf 53331750395921) (lf 127557510332520) (lf 53331750395921) (lf 53331750395921)) (node (lf 1657385143260479568) (lf 93469628776486) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1237015) (lf 1144013269854871604) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 9371873817837565493278) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288981) (lf 1044936277747367944) (lf 6510288981) (lf 6510288981)) (node (lf 1720444884832075870) (lf 127556503011396) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 4765048839) (lf 3195179) (lf 882808892198256678) (lf 4765048839)) (node (lf 6641602578041397330052) (lf 94567664025616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302198343) (lf 8265042170506912530496) (lf 5302198343) (lf 5302198343)) (node (lf 1876163) (lf 855785093665898508) (lf 1876163) (lf 1876163))) (node (node (lf 42334217707533) (lf 3195235) (lf 1098981674983522352) (lf 42334217707533)) (node (lf 59926672416781) (lf 109961363914776) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 2097235) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960491) (lf 1153011674492731412) (lf 7449960491) (lf 7449960491))) (node (node (lf 97316511015053) (lf 98966985670684) (lf 1099005865044639848) (lf 97316511015053)) (node (lf 4362477609) (lf 1008916274136809500) (lf 4362477609) (lf 4362477609)) (node (lf 1008921229322191048) (lf 140753462091886) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7852433461) (lf 107763548586026) (lf 7852433461) (lf 7852433461))) (node (node (lf 1261021641035644936) (lf 15033172035) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105565532782744) (lf 7600923341861002149928) (lf 105565532782744) (lf 105565532782744)) (node (lf 778333) (lf 8781695088973470040072) (lf 778333) (lf 778333)) (node (lf 141304291655872) (lf 17181868148) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 40134926082057) (lf 3408193) (lf 8707655929791062081578) (lf 40134926082057)) (node (lf 26940786663433) (lf 7379562399781945344016) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874309) (lf 9371954912317672259668) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 1153035863212032012) (lf 7047258149) (lf 7047258149))) (node (node (lf 7527046280383705464964) (lf 3309941) (lf 882806693980307506) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 8265096191712208519192) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 122608164356138) (lf 1695823) (lf 1695823)) (node (lf 13429720636300764741676) (lf 936849887495585812) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3422724115) (lf 123156241842204) (lf 1153051260133146692) (lf 3422724115)) (node (lf 11289920812058490978322) (lf 7600815249972386922526) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 102762974726248130400632852) (lf 91268592222216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 25233784920) (lf 134152230699056) (lf 25233784920) (lf 25233784920))) (node (node (lf 972878684850651272) (lf 954870336271843392) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 139650863194270) (lf 139649520484396) (lf 139650863194270) (lf 139650863194270)) (node (lf 1827019) (lf 91268860657676) (lf 1827019) (lf 1827019)) (node (lf 3293449) (lf 1153014974101405732) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 8707655926492527198244) (lf 77978150488493595035746308)) (node (lf 10671579283) (lf 1144019866924613667) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028272) (lf 113261777895476) (lf 175926223028272) (lf 175926223028272)) (node (lf 1728667) (lf 12617613324) (lf 1728667) (lf 1728667))) (node (node (lf 79791760605869320014209028) (lf 3547567) (lf 8707664936990316838954) (lf 79791760605869320014209028)) (node (lf 57727112224777) (lf 7527172381168909221904) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135164195684672269221896) (lf 1004399483054063624) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564517) (lf 1153055654421626892) (lf 7852564517) (lf 7852564517))) (node (node (lf 17043571204107) (lf 3449251) (lf 1098981675117740082) (lf 17043571204107)) (node (lf 130304812884133) (lf 864777994168942620) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465358) (lf 122608164405296) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 882808890990297108) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013756563) (lf 10603487262) (lf 1153052362060709992) (lf 12013756563)) (node (lf 133052920774802) (lf 7527046288075924013086) (lf 133052920774802) (lf 133052920774802)) (node (lf 9003002018649834406084) (lf 114358336749576) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089211) (lf 114361155321906) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1089541) (lf 3424537) (lf 936852087592583204) (lf 1089541)) (node (lf 105014032031887) (lf 7379382255796850196496) (lf 105014032031887) (lf 105014032031887)) (node (lf 1153027620231119024) (lf 8265069185507607035956) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1810645) (lf 1153011673955860492) (lf 1810645) (lf 1810645))) (node (node (lf 6198790635083801870468) (lf 3457357) (lf 140750106214442) (lf 6198790635083801870468)) (node (lf 101716705222793) (lf 954846689523630104) (lf 101716705222793) (lf 101716705222793)) (node (lf 8560226109437932765320) (lf 950356288330924052) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927719) (lf 846773496498749454) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671497359) (lf 9663963152) (lf 1044949475108126800) (lf 10671497359)) (node (lf 12819243151) (lf 810742494416699420) (lf 12819243151) (lf 12819243151)) (node (lf 5436465229) (lf 122608298688574) (lf 5436465229) (lf 5436465229)) (node (lf 1144045712696983758) (lf 97867541135396) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 117110136283283) (lf 878300894926897196) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447589) (lf 7527136360068471586846) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728711) (lf 8707610875103090622472) (lf 1728711) (lf 1728711)) (node (lf 17248788669) (lf 13960183888) (lf 17248788669) (lf 17248788669)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 846770199574429734) (lf 11074117765)) (node (lf 55528357437477) (lf 7084261372214724771856) (lf 55528357437477) (lf 55528357437477)) (node (lf 112713432342661) (lf 123158993305676) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345474257) (lf 7010555458514021908492) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13624270987) (lf 3490135) (lf 936849889374634032) (lf 13624270987)) (node (lf 15772000427) (lf 7600833261072361553944) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 1728696) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047028777) (lf 114359142055956) (lf 7047028777) (lf 7047028777))) (node (node (lf 44531361898505) (lf 13087473688) (lf 140750240579646) (lf 44531361898505)) (node (lf 1071961176731369614) (lf 15033171996) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 6510223377) (lf 134154580099188) (lf 6510223377) (lf 6510223377)) (node (lf 7852679219) (lf 107763280150566) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080563219) (lf 13087801408) (lf 2080563219) (lf 2080563219)) (node (lf 170428463464470) (lf 7527082322370501181480) (lf 170428463464470) (lf 170428463464470)) (node (lf 794713) (lf 936852085713534984) (lf 794713) (lf 794713)) (node (lf 141304358953151) (lf 129756331606096) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 10134610055) (lf 3211569) (lf 1153025969352065062) (lf 10134610055)) (node (lf 1368103) (lf 7379508356586416799760) (lf 1368103) (lf 1368103)) (node (lf 13893181639) (lf 9371864829330008408128) (lf 13893181639) (lf 13893181639)) (node (lf 1892515) (lf 140749837533196) (lf 1892515) (lf 1892515))) (node (node (lf 81000834017453136196747268) (lf 3211631) (lf 8707746005082144538672) (lf 81000834017453136196747268)) (node (lf 103915728511147) (lf 139648178307096) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323533) (lf 116010826104868) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846282987) (lf 8707628896098669903892) (lf 16846282987) (lf 16846282987))) (node (node (lf 97316510998665) (lf 105557411520540) (lf 7674728344649111994430) (lf 97316510998665)) (node (lf 12953460909) (lf 1144026463994478620) (lf 12953460909) (lf 12953460909)) (node (lf 696403) (lf 7231754255613330292744) (lf 696403) (lf 696403)) (node (lf 16443547829) (lf 134151828045866) (lf 16443547829) (lf 16443547829))) (node (node (lf 1261056275853246472) (lf 17047249022) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12685058221) (lf 8265042157312772997160) (lf 12685058221) (lf 12685058221)) (node (lf 680011) (lf 1152999579327774732) (lf 680011) (lf 680011)) (node (lf 3260675) (lf 7674593222366639472676) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 846774597486788644) (lf 1335429)) (node (lf 10478164980977407000588) (lf 918844288233209928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197744829) (lf 7379562419573154644020) (lf 141300197744829) (lf 141300197744829)) (node (lf 9224371956932425629850) (lf 127552744914956) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 92919001325703) (lf 3260741) (lf 1044936280029069354) (lf 92919001325703)) (node (lf 92919941079177) (lf 9371846788543219826704) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 14161117196) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 93468018163726) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789794827) (lf 3187075) (lf 8560226096787239862322) (lf 43432789794827)) (node (lf 8707709976289488486564) (lf 954849988058529820) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405666967695) (lf 1044957720908464176) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 1071960075340202004) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509587) (lf 864780749256523806) (lf 1153055660998295662) (lf 46731190509587)) (node (lf 64324987412501) (lf 98966650126366) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002017000365523092) (lf 17180983304) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114816747) (lf 17181327410) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 1098981674178215972) (lf 4630585349)) (node (lf 999903581552427150) (lf 711647907975233552) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1614019) (lf 112163071557696) (lf 1614019) (lf 1614019)) (node (lf 1040479) (lf 1153012773467504652) (lf 1040479) (lf 1040479))) (node (node (lf 7379454317793767399558) (lf 3457359) (lf 1153035865225297962) (lf 7379454317793767399558)) (node (lf 6789194545579406164104) (lf 86871619387416) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1663051) (lf 1062965520469164052) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 936852086116188174) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124955787) (lf 864780748316999696) (lf 1062977067757174888) (lf 113810124955787)) (node (lf 11476983951) (lf 864790088797028380) (lf 11476983951) (lf 11476983951)) (node (lf 6510223439) (lf 129756533555308) (lf 6510223439) (lf 6510223439)) (node (lf 7449944145) (lf 107763145932836) (lf 7449944145) (lf 7449944145))) (node (node (lf 117110136283269) (lf 1008913530458210348) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025317) (lf 9371810767442782191646) (lf 134702591025317) (lf 134702591025317)) (node (lf 2023647) (lf 828759097586614280) (lf 2023647) (lf 2023647)) (node (lf 1153058959936815324) (lf 16376103028) (lf 1153058959936815324) (lf 1153058959936815324)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 1153018272770555942) (lf 13221798021)) (node (lf 88255274414894044026257412) (lf 8264852992934283558928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747289221) (lf 139651802185806) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214564942032) (lf 9002803818478277361676) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 15944059559947) (lf 3375457) (lf 140749837828144) (lf 15944059559947)) (node (lf 26941055131661) (lf 7084360455804573614104) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344237589254090412032012) (lf 14161576004) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108541542568) (lf 134150351650836) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 44533509398541) (lf 1144021517937393688) (lf 140750643232836) (lf 44533509398541)) (node (lf 35737416605737) (lf 927847081589604380) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085573321) (lf 1098994320709419076) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846315699) (lf 130853024677926) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893331) (lf 13691805772) (lf 10268893331) (lf 10268893331)) (node (lf 106115288703129) (lf 109962437656616) (lf 106115288703129) (lf 106115288703129)) (node (lf 729113) (lf 7231979435594699227144) (lf 729113) (lf 729113)) (node (lf 9445881521099197104318) (lf 129757942218856) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13356032135) (lf 3277107) (lf 8781695105466144456742) (lf 13356032135)) (node (lf 127004935774343) (lf 105562780467216) (lf 127004935774343) (lf 127004935774343)) (node (lf 13893165191) (lf 8265096213702441074752) (lf 13893165191) (lf 13893165191)) (node (lf 1990851) (lf 1044938477039058956) (lf 1990851) (lf 1990851))) (node (node (lf 112711552835723) (lf 3408241) (lf 8707908134668730171440) (lf 112711552835723)) (node (lf 95119232770189) (lf 7822284261949826400280) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629901) (lf 950373881590972452) (lf 130306960629901) (lf 130306960629901)) (node (lf 15772246187) (lf 8707655917696434176020) (lf 15772246187) (lf 15772246187))) (node (node (lf 792713258540826760) (lf 109962102112284) (lf 1153049060707205182) (lf 792713258540826760)) (node (lf 12953460881) (lf 1144030862041055260) (lf 12953460881) (lf 12953460881)) (node (lf 1728707) (lf 846754804398145544) (lf 1728707) (lf 1728707)) (node (lf 17114783987) (lf 12617908272) (lf 17114783987) (lf 17114783987))) (node (node (lf 119309428007061) (lf 900827140743299136) (lf 119309428007061) (lf 119309428007061)) (node (lf 8523358271) (lf 9371756731943835041836) (lf 8523358271) (lf 8523358271)) (node (lf 1007643) (lf 6493920523659648335884) (lf 1007643) (lf 1007643)) (node (lf 3326211) (lf 6494019616045590200356) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335431) (lf 3457297) (lf 103366442385444) (lf 1335431)) (node (lf 1279072873654419468) (lf 1008922877850550356) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 106115557171377) (lf 8265006135112823734324) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510321693) (lf 6272631652368769122316) (lf 6510321693) (lf 6510321693))) (node (node (lf 92918464454789) (lf 3375433) (lf 140749837778986) (lf 92918464454789)) (node (lf 128105521160359) (lf 711652306021744664) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455598217) (lf 116011094343692) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 12617629710) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961593097067841052682) (lf 3383707) (lf 127555966795880) (lf 9961593097067841052682)) (node (lf 8707709976289488437388) (lf 11274616860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125297862) (lf 116010826219570) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503584176538450182222) (lf 7674728321559367811092) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 46732801155093) (lf 1144021518340046878) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740197) (lf 105563719991326) (lf 101716973740197) (lf 101716973740197)) (node (lf 680007) (lf 7231862342004387381256) (lf 680007) (lf 680007)) (node (lf 16846332141) (lf 13960151120) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 1153029267752779812) (lf 2483200005)) (node (lf 352291) (lf 864770297587531792) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 139650862661696) (lf 46734412161093) (lf 46734412161093)) (node (lf 2089183) (lf 846770197829599244) (lf 2089183) (lf 2089183))) (node (node (lf 2885787659) (lf 3391829) (lf 1153052357899960362) (lf 2885787659)) (node (lf 8560118009301034107016) (lf 9371657641756916432920) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15772262603) (lf 14966636582) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 1153051256509267982) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706439) (lf 1008913528579162128) (lf 1071986466035187820) (lf 13892706439)) (node (lf 16040419471) (lf 954862082686615580) (lf 16040419471) (lf 16040419471)) (node (lf 5436448841) (lf 116011631607876) (lf 5436448841) (lf 5436448841)) (node (lf 7315726385) (lf 130852890460196) (lf 7315726385) (lf 7315726385))) (node (node (lf 7822230218758660702340) (lf 878307492533633076) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859460757) (lf 8265060166213724373022) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023575) (lf 1153018270757289992) (lf 2023575) (lf 2023575)) (node (lf 1126034063100707004) (lf 134153170223166) (lf 1126034063100707004) (lf 1126034063100707004)))) (node (node (node (lf 2617319431) (lf 3227943) (lf 1044936279760633894) (lf 2617319431)) (node (lf 99517145063557) (lf 7379454313390888255504) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670170696942895236) (lf 7527172407557188288576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 8707664920497642422284) (lf 1892581) (lf 1892581))) (node (node (lf 15944059559941) (lf 3490145) (lf 1044938479454978096) (lf 15944059559941)) (node (lf 59926403964941) (lf 8264952076524132401176) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114897932) (lf 15839518828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108407095464) (lf 828752501322055700) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10035389090457605750792) (lf 107212987154460) (lf 140751448539216) (lf 10035389090457605750792)) (node (lf 4362477613) (lf 918844280247222300) (lf 4362477613) (lf 4362477613)) (node (lf 114912724066449) (lf 1071984268823871592) (lf 114912724066449) (lf 114912724066449)) (node (lf 7852679221) (lf 97867943788586) (lf 7852679221) (lf 7852679221))) (node (node (lf 10671546503) (lf 14228676692) (lf 10671546503) (lf 10671546503)) (node (lf 105565532881064) (lf 123156577386536) (lf 105565532881064) (lf 105565532881064)) (node (lf 15101272265) (lf 8560226073697495678984) (lf 15101272265) (lf 15101272265)) (node (lf 17249067201) (lf 134156257230956) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 22541666230281) (lf 3506487) (lf 846773498377797674) (lf 22541666230281)) (node (lf 26940786663461) (lf 116557896908816) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259987013) (lf 8265060189303468556360) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 140750105968652) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 3506545) (lf 1153052358302613552) (lf 112711552835717)) (node (lf 130303739125901) (lf 7600959361861928157208) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 1004399485067329574) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742765) (lf 846774596413046804) (lf 7315742765) (lf 7315742765))) (node (node (lf 936845489248256136) (lf 113260637044764) (lf 1153035866970128452) (lf 936845489248256136)) (node (lf 106114751733905) (lf 7084306415907579953182) (lf 106114751733905) (lf 106114751733905)) (node (lf 64327135043605) (lf 846758102933078024) (lf 64327135043605) (lf 64327135043605)) (node (lf 25233883240) (lf 127555160834096) (lf 25233883240) (lf 25233883240))) (node (node (lf 972878684850667668) (lf 927847087293972544) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 17114341567) (lf 113261241024556) (lf 17114341567) (lf 17114341567)) (node (lf 1810635) (lf 9002677717688710758412) (lf 1810635) (lf 1810635)) (node (lf 3547567) (lf 7010528450110397169700) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597579) (lf 3277077) (lf 1098979475154960420) (lf 1597579)) (node (lf 10551960982613777399822) (lf 6346364587667236257808) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 869299194305118384) (lf 8265042163909842763828) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101305045) (lf 846766899294666764) (lf 15101305045) (lf 15101305045))) (node (node (lf 92919001391241) (lf 3539273) (lf 1044938479052324906) (lf 92919001391241)) (node (lf 128104984289445) (lf 864774695634042904) (lf 128104984289445) (lf 128104984289445)) (node (lf 119311039013001) (lf 14161133582) (lf 119311039013001) (lf 119311039013001)) (node (lf 9003074085041038983332) (lf 17181032462) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 113809185431691) (lf 3506559) (lf 1062953978012991550) (lf 113809185431691)) (node (lf 16040468651) (lf 927833887449874460) (lf 16040468651) (lf 16040468651)) (node (lf 8781650092016033906830) (lf 950373882530496562) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452495) (lf 1153052356423565332) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 83418980840614172431630340) (lf 918826693899681832) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996995733) (lf 116558836432926) (lf 103915996995733) (lf 103915996995733)) (node (lf 1827033) (lf 6494001586253917896712) (lf 1827033) (lf 1827033)) (node (lf 17248985309) (lf 16376070260) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 10000343173) (lf 3440927) (lf 1153049058962374692) (lf 10000343173)) (node (lf 1400995) (lf 1008885487810871312) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 123158724870216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 9002776796880513089548) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476770955) (lf 3359063) (lf 8707664940288851722288) (lf 11476770955)) (node (lf 10994736873683535806474) (lf 7822176175558769311768) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8634004080183119200394) (lf 14161412144) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 860263) (lf 96766955749396) (lf 860263) (lf 860263))) (node (node (lf 9346855575561) (lf 107212584484888) (lf 140753864425588) (lf 9346855575561)) (node (lf 16040583311) (lf 13422362652) (lf 16040583311) (lf 16040583311)) (node (lf 5436448785) (lf 129756533588076) (lf 5436448785) (lf 5436448785)) (node (lf 1657385143260282928) (lf 96768163708966) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1677910035) (lf 1144021519816441908) (lf 1677910035) (lf 1677910035)) (node (lf 9002857885867424759956) (lf 8265096195010743402526) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973385289) (lf 1062950676256882696) (lf 5973385289) (lf 5973385289)) (node (lf 1720444884831944766) (lf 129755526299716) (lf 1720444884831944766) (lf 1720444884831944766)))) (node (node (node (lf 9597689991) (lf 3244331) (lf 936852087726800934) (lf 9597689991)) (node (lf 8412526040113757855906) (lf 8264916043329066860560) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6912811079) (lf 9371846814931498893376) (lf 6912811079) (lf 6912811079)) (node (lf 1876131) (lf 1044936278015803404) (lf 1876131) (lf 1876131))) (node (node (lf 42334217805837) (lf 3260771) (lf 140750106263600) (lf 42334217805837)) (node (lf 59926403915789) (lf 112160387203096) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 2097375) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 7674593213570546450452) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059469) (lf 286748) (lf 140753059151976) (lf 114908697059469)) (node (lf 3288670225) (lf 1144024264971190300) (lf 3288670225) (lf 3288670225)) (node (lf 941365585509941392) (lf 76974940848136) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13724904574675183108148) (lf 114360618450986) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10330573011789929414664) (lf 15033983072) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 864792845361676440) (lf 7822284270745919422504) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 761931) (lf 1153049057083326472) (lf 761931) (lf 761931)) (node (lf 3162371) (lf 6494001601647080685604) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79790579942186610048679940) (lf 3440961) (lf 9002803834970951778346) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 7527136352371890192400) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 14161084424) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 1153049057351761932) (lf 7852630117) (lf 7852630117))) (node (node (lf 918828891648401546) (lf 3252619) (lf 1062950679075455026) (lf 918828891648401546)) (node (lf 103915728511117) (lf 756691601501437980) (lf 103915728511117) (lf 103915728511117)) (node (lf 61028331806735) (lf 950357389721616432) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726093) (lf 1044936278552674324) (lf 15906726093) (lf 15906726093))) (node (node (lf 10134659219) (lf 123158389325852) (lf 1153049061915164752) (lf 10134659219)) (node (lf 98968060313746) (lf 7822176178857304195102) (lf 98968060313746) (lf 98968060313746)) (node (lf 102762974708232082422267924) (lf 93467615510536) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 206715971502168) (lf 17181311024) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 1269787) (lf 1008911876090232867) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 9371954890327439704108) (lf 1581121) (lf 1581121)) (node (lf 2056415) (lf 93467883945996) (lf 2056415) (lf 2056415)) (node (lf 3326217) (lf 828759099465662500) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 1106053) (lf 3326221) (lf 9002803831672416895012) (lf 1106053)) (node (lf 10671579275) (lf 1144019869408149568) (lf 10671579275) (lf 10671579275)) (node (lf 21475369008) (lf 116560312827956) (lf 21475369008) (lf 21475369008)) (node (lf 2056395) (lf 104463000387596) (lf 2056395) (lf 2056395))) (node (node (lf 84122371432583) (lf 3178821) (lf 1153019372550635562) (lf 84122371432583)) (node (lf 57727649128457) (lf 7600959357463881646096) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877768) (lf 116010825875464) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6778560549) (lf 81373390077966) (lf 6778560549) (lf 6778560549))) (node (node (lf 43431850270731) (lf 3473785) (lf 140750106279986) (lf 43431850270731)) (node (lf 130303739076749) (lf 900806791724777500) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929432590) (lf 950367285326413872) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307497500845) (lf 936852086518841364) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7748434236364146507923) (lf 10940039198) (lf 1153055660595642472) (lf 7748434236364146507923)) (node (lf 1482805) (lf 7600833264370896437278) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 127552476479496) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056435) (lf 127555295051826) (lf 2056435) (lf 2056435)))) (node (node (node (lf 872488965) (lf 3473689) (lf 1044938478649671716) (lf 872488965)) (node (lf 999886538786652302) (lf 7526956208386795044880) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620096901296) (lf 9371873829932193398836) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1810637) (lf 6494001588452941152268) (lf 1810637) (lf 1810637))) (node (node (lf 7379382255801213173892) (lf 3490125) (lf 1153025969620500522) (lf 7379382255801213173892)) (node (lf 128105521225897) (lf 1008889885857382424) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560262138234951729288) (lf 116010825973780) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 6912794663) (lf 1153018271159943182) (lf 6912794663) (lf 6912794663))) (node (node (lf 113810124972175) (lf 10939924496) (lf 1062963873617641552) (lf 113810124972175)) (node (lf 16040583345) (lf 11543085084) (lf 16040583345) (lf 16040583345)) (node (lf 44535523155985) (lf 116011631575108) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449976937) (lf 12349374500) (lf 7449976937) (lf 7449976937))) (node (node (lf 99516071190661) (lf 11544059948) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447573) (lf 7600923336363444011038) (lf 103916265447573) (lf 103916265447573)) (node (lf 2023635) (lf 8781397851398063046664) (lf 2023635) (lf 2023635)) (node (lf 16443613373) (lf 15570796648) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 828759099599880230) (lf 13221601413)) (node (lf 88253503491431971867082756) (lf 7379409277394614468624) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377215173) (lf 139651667968076) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397716005191888) (lf 7231916387398939181068) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 11476885643) (lf 3539287) (lf 1044936280431722544) (lf 11476885643)) (node (lf 1053936882281627786) (lf 8264916047727113371672) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928820162573) (lf 1827000) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108608430249) (lf 127553281785876) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44533509398543) (lf 864780748853870616) (lf 936856487249707076) (lf 44533509398543)) (node (lf 1071961176731336846) (lf 17046683676) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858317001) (lf 17181597884) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577896691) (lf 114360350015526) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080563207) (lf 13423108168) (lf 2080563207) (lf 2080563207)) (node (lf 170427658059798) (lf 7822230227550390878248) (lf 170427658059798) (lf 170427658059798)) (node (lf 6510288921) (lf 1044938476770623496) (lf 6510288921) (lf 6510288921)) (node (lf 141304358887615) (lf 130855843250256) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11208351879) (lf 3162419) (lf 8560226090190170095654) (lf 11208351879)) (node (lf 10847144904496058220550) (lf 7600869285471334072336) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503794375) (lf 7822347334334842257472) (lf 15503794375) (lf 15503794375)) (node (lf 1990891) (lf 855787292689154060) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017453136398098436) (lf 3244399) (lf 1153029268558086192) (lf 81000834017453136398098436)) (node (lf 97318390292621) (lf 7379562404179991855128) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629957) (lf 122607895871524) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 1153014973027663892) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697043081) (lf 105564055535644) (lf 8560172060188781084734) (lf 114908697043081)) (node (lf 11879686289) (lf 1008919572671741980) (lf 11879686289) (lf 11879686289)) (node (lf 942163) (lf 8559919828922833928200) (lf 942163) (lf 942163)) (node (lf 16443416757) (lf 17181261866) (lf 16443416757) (lf 16443416757))) (node (node (lf 101715094462613) (lf 900825483422728227) (lf 101715094462613) (lf 101715094462613)) (node (lf 105565801316524) (lf 7822338313941447966760) (lf 105565801316524) (lf 105565801316524)) (node (lf 1007699) (lf 81373255860236) (lf 1007699) (lf 1007699)) (node (lf 3285391) (lf 8560036937906308562980) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3293455) (lf 7674647265562168016932) (lf 1597573)) (node (lf 1279072873654468628) (lf 1008916280780783688) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115691389105) (lf 7527136372163099492404) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810525) (lf 129751768203276) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370119) (lf 3293509) (lf 1062950678538584106) (lf 110511187370119)) (node (lf 128104447402149) (lf 7600977371862391160848) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035271) (lf 14966423564) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241445) (lf 96766553096206) (lf 15638241445) (lf 15638241445))) (node (node (lf 43432789794823) (lf 3219847) (lf 1153049059901898802) (lf 43432789794823)) (node (lf 8707655931444491223180) (lf 1008893184392282140) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405532717255) (lf 1098994319367241776) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449960527) (lf 1098981673104474132) (lf 7449960527) (lf 7449960527))) (node (node (lf 15944596496389) (lf 864777994370547742) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987297813) (lf 7084360459103108497438) (lf 64324987297813) (lf 64324987297813)) (node (lf 778329) (lf 6125057697579801018376) (lf 778329) (lf 778329)) (node (lf 17249034485) (lf 1540280) (lf 17249034485) (lf 17249034485)))) (node (node (node (lf 1409392645) (lf 3391773) (lf 140750106165284) (lf 1409392645)) (node (lf 8191210140077751713934) (lf 774698303697944592) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 113262583201856) (lf 1630403) (lf 1630403)) (node (lf 778271) (lf 6494019602851450667020) (lf 778271) (lf 778271))) (node (node (lf 7379454317793767399556) (lf 3490127) (lf 1153049059365027882) (lf 7379454317793767399556)) (node (lf 8560118009301034123428) (lf 7084261376612771282968) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302231115) (lf 14161313828) (lf 5302231115) (lf 5302231115)) (node (lf 15638257831) (lf 1044938477173276686) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892706443) (lf 878307490117713936) (lf 1071984267011932264) (lf 13892706443)) (node (lf 16040419495) (lf 900818886352863260) (lf 16040419495) (lf 16040419495)) (node (lf 53331750412305) (lf 134154580066420) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449944113) (lf 114360215797796) (lf 7449944113) (lf 7449944113))) (node (node (lf 810731505810817156) (lf 12080930868) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025301) (lf 8265042151815214858270) (lf 134702591025301) (lf 134702591025301)) (node (lf 1826967) (lf 846773496096096264) (lf 1826967) (lf 1826967)) (node (lf 1153058959936815292) (lf 2097340) (lf 1153058959936815292) (lf 1153058959936815292)))) (node (node (node (lf 7231862348606289805445) (lf 3326245) (lf 846774597621006374) (lf 7231862348606289805445)) (node (lf 99517413531813) (lf 9371657637358869921808) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172896167502018) (lf 123159530176596) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214564909264) (lf 1153018271025725452) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 24740957888523) (lf 3408225) (lf 855787295105073200) (lf 24740957888523)) (node (lf 59926672416811) (lf 7379508360984463310872) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827885064449117683724) (lf 15570985064) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1049465172316979368) (lf 17181081620) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 44533509398537) (lf 86863767650332) (lf 1044949475376562256) (lf 44533509398537)) (node (lf 26941055115281) (lf 954868679756480540) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912858284177) (lf 140752455237700) (lf 114912858284177) (lf 114912858284177)) (node (lf 9224480056519836713138) (lf 134151559610406) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671562903) (lf 13825761358) (lf 10671562903) (lf 10671562903)) (node (lf 101716973658265) (lf 112161460944936) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101272277) (lf 7674701293364533772296) (lf 15101272277) (lf 15101272277)) (node (lf 9445881518900173848766) (lf 130857453863016) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 7305658333200028598407) (lf 3522869) (lf 1153049059096592422) (lf 7305658333200028598407)) (node (lf 15503515783) (lf 109960827043856) (lf 15503515783) (lf 15503515783)) (node (lf 15503777927) (lf 9371900858127027437632) (lf 15503777927) (lf 15503777927)) (node (lf 1990819) (lf 1062952875548573708) (lf 1990819) (lf 1990819))) (node (node (lf 95117487743109) (lf 3441009) (lf 1153049059767681072) (lf 95117487743109)) (node (lf 130303739125925) (lf 8265006119719660945432) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 1004417077119418404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 8781442893991406600212) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936828446616682632) (lf 109964249595932) (lf 1153051259730493502) (lf 936828446616682632)) (node (lf 106114751766697) (lf 1144037459110920220) (lf 106114751766697) (lf 106114751766697)) (node (lf 1990867) (lf 1152999579059339272) (lf 1990867) (lf 1990867)) (node (lf 17114783975) (lf 104465416306736) (lf 17114783975) (lf 17114783975))) (node (node (lf 119309428007049) (lf 918839888039215168) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823350956063) (lf 105564659515436) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584825608356753915930) (lf 828743704692031500) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3350935) (lf 6567806592340562624548) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3490065) (lf 855785095276511268) (lf 1597575)) (node (lf 1302559) (lf 1144037463741677664) (lf 1302559) (lf 1302559)) (node (lf 141300197728441) (lf 9371810779537410097204) (lf 141300197728441) (lf 141300197728441)) (node (lf 6241820749) (lf 6493992581253686394892) (lf 6241820749) (lf 6241820749))) (node (node (lf 92919001325701) (lf 3408201) (lf 855787294702420010) (lf 92919001325701)) (node (lf 128104447402121) (lf 774702701744455704) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906181) (lf 122608164110348) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547845) (lf 114358739402766) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961593097067773902854) (lf 3408255) (lf 129754990051436) (lf 9961593097067773902854)) (node (lf 11879669927) (lf 864783491727163420) (lf 11879669927) (lf 11879669927)) (node (lf 8191291231262545068174) (lf 122607895986226) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 8560226080294565445652) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46731190509573) (lf 810740302842593320) (lf 46731190509573) (lf 46731190509573)) (node (lf 101716973740181) (lf 109961766567966) (lf 101716973740181) (lf 101716973740181)) (node (lf 581655) (lf 8560027915313891016712) (lf 581655) (lf 581655)) (node (lf 16846332093) (lf 15570763880) (lf 16846332093) (lf 16846332093)))) (node (node (node (lf 4630683653) (lf 3522845) (lf 8560226089090658467876) (lf 4630683653)) (node (lf 417827) (lf 900799095143366672) (lf 417827) (lf 417827)) (node (lf 55530505183301) (lf 112163608428616) (lf 55530505183301) (lf 55530505183301)) (node (lf 1826975) (lf 7010528436916257636364) (lf 1826975) (lf 1826975))) (node (node (lf 2885804043) (lf 3424597) (lf 1153055656434892842) (lf 2885804043)) (node (lf 1400875) (lf 92369177608216) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 14161362986) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 90169885884436) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892837519) (lf 1144003925214478352) (lf 1099008063799459948) (lf 13892837519)) (node (lf 12819161231) (lf 1008905279020367900) (lf 12819161231) (lf 12819161231)) (node (lf 44535388905489) (lf 116012436914256) (lf 44535388905489) (lf 44535388905489)) (node (lf 7315529777) (lf 134151425392676) (lf 7315529777) (lf 7315529777))) (node (node (lf 954862087049461892) (lf 1144013269854748707) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322458773) (lf 9371864810638310735902) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002143725928598) (lf 828760197098258440) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1153055660864929980) (lf 17181425726) (lf 1153055660864929980) (lf 1153055660864929980)))) (node (node (node (lf 4764803079) (lf 3309863) (lf 1062950678270148646) (lf 4764803079)) (node (lf 125906229469349) (lf 7822176171160722800656) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670172895966150788) (lf 7600959383852160712768) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 1153019370537369612) (lf 1925349) (lf 1925349))) (node (node (lf 24740957921293) (lf 3514795) (lf 1062952877964492848) (lf 24740957921293)) (node (lf 26941055082509) (lf 9371756720948718764056) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 16376291444) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925227) (lf 846766899831537684) (lf 1925227) (lf 1925227))) (node (node (lf 10035389090457605734408) (lf 92369915805724) (lf 1062977068025610344) (lf 10035389090457605734408)) (node (lf 3288702993) (lf 927851479636181020) (lf 3288702993) (lf 3288702993)) (node (lf 123709085556881) (lf 140753059438696) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852564565) (lf 12349423658) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253401) (lf 15033172003) (lf 1253401) (lf 1253401)) (node (lf 105565532881048) (lf 139649252048936) (lf 105565532881048) (lf 105565532881048)) (node (lf 15101272217) (lf 1153035862943596552) (lf 15101272217) (lf 15101272217)) (node (lf 141304358772929) (lf 17181802604) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 7010555475006696325162) (lf 40133852274697)) (node (lf 22542605918217) (lf 123154966773776) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 8265069196502723313736) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 1153025967607234572) (lf 7852597349) (lf 7852597349))) (node (node (lf 774698310208405636) (lf 3195253) (lf 1153055656837546032) (lf 774698310208405636)) (node (lf 103915728511141) (lf 7822320290746845429784) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 122607895887910) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693645) (lf 103366442254356) (lf 7315693645) (lf 7315693645))) (node (node (lf 936845489248239752) (lf 116559171977244) (lf 8707908145663846449220) (lf 936845489248239752)) (node (lf 864788446778294416) (lf 7379454321087469649950) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 102762974726248130400632900) (lf 7674512142180183867400) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 25233883224) (lf 129754184122416) (lf 25233883224) (lf 25233883224))) (node (node (lf 7969822186296669536392) (lf 927847081589628992) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140200686117023) (lf 116559775957036) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056413) (lf 1153002877862707212) (lf 2056413) (lf 2056413)) (node (lf 3178761) (lf 8707628904894762926116) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335443) (lf 3293461) (lf 140749837729828) (lf 1335443)) (node (lf 10551960982613777367054) (lf 6641512492847125954576) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9445602264933595545776) (lf 9371846808334429126708) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101305037) (lf 7010501415318493364236) (lf 15101305037) (lf 15101305037))) (node (node (lf 110511187435657) (lf 3375437) (lf 1062952877561839658) (lf 110511187435657)) (node (lf 101716168319113) (lf 900803493189877784) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 116011094360078) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449944167) (lf 846766899428884494) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365063) (lf 3539327) (lf 1071961177267748926) (lf 87420906365063)) (node (lf 12819243175) (lf 954855485616750620) (lf 12819243175) (lf 12819243175)) (node (lf 1712209) (lf 1062965522482430002) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 91270471270436) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980840616371454885892) (lf 927833893154439208) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702859460787) (lf 123155906297886) (lf 134702859460787) (lf 134702859460787)) (node (lf 1777863) (lf 828753600028393480) (lf 1777863) (lf 1777863)) (node (lf 17248985277) (lf 2097336) (lf 17248985277) (lf 17248985277)))) (node (node (node (lf 11074084997) (lf 3473695) (lf 9003074047650059616292) (lf 11074084997)) (node (lf 1466531) (lf 1143993478645252112) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 139651399532616) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348696) (lf 1153014972490792972) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13624254603) (lf 3408215) (lf 1153019372953288752) (lf 13624254603)) (node (lf 10994736873683535806474) (lf 6641602569237720039448) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1679437) (lf 14966718512) (lf 1679437) (lf 1679437)) (node (lf 860233) (lf 97866467393556) (lf 860233) (lf 860233))) (node (node (lf 26939175854093) (lf 878288798956634136) (lf 936853188714823742) (lf 26939175854093)) (node (lf 855780697633505422) (lf 13690830876) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 6510223433) (lf 129757338894444) (lf 6510223433) (lf 6510223433)) (node (lf 1657385142991847472) (lf 97867675353126) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 2080579607) (lf 12885426211) (lf 2080579607) (lf 2080579607)) (node (lf 9002857884217955877012) (lf 94569274638376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 729173) (lf 1098979473275912200) (lf 729173) (lf 729173)) (node (lf 1720444884026638398) (lf 134153572876356) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 10134560903) (lf 3309867) (lf 1044938478783889446) (lf 10134560903)) (node (lf 8412490009117514285188) (lf 9371720687753653223440) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6912860231) (lf 7600977398250670227520) (lf 6912860231) (lf 6912860231)) (node (lf 1925351) (lf 1062950676525318156) (lf 1925351) (lf 1925351))) (node (node (lf 80999653353768227677749252) (lf 3309923) (lf 7674701315354766327856) (lf 80999653353768227677749252)) (node (lf 11068532859376786292772) (lf 113259898847256) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306155323589) (lf 1004393987374891044) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846266603) (lf 6494019607249497178132) (lf 16846266603) (lf 16846266603))) (node (node (lf 97316511015049) (lf 1335324) (lf 1071986466303623276) (lf 97316511015049)) (node (lf 4362477585) (lf 927853678659469340) (lf 4362477585) (lf 4362477585)) (node (lf 1008921229322190992) (lf 6124949611188743929864) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16443662549) (lf 127554758180906) (lf 16443662549) (lf 16443662549))) (node (node (lf 1261056275853262868) (lf 17046683683) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115557138605) (lf 8265006128515753967656) (lf 106115557138605) (lf 106115557138605)) (node (lf 1007709) (lf 1153051256106614792) (lf 1007709) (lf 1007709)) (node (lf 3195139) (lf 6567788577942053109796) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760605864921497911300) (lf 3473729) (lf 1153018273038991402) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 7600923328666862616592) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 14966390792) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 9003074034455920082956) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828891447050372) (lf 3375481) (lf 1098979476094484530) (lf 918828891447050372)) (node (lf 130304812916909) (lf 774706000279355420) (lf 130304812916909) (lf 130304812916909)) (node (lf 61028197523471) (lf 116010826203184) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726061) (lf 1062950677062189076) (lf 15906726061) (lf 15906726061))) (node (node (lf 10403094675) (lf 139648916504604) (lf 1153051260938453072) (lf 10403094675)) (node (lf 133052988022946) (lf 9371702681051725103134) (lf 133052988022946) (lf 133052988022946)) (node (lf 134704738771141) (lf 96766150443016) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056315) (lf 12349489202) (lf 2056315) (lf 2056315))) (node (node (lf 2080612379) (lf 1008911880586788928) (lf 2080612379) (lf 2080612379)) (node (lf 175926223028272) (lf 105565196386356) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826971) (lf 96766418878476) (lf 1826971) (lf 1826971)) (node (lf 3178765) (lf 846773497975144484) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p38370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6498753118fa64c3e310864aa61b06ac2c4530b8b924c2635f877a8c77170c29f863aa60f049c8df53058d5e1b3a981d19100454c06347825ca5ff170c2a0863ca5fb04a48df4913922a244c94e52fb8c2a4a6292ac56b24a94be694c81bf11b2086c421c88510854bde30f85570c914bd630587b090e7241443952f38c2a171c94c92f183be4bbe46892ed920a2092956c91525594bae2cc8821122a22f2974c8791102245446b883911aa086c2f0863ea4f749ec10d52e787da4a5e94b929ca4f349e448952e587163ce2957d2af10714b8e3c6878b0ce54b8602181af003203fa96fc56f0f161d3a96ec9151072468296dc1270a2d4b662b586230b114b5e2b58588a5ab11042c252d38a9612cc27852d1819605b2967c56b0b094b3646b88d4a5971b7493152c983020df2963d2a70c7d4b160e181dea587083c960d28310454afe8da81de815f075423485b6815b02b400380aea57b18d41fc87caa57718843d852b99072245495bc87908054ad635492b38d121b3a38fc7190e3e19ca944c56525114ac6314919d119a245441c919aa55f245446652ad8c5a244c3de52ab840e0464113528d8b82159494652a9a33a4a9e20092a591aa235c44052a3919a4a8648a8912a53f2454489929aa53b18b41f687bca53718b41f887bca533171c31f52979226245494ac87908014a4e23284a8a523122445ac8b5112f244444b48b7920a22da947c5650b7615ec8eb919ca51b15ec0ef928b916a244441152898af622dc4828831041d4a1e35487c89083235c4205285a396083a941c911105d4a063bb927f91aa235c484527d87d6468493dc401107249e648a8878a4ef20e448a882ca3ff18c48ff5275840e08a2124c039049149ce31184410b0d49c62e681e290a301fc428890d0fed1ade35b86b50b6d49be9278749004219ca036c23b0d6e01b2936c04301fd49ae1628672a4d32424933c8d7105149963579234a4631a3491852638d121c2a930c23d017a0bc416342bb84620b4c15d525f82b603da92ec3a907a9496e37180bd05ea0b1a90ad215108d0406063860c81fb03f40048100a47308fc3a5923904e1496634486af05261b3292bc6db057b02dc15e52558c3a1622929c6ad0945494621484c9087d493e11f83990705223e465888ea49b484c422524b8cb2199c385524981fe491e26e84ed0c19491623384a8a4870a441385241808606ba91fc6d90df50b9e17382c6a47b11a4011523b885215d421e523980260e12710c23f1c4148de2e885b6a46b1a2436652338096160c0db5231891a1b3a917c68b0d9901b60368270a3bb012c8ee4801921e2002916c6270f6148ae42e87e323f91f763ee8004a45304fc1b047df8fbe0012913c8fd11c1115e21684eb08ad489621486830aea10fa911c23900920ec413152218ba21622433c4e709b21832415c90d10cd1fd63fa882aa43f181c27a48fb8eba067c3f5c7eb11f51ede43588fd10b91ebe3d785f70f6d48762168456a43701b42db5219885210fc47cc75d111a23a447c521784720114181825a90b321644868886a42b243c43248e38ca6214c48788da8fdf1fbc4715213921a214242ac239009a1a6c130467d8cfa132437d47e38fc6215215dc6d905751b7e36f86e10c1921b6429885b921e216a3f3c7e710d9484690587fea41f10b4026869b08a548363e387da903f10b4026869b08a91fae3f5881ea417243442c486990a613e6487886889e713e42fa84f2900b232c402520991fa222a1c1c7490705481e11c804d0d36097a424c8fd1091481634080350499480e37680c9058d48063ff888701ca066421f51ff8c3a173c32451fd846a016413351fb902247e648a8838a3ef1aa436551f58d1a1b2a8c6c6930f592a1e54385430a6a47d2543d18d23ea1494543518d8a7a14c46395187a31a461a8faca8f0a562a128f9c0550d46099a8c6d18b0e4e46328f8c0c90c1947be3bd91ed880a226e481890510f91fce35f86c116ed1fc648389090fe21fcc44d8829090e165c0f051eb91e6226a8f4c6310baa15643244b918d7e2ac236ac6bf17211b4e36a86550da5365e13e82751b2d479e31885490966145a8f2c6332375478e05e82e701ed123624b848d0b6d44b68f187390e6e44b28f1d0c70e6643228f0c6e50e49477e8d7822f0957081c01144a58956167c25251dd885a160c34b84568dcf1f143ed46e58dce1b9430651db8bb207da8ecc5d903f1475e46791d5922222d28e9c20d23a322dc8e7c9051061473630a820d0c7a472e4178911119d472625784cca38f12ec28e51c59e5a0a647b851c39bf20a646ff48af8fe622ba8e0c3f918a146fe31984650966151c28b51bd8c6215348ddc4650a3546e623286310a9a145a8dbc6310aa6187c32351b59072245441051b38f7a07ee42088d7123907c60fd85a303e146c606382c6a35f074c102822ea35b1a2c36551ab8dfa46a63818672a34f0d7c29e80d902a5468631781ff2341469637f87050ce5468e2e68776a3430fac8cd519f8e5a1ca48ab45db83e607d404e83d48b1f15942c785db0af5467631485bb0c2218fa8cdc1c904354666309853b0999465e31485450b8e190a8cac6130c5214ec8c9c5c70c75464605d80bf0c19463e33586570092098a710c1810701365611882489acb3654018802b1ac9365671080271b29) (ReplayFast.packedGroup 6 0x16623f6c8bf0b31118e4498462800b1fb400247e58fca00123f0c7e1000918ee314863aa833072410dc62f0435505e2e3863d8c5218f2a0ac0190701504e1cc874903060e0296ac5d10c464b529ebc1cf04511efe31687bea6e718949b952878c6a4a1a97bc63125ed4c462ec93d6a4eb18dc93a52c9847e4b2291cc63526211ad635a9238a44b00dc9125257846a495a1c1c23f0705471e31991c684c708e4131426184720982227c42d089d115621684548e9f15bc3a751b1847a46c20c3c571030d097611c825c84bf08e412f425b8472096a138c23b04e11936318864c8c9718c432546498c621922323c6310c8d16362b5858c8b0f15ac2c3458b8ad6162a25ec43109791146216845088a710b422945178c66145a327c6310c9d11c62178470858f08f416345198c66146228ac6330a29146e319851a8a3b18cc28e47d18c6a1f423e4c6350f911f3631a87cc870b08fc1c24381847e0e021bec23f06f90dfe11f837e845b18dc11642278c6e089a114c637045108ae31b822a8f9718d43e547cf8c6a1f3a9fcc5d527f14b7e3b692dea4b708f492d5203847a480a8dbc5d5236d46be31b91aea82307340f9422f8c6e08baa07c2190bd6140aa06c4650a9e12a2a05c4af0995464e2e3862903c64bbc8c95409896613d2a03c79b09e5501603881e0a807155425154018cc21b329b9c56b0ec64dca943c76f250d4ffe1c79014a69b07d40fc81a3267d4aae31b92aa922b15d46874839907224549a653f98c624fe2913c35d0e7d222e913888a914f235c4534897912e22829fec1ff041d4fee34786cea53322d424148d58c524a6446a88d712124fea97dc62925f5046608c811f00454fee2e6939ca7f3187c2a98648a7ef1294251868b0d5a1b329fac5c50d824db431fc6290c7d20be488882f04294fce2e6807b0d8a4fc641481e2a7df187c2a484eea7db24043b953eb8b9a1dea9f4c62f037e086a9f3c52927654c365f78bbf261a16e49c8c6c106b64e4a9b5c53f0e7d4c0611c9300a61b4c349b5863526222fe2986cbef177e4c349c853e383124b5a9c8cac106b617349c89362a61b4dac98685d717f14c369b58bef177e2fec5fc835b0d8218849f191e906ee4c341f38f6ca61b4c345fb85bf27cb0fb48f753e38c622efc360835b17e21b4c2e491ef07d20fbc5c081cf0c923dd4116816306ed4f863c487870ce54f7e2a584eea7bb17e430587b49133241444c53dba5de076a9c1d38303c54f6643e8400906f221441b53d7839e027c0f953d583fe466a9e9c3a707cd4f463bd92ad11fd4c3e318930e90d723f44354da78c62369a96dc63708ca153c96d536da6da23529e7c5d326194f3606584d0a79718dc2fc83f9045146ee31b91baa79303c401151bb826e46ea2bcc5650af14e1631b8da78c42369a2c2c58525aa111c3855371a70a101a412d37110494f1e30c928d83264a329e2c07902ad4b761f592dd256d4ae631792b8a7870fac8f753c1920a240c3bd53bfa50621ea9c5c35b27154ef636e9332a7771b0487753b99132241440953b7886a45e2414d36d10514ed630c9360a767116c24353558c364d529d8c7411206241447753af84720eea9d6c04903614eae0cc820ea7370eec9cd83bca513066494453a98ea216223f4c00511961fa29d3c61503fe4be631792f8a61b1d9c98653a5837e077a2c4c56b0c4a16229d1c07503c5466e31783f123354e862b281890af54e7e4678911105e08429cec6c50ef54e6e024825ea7330f540f853978bb2027c0bb8175017203fc023804309464e562d981f2a7271dec9c8c90326e324149b853778c364dda9bcc77b0e264de4483538f8c62369e2eb864a9033221440c4d999bb6366413c8da691532454454538d8dca1aa4392538b8d8247ba0f2c03b01ed076e0f2859303b54e262f685df041d4e1e1c6820ea70b077c9c1d2ed10f94e0629786150c5212bc9be8811102a245447988a911a6140c2c8863ca6ff15942df81990eb618642bd52d58ad64b529bec0d90a4e054a939c56b24e54dee1f68400a6f31cfc478c8f311e14dde06c8214a6eb189c3d653658c524d929b9c4470b094dc643e8406a6d718a49b58bbea6df18a49b552218ad618943b39220a6db235c484877aa63f170498f530d8ad61894986536b8b8a4c6c9b4c8d511ae24249b1536791aa235c4408406a6cb4cc498d53638d821dea9b0c193041d49ee317927aa6bf15ac98651b38c5a46ca9a7c5cd269d473e30d80d9104a473c106535da6821dda9adc1ad034a008a9acc6bf090d4d5e31287b4a6ab03641065353896618329a8c5c5233a1d6c940534f83be49a43bb534d905a08429a5c1990c321d6c94451b3a366086a9a4c5d303e94ca631a87d526514d1e0908174a5734ae410d5279a4f2100a9a2c189041d4b662e992d8a687027c8ec5341a3aa240299fc093010e008a99ec75b0eed4cee01d80fa90e3245443853398e324cca99bd2a111fd4cd622d88bd922a22f42cc53338eda1dbc3395331a54a1012997c5ed253516262e98588a65b1d443bb4883910a220a995c91b115b23cc45653298f0a1f2a993c07703c54c963b386250f614c8e43e9320a58f18a4963532186be101a98fc19303bd4c4e3189312a63b0f340f8531b8b8a185431f53198e261cea98bc35f1ed54c561f6862d258f171430a92c6a627)) (q (ReplayFast.packedGroup 6 0x557e0c986192ab55576467928327f9556e94292faaa8f1d44aa35559a65e2332aabc4310c1911d623a8778aaab01e40aa55538c2218f2957d2af233907ee0fd87beaaa30c8c20f48758b6a08ba420c87510e62104aa7c9192335553634a954b808a098a364c6c70d9219caaa4c2690559551e45091a2aa8b1a443b548c5918a223c21d55438d92110c25054cf8216533c282554182160862a9ec8d125da233443881c303be078c0c480712a7954fe1b4841ea413482421d553d877a0acca9dc37904ca0f1aa9cc281219952260e19488aa6f21dc4275535a1ce15d4778471d8e3a1c5c3395533a5ae4b3c3d681a92a631a4c229551b8f921f2c38683e92a36141aa97c023025b081c0968226aa5b1afc2e484af08b61c4c28093c1115554ae08183e9045954a60ff821aaa4f11c42db552583323c42a2cc57728b213529f6d3ed0aed548e06c84351c11548635f8713278222ac48c9492aa3f081c0958226aa3b15ec9f6d1d527d9546e45888430439224e4498908a9ab47e445494d504314df69be872b09a154660e48218aa2f12dc27b55118ea25442a87c6150b8a543aa8ad3fd2a27472c31f55118eee543e484950da59a18faa85c0b901ed54262d884a8aa0f1ab48d655058a9e540e2328514aa034aac4885281a50218f2a7fc8a10eed1dce3a88772a9fb17a426854fba59a1902a7cc5a10b6a07caa7bc69708a953d622d934ca9e7048c01154f188aa1a4c27a54ef845e53b60958131004553aea5887b4a9d323444508772a9cf09a403754e5a55e18f2a71c09d03e1538604e81f8a9bf12cc28e54dd8d364872a6dcfc31e8e09e479754d98b6a07e2a6bc1cf03f153562cb8502a9a710cc25354d18e26141c2828597299f17ac10c54cd88ca157aa65c4a3086615e2a64c6dd0e15531e2198751259d531603b946ea9874c6ca60c8d1297f4bb4a5ec1c3263d52ee456891b0f7d4a4621a8617252215e2a5cc04708a552de280932b0f7552d605c80faa96710cc0c48586a8f751ec24254b18c0e13daa57c041014d4af63c292bca95b01dc2e5845b0d7e121ca55c89d0fea51baa54c013035d529e9f0860ca7431d449d054a58b8e0654a2b54a38e261eeaa4fc61b25062244a4f54a183fa0832a4fc20d293b17ac266549b808603daa4cc4b50ce5525e8d59495896a13baa49c501292317a43dd548f8bda1ef2a46d19101f54cbe8fc92a123374cbc8cd548b8b3247ac24354898eb606549a752018b9e4802a43c5650952129422c84330fda47542bb548580ee520e2e586bf290320a4a37547f803206baa3ec03b09e122d645a8576a8f7165c0f154798022029aa12c489090e10cc2cb81dd0ee60624a125477886613ca9f1c75127c51b963728513097951d62328516a8e71e143ed5471896e13c2a37c1c303c551b60208450a8d702e407f546982521462a03d2d50882501aa33c12902e951960df81ff0431518e8eb8576a8c3185431f81ff119a47e410c545fa4ee0862a2ed2a10f75516e21a85790996516645288b8a8af18443ad9440a533185c21a92990af1505e2e79238915f140439d88af11e9225e241889709954bc6a0b85c725e14d6622d9358a8ab074c01154538c121472a28c10301960dac0b6544f8d2e114aa26c10302dd512e2598514a8934d742bd54478bd6140aa22c36b02e9510e97692c4a88318f48eb857aa87f074c0c3543d8b1a483c1e0543b8f0a1f32a1cc7e9118950de094851aa86b11e445e54338d1a114aa18c7270a0150be2e892d6a85b22849f5542b817a03faa14c6bf0911509e3a891a2a84b1d442c6481b8fba206aa11c6e9058d5086026869b04c5507e3c287caa83b49fc321541b91424c22a0bc5cd0c85503e3c287c8a69b12bc280531b8c2a505a97fc8a90a014bce96792d7035a114a974c04b08a512b625680cb0999494692880e0a51f12cc28b52898e261402937c68d089d49463f08802a48700f40208586a433018c2db52058ea206242c552018c3a191a8f9c0490b15477e26585011152227a8e6c4292401365e315940e9223174c9a645858ad61612487c6192511243631492f2920b18a497449038d0648623f8c5cb0fe123f631b91de91ef18a48e648f38c224a3a474c23f24dd237e31492fe84931a1c12448dd8c524c6a057c637015d0b9e11e82e6857b08cc15e48db8cfe494246bc23b2485232e13d8d96919309fc8f948858462481210ec62f0439190e314864286f708dc1bd42678466099a15cc23505710afe11a82be858308d4160443b885210ea21ec429087910fe214843e8afb15942be424d84620932281c62b0a0515ee2b2857a8aef15942bb46418c5219023dec62d0f7908863178220843318bc10c421f8c5e087a3ddc62d0f751f0631687c08a1318ac28445078c56141a280c62b0a0114163158504849708c412542478462091a437c88510dd224e46b8892902f235c40b483591ae20d23f0c8fd0fc1230e48788c28fbf243c3ef48c7921e23da444c90f1111211e4878846914b23cc452481591e6205245fc905117d228648289028bdf24442f7489192222282431c91110c521de43b8890901f232c40747fb91961fea40ec8e91039118e48684628fbb24343ee4809921a2022329c8dd0ca5231646f86529187236c32945ef919217ba2ccc8c30b3123064638598917f23042cc4893918a) (q (ReplayFast.packedGroup 6 0x1854b0a92fb0316233446788d110e24a8445096530ef619dc4dc88bf08561a8402b847900fe1fdc3fc84630fba231c10184b10bde1e043ae49b98bce1eec3978cba936f070cb2196330b8e466c31492bf079609cc5c989bd13722ce430a9615121a4bec0c587510312063c46788d111222284976877b03c626dc45f8cdb082258924dbc0710d7626dc4dd813b08b2015c23c8c1f00fe1744939940d0fee162c2548c23184e1f74219851f01a24722ae4d41d1801466eb2196330b8a4afc1e586252b92586cac99659119a23448fc88a12336574c3bd5659ac360f2cb2196332b264bec59c5593839217141f895932c9f556431f55c987a20f2c56581c92c9e590cb1992bf07965724b2ac8d125f62caaae4c62511424f8c8d185a10ea25722b27c41b082e590cb1992bf0796586ca0e8f6d2c9e5952b2bc17509c205b2b2ac6250faa30048cdc1c90b8a174493993e3123223448cd863f0c26308a9f1c8a125da4f8aa0ec5c50a7e507498452738ba24b54939958f8ea20624ac75653846608dc1e3565191e21cf2b27c5c5107a47e445088cd0ef61ce432145e58bca1402b26c3e92831592e2e681dea7c717349f191a2ac9317a42805647845a18242d9851cac8b22849855643a57e59062e79312a7c74f8c0ef563f8b9e1874b1cd2cf2c724b5aae1c1372b8558f61bf874d0e961f2ab1dd2d7259e0604b1cc04b035d07ee1f881fb27a958de13586b8ac6b1ddc99b87baac4b589408c563387963022b18c5612c56157ab17d1af2c5e08bc47e860908da145ab17c5b303aa145c25d8022ac5b146c28c85b30c1208bab15c5d124e558a632f86caac4b0dd41f981252bb608acb1285a30bf2589e02180470b0d0466b00811909575804116822b03aa12aab12d6012bb604940ea822b02da081c04a8022ac474ccc3e7562182360484011561f812a022401155a3808a568a971d2e32c3b1f2c99cd3390f9911de2a08476a9170da43ea8422a57f4afca45961b87960f4456552af839207fc1f892af0435586630384eeac13168c2d984a6a9170f2cb04948b257e3022b0bc555094958568d1927f25f5584e19782b0ac130f2cb0492bf180d58460df957eac1f10ecb06c8891015582695f83cb2c11582e23681230a2d58260e1957f16555226b00837ca57f52249a892beac0f199c3b556059f023b0c1c48f28a57f4afc5a156038faa3ebab00c20503a608a2a1fc205287d57fe16590baa9134afca4583d1154e4afca45948916d557f60df956ca3531b748d455d58c4e570638487b2aad70354ab552bfab82575420b95ed07a2522c57084750eb6066495f55d587a25704af495d515c157ee0e1956cabf3081430655f78a1a157aafac4af0a0957ce3ad8f0ea69716fc9a555f18e261efaaf7c6212a8b4ca43c2876d0f6255143d955ed83223b0aa2dc1931d8551560ea9454a51314d4257845b251150c629a84af2862516aaf5c1250455571e30f95c6abbf064c2e095d783fe163aa45d5df29160f44aeb8ae12bd30664af3c6192ae716fcab955e58b7e5122af1c5510c994cd60e49334abc316fc2e48af6abbf0f44aeb8a9aabbb175498955c98f0a5722aebd5d716865704a4587d9032a3b3aaebd48b2bae105c0c895c11d85576e1f995d9824a08b2449c8930ef5575ea4595c12bab064476755858b9a5612ae6c3f3045952ae2ea85590c9d522eae685bf0aca1f641e883cb0c421934ac6851f2baa2a6459781c30d7e575c518807729162ccc2a48b31086a52ac244548b8c56116ca4555d78a3e15942ab855116622ccc21a862b08b6120c8f58598abab1f64ae695c107a20f2cae88acaaba71afc60f55d183263b3aae7c6bf1fa14a3630c81c3251957361e58c06ab9707fc9f455c98f62102499455c78aae1932ae2c0d90c360842a62c5cd29894d7609b822a8aef4d742bb55c3897a1832a2cc617086a5162ae0c3d1079606caadfc849100556f62d1864aab6f56dcadf95bd20e956fe16582d71c6956f61688e42ab6f3ffcadb8ff2ab770b2c16c909eab730b4c86b55b7859a387257dc0490ef31a6413144758b8a2bea0f0c56508ea22cc45d91d5117a1fd448081e108f21de295fcae32b422b822c7c1bf257e4fa22bec04b243911de03b919288eb15942c7857d08ee078441087f5117a242c23a447788ee11fc45e88ff0ef156d62ef863ea5471efc951863c95f716fc2e68afa8af7185c2bd55b38936123c2db55b18d5a1aac2db55af8e4a0d0aad5d5ab0a2d56b629a9290ab570cf428a55a98d321daaad3d3410af5558e3459562ab4b56547d651d7a3ae18f2ad1c695060e098aad0c6112891567e7d084111f5d56762df959b8c2e55caaccc4350af1565e93f863cab2b3e041c58f28ab2717842ef91b2ab230dbc18a558f83864d3aac6c5d50c9521962d1822890b7216c432558b9bc235ac0a48e8eab13151432055878b8a544a9fec61527f924161f581c9120a1002aaec6152aba2372ac2d2ed28dd560e0c881dea3af4ab446641b9a3ae4dfa0d9c1b9001606caac0c53b01b223daabfc193121955f609b91beaaf7070c48655798c3255748ce55778012029aabac1992ae71d6ca245571a58652f2ab7d4bd236a4f52ab6c191121955ae06c80cd087621dc0025569808a03daab3c0c3004555960488022a98353048ce55638d121ebaab0c375083d) (ReplayFast.packedGroup 6 0xcbc1388719000e0044381832301fe56da46bd3290ede269ca9f92352cfe20bc82f86c1265251043ea87850f9a269c36e953f2d2220bc46b932506f21dbc3b6899b13324ccc8d487650f620eec31083cd179e2f4c58a8bd5156e14e4a61553f8faa20bca9f88d6ad3f002400c81b0aac30de441787850faa1f34a2089a70dba235c992838726521dbc3b6969f17e62fdc38586170eca1a543d883bb0c4210ac5fc9551a7ea2efa4d3d67f0faa1e1441788d728824ca43b687cd0f661ebc30786210c4e1d94ab080fd2aa2296cb4d89a713522fcc5fc871d0a76157c73d5551a8821f5441787850f66189c99487cd11ae59fc3d7860f0c421d94ab0967b28821f5441787850f66189c99487cd11ae59fc3d7860f0c421d94ab080fd1c521c641e59550aac31d443b795610e325a8c83086cd0df22f3c360906ead472fcc5fc96938b8a14e494047198ede09c438c9692aa7f0f2ca9f567f878659fab50c27904fa3ffab4fc9a7135246a2ab0c3cb2ac15a7600e800f01fd5a6e52d8b2701b22fcab4cc2570eca0eea507c6bf141d5a5e272855ead2b08243065693802a005c99956918d2a594c12f568f807e5a3634a825ea88320bc3ea8365084545762dd944091af20bc46b86250faa457495f953eacff20bc3ea9144aaeb206446c515d91ae1884312860f2aea1f54994876f105e59f48ae55458faa1e1418e87cca77b03640ab48d78faa1e143e688d7063a599246bc82f26521f543c287cd0f661b742d09545207e596c2d385b50c6a235c9de801d086218341048423065208b246bc82f0faa1e143d988d7134e1c243ea882f2a8a4ca42d087850f9a1ecc36e903f2ca6235c4d38239003659fc07c836506155a161b98422acff0db4b32c7d5105e108a46bc82f0faa235c1b6842291af0b24b3f9685277a1e143ea87cd265220bc3d996652ce608f4adb80150ede5a2446b568b8a92191ab44ce7505a24292b42c2c92cfe5a143c287d5105e1f3499487b32cca1b74b39876f002e007416395b711ae090c1b4899a91af405481088d72d0f0f0c7f15685935e26c49de56838d320972b3dd67b2d03037406b8a70acff1884312860f105e4ca43b787d52cfe4afc88d567facfa4574abad5750d822f02437c75b10dd55d63608bd5162a2f4c2e29574acfb558c366567b9466036c59f567985ba3fcab3bc04504b559d695f83d8a77b20bc99485a10faa1e143e695450f6640fc9de5673905e4ca42d385a10f0a1f5431a80fd0c4e43fcaa2567188560f62b37c6e924c159b609f814d2cd3539410c56658dba1a54b2982629cb74474ad18e5aa31b4644a4d503f8c4a1d8c8c692cea00f208c941820a90df4dfc0cc8391917621bc1c84ff99ff240fc1679006acc3402471282db2081597e7eb82d51ecd565e90186e925cb46c4306516f9ff60e2c16c90b70f4e42ca853d0a721c60b2c16782cd206645bcad18e76905f1f54417959708564b92acbc82f2652168498983e10faa1e143e68723178230245958c050b8a1854360852d1fdf565c3bd4f91878641625f4c097011a008a417d65f17d24ca42d0931307c60f843ea87850f9a20bc7f78f9117aa10541ec82432cca509e1a88f229fdf20bc99487d50f0a1f347f792e586d210927f7c5a1262627745a289d907c21e143ea83d1257e2b8c31292e50b9a070cac186dd0fea1eb44859426905f597c5f483e307c24ca43ea87850f9a20bc4b1895f1fde59a421283d1257e1c64972c6250f0a4ccc3b196610f593fbe7c88b1507b2090cb328f389f2310947f78f90905f4b94b2f8be926521f547cf85c507c60f843ea841507b2599430a8f7d0c7e3ce4467838905ae20ba972c6150b8a597c3ea9669084a3edc31f83c311a23d44450828b25ca1ddab35c2d31d912fa699485a126260f8c3ea8bf9164e18549fa8bbf1f3e0f8c1f08be9164e0f44afd8ac09fbb09fc7ee5669882a3e7a808c29b04b53fbe1e183231e8138c685f901305b2444270cce311c320b4c1688e549c33404416a8e189c6342147f782dd1c61599e00c81b6accb16d42d0825b007e598e02481f2a1ff4644b1380f69de743fc779838f201559862d09639259e1a4cb2d565f8faa0f84b1e8f8cacbb491c07b95db0411596e00f80212665596634a825cacab010c0db5653801a003c99942158c3a173c325420b8416178410a56338d561dc2518c5450a72289a4dbc04b004519de2e2863e88570f2c1e8842b1595118e2ee863c8857118cb219633257e0f2c2158a311372070c4db8b2f0cee2342b12c6130c79586e3c7860caba70fdc08c519b8c2614e431e49bd8c4a1632231d6432c664bec468842b079626f42e392bf08c61744a0d8a6488c7590cb1981c325f6234423192be937b590cb1985c725f6234497681c303c601dc95f83cb137932ee7be84171ed9309e02380b901f126f60e192fb11a218949f185d1180126ee05e80f89373171c2a080770c864bbca3749b78b8e4bec31f86431462184c2a08b3124e62cba215c1c308551b56024858c8857590cb1985c723364afc1e5842b16024bec46888a10ef619dc36a442b88560fdcaed85b52651231e024804d0b0d1a863a8961488570dd4b2196330b8e4afc1e58273136e1a84215946f25da5952350c1c3121a2caa215c13b0ae610ac59546778ba2118e31293e2885700a40e185c70c52)))) (q (q (ReplayFast.packedGroup 6 0x4fbe216843127dd5bbe2e7861d259d5a4e218842f0aa204a428b561b885a10bc331865b0baa15647f4c4a1094602843664ddb86e60f7c2134d999bb6366413f82851fd141b62aa96eea0770a6c12f4fe78c161eca6edcddb20da09dc81d4db18c265a4a6d1c79b0619363e21684310ada1894b0d92ce9197363c6d888cb1fce0a046d156f7885a10bc2ec84a6adeb58248ec563dac7a426ab79d6f1211e0b6483956f185960b4c86455ffabfe4032b77c42d085e412e04f85d90945400e7208e5f059e38ca6d8cd8f1b62400c13b904aa73f18449cf9552addb0a74b6756eb85d21c2a75fcebf07163adab74c9f1086a27ea173c0bd05cd5b9e12783ba8977047425d8516a863116c30d85cb086a064c2bc9299116622a4a1856e58c3a161ab71c58308a95b862eb9238adbf16bc2ce80a103f15566aac8640a5f3177c2f692f8adbb11542774ceb9a0a33ac67d4457808e1a4c22b554981125522505ca0b1406564c4c856978c6618c4b4b56b18e262e9a464c5af0b3a5ac2119c23311915b6e0b28376adb348d43da56d782ce03dab6ac23d058e19a40114ceb859633aab69c00d01fd34fe69f8d0505b233aab46c0452d195b466588cbf059632e2b67c68f2d9b011412f56cba6ce4672b64ccb119aa0b6465f56c78e8a0deab62c68f05464fc601f825e852f0a5c9f856c380fe1fec42656c18cbe1c2ab5fca2d147e564c51e426f8cc609bc01156bd8d5e09c2b5dc6af0d995ae6162830cad5b1f6c3d84d01ad5a30d267bcd0119ee09d467353f18d5e33d6030827099bf1b6415f4c8591324eca641c1bf27e131fe65a8cb104ee31fa640cc8119ea321413b8ce29903320c13a827b1901320e641828119bd48a6ac98afca42b485491456b787961072b5ac4730ab55ace92696a2a98708fc13494c30cda008ab58c3cf29c15abe1f686350c6e0fac5d055bfab7e037ab56c3f117295aae02a9698ad5302dc15f56a78c6a18c43ed56a58db60afab51c0592d331a9413347018e0219cab48c1ff0c2a0832aa9c5bb2aa55a269cf864090b702dc1b0c85b06c134ae6958d010506339ab42c02b1b2900c60188d94acfb483c22980410569599624a920e90b7216c15f47fd80fe21dc3fe565d816a0afaaf5c3f32bd557be2eb92f6aac7116c2948502aac30db420e54c1a0360e2487e4c738a7231caa53c5250a5631d2639c52d0a7e31caa45c627294d516624c868d0082115299cc5bd28b14ca62e185290c79449e0bf80c1004544962e186429fbf2b9c96a8ae8923714b438987bb1236247445692cd0a02164431e4fcf8e2652ec9444f798ba6024c0d481f29c33390c7ff82dd21ad2f9689390c50e6a44924d0c6e30d2a0bbc38549598d821afc5f249419fa623a67bc87351f9d235e176804501fd20be35f896e8e334ca43b6882f0faa23a43d78fdf11ae196c3c287b30c4a1dac3a886270c42183c38c87cd291625641e689412671256620f83650c1e003c010801d0cb603fc12f831d070a38645df93f5135923a647486272ac125069fa89a112b253044a055619fbe235c334865b2cca0d943855545a03236ec13b9054a673252c4be928d142923a67ef88d726521e1441787d50f6219a432d876f267223a421053398e3220bc3ea91069fbf3f7c99c54418c4a189c90e4fdf847a08e4006801b105e5514a209545059220bc994876f0faa0dbcb3e8fdeaa8b20bc3ea9684a6735514a458719105e4ca43b787d52cfa2efc3609338aa8b08f4417823f0cd608e400f800d0036197438c93290b4e16d43ea87850c6a59e4a6d87b32cba1c2aa6dc00d0036189c07f548b905e522a827c00d003603da7efc82f0e324ce411e8239001a006c827834b1fbe2efca20c30d06161c2407c4fdf847208ec11f828304fa3f7a827c82f0e3208fc11c9441209e4032a20c82f047e1c645df83652175413e99c823b047e09e48275339847e440a46bc82f0faa235c2114d9d8d261a5c3d74d918d822c625e1c6bf1785363e6c8828304fa0a1c6c74d919b220a1413c8d9c9fbb4ce486e4d919fba364299cd02f05ae39d28d4c699075a1daa886d09d204e0b2c86a5051a04e39b416b90d491af0d943ea8785105e4ce4828836d11ad414631387030f653d266c38f4904ee3cc2807c6c1177d3e1e7928f3f04f23e1a46bc8d7267246a43ea87852652168441795630e3216c43e69441201e1d943d887af0c424142807c82f0faa1e1499485a1207e558c38c85b10f9a57bc88686970d32403a886c7d50f0a4ca42d0903f105e57bcab187190b621f343d790518d2a1a4c807c72306d2157c5df84a1150e41448868279201d510646b933923524ca43b6837f0faa1e1499485a1207e20bcab1876d0b621f343b287b10f5e188434a838529865584009800b07822efc1e68723014a157c2548a8729b546a699c93290ede1db43ea87850f9a0b24a2091a92a8a59fe1b680fcacf3403484182d11ca5551641787d528821a54aa29673ad1240bab1ed02505a239aaab0d2bf2d3254fe1e094c383020e12a20c2c90e3220bc3ea87850f9a1ebc3b2869928820c74b1e8e18a8830db4b395339a6521f543c29338979f2f3ca208e3505a63872a20c2d52cf12f3e737902905a2427a4d3c2d522a1235e3ea87850f9a0c8cb324719905e4ca43b787d50f0a1f34a2089a70dba5584a9f969111ae) (q (ReplayFast.packedGroup 6 0x603e2ea854d0c8d4f36186830b0de24f32c06c1c92e95602e3608774b01347b43bb58078dda12f2c02c5272391600e44c8482912f116c44b480181be200403e58018d7e4faa92ac5cf24a95ffe2ea84650a9a128a91ec42f247911e623c88beaffb185cacc91d512024c2a408c81102a5531e35f8c0c91cb239438a480190021fe23bec8a111321df4a638482aff721f420257b78b9a0fbcbdb57f98a7a036cbfbc6f909a147ee8fd8152a4df3ee49378fc2afeb15448ff57f38d7e30aabf8c2cb205d5fbe34486caafdb21f4434c8a125da21cc9f591a32c9649c41e283c90e8a05ec434485184660154428486986f621a411944f990a613e41bd57eb8eca1d8438f41df8b9a21e443e887111424bb41e291a3071a077abf4c54f23c95f9e35f85350e7d5f96447843c91df1cec9e088ee915f1afc22d86f9115d5f8e02286a6afc31adc13857df8cc619b43b8973eab5f08ecad757dd8cba199436557dbab621b2abecc65d0cca1b32bebc2ed15f55f5632e8665047608e436582aeafa717a42664a2b957a01e451557d1a57e0dbc21348f586ae23d2be7d2a10f7d5f361ae86c126f15f2e24a8493056a5f2602694dcaf8f10d47dd57c588a2113c90780410d1a0ad2be1c43515c15f066ce844eaf7f195c32f86ccaf7b0eac0248260af771be43a057b990820fc41e257b78eee23fc461d1f92542230a641c6c100ea320abdac54f28cd5ece0249778af63093c1e0553faa7e0eea9d8c53527615ebe32e866b0e155eb62e79255289e5b92898d13721961cd489857ab8df25ea61ab80db1c955e9e2349236af4b480c30657a38dc60b1a26ac239047a0c2a267c4cf0bba1352bd0c3f118a55e7e127830aaf3b1f54bb7579b856a0ab435791acaf3301d43609480a66f4cdc9855797849e56425e1c6c1178550ce2499432af2b06041cb8380af270da42135791a57e5e3e1b4841caf1b1a54130578b816a0d82bc4c4690122129abc3c3f114f15e1634c82f92d995306a608efea277433489d872f22655e0e2ce860caf0318d490180bd0c1a1e34163577f8d221a4c2c6577d88d212a2bbdc07102e95de634a8262a53f0fc494f4123824605d2bbbc12923c953ce08e94f2aeeb04a40b957738ea20eea353c69904c102161e283c906f61a9c042554f907a553a1bcc8a110e6468c1e2875106f20ef2bb8c46d0a395dbe3c287b2aedb1b1430b84352e6d5dae09a8022aed31a6caa5576785963ce2bb2c25906295d8e1f48718a99b129ca6684a4aa37042ca8d57618d2615f2bafc177082a07c2baec4650975518e299843528c618f2badc7230fa2181cbacc5190a3a11942b1543da5ae1744a1e56078cae581ababc239077116162e88584aeab1a643da5753a48607ca52ac6bf0d822952ba8c3ed17414a4e2ea854d25254ec69d8877aae9f0d6c1aa8bbea52b0fbc94a9745a3f24a84ba2574d86a6101aba5c3ef24f617b494b529f8386077c2c788210bda4a7aba4c8eb11da4a8444887bd29fb177ca7e574787de101495c92ad90f217b495655658baa153423284a109520104ab2574587de230e3de85ed27d11bde37b86f31185523e8fc92a1291e0872641c5cd190523d629e80db0df213543a088a711e95d0e3e9941eab5f199411e866b2b5d5d06163865704c55cfe217856d0b6d5cf6309863aae7718d42b586250f0a4642b9cc0e901de008aa08c5d303465042b9bc5bf27d942a691a86892d810c7e191831f0fa13fe61508493009d15ee7fc857b05b20b2c858457ba1e20b4c83e4391872215ea726ce4d0aea37b283cd07905b60b348545079a1ca0b5483c573583a201bab99c1212e6311a4a734de99be637a416c8decae5f434486d85751dd54e562cf9394ae5b11a4037572b813e5becb7b57298952128c346921cae4f017401d80a8a67b17640f981f501460f52549c5bf267925e629e85390a4a2a4a4bbc97712f2008a6c8c6bf1b214bfe38993790e7e164497f88ea916b22d424146538eae1d4c1bd80858fce194a041c0830002021221bc5350dee10dc26555f58e261efc99595f4ae4b0f3ca71572387820ee43a48384ae4304bc8e3571f83a2023c0f945778b92185c21a875b0aed5c7605183cf03e15c6e98785a1257956f6115822d0bf256f2b8cc12928eb153ca3a47cb8f0a1f2cb0e85a1207d5c5e2ea854d0c915c562e681952b355c4e2cf86488a3704a4391851a84cf238c13357118c5a4a8445e85e70f795c3e2a886490b3e168c28b8609044d5c3630b9598ae17199411d823d0cd61c941a056eb8d821afc55c512d8c2a593a5f2d12d17c95a6eb3d969aab07070cac155ad8b7a56b2984c5c3261152062e69480a8af1714a2b52918b7a4a4294cc5bd25315b8e37196eaadbf0f44b6f426f847609bab2ec2cd2cb9529e29694a6a2bb18448ae41d383a6089aadcc2cb2b7151be2e6946e8d2f1a5cb7157098d5248d2b45c61f2d15235e05e88d6a02300fc80855e18b9a5782124c2310491236e01988daadcb173cb7257078bae4c4a57dc3b715f54dce2e89372ac931c4cb2487c0aaf30664abc57058c7614fc46988f10e8148de2b592368dcb14a422d8500818b183406286e4a3bf12bc8ef5703839e07e4955933eae0312bcab156ff87ea1c62b7ec17702da04a42ad4fe9885a10bc331865b0ba23fa2b7dc6630cb61b32b7cc09d0d9d) (ReplayFast.packedGroup 6 0x189c8f498d7304263849348c6f0d7e50c2a0dc0cb041549a693494bc8acf608461998d72836159a937c0cb31513fa638480f307ca620a2b3c8c131ae60847f4926f0aaa58440df81ff0ace52f441091f9285d159e2e681ff304231b497d88cd11a247e4976836b0acd5846c1098d71fd206fcc6e961110522f7ac6ecc6d26de2f72937c1ff18b6557c62c4fe99182608461585552c564b547f4876719b64a24c6e83dd0f3e3e3a66dc00d003e06ba460d82115b2637cc6b98211182336c9378c652ade3182937d82131ae637c31091e91182336cc7086bf24de50c6a16954ea4df14d46378435286249bc2a88c6ab1c33174ab78c58905317343608829263d336ec108c2d19b6637cc6b91ff0aa223042e681bf304218bc61785e718694fa65f085e717b5336ec6f85cf31ae23040df862123d2608462e93e32a9d23062e681bf0c4247a40ff98210c5e1e143e99239313e08543268cdb0b420fa42a887c927d21c3441d883d107e210c8ea92ed115a638462a8c5f08b62302c70c5cd31c253d463381932e19637ec6f98efb0422b62bd8c3e52f6163b61f28beeb1d744b460b58e9a32203fac73c1892441637ec6b98df3042506c61958e591426002c71d64511a1637ec6f98d6b1c352f462c58dfb042637c61992fb119e4a0c9fe81931861637ec108c33304230ac2e892fb11a218940df93e2b0f311cc3ed9878b1bb0f747cf541b8b9a4beca0d88d0b1b70fa43e854b7a7ea2f62a17c219020650baa4bd42d11a14a26313855501424b54220875f094a1b1ca4b86c88bcf14d49448713095e116c45594b70bce22fac6cd2d70b1a174490758d7b0422ceac6ac4b32c1510e61538438b1a714fc29c8c54b1a31a4c90e57bb86a25eeac67c00b0cb20e02c66c2d31eb1632e02481b6a86f1544a1b58c9a50e631ebf791ad0f596316b9c816c8d2f012c34b58c3b0324c2ac52c2dd1eed6086c5283eb30424c2ac60c53f0c8549a6934930ab17f167c28b536b8d7e4daaa27c587289e4b5aa86d50d110162f61f78b46b0bf189c079870930bd5d16024825a88f306fc2e4862f2e8a0fbc8d988ff10424fa42f3877b24e211e441e58bbab6a1002c5cd1ab0f6962de35f8fbaaf875f0c56e58a5a4fa629431091e9167962d608d919102d962ce6c68f3904ee3d42c38c09f0c4a5044c579871004562ae04f98aa823b5ca408e91beab6b1714ada58b183920fac10f5871ae7661c2c57c5d9035211229a2d34525ad56d643c888125424b34ada58ad8bbe4a5ac55c1d12e6562a60b681770206147c28158a5920a6292c53c401252e21ec9419388b14b49f45a258a3a54e190a93dc1ff24f562863b39254b13f48e42d09742b13b1d4492a589b832e50e28f6c35b0d8247b2c24c3d71f1d5dee3ed8faea88b0dc40ba542f8142511228dc4650a354d5e2aa98488e231894a17470f8ece4d5a2b4cb410a462cfa2b3c1bf2ef510e60818174886f0c943e8410fa3d6234a086d4f50a06159c2b4843709061c44387810d021e10e2c4cc071031207c2c4bc8cf25064ff2b9bd3952e6e128ac4ac6c1162d121622d85210909624e8f593b2912f1afc2578896aa33040ca8c589180ce09c2c47d41100454da629c8b1726d218f2c46c6930d224b3ac45d3f5179562260c493fcb10f010c0d848b19162210c10c588586ce05b2c41c24f06e20c5221cc439287162062e68892b0ff58ac1d792d4a51f152c947587dae720c2ac3dc37102d9162e3a8858aa81714e4a0558798da6573abf3c6e323615db6b10816cab331bc480182d505b641ca9d8c555088213c204ac09502d9194e30b85bf0aca072431786c52eda61d444988ff1202117443892a123aa0f143de95990f06194a472c6c12eda4ec422d97e70ea62392c3bc05d00454ec62e493b0b0eb17249ce58738d7e2a7a9dfc403277e0842adad5b50f7961c608d816ca9e353c4278586f86c63db2c36c097034e07c295cc3eb03924ae2c35c55723fd61a630d80dd0421619e075816ea3f747ec10e5865810e5ce40b954ffa9fe1002c31c65b00455dee10c81e302065dea3b4c76930c3112c2c6585f8966152c27a585d91064deac2dc35f08055cde2199736b0b30d4c201585781ae0842c2ac355080d614eb1380f8889311249219627118e013aa7ac52129e9585e220809f2c2d61462d2860cb09f03cc279584d8882174491e808b0945612e2e486bf08b6159444951eda3da1dd2c24c0f302ed5c4e30f85492e26512ac23c5490c9161162ac91feb087175c3245841853e485ac1fc5c5250160f63ad8774b0770a9c3694af5b07614c42a18af4b07728942958a28b073164c3bb54ffa9fe49eac1bd645264560d6391855cb0673df46c682811e7160c68d096451079243e2df875b03fe243a482c5c5120960bea968c66a787172435f93c2b05b1b0435f8bd88ca705ec329582b94a212bcc14c35b0d824bfac0dc3ef3035609e22d8892a7db185c21a86bf27d960963608bcc91cb1bcc37b88e4b0470f3c12782b4b043242cc0fc88308015e9e0e897a6b03b12bcbfc57d3916622e495088a52fa61ef2753ce4f1b6a04f4753581bae8e164cc04548d85925232c0cc8a12a9d4fb62e493ecb02f48f42db572988ca153cb9454ff8b2653fac0ac3fb22163c4c1c49032b0271d943b08672a9ff53fc43e47738d761dcac08c6f91c1d))) (q (ReplayFast.packedGroup 6 0x62242ec809f267a538c9ca81bb095210e410c411b80b608842aa856720da176404f810d2bde60843179611023a224c4ff8c6d0392186408d8189034e21cc4598bde90e716fc2b286c110e5046ec10856700b657bc04f85d913fe58442aa906d2e3e4e542518445004603ac08d816e912704740ff85670442027c02d85550b8a185431f88cd119e47e4941889303125a44065951902dd224e04f85d92c22155483697252e3e07cc9ca81bb0952128c10c97d9088a040cc338022823b159c110809f0bb2584402d855520da0434af798210c5e23045a889670c22072408e8189034e224c459c3cf11924d0c2d485b303a212a4aa180230d8e12dc075948b018205ba449c5bf0aca2c5cc4a8873a6c6224c480845923aa532a08ec5bf12ce57bc5a8809f0bb258442aa906d2e4a5c7c9ca8b1709464d8c222890900464b3408e95530a5a2d32110c10d0ace016caf7982118b6316411098210392159c02d95ef18b6043462c8611169252dc0ff919d013a5c9446688cf031247e4941821928a25a423acc52d18ad194e2ec809f07aa4e649a185b3039a128c22281b68b2317643178b2d169e2d443ad81c90b7e1844a24948703121aecb9b44ad879e61b2110cc0d03722d22086c56700b657bcc1085d3021a027c836855525aa11049fb875109464a2423289ff13ea259c2e2852d0c2a4a02086c5670ba6016c31395ef3042316c2e281c9169207fc30a94b70c7e027446688d123f2228410c877702061d441b59657259d016e2b3982111ca016c2e4810d18c618842eb96e10c92319428f855118be116ca90410d80b604342b39821095a18842eb96e10c92147c2a882210aee60bc63742218ace12b42eb805b2dc21884324851f0aa225a430d81ff3042172408686bf0ca61d6404e85912a5a30446339725086a07241f881892e1a22ccbe991f9019603741108bef020661ea2c8cc1718de31ac2c897248ca71afc439952d18ce27cc4fb865290e717243178c6f18d615940e49826895b23940869821095a30549348b508b23116c0c4929880b7608402d862123d230aa133c5a903a24c0a086c8e50ace6084133810d18c65b848ff8c650a3e15441f8964518be22ac48c845b2c91043613398210ace1644b7091ff0a3e15444b4861b261623fc4808907114222448f5954f115217245048a0518d621cc35f845b095e0432439c62f266a31aa3acc5c90c5e07249f4459191ca3182133d8210ace23944b286250c5e016cb7091e923fe317462a89e713d6147c2a883f11692072462b88e303fe186c38984af0b22165422f84610f7e245c48c85ef114221cc3c187810eee4d8c1e4875904cd25a6c108b532a5a2d324b2c625279e305460796e123d247fc60b8c0d0a3e1544a968c10837306e48ce48e58c72507402dd82100b630ca471c71329764d32352d5b10d99016e50098210b8a4da4472805b0b8a12b4c10861311c663ac31f88d1114244b435248e38c2612b402d98210b8a14e431e88d111425442352ca9318dd016e2e2982111ca60842b385d90b8a12b430994f904e6016c31f88cf11a24a0c450932d0c4a49fa02dc6130b8a14e431e88cd11a221c495088a116a62cb44b4896503920fc494d87772e220f243df87830f021d6402d96990d4a238aa7cc4ad0fb60f547cf53698b8a608462e912d169149fec4492d694032804630526998da16fc0cc959a98c360846194a01895a159cc108c61013a027c62a861324fe2802630c4ad0ace60849348c55181e4da4a7c935118c153e64f789f131560dacc385369b042159c2e2939903124da2a6cc5c50c221d6cad3980aa6d32d2c968c6152a2949a62e284ad3042184c934936929f25bf40ff863f119a233c8fc928325a20624a6c52d18c26171431f88d11142233c44888cd23f2159c2ec9821267a06ec10c81030ef61aecb04940d086614e4c418a9325a2319ac41cc1125a30dac96891c8adfb12b4b7e587988b2129ab7ec5c50c2614e431e88d111426084a88cb2d15262d3aa7ccc0d18b21d6c6d85369b04249a430985c526d20624c6b81ff0c7e233446791f925065366b4880cb01ba2fbc1b8951902d94da62b386250ba6184c2e2951125ad49fe2e986250c261714c698db10c7a1d4446792d7250662245a452698ace12b41ea81f10312184c2e298212a2a184c2e29368940317146068bd918b2634c3ad863d24fe602a329c3f10ca512b693498213106318c2b393cf18da10d425684730fb661e41e7986d08a23f02472cc65225a2d2a256d2690b92159c9e798213106318c63684350d7e14d42568071013a12245ef91eb120e61d2256d8210ace4f3cc418c6d24d2318c29a86bf16a210d430d87850b9211cc4728bdf2e4a0624b8692991172116422d88a518d204a425649fd8b425362256c36b0e465bf4256851c91cb14d435f81c9086a159450089fd0f721724317987511fe241cbfe889310e247ac478818908b6117424494f918d2239413d872331b60f22c41d41d24d150be2e2912ca4d349a4c10942f186558460e681a103e550be2b398210b8a185431f88cf2506622cc449724a4d360842b388c10b7e15943178b49013e17645a58b510c2e14e40e49625119a233c46888bd23aa228422c92690d7662542539725086606242bc52698b7e1dea460d3cf169d159ec7785671182155c8ff95c70fa6) (q (ReplayFast.packedGroup 6 0x5ca40c486bb0d121a2c0db85ab1902123c0ba81770206032c1f187af082258045d9899d23bb2caca2b8b429b1f2c8c5b694d916712ece5d9945f0ad12ece2968539176532062ec85710b6e267cb194be78c263fba4cfc3e30faa1eba2d5c5fd0be20f8c3da457da6860f3404f85d903e6048c1b993570afa09842d58467094e128c35d86af0a3e267cad88c811fde18443098be6933f15c40db499d8c2a3fba2d5c3e326860f3404f85d903e6048c0db818102fe15c400c826106e64d5c2be97292e5609bc4cf830d27c2469436684a5094e147c2d885ab1339267e9a183cd013e0dcc9ab85d903e6048c0db80190ae205fc0c09729013e0dcc9ab85d903e6048c2be972b04de1b3425284a70a3e16c42d593e124d62676333874f097a1d44306860f307d09be091809f06e64d5c2ec865d0cca003400f8983243a09bc1e68997036e07ca4cbc09f12af1b34b04426f813e1b34b7a4123813e0dcc0918983308a09bc4ab4983847208ec1e882ac92af08e411d86650cba268c329c6cd119509beb998123047208ec332865d047e027c1b993570bb209bc1e683d10d9a5034465899f132e26742928613307e1d441f195a484df08e411d86650cba17648ec81f1055a16cc0c486cd0952232c28f89830ca6255a091c09f28220dcc2ec81232e565b7c1e8937d003a0f8c21382091b1d048e04f941106e64d5cc1380ef01d25ce491e94d103a24d0c1e893730c4a59c48ee83e3013e0dccb9c812303a24d0c07780e9247a5884b9a826f27c21ed43d886ff05ea1f54208872506895a4635d8fef8b8a3fbaa2fc1c903fe517cb4841238a9e048ac28d283119e1902b34c1ff0b8a1854b3446538b8a194ac17c5c528c1609e04f837302da504431298af2c415f4e2e281c92fa6518459157d38b8a0fc48968b1d2bea2c6ab38c09f0bb2128c253815d0d9a1abcb9a531d813e4c720a9d57502a54516b388f26a0cb419420a914487ef0fdc38c54e98b8a1afca74863aaf7707e40fa805d007a449a8b6c23930c60982832d0e320ca09f413d827522da374c819976b807e5d7634782609edf3dbc1e18f68aeaf538c04e922305595d4e2b8856b036d43aeba990ef0e5a43aaba9c7310e5e45f2ae6c1cf2b995d462e981a92ea55cde3a4837eae67073caed573180a6009c09e807eae4f19e4119843b1112214ab8fd71f06620c2ab8fc0492f1a38661988310917705246c14837a6fe066445d883704152f8e70c8be2ae37031443a44878b26165c243535f8ba64d7a224c5d108915c3e37582c6ae1b090c79446438b8a190ab82c8a9254214bab81c18931395bf61d686a6ad333ff480c827d1fc13b5676a838d20393866b4c8e1905ae39bab4cc2dd05b2390a5f1d02917c63862b38cf6b05063e5aa5dc6b72a4d206e3c286210fa61ec20cdc81b03354df60e791d8a657184c29d8640916318943c287ac8f9f05fc0d747c1ace20f5a297d4910a09149e093970f0bea17e428b85b3044d142646881c307da21a210fc52f11822334a5d87ce843b087c10e85970bd617b4284932b0f81086625785270216186c06c81ff043222c441d883f112220549be5675839e08b2b2bc00b00120bac16386670701473633f84c9239901a6177977880cb019403485b703da0f5ab24cf9f1ed610647c755a7827640dc2a18c5aab3706646f85557840a5c0aaaac35f26ce5622aa7c6150c7d523e1f7948eaa9304d49a955438e2630d2460c8a923f22302a65c3592aa91f3e32086430bba532a283c10b23f222a49a383e90f9e1c342835533acea0f5aa96c0912e6154860509732aa331f4cb8d551387d65d42a88c5bd2e1953e60ac9726a9a31764b8f41d3840a074a0f0c5cb03c1533e292952ca1ff15ac87f54c38c4a54ca8e6c03323991c560c094c28deb12d4377445d88ba1bd438a51b3839246caa65c593116152ee2f086409163042c4588504a96f15048924be385b6387252bca5700ee2f8aa43c68f0092098aa28cafb2f661ed2a24c77930c2098aa23c431085a13daa14c5710ade0e029f4c72318a94da68df83290a054d4e25997708eb314fc3ac534d86d6552297cc5c7037e0fc4b2792f90bc246ca9a3c8a923f2042c10f821d0b2e511a28dc54f0a35279e1e789e6a683153cbae5335886a50a239dc70d0e754c0e1e780a3049e0d8c15a528187d6101293fc709135149a62b69556a2c31514321506daf9e2332833c46f0b6d40de29f854514f51cee35f873a9bab13dc27984b30ac131be7fd904105aa3892633d16121460b3c86d4c65847e5d5a630c08f23b531560948b538a9628262598518940b1c243da4a01837e592a446c81d111927de2b8856f070927ce25998510a3927ae134973493cf028c8ed49698c664d4a4b2c44d0b0d240608594d091930da446448e5825e5daa464d2bf2a7923060858507a99e165c28348b3a7d6224e35d953c8a0712cc2a3950288c720fc8fc88ad119a118c28148738d825eea086c75b26fe4d043ba405b8ace016caf798211866507408646538c2a625c31e45919baa40dc13b906688730dac9a3422186d65db208ec6bf2e09046e30a95132d2104362b3805b2bde60840868221013e155408d811d182a31b43ad85bf0eee24048ea937f0b21047608d805b044215542b3809f021a57bcc1085c50b22194c0ff86150c7e233446791f92506) (ReplayFast.packedGroup 6 0x3d3a0ced0cf00da1ad478f803519763d347a18415071249ac425881d07b6075c0ce85751e8a1b4c2499256a4d71ad478f803519763d347a184150712221416482dd1bf60ddc0b4925699771aa493546b58d1e19d41308f428ceb0bdc1d2825c84c31a3cb5d406da19e3cf433a86af0d1e09c400386b504c101ae036827100d616da33acf3d0d5e433c33a827107b61b46a6886d28ceb3c8c79e8499219e32ec75e80350d5e32fc65e827107b2004c03581d729a248c43688f710cb219d434583811ef63da41c7875c99773af479180351e7a1abc65f8cbd0932433c036829704e2001c008805100ce01ac2db92311ee23db41ef83a907263dec7b4817b000a37fc07b849b02e91ad61d28f6c8933126414b90cf0b4216d40f983db07b21ad465d535d882e3df2993c84d0aea5f9235ac6ab082a1b34347868b0d6a0efa24cd0cf1d723cf424c9326a6af0e3c44253279af600a435592351e9616c42d086d30d9a11cc33a868f0d1a1a2c78f8f4509463d3c1c78575087a223c426888505920b746fd8f4302d210541bb526ba46a3d2c36986cd08e619d4347868d0d163c7c7a28f4f071e15d421e888f109a441418e8f3a8933433c3558f3d246a3d2c75c84991e8a49ac194831d1d161b4c3668f3b093e1a3c34586d91e8e3c7c7a784c305a6489442c96a8a4d7433c35592351e963d34369849f24af1ca47a350cf854e0a5479e44998932433a90ed6b304954416169888481a70b4c0694f0f81ee02ec1134ef5802200240544bb39e523db413a8f42911b223476b902d071a4032446c88d1dea0e2c787488d871e0e248824231828237fa0cfcf7d1d3a04fc70940a58022002405240d38d020934422920b0db20af2068c0371765033e3a3874b077d00161c7857504621a0c21480d1049a033c00287e510ee207491280dd033d033e06780d3111a067a068c57508522114425884d0fba2074447819f01a248920cec17b0339126e24d86d2a3bb1a141c780350495450e05b92570226203c42f51419f5e3ede7db840b1ef9441e1fc8723026e58b2867c68d0da1191e2ac85d50c8d38662e593269bb7176491e8023011e128a6d1c3f326b9363e0b08205044d320676092c91efd149e2a8852698f7027c2ec8623088258ac2aa98af0946068c91e80eb28e12ef620483d68fd70b4c91f475d82f615d43a2819d0fd61d725d9c19d111b223421f4b7d8aea1d144814b719e060e248804b6f84ee0a0482640819d9e0e247c6405780ae02024cfd4cd0ac5265e8178f110712441a471c467094d16ae37c843a8ad312e428e448f8e5e1cd48c443f5800e004c0db94d0809f16ac027848f079a5c1c604426f8a4a238a091c5252be9013e13785ab07a25cac027856903120dcc04f93570246123c1fa9707188915a604f85d929a207cc0e6973887eb5c1cace8c4e809f16ac1e8848f06e6027c0bb855917aa027c1b98123091e16ac1e681770ab20f441f18c090bb20fd402784230f360c54b7e91a910aa1a640248661132e07ca027c09f06e616ac1e683d102da123c0bb855907c63024b8f804f1c310fd62d583cd07a20f8cb99809f06e605dc2a785590a3e05b4081848f02464d5c4cf804f03125c7c38c83f52f422ecc62943f5976a56745de404f87c60dcc04f816d0b560f441e685d929a2013c2b4832d10aa0c2a027c09f0bb207cc0e6939529a20dcc2d583cd07a205b45b8826f2e560f8c0bb848f02464d5c5be849307ea0c2c027956687eb05dc2a785590a3e05b4081824113420d041f483f517662dbc4378c7a97673114afa8c4a96fb129c42a88ca96e31764b84833b11962154bc696092cc5267e1f1899f0f5e0c442088335173e5e848a090cf0e56450a50ac17f041116ae137809f06e647640f881cd03a216acb95973902da58840d38a1507c65c7a50ac3e32ac126762df951c8b57048c2d5809f03e20dcc9ab8123031247640e881cd091e09bc07780e92e7206dcb0d96f712fa284c1ef824f142a1aec30d82ad0b7e1c54bb9951c891f048c04f8373091e4afc8ec81f1039a267407780e9036e0f7c6ed824f083a0ab438a832b1b460eea4cec48f024616ae1b9809f02da4afc8ec81cd03e20f8c20e92bf06e60cdc156824f04a206da2bec7132e09123e2e2809f06e64d5c091826f2e56123c0e881cd2e7213fc0bb851f02da040c0e781bb0c7a233c46891d5114215f42d5966926fe4d8c5b89621034e4c722d5c5c526c62c522bec5c50afa60bc9b18b1e8afb4d8c5be44ff8c22184c30a8b60891f027c1b985d903e6123c077804909fe0f8c18a44ff8bb2027c9a1848f03e60dcc07781770a3e062409184ff0c2a5a441f1809f0bb207cc247804b094e119c2d8934300920dcc077816d00160f34b95826f234a1e1c1b9830b06620df4211879b0e9d15a603682710d5e129a27fc3cd23b9123e4ce848f0afa195404f837326ae1764091972903e606249a183cd036e004caed827106e64d5c5d9856909fe2c3458486170b5513fe27f8b6128ae2cc227fc3f1039217143dc86132c4a3fbc46686c125425c4458e97d309fe1efa5d9d6ff1b1d2676aed857d0caa4d0c1e6809f0bb207cc09181b7002609c430a848f06e64d5c0c485c52a2a16ae2d588cb10aa129428f86c11fdd16ae5be8b792b3a2dc2247d343079a027c2ec81f30afa19641b993570246))))) (q (q (q (ReplayFast.packedGroup 6 0x5aa403896712e120a6420a939907b9597eb94977f2d521e7cb2f577f8f4e5cd63cd8faeae535374b949671859259c4b9a96a92ee75eccba3c3ab1f1d5cd6024922307621a5412d82991f3159c602482c905aa59c41d8825b2e570a647ab57298c4a6362b84cf9905aa3d5ab54cfa92ce30b547ac54dd859259c4b4496a92dee5c7c34a94dd2446013401f9709059a3aec7ad8d7d02921e9c7b2857514ea1eac36a5709ad125aa4b7b96712e121e9c7085709ad125aa4b8f96f729ba0134b3887512e115c7eb8f8dfd059637e2b8fc2d7059a3c82b7bce05059a3d62a6ec2c92ce21a54bbc96a92d1259a491196f72e12483c91094dcae131a5416492231c2238246f385752e121eac2c6570986ae29d2b7bd6a9059a59c4b6fc7a31ecd5aa6b4496711ea63db43d58dff05a23c8c7b687a705921a549118ebd2d525de4b59c3a51ed55aa67bd86d5009a3dc4b48c57514ea035c06d8b60ad130b2407e5671859258b407e9624acd30ecc3bc56638aea00dc47dc17b0e8a0e3447d49038aea00dc3a2838d120558b6b1682db05aa3d4ab16cf61059a3ddab12cdff1c1e0b3c6fe41df83be5fb2b06c5cd25894f66a1693d8a8871004a21887c890f01dc2a186bf080a21f444c92ed090e38620efc1c303bd582646e95f591b256ee4419320ab7353b447e55a5823254de3129750aa5f12b4011491f839e12b41e7935703f207d42ae808d034254ba421c1c327c520fe06b96888a5f210c48f883f115a042c389852e849354dc124541b8312506a36ac04d0da95246a2a85b6a4df116c257926f2391475e1ba809d02d9231646295528bbb17142f485dd23ad355639587351aa91b96a4886e4ab3b064c2bc506da0da4bea921c1250232589c921816caacf401c0ed555b87965e3aa8ec03b014e004407c55158c32064c10654eb8fb21932a6cc61b01b26012a68c60b044d5336312860ca8bf47e4a9453c58c4e27ca1a7c34f2789515e04b81f6a89f00fc0f85367a6ce23726c7c1cf2556363c99f541382a619025bec1cf16f94ffe0df9746a7b74bb4bfd4817902e22029e5c41321494ec69e586090bf21554b1593b118f605fc3e780eb309a4d6a9e5c6090bf2155422280f109e13f96313870929d5309e2708c269457073c51546a58d1e1a92328c3a1259112462db849103f10af6909920b23fa194415e4591a7963f9413f8590a797090414285909acb00b46b253ab8c461104277537d87f204dc3e886070c1614742d9822ea6af0f3c993c0a323b14b96a7683312c0149ae9ed863ea4bb480c37192e4a44f1b049135257a5da560a918c13d03b948ae2af92d50ac146f62989378a20b0fb4202887925424b743df887f102a21f445093652209467e0c49254a20b2e24386930b0e262e0c5c391bd0a06040c0948b85234e290287cc6a30db20aea867c1cf044d40a6ba78bef06a20d5c5294ff39bfe04f46bf4fd39fa63c8a7f6c2d51fd93f4e7a982d11bfd099e0e682669f933f248cf914f0e4e45427e4d15322b21ccc8af4fbf9f7e56ecadc90749f7f3ffc81482cf1fe520e69ea80d710713ede10382269e9f03f431391909e6f002c1c24e999d323bda74dd015071643e274cd3ff2231362e14e93009ae318649d548c18a62230266cc2952d7919d614c867499ab0bdc8084cc18d020b740184cbb8c3e611a65cc3e90f7932d60c8955a99473edc20b840d0832430a5bed3cb271d2bde2a48a089457175c51596749513064452bc3ed314d28aebdd8228918b5c14466408f83a2023c8ec48758b8e628a40ec8750fa11ede2e395828da30fbcbe792b68d6b490ca27449981da03d401143998852231215dd22b057908debbf858d25ae13ac2e894b8833b067452b807b00ea2a220ceca2b15ed01b636c96a880a3130c23e843a800b433c24c806d0d6a00140ce80510f6e0c8c36882370d5e0e646588f3519760aec3948f2e87330e1c11b838f07aa1054b028ccb07323eb2368c6af2d7a004c36886d329a20f6c20a86cd0cb21a2c1c283be8da31b443e047b780a2067479f86b51e3e32cc65a86d308e60e647a7881d0f6e3d14346848d0d9a060c330838107263d0a40ec2c91e8610541c983e687331b4c345941307321d2436695b10ba21daa3dbc681006a4c9c9ab4051833a1ad40288f4b103a3d0a1bdc2c90e1508de2b8856f070a3302028c3210d5e49647998f8919a6335474c803519760a5cb5e82bb2462362418b8323002601447e28fbd1ec23f4c927847d028a1a1c05b84fd1faa044cb06923a833b1ad40ce4005a19e126403686b5000a067675b8eb9033a4964764419d86423a1c6508ca30d5e32ec14b96bd1ae20c5c19180511d763b2c15d82d31d8a051427e9142800b433c24c806d0d6a0674357922f0f6e0c84357817b046e001466b8f371d36336465d9231006a1a047df842905763f2426182971b16014c23e843b110e1f7405b83171ec90aeead986d2800b212c3db8745064205ec18b837b057632dc65c86af197648c47ad803502f65af4003801100a200146fe8b7d097e130c7ae816901f132ee2d1806a85774414422920b05750dee7448f210db20dea425c389071a3cda3dbd6bb064205ec34586891faa3ccc74c838f0e8a0c5c1918f611fa61b6c1bdc0b705821edc1bd419d9e8606747a5881d8f463d420cec06d219e3d0c20a819d24ba) (q (ReplayFast.packedGroup 6 0x1643998f2f02f3138407e40a583de5f8202cc1690e663cba002c0591e4637e47988415054e1d7479780a5074e0e4c0028f250e523cd419383c31e550296bf28f2280b30e941608f712ed237fa028cbc505aa0b3c03e82c90e8a0164052817900a20e941608dff2dbe3dd2160c3a50532362c90b8e0c80a300b433f86d91e4637e47988415054e1d747978051110e482c1bb815b1d1202dc160475d82d20dda0bcc1792f9d1d0e11a80b700a61f720bcc05902f23e5a1ccc67f0eb905e65e282d5059e380c16496cf053a3daa052c0590e8a2f1416a82cf00fa0b240bc80a5073235fc6ae96ed1b0d0e6616496c51f2d029603e8d7900fa016479882c9178a1d141678f2305aa37e41548165014a0dda0bcc7431e4637e46bc8415054a5b6a02cc745178a0b54167807d05920164239847f08f60e640bc8743874a1d0c90b825b007e35723a1c299053e35fa0bccf231bf235e40bc82a500761ff22d5c5d3259d0e66be7805908fe11cc5e282d5059e0b246c08f6b1c060a6c01f8e8c82f305940b48d8480b31d145e282d5059e01f42d580591e4637fcb59921680b316ac02c81792f0a1d1490b83a51f3a16ac02c81790e8a485c1c383b107360e94760867f1eaa3dfc443882b2d8d05e65e287450b56016433f82d50de20b240bc970904b6335412e8e11000e01246ae86551bce3d544439213046609c46fd4179874a380a02cc07d00b23c7c19187271e69029620c8f3880b301f402c88f91af101665e386a300fa2f1416a8df90b561aec3a2867f0db20b240b2803b1e4e306c74480fd01ee12fc052805903d63ada02cc059016e09942148235073210ec3a1888724261f748fe817902f63e1c1c98380978f01f45e282d51bf216ac1648025005a00dc6bc8eb702ca03dc05281eb2f9d16ae5e2807d0b5600b45e38c191af20a94be74c19978e0a6414d8d80978f0b3c7918d7f053e3daa2d5cbc5059e01f42d586a31d7616ac3518c1900fa16ac351869f1af916ae5e282cf00fa16ac5e38ebb0b562f1c60c807d0b562f1c74483211e3d16ae13985ab178a0b3c03e91fd0e4e37f475dcf231e7a0a2c7b54dfd983235f678f83231e69306614c82891e8116ae33f85ab10a52f1e47c8bc505aa0b3c03e82c9178e306414d8df91d12306e01d81652a1530661648f231bfe3a3c01f9304978f0b246bc8d7f1aba35ac022925e8e8b2f14167807d1e523db43a2829b053a0a246c18fa71e8623e623f802d0df25c9a3a2c6f100fa3ca4b548045178a0b3c7b682c904b65b3cbc283871f4e3eb45e38ec31f1e0e547c087451f1e15d433f82c91f5e106c60c88f91ea9306623f96db1b052f1e16480452e8e096a5e2cf591eae3bd47ad8c1900fa3c8437882c9074a5c245e282992d763d4a5e2cf65074a096c90b825d000e002c024803f1bfa195432c868f1d7635f42648f5f0aea306c5e2827f04e23cea5e2cbc525aa2f1a7aac03724753bd67ab807d1e420134164869b04c60e947ac4c1980fa3c84bc6972b2f1a01f479086f1059230647af8d8b2d9e3bd4b544c1980fa3c841648c190092096c1d88f5898333f546be807d1e420b249038f5b08fe1bc475d978f2d5237f42648f6300163bd4b41825d1eca19642ba8c1918370e341c08f549833306c60c97d38c461b52bc7c04504b63bd47ac578d80fa3c8437882c92c5a58940228f591ec601f47908f532d763d5ab6fc68f2a955aee150966b8e6a3d7a7eac07d1e423d647ea829f1ead4c160ac950a9fab0b2401f8f6384b63bd61d28f569d1b05943fecef501ed01f637882c92d220b6416982dd1ea637f403e8d7d02ca5e3c20a82a506ed01f6120807d2f9d0a4e149930480fb0b641698f530de25a4420a824100fa5e3416e8dfd05923a3415383770ffa05a423e8f5c8ffb00ac340837702d21ff47ae82771e760c8c3948f629d1b1bc47ea96de8ffb04ec0ad81691d1a3d7402987fd00a13f56378824100fa5e3423f82d905a63d4cb48841500560b746fe82c90df21ccc7ae816906ee0a44b938f3a80fb1bc4b4882d905a65aec03e81d71ea65fb4b358f57082a5f4c7ea91dd108a484c1ed82a705225b7cbfdc2331e755b1e0bd96c6afdb0b24378969105b20b4c7a982412f9e10549e956bb84e60a1413b8f5f1e761a34b5d407d85a60b746fe82d91ea61a043789691059201f41c3978f2fcb10541f3407d808e00ac164824b109a1fecbf2807d0276011c07e950b09c23a340a28f5cafcb014c746925f8172497abe9c79f1ecd5e36bc68f2caf9f3c9cbc7c2d31ead5c2616496830d32552cbc7962d05325c22bc7d62511130a6470145ab911216aab54d6a91c093f567b282d31fa95e367de82d31eb559aeb358ebaae5315d47e056df9ebe0b4c7e65691b19a3ea233ac6752ce3597cb4882d12ce119d633a94dd05925b7cb54978d2e524042bc6cd8905aa35f2b6fc67529ba0b2434a903b1b061e8c6c6503b807e40eab48d65f1e420b54b6f46758cea597cb4882d505a25b7e79987a31e715a4633a965f1e4259c616e96df1ec1597e7ac82d11e5119d6a6e96710d2a597cbe4977f2d223e8c33a8f92aee70eb414c9658ad230b24a6e96710d2a597cb4892232ee55a46b488ec30f463b3ab48c6952d223eb433a8f9c944f289c06d80dd1431289e51380d7154159c6b5496712e530e94b845671a9ba) (ReplayFast.packedGroup 6 0x4b3c1db8586a40b0e841d1858c9feb064cad0499b928a266c4d4c9d5298a27548ce88d125da25142e292c4933725142e2842d0ba2258c97d88d111424bb4902458b8b8a2744216842f133625144d4858b00e23fd431f88d124e227542e884a70d7650b2938c9450b8a3fd431f88d125da52f44b14ff58c2a258a2c5c9630b8a10b430a88dd24d623440c4819311424bb44ea92710ba2162cc1c49a9939225147fa8529224a234445085c50eee258c30a8529128a449446791d50b8a26a423f959d13aa2344976842d0ea2525c2c681892589525e30a8529224a233c8ea85c508fe567431289d49feb14a4a4b9124935314a47fa9124933727144b188dd11b2220c4cd9855135126c60e795d89337258c46e88d1114217143bb896311ba234445085c50ef61d44216899b13624d444ea86250b55266e33683e50d82266c1e7824f2a7d48168d1920525895616308875b307d53861e894e0843b14c410e54e5a7aa20ec9418d70904b209496254c58326258a372c7130dc94d8630a9360a9771764216842f0942128c05196faa75f18d49d74ecb8e263b2aa49c07103e14ebe1fb93aea8c71744a1ac625085a003c01094350b0d4d9e15097bc86b30d649b35423839e508aa22c1cf268550de47f8776a86b4f94967542387f257629f9c1c331014f9e216800f00425b94b7793e58ece06ba80ec63120394f8e39a8404a787410474082d121654ebe3c282c0a7470b347095119a14a43741679162a03b073c2eb97dea0035b9457d96ee9feb56144684ef38b76518a76ac1b12ba138de80e8ef307163b5270fce3720023fd41668e1e9d373a6c88c539ba9ca54a29a4c60b0f594cde1f993d6a647484466f52c383fe4b0c9d2530587be5e5a80ecef31e020e2480e52db85465daa83bd6911e5139162e193e69c6f38dc16b82d120ed38de72282cb1c6d4ade70d8e3305a6397a943c1530c793f9e2fc8fe6a4ef0bdc6be526f8c4a4b3a000c805101e03840008110a4d301241d8825aa49b0284a22523b85d60e6cba051c3853e5bf26aec6d92cb922b609f8d5c912b390470d82cb1c651fb60e1964b25de19da2ccc1ab26911216315852108b6159430b84350fda22f42cc8891112a22b42424f5f8e263f6277ad3af273538661f9806b8c6e0494af595db06da386430282070b4616d4035865f0d660b1c1a24e19824a57ac1b6833f068e081ca114bf38d822fca5fac36d047a08ec09283f3067d2fce2968fee97170dd4b5b4b878c4e25a2462c52d0e26231257fc2270c124b6a50eca1d14be54642938bf317f64c2c47f88a9254247f45fa4a5f943a2c9c5f98aff0fb25c1c10a8ac10386297a5c2c6bf27a12bfe5f98a5b17de2e149c28afe970b17243e98bfb06be1afc9f24aff95822b145fb8ac38b9e070c3108ac2958b52f4976932295874f8c9914a9786be077a44dc89b0ef529061af83ed145f3d8c95b41df83860fb40ef4a1d8c422fcc2398a1d152e2e0c2e48ac3170a2b145c58aff0fb22fbc520930b155628bc47f4aff8c5a2fcc9c7864d155615440e185e7170d2b1631087d3245a3f42561cbf32b8e57bc3ec87d315562fbc5208b8a952f18bc5f986210b92016c3ec97072bc60854ae381c914be2b1456186bf0bce3f4477a8ac894bf4fcc7cf92bf177d29060e1930b11fe4a8445485c907da470c8fe97110e1a2e1c22c9436945f4a844548bf30c425b842eb8b8b0c9247f42a88b86943b2874b708bf3145e2904c618a5e945f5c1c5f796e1145e2bfc7af8b8a945f5c1c5f78bf306be4f0a50ece1917e65bfc9348b810fb208545f9932f104228bc54b8a1d297a29d254bcbf3265e2084a628ac0945f2a5ca628a2e9c332fcc5f7923b249a49a49378e1930622a5a937d831145d38660df932f1c3149a652f9485159149365c58aff1ebe290291dcbf30fa63bd4ae7522d8f0a632290dc4a9094a111491e51fd88b614ac3899492a3970644af351c58322629a44dc89b2641470e99b87bea20b4f8c4684fd583864faca1a946e9d133a249954f9381b24cac8e5820a9f0f1d6c4794f8186be4b7270cc8211c313dc64688f65914261d27a9c5311ea53d8e95095f09ebf0d7c8824f5b8bae3d5631086489ea70fbc10e4f3b839e383609282268a5f0fa4515421d8e2614bc085821c83bf077c2024bf397e24fe479d862123d203f45f98b27261a296c5f780d906be37fc70191c3054e3d4c33d8e0c9ea709cc6ff91c3054e0a441528e0d1bf63574119924d2d093ceeaee8bf09e6b4c4c2d195da9e5b1f642114485890a01c49374f21918e1de277ac785250e1884ac698c697071afc5c14ebba43652ea45ac5bd086a148422d88b4843707fc9fe927704353a362b895f89d13472cae24dfd83fe1ff69ea87fd107535f61d9968298374b040ee4c198f0e48b492549b7813e4d0c04781f1039a26da5e3c76d06fd2f163b388b09653415414190469057155427a47fda50657123aec04b08a11d162e381c327450b0600e8021041249a20bcc19503222ca203ec215257d01461c9837e800b014400297ce80a300140288f93000a2f141678f6b05920b5403e8f9500b2380a03ec2c9240e0a743998f9680b305a40bc400580a22f1416a82cf00fa0b240028f291f463db414c9206800b001402c8e092386481a02cc3a52a96485c34d91c4800b00147918df91e5a))) (q (ReplayFast.packedGroup 6 0x529624a946c9a9732b46ac85751a95514eb479452a92f18042b585f32f92207c24984f48adb08f42b7856d0dc61a54339545f93d6008aa29cc87074a32226aecd5d242203821d9c56f0ad61a641d9876aa89315ac2b885a90b3606dc0fb54018ad616942cd84a709521384be453ef8ad615c4c65488f909a223c912539b82d6059c1875381864e08ba8c0c47f2301470e2b7856b23854df60219752a66b18042b585f329e21142927c03b0ada15c405c9876a477166cbc150d7a8be2332801d0d71c860b5483a4ff7ab32400c166908e9c7756648644e159c2a0b5c16d82cd1fed385670a8e23059638ea70ac2cf05b2385290ac5110a2931d663a853d0a722a2a63aca850a8a31d2261c4c31cf245d4263917a8a2318cc2d285110c19130e261917f098a3a02261c4c3099239ea8e1c68b0ed521b66ea85628db71b6cb55886d057d39360c081b09c8f39347234895912a470c7fe82cd1fe1470e16b82d120e53f4eb8f8fd2887b11fc21e5181805a5c9a79fc5351e7d2a1e1758a869feb16ec7fa50eb8d06598a45ac617116927ae04689eaa18f1704ace47eb8d021faa779c6131de510fe343843e80db0b3c0364ff9873648ea03ec41100f93f861c696c69acb01c46b24c2782ba309a1cdc39b2cad3eceb4985289f3700fc8e14f8985f25bb2179c2f32fcd3dbe183968c81930324c034f4da7de14a2042c59701091df62e4877c86f3070c1bc45e78c5a179a7a2c4292ad53cfe2df9334920314c44804f1f8b7e5ff2777c2ab1ff13b262e994c29d73188ca2449f38c6627ca748c1c92f713a2ebe597c48873170cc604089811210e2743c3b1009206ba21fc039087d380630a939a9bf7073cad2421b8392086a6fcc03b2a15367e01d80bd2dad308615096fc96c301241d5825a873f0e7c0c2838296533f647eb87271fa12b5616c82db1bf12afe1c4838d208525963118964954f54d487b4a87874a05e2404d01b05b6386a238c4711b3e411c143905488e311c413d827d1b7511c66d6827f218d112623884492d3111c65948fe0889309d413c90c687bf08f4b0082232daa005c09884aa844708f4004801d018612aa0bcc25d04b6195c00482c68003000490183f32c02202419a80c3026e04c4092831b2e1e0b1cb6a86570cbe199c3718dfb1c02040cb0083e10702088c20b87a50f3e05e4238954b007e0f7c22481f1157e287c54c8ad315a22b541ab93808893552c1ef8f9908922c9437c8b3088e30ab4157809b0d951126aa586d507be3e642af8f9512f211c40c98c2082f338dcaa5804d007e1b541ef81f10566157c7cc817915ba11240c88ec508e31cdc3948eee88932d7c5b08b63147214c4a5241798abe112423886f902f111c66f784c709923c52224c6bb0abe288422480d912f2382a224caa709fe14ec7f742238e3218dc21292bf0ee215ac312860d0f5a112411184710b6e15fc5434e078d025a12543c449235a58c42778a8721d64602700c7d900fa10926fdc0011012030c16386e30cbe195c18d83350d9a25064a08d7b9af61cac3978fcc9af73ddc3938f7492af176404c81f290130fccb008001240618dc115822d0bf2181430582072fce46c42d981d52b2e195c32f851d2daa0d1c1b6841906d256f440480fd008e00ec27789570ac1202620c92030b6614741ef855f26350f7e27a8561088a13da000c00110120f7c17583f32c024df2442c4171c4920260008e871e9a0cd417283df05e60bac17882c907e658041be88091c020f0c7034809ac020df41fe88851f660e2413a8f8910123a42442d60106fa0ff4442842b178209d47b748859ed63e647cd8e9290134854660411587123dfa000ce871e9a0b941ef82f305d60bc41648f3d1e3e0cd411e8dfb1e9600042068f5080033a2c09f80b3042e58041be8f3f07122214422884d1012000408a8111099213ec0298f450a5235ec02084aa9d0f3d3417282f305d60bc41648eb9066a3af41fe8de71d923adc7438f9b8d0209d490a80309e9b0b941ef82f31e9a0fccb008f9a9f673af47918389071e3da47bd924f1ed53e6e7cd935d1ed53e6e7d98fd9082e3e6a9becf2b07860df47924fb38e560df47d983c31f113d367a68f3d0e563d2a98dcfd91f961ca47eb52eb8cb2500293fc72326f9441639181cf07f204dc9be822f0b62514a80ec1b70046074448840d58c3203540cb820c9ebf093c1e782ac9d97188432649d18b42503a4d4c56525d652f22c5c6c106a21cfa294c9d11352162c29489e52b261f644ee49d18b161f544d4c5291337271493e89628b17258c2c589dd135214a44cd89c52c3660c44e4458b8b1626a633489d10cc65bfc4f287251ebd266e294821713a2007400b81391256042c74e4529933625144b1852913ba4f9c4ea8193001e00840d889d11352279433486630e4a3b2a76ac963128a18dc218856d0c424f9c3c289d50c1a18640c981fd2ae126a64b18945001e00843e993e71daa27524cdc9890a5227742eb9239203922ae455891923f914a64c486370cda198c2c58529039e266c4e485d92e7e0fdc3b8499b8a5217144e897332b9a0fcc495810327ae258c2fc81fd0c2a18fc46688cf11524a0cb8089cd0422032c06b927f288d14a64e8899b128a272429489a9038626e449595eb2bb6258c2fc85a3220a4c6a4d4c9a9128949c60e188bc876f) (q (ReplayFast.packedGroup 6 0x466652183572c9144864c4898729c60274b1a8189065a3e1c0b68b9d017a44840d1901ca0fb105c3d18edf800a3e621efc0950832105c206879f0f4a0f8c1f08edf081a580420c84170f261e8c3cf87a507c60f841be960107be44849b08e372842466436a94191bda37bc71e907d2cf550660cc819115c14d86890804915a90f7e31b83df26c2229c71b937d23194d86b00823904c6196c99bd4ed09553b7eb0095db024a26c45fa837d0b4658e40d98e37266e01ac0b683df1dbe0cfa99bc0452a96196c08c51998472573409b85292b8253b2862c75b133902563ec809516893ff6b788ffc812b105c3d1879f07c2431404a941d167a3e6496a86f9167d02560eb81b32bce2d0a035c06b024a0252890c043008a38da862c419082e1f64890896312be2a6c0e79733266e573451997bb026e0d5c2a285d90ac24312890c419082e1e8c206879f07c60f8454d8b0307e244828cac24306a23ff2890d1210eb62d0c80b90938ba63fda840c25b24d21fa27eac54f272d3dde29a8435099d3d86b64860c9987001470a8cc31eed3c3e01d80fe9c2b00147b04cc385963cca56accc315aa3ccc16b8e0e99873c8cc528dfe99730c5c00048d5807637e478748a79c2a229a432c3e107c642045c6909318120fdc6058b2b10ca2b2c0e786150cee233446788d125424a0c4508bc10422235406b842b081201ac5304bc183fa17b465c93d691ab083c108818901ae07d40f88a610bb202746009875178121961f08b2b21022e348498c090c2a0fdc605862d0b8e465460186270cee233446788d125424a0c45092ed297a301c432820f031258ac60088d5178210ac6618fd490cb07f42f687bd07d22194421519587c242045c6909318122cac8ca8a610c2a19dc467928330d207f4af5519587c22cac06e83e32126302430a91950a76233c941889130d2082c0fe85eb0312064c8cc84d1180e10cc00286250b1a161c90187972475424e59587d92e0e4c4c2e781b315965744603508187c22cac0ff909314c2420441d91f925062334c348c032162302430a93fd04220624065863b18021554b158c0726c22b2c04f975ea1631f64ae3509383fe035c8588c072c82302430a9092a16307fc30c9093842220b48fc908183fe4f54a0c9763181541f690184f69fef1894770d4212de53b7e01f828d04b538f67709093071a42026f5cedf05b637aa6f9d07d1c7a0b6c8584ded9bda0b3416a8eec9bdb37b41678df29cb7430c16782cd1cb538ee7fb8e3aade73c849674fed85960b3c8204e2f85960b5c71f4e17af8a4022453c8a71c2e0b747f64e179c2e0b4c7174ff1ade63fc2924c00b030a49227f8cff1059e406a76cced1059e3b62a60c2d929812dc65b8901eafcf0b6472f54158f0e5054b8757e5a65e20b2be7cffd1dd20e2485c57cb8032002c07b57c5a0fe0b4472757bda1e60b747275587ab0e0842b33c0092ccd5ee605e926caf2f389480482cd1ff55e3e3d5879924b95e3616d8cfe873f50a41cf578390123ff2bb5c2db20355da689e8f03071e407ababc6570cb2505416352238d1e488aba3c6992a95405e861911d05b2405ab9fd0cd212a0b2c16782cd203e44e4ad18e64ae570a3c9805727807e096ab8fc37f06fa199c00c82c68be317c42fe87acae370b4c77656f1ade241ca1cfc39f0c193b467728edf05b23b42b84c2150ed55c061a5966105b20b5c74056fd9f9a3ef423d8fc4adf71c944a056ed875a5a0a7cbcf411f2e09e479349d193a24c3a8cbc5490c99054e2a28153232d5b7e30f9842ad6f06ac0f8565b842a06daae0c049289d318630585f92b8128163138a04957b17143bb4abb957610d455e4857870e0f3421580ac8fd3024c0f847e783a231823f2d61527d6062ca3780530fca1fa43f388571fc33f8411983c6aa2f188ca8b540d8bb25032b1ac09d06ea5d5c156868f056552763028a15232203040b651cf8326473c98f53df8c1217e4078854b024e13c4020816e869f035c1a747df89664f7a08bc1170fbe202aa12c5c5307e41ee2ef963497d30f445f481f0a00b228444c92ed28493cfec4c8f3e914f3854802907b05a2392a41ac0d9106a229ca4e95c491170624b0646fb8cfe5adc44586faaca7594cb2d81b699033204793838b1f395b6e2058718ac5b06cc72683baa36346c4bd25625ac5a5892b6bd2b705aa0b747f856c7a32249b2b60c5a72e350316062822ead77432c7fe838b2171515e1e79456a5d35bbc9749254a3a34744a88547b8b962264976947aad6f19fc019843a9ad75adc0a3814f1ad55ade6bf81451d1d5ace7b98d850292382a99ac0412669365633d82851b295a661688ce8ad271954b60485184fe214236dc0b504ee0b4436d56918c4e13d2428c02710a15a3e0028e0f1ec20b44799568d8c425c5ab42c68f053a1b32b31c62709e14b8e29492e30e49588e34a830524451e3630a985104151e2e3c5878d0e3e588ab2ec5cf2c7155c611d823d068152a600394a89b4355c46d0565783320644576547f801251fab18c8232c19586e0ca8b4eabf3168cb1c55e7832a1d6c78055dd90862342aecc68d0d164b3a6b8c5c11ae2495e92b8830ab4b06a4ad0c1a329dd56761f58b8caae355c482f5599a67e07caab8c2851fc555ae04e836b056954960d99524aa6b0fe43ed54c58f360f02a61c4c91a69) (ReplayFast.packedGroup 6 0x1b046288c49095e149497f4f81833a2b845ce8bf7813a0dac2eb81cf024a07cca6b822702da0f3c102965495c3016c7c049d5823e01ba3b9c7730569274e9ac8153308e47044e98a750c36555462749d38c36313c46e88d91106234445093f5261261545e989d313aa2e7461d8bf7013a0dac0e781252a4205b45708226a38349f49ac4ae1840a5ce20a9c15315c1301e2ef985682a74d640a98c070386546462883ed03be4714434835f123229d4af885271891301e93e8b9c82a72b849ac9847180e29d41af81df25ba14f406c94850386186c25f8c4f18762e7462891931fde054c9b291c100e21aec08185a30b6616d4254975b0abd301e9ac98470386186c62792fb0a7258549fa956d121a464c7f788cd11b21d445e98c07031201c435d887111060dacc2a8bf707ca093c1df953b05614d9606c835f189e054ca9593649f033e0453a53b38baa48e29acc19d1861179631586bf0a564c2c22d88ff27e622a42f2512b8a8622ac44c86ef8b9a01dc9ac419d833a2d0a25cc4b90ddd26ee127930513760c325e0c1d103f11fa60d387e8833b44ac9d9819d2e0e0fdca8e8c4f18a229d4ac488cf250623349508c4301b2186c5e08210aa3b5ccc0ce512b833a5c1cbf893b31886186c5ce8c4f0a72556279ac09f2f6906760ce8b4288eb1be450e419da25611d43ec86212b1a4ecc6218f3514ea036470980fd2a3a0f8c6c697d1033944ae5708b9d037e11d431087d92766310cc268c492bc644ac53a584d8c421f6410c8a7529564c4c61d85b90d7e3f4491685e718a144ae5ce81bf043214f4a429799189230ec5e9854d257e44aabb1d7590abd1e3606e878ca69b093c9a6987c919317d430387b088eb313c5a18ae125f623449769763189e2d0c57092fb11a222849d98c430c2611d41f0961527d61d4435d93f511922f4abfbc0dd2fed4ecec26970715c2613430f93f91876173435f87d9216253ac53a851f0a9201dc6248fd1276648b444c88ab18a1613625f98478a12313a642cc85115560e67d78f8f08223e82c18c3f308394a962e292a4b04f0b1437a5807ac0253b411657fd858a4ccaac4c6152b114efe06b8353277d5fb619a8170adf3027cb7c57c582923daaa7dc10311f914262848b42a7d3241458645098a12310cbf68c310b8a237446888d91142220c3bd94fb27d24c8453a54fb87da53ec3978404a7d3314430a93e9189214b432088cd23f246845ce91c113614cc61af93312b1153ee30a81fb0f7e2e7448e97c529f55fb6bf697f1adfe3142bf6c5c52fda564c53a8b9d0a8a4584ae688cd020604dc2be8c48afdb5ccc5ce81fb0e1a1c4c62a8c48aa5f073c93a952eaf8b151429f852d14ea30ec9838c48a0b34164224576586ae504ab82c0f52ec94f2628e8528907f151441f434f8a820d3a9d3c52d2e0949e607593c89127224c8d1450998864e9cbe2850916851a861f685c724f1142657092fb11b2220c3138c3130aa2fdc38483e50a1231443c286a10f6914261c3850889f31e0413d84f92d5554361f685c70802543497357638f6e301a9d3d7c516864e9c5704893a7d61d4444953a7a74e2e7430a83e127ea0fccbc88bd2a74f4bec46691f927aa4e9cbb18c50af8b2d0c57095fb180d5f0e06b820aa4f349e4202950d8bbe5432bddc35701ae3902952d161254a616abafd6451155503604f940ca4f349e494e54eb8c4253aa55dcabb15713aee8ab902705ba39b235bcebb0d6e1dc2b79d893120d10fe0d4901c83e7175c0e781f28493092421f5657adca1384900561bacae586c54e56f182ea00ec0b956d7ac1612cca6652b79dd2432c1c690b8a0375b5c84792b705a2406ab69ced92ca91ad62e981eb0d6958d62b5962731d15066a0c90248e8f1d1c3b8513da592440689e9100abcf10241a255d187a2538aae0cfdb071e3b3a89ed01f071644f2acbce7f071a3952a9ccf6f0796568aa66c007002203faa4ec59f0b421ae286ec47f10a133ee86e8cfb2149416680f949d052e433413a9058a93b54e46e05419a1360b2c86953619e5249ae7ac82cb1ed9487685297f121b9145621784310a2a14a28e9c2a12d9d46668608e5905b6445a8cac0bd24b65c3c3d95121af422e7a787c0bd1e1d447e19a816ca1b7030c0b94b2587c22194592509f817a0b1a343d7c315b500e601c86872439400e80a908905964302724d04505964122715d47f003200243129639137a1744a984e27a5c208da6b3c01b2da5358686d8e73059a428a6afcd5f04fa09ec6b34d5f9abe0a1c7154d059ac2389c13f8e4899f70b3473a4c979a0a33ec1668c969c6b400c71a909f059a39ba84fd09f1c6b0b6c1678e349db3006400580fe9da73b64769511d8ad65332845d21704b600fc0b6507d9ff63fb480450178322402e2e695d69ffb003400f81b69fe33fc47fe4e5b8026001c0db4d25998602f456a4d23817a5b5204ac095082e1e8c3ea87d9168e41f46294cc7833218648e9937e87bf42e480582d921f9025643287930f461e941f183e1012a103420b841907e2405c88e8e5b1a4a348c651908b2b2e1cac88f409587be331c04a507d8c2a59247cc87350e6e3fba663c419082e1e4c3ec879f0f4a0f8c1f08b9f0c2a171483e920322422ab40c88ec124d6331c662919900e252743065121973e46648908b7302f24652890d71f2241)))) (q (q (ReplayFast.packedGroup 6 0xfa4202887d178b591461f4ab582fa505c5358c47149e18742e78767259e10ccc50818914f2036429e949f2c6129ae0be94170ece4b54c358a4f14f22996a428c3e949f05f4c5097730312295a2c7cbc52a6105f6535858f02fa173c30e91e9149e2ad45328a9714c12ad60be858f14d618748f485cf07fa1f4c1eb8c0314c20364732973b30a529ae2c7817d0c3a29acac687d3149e2ad4a8991c4956b06442e68c470c364b0c5d04a6b949e064452b861d0b1e47a49f385cf14d620d455a87d3124e587255ac5cf0c3a20d453c4a6b949e06440be93e707fa311c3e983d7312d293e30e858f23d205f42e78add106a28822cbd2570415163e2cb8a4f156a163c5354ab5949e165c5358c01290a4c2c53088a10a4e22ac6024a6b949e173c91c8c0a94cb308c41a8a6a949f173c9878597032205f430e83fd07ae62043cf92cf241e32022cbc597149e164c558930b30ba242a527c61d149e1f4c9168adb0fa60ff435f9894949f2ad42cbc5972ee62b6c525c5272c8a22ac56f459782fa28842e7861d306e20d4579417da7ce173c30e856b0c62165c8db855326e658ac96a8441280e51fca548cdb0ebe1e6c2779627004612d40be98928b2f173c53292393132165c605858f8b1e2e322cbd89914ca292c2ab8a4f252a2e5c0c885cd0d7e4c2ca168907121221f4418891923d6499cc2a840704164e24b258a1d01961eec2cb87090e6251dc2414a4f8b9e62645329239187e173c91c86bf285a21f4a898400949762642e78a652f7232ec5279295148e5d7c5254a4faf7229942e792393132467c527589994ca5dcc2c98aacaee7173c91c8ae494cb61acbdc861d07fa5dcc3e9922d07ae626453286bf226562661fe977307ae1f4cbdc986b14424f9c0c898979e06336cb0e5773af7261acbb9589587ae44cabdcd3f92f71624e33984672b621282bdccac32f71620e5208c04af734c8443e88a126162b6abb9ca7914422a24530407980ee01e455b535d882a4d7221ec6790879562e0b195f6873b0e7496447e9879a1fa26fcc2f12f712c961f18b2493a31f4c4e84d95805636520acc1591bf155ce17d9772a18f18648634b4f833a2d3a350c5d30d4121a60e18868923f555c48f506584e64192248c5d9092126de21689b684cf16bc13352718b9a49c260ccc190f5d121e1af8486a5cb08f497253c58c664f127f9c1952ae522b6ac58ff3028622b2c40c3fd309161f608591faa4f74644c2943b5ac560ed496a519f8c3a173c421883d2341244e1f698ad1225163e2e681ff2f6e0fbc3a8919f0b1d2ad693e8ab49adf04fc6b7459387de629c200927b031221f42c9925511424cb2c3dca7914de5d7c5395877a642210c43e5001a8424002c3ac1892f5961c61fc878a978b1f4c9008767178a137cb775243824a2fdc92154b3874e52caa0dd1b70aa6506ab2bd6272cae5f2c0d745918b223612a0dd62b2836501aa59c3a924a920d606c853d0c364c8443d8881250620d4a59820ab0db0624c5055318ece5bbcc5081ad0c421f4c5e2958d2a615666a1f9598aedb589c463830eab33073c9559598adf710bc21893c8ac3b0fe43e5478b8f165872995c37131893ed64ec89dd0046100443c92a12be21efc625870d2ee13e0eb7785510ab2155c97495312866195432b96fa9e573ed4795838b1f0541b67b48f7b07163c8a4b2d33f2ed91a860d48964831755b40c544f9a5be1c7a1e4d2a72655078e0d181a929d9062e97d88d125da233495088710b8e0fb40e186a12af60f2494e906d078a078c0c584f8a68b17e40fe9344b0cf013425258638a2e14a28f9d42123e52fde11d823d067d244e09d8a1d06a6244a2edc1cf0bae2fdc7fe85dab0c314a4b105557879e0274a6b514daf8245325fbc5d7039e2fdc09283d52aae089ac2bcd8f0c915f0e2fc860b2d595b9ebef802287730ee41dd549981b2080a960c0dd1521474616e8e048407474410542018276064ca5e92c12f85045e2f585ed0406080448d8116a77f0cac156514d886a45329dcc1a727714d361b3809d2fa24d32533ca6b118a299a9dcc3e504b20f029d0c3e52dcd4b4e31392d283bb07740a59514888713cc27a84432931122629e85bd00f21b0c21a93bd2772122252fd3bf14bd0ee69d083b8a8971524a25579f86c65e7a489c3ed14be100c9df88790bda244a9edc3ed27b652f2a21c3ed28855f0ebe18a5eb0a304dc504584fa3422e82c26c557309d203e4078110afa308ec11c82ac976f2edc5bf97d117610a4e3448292a887064c2e09442afe3073c95582270bf208143d887ad267e0bfc0b657d18d8656b2383c3e52ba91c06383870089a715d4269575b8eca1c0c9ba572da6665472a9dc45b0a424a62a2bc1a728ad50262a49408a517186498f928b218d54ae1fc95272c0214a499b552787f249fc09b85b504593eb67618fa30aea3eb2a8ec7850fa14d96a0786ff26654bfe2d4919083ab0754b964f3d9e7a3dd413f8d7ea5bb135c271860ca51f004c0e695268e3f1c8c294871ea38317e41134f8182d613ca624c35f104930ee384937496a7049c5a94b9d824e4a3a570d2672589274e09681330045054e4e9935902a63e0453a835f033a2b845ce81cf2a3231441f68a41080a312443e81371142089c98585f92e2e30ea7c0c19d15c257bc6218f81173a2f4ca11852706b6) (q (ReplayFast.packedGroup 6 0x17143bd86bb0eee1d444a2836715ca0fe40928bf7235e236444183fd07ae0df420382b505664b7c39a872f04a609ac8d2871f226911d620286152aaa2882202c08515c506f66c08f4104ee3c9a0bec6190c36310a042d27d037a021420285d70c4205f48f495ef0c9215445cb89c9173105f60de808514860d7c49c81bd010a2e342028475079e05f40a986190f720ff4a8983fb09a60d8c8614475837a02145b981bd010a05f40a985bf0f72544c9c54405927206f4042817d02a6076c55640858c4224e40be84050bae19240a9808523d2149c7d995ef08ea147c6008c39186e555c2579829179911d6af785272616228445589cf1882363c78f818903e5021649c8405039e188423a80850bae192428f8a6114de5c5c9fc935714e660ac53840859272101431085d70c9205f40a985bf08ea147c35f930b11fe241c450887123d622ac5398929124a32ec53883ed27da10d478f93d10ea61d5c241818d0f06021223ac939080a18842eb86490a3e05f40a9835f08ea164c2ed873f079e3dac1b189128e7f1b04c12971714822f422edc939080a18842eb86490a3e05f40a9835f08ea16fc9bc91ef0ef60fa44839675102a040c09b91a718724fe462045938c4224e42c98c0088eb16fc1af858f0d7e4c2c8f7890707d22054b3a9601020604dc09894cb0a5230145e889cf2a5d10162ed84750c4210148f48ada880b11d40be815315b628841af8a4115be1014abe8adc8d3f14ac2c7447582fa054c2df847503264c2c570890888eb292c23a45e3914222aa23ac4750bb705f4a21815288eb288423a89128b1f1afc39f44d3943a297c956985888eb11d40be81530b7e0f941af86bf09a62b74244986f156d134e31087091e9a250c1af91ef237a0fa456f81370a92502407a962e88eb24e423a948514c111d649c8aca837b188449c817d037a054c2df84d30bae47a4af786492dc2147c2a88c4708ea2e4c5d88bbb0d7e10d422d9299090606248f59725120e4d8c5bf4475adc218848f48c3f02fa18848f495ef0bb6054cb708c471f66175c9c786bf086a163caab86d322921e8c1f2847522ed176ea36875d03e5163e1fe85da89a7134c2c78621037a1f4c323922d02fa054c5568193251a1d4440d85e31e3244cc1d381b28bc71afc5cb458f9742134ea8c81bd0a4e18848f4817d02a615945728c3f189a1afc100c62b08b64fca0dec1bd2dc208040be81530f0a1f4c49c8a211486249c4958a6103264a34a5e87511046206c94183e504165a6cbad987084031f4c3108201155a5634a428b96840305f40a9893909a6163c946875110360f94100458f8fa64af42d0864f0a3e1e141fc87cd0e1a3b5431089432fd60d7c99087ad10fe1bc4b2844d3958a2b2a0deca79037a05f40a985bf0bae188449c858f1742073c324851f09a630fc9ab93f917ae311c9b189071216205444191a730b6040c1f4967489a727944f0930b120e242c40a888330b60fa45159675079e040ca658bd6837b29e40be815309a628741a989df037a2b92269c17d02a616fc2b2893915ca302c1af83e5251a1d4426985d50d3e311c06c853d297a070c41088270fea4a2c8e78815121610cc2f181570ef649c403886bb30f11a7e3108709140a181c2a984ef0866070c94544d394ca2b920e5d62d2f61065ec328174819b0fb430c85bf26f64b9cc53887910f621f42f687830f02065c0c6887125424a0c45087bf04221ddc3bd869f019a1d5ca1c808503965c42202c0d907da18642df980923de101443c887b25424a0c448929d0f7e17b42f4872709a64d520edc5bf07da4f6ca5e88690fea246448587bf0e5e1dea0e0c4b729e106f60c986190b7e4dc420381bd038221ec43e95e525064754976942d0eae082c86381db08fe3d124b2d1c1271d24e60be8835abd2054a2c9d7173105163e2c78c0a82fb24e42c989390c3a05f44b291e9315e20d49e783fd1256290c49381cf23fe4fe4b8b851f14e229cc99e84af0346078cc14822714a2081ca96802292cb271c49c883512ca290c5cc8b972fea2726a678b9a92cb24e40be861d12c9271e49c88350f7205f4af785cf197661ea41ac93902fa173c30e89c7315e4c8441a887910f64a84941941b173227344e581cf300e5c5c1f495f11881271e49c817d0b9e18749908835306e21e44e48b97138e30dc0e786a11976601c61c83e91ec525960e78a572ea261d249cd27d02fa1874527896523d2290c30e91e9315e4f3c9c787d3127224dc0e783fd267a068c0f18227040e48f401189eb07aa023a4b2ca4f02fa187453589650b1e2e824b2c17d0c3a4e3c0e787d32ea25eb40d189650a4e04b449b8a8d1272008cb2289d308da21f4b3a83e907fe0d6c4f58a5892cb05f40e791ff0aba4aac30e97512f5a068c0c4938f0fa6311c30d8f3b024a26c40fe83e9178a14a443e883107fe084c1a580cb2b5e2592535ca4f02fa57bc30e938f0fa629e2527c5cf0c3a20d4c1b817d0c3a4e3c3e991ff188e154c61f48eb8fa63b2a39fc7130e7e23ac45492a123f9163e3e9938e82fb173c30e817d314206245278a6b0b1d2ad6a9695b894d717340ef83ed10864b1448c87f50f7e242c39793ea8b1f293c535817d0b1e1734c50818917420facaeb4a6b82fa62840d6876727ce173c30e941714d62ad48f492f323fe19747c181190696) (ReplayFast.packedGroup 6 0x2142e68bf906aa4dc49c9818903261afc0a992211879062e06483fd015e0f9c0c540c58c6e03120a8c7510ece3fd40a940af82a21e1406485cd03ae0ff40e180af11ba55ecb0a956d2afe23440c4875102a6228497688690c4a1deca3783e910861aec03885a10ba21f44ae483e50e1e281411b943d31b20f6c1b182b1065e5e7a057c0c924fa070c0a887850b9a02145cf83f903960f9405781530c32064c94694bd251620a43a888230fea2f5450292831122242c1278c450ef6600461e86bb06c60214064927d173e0fe42e688251892082c107873914ee13040fe93cd024a0284b09881c815f0544064927d010a2e7c1fc81cb07ca27744ec87850b9a15ac3b386250e1e281437887050dfe3114999861b24fe1f44625870d0e3e149425785e525be23bc61e86c10ba248845ea80af108619441b1935b11460b0c9e641cb810a032493e8b9f038617340eb8c090322560c8e5934f18921fd40a9875114ee242c3128125300246bc2ed8c3c8317075cc404151819202141fe81c302a22374b0a956d2afe062c46688d10ea2054c8fc88690c4a0fa442185a3309e302c11483e52f850546064808507fa314c54483ed03b63024434815307ca246494e877f0fb64c92066c24f07ca072a064c15111ba23348fc91a10192054446e88d911060334c2a8b80819310141ac81510b8a237446888a1058203241e7824f2ad61aec3bd435982a2237446691f92342054430a80cd068b4fd45b942c182a2237446691f923420b040a888dd11b2220c0668a432e9a2e02160c15111ba23348fc91a1019a03242028a4305822dcc1e78363262d0b061ac81508193054446e88cd23f24684066815111ba236444184012d5e544c3c2959d119e47549bf83e902a6189416084050ba615ac203834b11a2228494186150b8a1ddc3bd89870ea2555498486bb0b124d149378a43172e4b2402581a30c1a111c96a940d25be5884064871f068910fe1b5809d0ba615ac21f81f90b5e62d223ac3e506d602747af83cf27424ee423a871503420b0c9a6475787ca1e6cb5c9812887f0274a08843f29c51cfe85f83892011054693e8085173e03360a8931501990d3606c94fc819b0544202887f0592033439f834d024a073c95583cf013a555c1b584ad2fa205b42cf87e701fe2e74294434d8e7e033443f93cf13620fa40e792ab010a2f54627834d0c321d5a39fc0cd10fe0b2439f812506d602740ba816d07fa0f9c79d860b0bf2073c955808513ba276460495e9189e174c7bc89131fee03fc13489eb2a42139415895070f6921fe066887f124a02141fe89ab135a1f9c9864925810a0d9c79d82050c1226c41f48125039e4aac4ee89d9267e05b40778fb490ff03340928f3b0bf207f40428bf9040a073c39f8367013a05d428f816d01e6032c04289dd13b23024622932b2bd2186ca9089eb189e30f42cf8459272a11b40c48c4b042612bc4168831106622a43be88a529ea1c9c268473f839e4aac1fe83d5010a27744ec8c09122257a462740cd8e7e0e1c0428a7713ae276c06693cf189d1cfe04283ed14ee100494b98a7181221ec43e85ed031257a494188a1189e57142e9862525ae161c622875108821cfc3bb45939b5e04f475241519252164c202892502a2508c0428a7682a3101449489251256441429483f9279e054c2df8943079e0d4c06b8085080e21ec43e887f2506228440a820b13b206240a8930b1879250e042939117a924ae2028929124a1e1406b9423059218dc04283fd07ce24ac0a98837181124ae2e9875d1c091f9e79d8205024a073c9559557095a167ca2f4151839e1f9c8ed8071013253ec0a84929880a24a449591050a520fe4a1188dd11a2228430a85c50eee1dec3a886bb2c12296c9fa930b14a229bc1b180a33046176449388dd119e47549418615039e29849bf8a750c4a4d1496b98af2b4124ae46e88d11142233c8ea85c5010a0ff45fd892b18a24dfc60583e5128629e479d932d2f85250e46e88cf23aa24ac628937f18160f9446e88d1114217140e7877713ca27843a889430312069c0d0895929de07f43059581140a311a4acc3e92549250e46e88d1114217143bb875108ea0d645eb492b839e18dc2e986252fbe4b1c1f485d311ba234445088cf250618542e281cf0eee27843a893452b4a4b5a494c925080a508c0428a77080a24ac4944939b04e604a495d321279e054c2df808510fa22845fc930b27221dec61e8bd50d764c0a494d423010a29dc990887b10fa4754450808513b230249bf930b02a630f431298af2a5524960428c52873300dc1cc49139ef2623a483c2c905960b34794954d1c091e0e06b92c08ebb03f431190fe8eaf16fc1ff887b10fa4754450877b0d761d744d1875712b11d762df938a8eaf1764988809f0312069c0d08579247a534a3a9c8310425070600481c08e7f172461e4475879e5ec2202c4750b2610122edc5d12c7111d623a8ac08b27237446c888330a9134e38993a688eb101446e88d911064dec23a4483ab661b2a23ac475090660845564483880a11d41b38ae507f204945fb91af11ba234445088cf112218542e293f5283a1dec4a28ab715b61aec050851b15be14b424183e5049e3fa41588add04d212bcb9c93cd062a0b1419787052e59120e202941d15b611d430a93f5156e028446e88d11142))) (q (ReplayFast.packedGroup 6 0x176c05789d9087e0f4420495e9033a161c5cf97a117aa0d4465145878ba618dc0e797df1bf510fe05789d903f60e7c16481cb0bb61d742c382c9012a0dd4ae892c9219a0274af49101033a1ea43cb87a72f365c0463d969d087d1d7616480952102407c1218bd48d4306640ce45878482424c437819c843b0fc4c1c41e390ca38120e5c1cb015e08740fd858714ed072e0f180af181202bc1cf81fb0f060b2407e81cb015e0e7c2ed81fb059218943ae882507a222145ea41e3815e29dc0578c0903f602bc06b8b9f0c4e176c1cf80af03f60b240e795e9107206741e885d30d421d745ea81e3110b090c4428e1c9073073c16495e9033a174c35081e3104b396404a8e648ebb174ca108f210b55176e0578ae2873f02bc38a41e38c6e1d74a8594d0815f08740fd82c903c602bc31097070fb2176c432839f2c822b440ce80dd1cea03f4323914d159d0e7e2ed88650fb25c1c31081ff059242c48db8a1f159e035c73a839f033a18641088543105a45548fc88a90a92240456945db8fb25c1cb20819d03660664767439f8b9e595a057c7d9015e21947d740af8fb25c1c31080af2c8206740d9817d033220e4989958d0b46576c5c890c4815f1f64b8386210c620b2485891b72c8206740d980af0c32066498994eb0b46147c2a485db01ae0d5c6fb8ef109ca135c20a840b104a08a493a860b2ad24dd41cf8b708bb7176c51248398592289c07e8df6904b2ac42c78ab283c708740fd81e3104a016c3a582c901fa24447024825924a07fc0a98619010a209441c8928924b021449295ef15b124962e780850b0e4fe465d88688b0f07fc9978943105a301a0f1c1fb043a161c0f182c18582054a47acc0f086a30323a5c08501ae037453e41e3810a078cbfa98451249122e8158e7105a242820f1c5d7059240048ff82150c3a02144ac80fd03c62e3c5228ba501ae186c37c848b1cde1e6cc4694c925d239c4b4696b089171be452286310f3e1e8c92a96ef1cfe388c219838b11ea395472f86bf03ce5e545d1874b091648da4acc5d7010a4fe465d892583c622be5d3975f1745161e0428aaf159a161caf48aec8b0f188404291ff0a3e161c293986b23d22bac5748ae70e2612bc4574587810a173c98782c91fee18845668a231176035c1ab89111c3a390c2c38ae90df239bc3cd988d2dc658ec739838b2cf1161e9fc8cbb0b0e2b9a488c2c907cd23fe36f870a9177173c31086312f961d743c7965c8b0f1a7c575444781d624440e681d124f1087610e8c2915ae0214b838c16843b314c32881cb2c8219420fdc44703f6161c45d821d143a2faa45dca1d17f9161e22381fb117623fc4928c090b0e064c495d6410339249622381fb043a23fe45d81fb11fe24ac61448ff888e07ec45d88ff03225e8480548ff83fe59046b8819c9177111c0fd8651010a2ffc10ec1910b0d07ee10e81fb17f11dd679f951083f707ec10e84470ea65e841f1959e8ea70f8c7c7458783fe250c997882d271107ee10e8085182a111c0ff8753088e08740428c7115de30542e98625010a07fc4a1932f03f63a442ef85e911fe20b444f9389270e062445d87750b0e1724393843318b658ac631872d09950f161c683c4843b111c50e821d2e0e2b2c1f1892492870fc48d949258fb25c1c492421d843a2872494c05b14c51ff62b5927a843b194431081ff010a24a41f8805b14c61ff499791b3181e20b42ef8709042208740659409182124a632888250ca2021402d892914d9209641281529253630c4a181ff010a24a24a1c085265e30ac416941a92531ff461648bba65e50da412c1ff29c9111e223882512523024223882512522e7c223882512522fe41f1819103ae22ec0d995331ded22ee1f18faf07c606440eb8f8f0822106cb0088bb14ee1894aed85a3286a490a45dc1d71d863db40d78043007a22ec7024929943a24a4495c3e30fb2075c3e0911a925328743ec81d707c62496b2080ae904b2094489c08517fd209622388250e2923be45586bf30052096042882517dd21fe43f8a5300f629ea43fc07700ea2f62434ca7b2ebe29fa412c1db0c42021432888250ca206440428a6d2c1a1884042882110464a84941938904161eec06580d9185a1c24a048829aa8630ba412c52723d220766178c2b0e26179227dc41b1f5d13060c99498888f111c260881d173e20940ce8bf918a616fc1f1836507e65cccae68137083a29dc1e895e9179213ec6124825839e1894ba885d30c6e2764bef83f3300d207622387148ea74d2c6364715810a30ca287c50f0b6d13065718447943a111cb8381db03c613040a944fb8d820d748de44c1ae0e0b0604295e917fd078e3109707010a194438a84c109f614a438981cf2ea20214160980707d21efc48b92831856078c8f48a6c83c7073c0428c2b27f24cf4616818903c6186c06c94a1044d1c560e797510bae0214baf87150a4e30ba38ac08514da11cc0428c2f026e32ec1138c2d2f5a59140fe861b01b206243a94651810a30d22edc75b0d7e2672260cc2f2d1a30aa223c18b0fb20f8c1b28aad080b0fcc211435987e6368c09b9646858302144e041db810a2e520e5d5e90339062e0428ad88193104420990c0815f54940ce40858316021446e88d91106234497680af019255eca5e818902a64884c2a964517e1021606481c3015e) (q (ReplayFast.packedGroup 6 0x28e40428a7c94b3001c00880f68b2729642c94bc5817a0bb4ab44bbb8f921bd49994a5394a63db24d3d09b134e39aa4e9ce05027a3a5242dc14310b5017e02f9218893f0b2407b4161807e274c24f8561015205849a94b939f5a06725c8cd831c0a052c7d24b718bee487a576c5f729612b86b0d8acc943f19b4218871f143d2b5e844911705a64052569c54318e92b46a9f837e959f2b3c8a484811b852b3e23d847d1b8d2ace5599156815b05940564ac59b2637241698daa94e729cc8a84a8d951a3682538ca7120c12ace81382d321392a36546827904fe364a558ce9f05a63a8a546d0271b8e09dc82f4a89a2a2409416e8e6a950b408c169909894e7426c169902494e33f8c169904494df003c7d980f894d70ccc3c545938b26390a055c011001202aa534c63729212996a2a822e94bf4afc1e58eb894a7294c74a40e7a896167cb4540e3808a013427b400381c6000c0734a5994b2358c09f8d6c94b3050c0a48de2829f053c7d24a579a8a34d42ba8ca894a7050c6c14a4fa22a0a1c6dc4a4b85b2455a515ca2b1b260a1c8134a2b85060a046e34a279e520b647d44a1f885e4f22089c053028a044a45dc0b5117603920b0c05d02c1274e24f89d293cb00acadf8d94860305a418080fc93c3151451c49db8926483a4e7c545139d275e34a82fb207505860b080a893a71aa415193fa939f14e429f8a848b7b1a4ca5c44858b7a12124e6c12507f256f24e5cb3b13930fb45a349c785920dda4b2c1cf12c926d6a538c770a6a31e24d8c535152126b65848b07086a2c3223ccb47167a4a5c2f68478922f2d9421a8b5c92230b4473a48ffb17a2cea47aca3f01b62d92283c50710f121fe43f8a2291774844b52481d9bce38242ba8e1089eb480c27784f5008e115432b92608f075bbc26f91fe8447088cbd1473980b62e52398c085103917be7698ed105965c6a2edcc2b185e084e1ab858e83c712bc38981e283f75f2cc4341cb8bae072a0f1c62d0bde245c3dd41cb839e07d2057c0af0b0e3eba057c587015e07ec0e581e31812075c16480850fb2305c10981b311fe26b42ed4213810a1f64310863105921e0c3c8879b24aa304c30c819319521cc422b8f050426303cc7488f500761564bff8f070a4a3042109c0cb195218c40428557248e3c1c0fe82131062228445d8eeb0e724faa45dc16523d235d423e8c0c8e63064c31080851be2037460785571e0e22ec775873905ae0b343988f091dae3b8c78692db2fd922ee0c98ca9059222ec77182d11dae596414c8ef6917718c492e4783810a1f644d989b50c4218c43c18c130c32064c6548f0b0df2303c2ab8f070e661ca44ce8f091e1a1d4435493dd0f6a4f848f0868d0fbd1e0e04287d9182e188431882c90b9e49543c785db30d658d22edc2c920021f640428be30696176c60780dd0ebb1be473745db8fb218842ab9409280e304434f8c0c83c7072c2c380af03ae07ec16480850bb6305453480d703c603f4313875d06ae173406b8085182a3b0c0c9819d2c56307403b86bf0a86055c80288128bb7075c3c185db03651e0e04287d903ae176ca2d8c128bb702143ec8a6301ae0b2445d8e0487bb0b243da970f1f7d072e0fd80af0b0e072c1ee85db1362075c0d9862505921e0c3c8879b1222389c02184eb09ba1f3c91d926e9223176c0fd82c9039602bc2c383dd13621e0cbd981d728fe5e8cadb4783815e075c0d9862528fe161c0fd82c90f06010c3e789112e8226ae0028fa892230b2469f8fbf24065c3c88e45db83f602bc2c381cb07ba06442ed89c71dd606440a989111355271e0fd80af0b0e072c1ee89b08bb70b2431289b11dd6176c16482d905b63b5c6f894212e8e26f24d8c36d0fb50f760eb82c90c421f64af681b328fe23fc1ee8783135b61ac97043dd83ae06cc1ee816923fd0f764d681d707ba39624d6c1d703660b2480089ad05ba0f7480a49ad87ba445a4d5c2c91e160b6416d82cf1dae566c7718045017a5d021eec36b07b9072e057858703ae072c0d995ec839707ec05781d70b0e0b2431295ed28fe526c0e587832f66268e7b68e0505ae3ca23c1c2c91c6a2f8cb879450839707ec05785870396075c0c8878312b30d2c20d96489253396480a82d12111176e785879b137a08dca108df105ae3b5a0e5c5db039524463cd95f28bb706440eb82c9200222ec2ed88ff122124967d491d11e5123fe2e7856b0c4218c43c8879b311a5bbcb2e817f10ce23fa488c7d90592075c80088bb07ae396480a82dd222d176e92a879b0bb5221601d947901ed1e0e16480851502035c761875d1c09176e76b8f0b05ba37c22c3c1fb0b0e2194488458783f602bc2c385db0322075c2e68885177a1e0c5cf97a12bad1e0e04a81d72c021e0a442c0951f3d21be16d8e02904b09ec7f547839d9e4d7474381af1e72010c16b8e128ebb51fca4d45db8322075cb2081b3012a3b3a2c3c91103f510fe16b976a8397472c0a940af839602bc604439fae4e096c02481f0839710fc2ed81cb073e02bc0fd82c913b21e0c1e895e917aa067412185d30eba40bc2088587224240823c1c2c90f0657441ba92c9104a2becbd99093231e0674b3382c710731d6c633482586ea109c20e809d055a3a6c3cd832b1f7d1e0e16495e9033a174c5ea8243202a1d76b4191f304b510fe0fd839f0396) (ReplayFast.packedGroup 6 0x358a1ffcdb903a90ec604289cb30b6070c9c141d58fb22cec31c87f103aa04b43ec81010c620ffc297879f0f461e4c3d287d307ca2fbc2f491e90bc6054c2b585cf314261ac8ff83b125d258d40b5865715e9178e8f485270bc517a63ec81d5172914be3ec810100e22abc3d287d30a4e47a45788aeb15ce172435f852b19090ffe3ec8a6d07fe1f641f28bef31420624297810100e2035cab343ff8a5e054c1f287d914da1f645f7810100e2035c0e183fe8a5f04b43ec8ad887ff17040c98c1b04150dde1bb8a9c83ab1f4c0ea82171b2604b40ea82171ae10ddea428b4883ab1f6459d87d30fb2016c3ec8639015e0f945f787a50f261e8c0ff812d020201c43188ad9037e0ddc0a998a1074e0ec40ea43778b824ed40c98c1a825b0ddc08087d9025a1e7c3d287d30bd2205c04285d70c921b4459c898112fe2c446c78a3f07fe028c04c8495164649bc5b6875b23da0fa471143ff86be02144bf8c4713022d742bb964516da21f435a852f07fd1b462eb8649010a1b4463a809f0aa2368a368c08506be272c36848178fa636ac1bb44038806205c0ab45e986ee1f4c2eb8cbb010a4fe46d145db8a622d5a1bbc12d0fb218e43e981cb8b0e2cea096c5d70fb204042ed8085025a027404f95ef00b61b4c6c887a30f4a1f4c1f286491f665d3c50e851f02d61544876858f0df225c46c7412d8bb602142eb87d902021e8c3d287d307ca4f3c50e85e9039e23543248869025a0ddc519412d8202073c46a83cf0146025c04681cb0aba0ec40d0812d2daa406a1bbc08506ee5eac59f48698bae192428f807119764fe4434808516da2da45ae85bf13dd21a69fc85d7197636522f4c7d30fb202142f48b028b1f2c44585858f160d17a604288ff0bd22d1a2edc5d70fb204042ed805b10d2259c4b58b050f4a615a434c101013e02742eb87d90f461e943e983e5261a19247d9816b02ce15444348d8f047208f44534869915e2eb22edc7d916761f4c2eb87d9020201c43d187a507ca4f3c5f781530b7e38740e788d50c92147c2ed874b10d229f4497892d0df2247c6f3486997de16fc28f85db0bae2fbc4e089c5185a247c37c83772f51176e2eb8cbb27f2176c4348a828bb74fe42eb8cbb0bb631ac4f78c5c8bb74fe42eb8cbb0bb5387661a8bef1d0e035c5ca81ff2fca38726f3d0291bcd27be35f96f30ef5065e1b39621032d25c64f7808512e12ea65d4808516193a460428b029d0f31d45364a45948a02145164e7f974602145834a7b94f6021451b4af5a362229a109ca2315e22b9c5758af50425387670e82109ccf016c5574e1d8416186470e4e5d83fe2e526ffc5d729ad07ee1ab80d71d7a07ec6ff4dbb9b7644bc72e908d20321b6c82a4e4b90963e2c1c78f249b03195cb144d7f865a232a639cd7f1eea0a1479149c9816a4c8a480c13d1d2521fe6c097c51c0504064e487d91676040431c87f18fa6161a080c9c907c2040459d477180b62c12398c6bf00ee1fc498541d5998a3e64793918d05ba380a080c3e103aa04022f1c73118d6080462e410193920f841f28bef0fa604041d483a724aa054c30c85bf14da30d406b85e318e6384456c45e394da24045ca410187c204040eac9c90f4a1f4c8f48c350e7230ac293930b0bc630ba0d6c62b30950406080861d0b9e15ac1f089c90c6247fcb5b879f0f461e4c3e983e527ce628493790ff17de0ec40d281ad203608f490191b1223a195c32f8667018e0824b6a94551c4653b418c832b0ee2399cbdd81d5090621fc52a8dba920307fc108882d106247e445488a112021dec9858c2f0d764a4c615410182a60f844e487a30f261e941f28a6d17de040456c81931c95040631885d72c2207c40fc81a7076216a40e8918d2036480c08096d49cdf52fc4184e67856a0ab424986af23e9392e0eb80d71c0607ec7604e23ac024cda70ed86d02a538460e18e098326401c98f4de786ee392a6e4c125310927263e989c91b8702145a349c98f4a370c3e989c923d2149c0428da2939302144e486d115ef0d7c51949c9810a2722368c08507fe21e443e92a1114257c49858b412e2e2cf22f4c355010a1b442018a330e1a1c4c43c887b16824a84a4788910f7a040c2ef85e915ee5fe459f4dc58a624d1a6e1c7d31b7302145818dab810a60345a3457d8a6215f26d1cb47167a5d7c5a04da1810a2cfa6b8c7d31ae1080635f8565040136561aa8085167a1a7c5a04d93810a2d1c0429295160535c60428aa9301a2a526b1c085153531de2e68c7506be101c43e88a1010a1ddc595875b168531d60428a3282df04940b74c738bae07cc1d394d698e314e453e4c4d837e171ca30430189ca0c02567cacf1899312675182d11d3d27fe6248d62887b00b421e497b93fe25ea358c6b1095129ae3918529047a29aa628d7cb0411313e84c8ee30aea428a0c1c18306f931368a78dc508fe451a4dacc73136931266d582d11b25310684e82d1204d27fe04289fe987f10bc218986298730044abb4c37817a4cea614cce91a060b5c64a4c259be239a42ba8e72984709f488a41f78b5207da60ecd831e863e8c8c08fa6981f32dcb4c8c949813413c8d580fc980f409c73682d121393016810909705a2399a601d65f1c092fc63829364814b01840f480a4949f293c8604a2b94563ffc6d7828521a9274e4e98d8297d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f410a808502a606cc0ea86210c8e48b41eb97f31df905f61d48391010a072c0d6810102fa0854c4f815307d21304aef852e82fb0e441d4862103961e140d681010c620f5c0be85cf0ffa141c73280d91d0d132e0c88ad882fb0e441d48153035a05f408081cb07f207543c280850c4218c4ba1943b2d8207f4107883125da22dc9bf8479ac1a2b321d4c10107220ea40808da7072211e40e5989f07d2577c0c54479872204041d48391010a11e45ca8101099511e61c8808508f22e52260ca45010a2e9455784c1276639fa23cc1cb02022df41c88085035a0f9450e874b08f2384451144798396040423c83e5143a072c2908391035a04043c286210c32021495e83f90b6a169ca1d80c503fa61a441988a50aee607457545779cde61a2290c391010a06b457483e5143a1d2c70844cb939a072a1c8c1cb2dfe04040e584cb07221884323922d271e0f5c89986bf1679132e265852107c62872290ca3316760404310852106be101c43e88a10aee2d04c07930b167915de1af840710f247e4581810b316114861c88101270a072c0d68b3f07f211e42948b2b12be2a6c3e597151685132e0e596ff05920f9c1c8c1cb035a04041c8862107c22744ac6864d00b660d21d2c7a721e50e461c881cb035a040410a862107ca2744ac6864d143a1c3428f84cb0aa214845868b07135a2c2c30b83a48a4354640e544cb8202072c31089d10c9a56340d6983488f30fe4391943a840712bc22d8521117a227c26542019ade35a20eac573010a064c57041cb8c72075405783e5143a0f840e581ad020211e428383a90c42191c9c7818b01ba064c10182008a0f0214616447987c23a1a1d4c21502a50e9637c845b23bd07561d281cb035a04045928215033a1d6c310958d2e0e0ea4af181d516ca4fb45ae41d58eb60754b8a93ed153d075655081d516bd0ea651c971514310e961d281cb035a04041d48a330c424e3c323821508f2311c59c8b6d2e2a2aa223cc47916962cb45a79715153911e623c850707de4a5cba585ed037e53fc54c875b1549141e5808b070aee2c3223ccb09252a2a821d4c1cb020228cca5585271b450e961f081011b4e0e940808b3b168e1884ac68a9b16060fbc23c43a5820208541d483e107490ea60809384874b072c1c883e5143a18840d68101146652ac29395e10c9a147c1d28b6d16ba2da430b89170df2225a1d2c1012956149c6ca8b3a872306b459f41cb820208540e541e19d9e5ca47ed41cb83965c1c0e5813b035a04040f083e107c6188498994eb036603f450e819d2b1a16e428f886501b6185c3ad8391074a4dfc66388b90bd6229434384cc874b0e9454f439190ca1d6c0ca8def072237d420a82410f4e37a20f0c1cb0c72141c0d68c43039604043108b252b1a1d6c5508b6516aa065431681e08397072c1d3c5d702024c3a1d2c6f926710e4e0428b091ea62d7a0e5c39315b20e4c31c83a507ca072a1d2c1ad027603f41c98bef07ce04041d280db074e52cc73243a7a6b22fbc06d81ad027603f40808b3b032637dc9e98e64874b0e4c0d68c2c8727358c1c98ac3027631da1c9c1ad1b420f9450e80db06a604ec07e80850202101c732887b10fa0ea41d38393074a22447428df71cae389434290eb006a23ec30b98050b9617a403b853728f5172e3108085301e2d022c7c7090f0a1c7ca0797fd177506b630f8101271e06b2297c90f159906b608095c70359084ea898d00835b06b430f8101232d06b610981ad2dfe18e4283c3e10b0d084e54d81ad0c3e04048db83e1164a193410a851f033a06cc10981950a0e1cc451d45078c5606543ad81e183860782109cb25020208540ce8195261e16841f18a1d146e2d5c1ab81d516ba5d0cb6d84091dd1075638981d4835b187c0809197020246dc31c81ad010a14bc765851f261e16842838a2315ce2bac557821308b607fc3c2951a8a0f06b404281010a5e08549ac861f236e141c916989f07d2577cae78ba28a0f021410085070b1e29fa297c1ad010a14bc56c4213810a02bc10998ec8a5f06b40428529020246dc297892d14f629fc2c786b5010a070c53f845b0c56172c4d4458f8d7e172c0428a83278222aa297c1ad010a14a4080852f0f0a1b442c793590bc627d4b0e46d18a5e1e140d680850a5204048db89e90b1e1ad6b0e93588b1f070c042928d1c121d4406b8c3b17dd14be0d68101236e0804283c085185e02148958c348403021461541ad820246dc0d68b4d16922a742f18a34835b187c08091b7040206b450c8aa3152a61cc7a986b51fa106b60808201042a46dc2838a4514f628ec53a81bf0359141e0808ecb0a3e040498785a10a5e627c1f48487160e2d5c28393208a5f0d7c29793ff0b1d08062948101236e0804368893b14322a7c551835f0d3e587455446d182020804900851f0b9e14a430f91b70da2248453d8a3b0d7e116c3be88ab2c3a28fa368c2010b9e187cc3b4201820246dc1008a1930e6578444d4201820246dc3688a7b1476080453a46d1a90a04048db85e88d6b48b455445e9810a2cf22f1c543295914be0428b5d155228fc5b486ef2b7622721ffd4af28f9018e03191e687631c84b1b41d58b9a3fcc3ad907a825b177c4a141018fa60ffc3d281d5010a040429391e91b4504060ea87d9020201c409685cd076231d2096c1d5025a) (q (ReplayFast.packedGroup 6 0xda423c40a983160d3c0dd8927039e18dc5288577015207bcbef83f3039e18dc9eb9601045a49d4302837d00ba008c05280990da629547d3841720ca41bc1e1910e81530fcc2bb818b0376249c0e786372c0208b493a805d015202642ec96e6815315dc0c581cf045a15f40dd8a510642017436980a9007e3e5a248d2eb2c6612422bbc18b037629440e786d10aee105420d840f27ae08b43f18fe72ae60c84c5945778da2062c1a781bb039e07e48ec81f10ba61b4cb338a552b9a0d941948321063615dcba28dba8da30fcc0c5834f0376073c9eb9601045a17e40818137026214a4b8595b92ea20674af48a668afb06ec1f98479884a10741f1809514b5004e003801311350d3e0dd818b039e0f342cc819d08f212b41f99601069d11e62be81bb0316073c1e68599033a0f340e783f32b9a04c4b0084790bdb07d42ec80a9001600fc49d457d8316073c1e68599033a06ec0f881a108f3069c1a7d5cd026e040c2c58937118a24ca0ddd733031706ecafd808503162b620ddc34f0376062e23c85c725f623449769583069e062c23c8a6125f6234497689b9297a3004368819c88f30fdc23c8ae507e6062c510958911a222841a786150b8a15f43888777235e17b43a886252bf117b60fe85eb0bda08bc48d813715bd1c4646e88cf25061854744820f15ba0624a0e962b15b511e623c81b9033911e61a78aca8377021456692fb11a24bb445084792c2a4faca5e81890ea2304c0428711298d062e0c585c703764bec46892ed2b060d3c489418b831606ee1a789ad07e6576caf5836d2c02168c0dd85f903fa26ecab687c09377109420e879f2abe58e40ce49ad869e0fccaed836d0b4626b4a1a83a6935b54cc212841d07c60254560488b8a7e1afc7f7486b8a8a60fa1a7c34f0316021497d88d111424bb4a5e98012c1a054cc738c2a8fc717e497a477da97a054a39cd363179516d643587e31fc1164e12a83c0874f0fccaed83a72bd50d3e1fb834e89f713ec7b643e1a5f6171cb0a87510e290d3e2c98365080e0d3c97d83e10b8e16d41e587148b6b185497d88d125da4fd4a4285b48b270d3c1f087390b251c5646888a10e29045e30a81168b27101c2a2834f25f6236440c88d125da164c06b835702ae01dc03a85b5979a52f4b0698e717a5101e1a785b507c21df497d88d125da185420383cb11165ec2052c3d1014926a605d8c50928b007453748bb859a22ea4a1c3b52a7d0e661c6839892770ed4b91492d82023e3a490c3b51de9247e09d8ad28b0f0ed42c340c9881a0322202c1010809245eb6b8a58921b0ed45c548ff876a2ef247dc19d1751237e9e790928e1f0ed438740cf876a033a46ac3b526490efe1da83be877b0ed41de43c1876a0f021ddc3b507750f9e1da83e68b7b13ac2de48bd876a4df245cc3b519a9206e080881a916f0ed463248b3876a485a457c3b519951f963f2960c913b0ed4a9e489ba03a06ba44bc3b51375224e1c38c808887511c221406b87e601aa43ec01924910de61da837889130d7424443b9876a0ee243dc571251d21e61da908a90e70ed48404869a8a6596241fc3b52989205e0808fa08ffb04047b647f19abe34123e5ce491fc51bee26486fa8efb57acaed85f90b4606ec486957f03124b5c0ce43e18ea21d9c1f0473986d20f2c97d88d11142171c38ac3b5116516d697d88d11142171c1da85b507960da444945b58c2a386420345938e8a2efa2c5c1370a5253b212cc3b504b20f04021830a880f4fd4528434f880e0d3c57283652b12233c94188cd25420fcc30a83b50afa46bc5fb858b0796093cb9181890e2a07f42f585ed045e246c3dd89450b4616a42d985b515be1c34b908a69007a010c2c947158c2a08349aa80cb260a1c2456e458b8c2a4fd455b457dab12233408181370afa2b7a1a7cae5080e0fcc1da955b027618541a79550880f185420383f3076a162c510836507e604945fa86ef0a3e3fbc3608ab68ddf30fcb788118880f0fcc30a83b5080e162e5c58a20880f386450d86c11fde14b429f8a31145255f4512434fab12234c47885450c2a0d3c55b858b10e61c4c56e957d15bd0f969fa8bd687c33fd40ce43b587c204041da8b44840f12cc2a5960b12d2081c10293df00450f8608083e10e2a0ed61da93cf0dde02141f28b2716860d54b6543b58dde02141f28a9b164e171c1aa8739080e50744408b3d259a0ed48cd8b3e8ed32a6ca868b468e730214b658b428e63073c4f381a1034e53b455a46ef87c22cec377861507c20f945f78731172a3a1c0ff883e8e631bbc1f087388ddf1bbc9e783e1186216ec0e7861507ca2fbc3988e8701ae15141ab939f0c7a4a1c0fe85ed119a040c950822f07d21ef41fc8c348e630f844e289c10fce622a342c6850a7e30aa377c3e115b24bec46888a1300230ac97694bd02a61b4631286b58ba2210a342c52d0a7230bc9838c2c8c8f25f40428a028c572c0c97c8a9a869f288456d834f2aea237a1a7cab714420d3c56d461785923f4cbd18ad48bc75c04bde96608b97385c71797968aef073c46a949b03e114be71f82dd1ff514865d58085161d130697e8b0a87533bb4872857521e10e9e2fc85a324850e4621994d9185907564828afc8397049c5ce85b3045906b60028fd682fb188c3b4410182025bfc0e54101874e0e440e583a90202) (ReplayFast.packedGroup 6 0x18fc46888a1119e224446692a1007a0f341da813b01521514b7f83651742107c1f493f50f7a2dcc3bf81272baa225c5cc86f10699054608b8615033a16ec01e83cd058218fc46791d5077202a40a888f30af21d44219818b1f262e620c5c7d5174226241e693b90c7e233495083b5031628147f281a10efe03b401187bb29461c34aa48b9a82a3045c30a819d0b7600f41e682c10c7e233c8ea83b911a2228409d80a903120d940c593f502a22dca0c5c36513120f3431387090b324fd45b997b1260a1d443c7826729d2279c5cb4151af62049c3cd8896822f5bfc160819d0b76185431f88cf2506151446c881923aa02a40a88579085226145d08b8101ae0d5c0c58157041a014c08b4151833a062416085bb0c2a18fc46c8819007a0f3405485451702035c1ab949302ad00f601e819d0b760b0430a863f0ca20336b7f8676807b00f41da834507965e4a01ec2c1076a06742dd86150c7e1a140a8865103f60d141e597b1019a0dbc127803d04b24efc20e41fb858206742dd86150c7e1a143288345032602a41b48b81027607ea1a2c0a90c2a0d12342c19d0b761f540548aad0cef44b457241dd832620ec41e928325da0772328c8d125da233c94188cd23f207fc0c981bf28ca48c4a8a463b8c4e62e208bc02d022d164e32d8a1e84ab0ed4aad412784aa025c3b98126840f04d410344d3807e00f41e0446d87d238021dcc23f04720ee21f0c0c922350d3e2aa86d285835bfc0ce82c1069e4abc0dc8c0a869f0b040ff819d0c2a0d3c53c83e525620fa4486434f833a4abc160c19d01522e8452182c12bd22e32160c0a91312261c0ce85bb0c2a0ed41f083cd0fd211b498e808f0342008c1a79341119a2e6c950871305821efa236c7e9079a26244c38b970c761afc29f88cd119e234445492a123aa2264372877517362e64c2f86270a9612cc5c0960b29e249e40d095d103e22dcc369816506a243a21f0c0a90c2a2ab49fa8b7307960dd41f04391a55e06721a7c63d0c7614b45cb934117350b061f4956083171514bb24127834e164a054c127031644140c582c10ba602a40428127069e29b4ac488d11142233c44885c5185e5914615932d25aa0e4493742c181520214093834f14da562446791d518624dfc5ff88d1114217144e289c103160b041fc87310e710d3ea11818a824f02a4328818b058202a4042846d18621894c578615024e19dc46781cf0a8a134c3428c2d01b20d3c3a8983e89a7151433b88d311e223344e289c10f7230bc4148f6309a6489c1f48103179654b447e446d815202142368c2f0c2a049c33b88cf23aa4dfc5ff818b05824a0c0e78685185a4ddc0c489e731151a16abe82c088db02a404286150cee233c8ea937f17fe0b0446888a1119a17140c589c1138a3d8c9b183e90e622f2a160c0a9010a1854160434f8ba6162493781890866527a093c0a9010a17144e087b9138a062c0e7861514da049c6fd83e905820d3c61795430d0a4a8a160c88b1855081e23689ea824f049c05482c0824f0ed4054818b039e185431c8085138a3a1c61886d118561a9409382270bf218143058207185a3bcc3a897c28da30ed498894451e760ebcbe146a5985e271461593290fce23447b28bca8c2f0634c4d45ed8bda07c22ccc3b52e0915f69d487768aef151463844fba41a072a23cc76f0eda46943c283b50e0e28143e18938883708fc11c83ba8787008c91e89d4869f049c57f4155a6ba13ea054c3f70151053e1f98e2281530fcc0a783690316073c93a9601029e0f4499380a9084a10741da8155031207d42e997d5033a2fa41f18095033226920aac18b27ae07f41a7414f87e605540a7834b082a13ea0a7c18b02aa0f340a79601039e08b431b93d70c0a02941be80a9027618e409b970b0a8a162c04c85611f0a3d1c1e18fb0829f0fcc0c58155039e18dc9eb822d0c0a053c20d83210aee3d44c598d8d04fe12447e8414f831605541e6960106fa4f5c30586090c0a17e40e79275045a02a409d86370c7204dc09885292e16008cba8819d08f215142be814f008a0124b5989570ac1053e2a28529027618e40a785610abe17644ab8445094e238c0c480430b6223cc30b84f70ea22efc3a78700829f3f2c7b98d85082e053a2bec6d325d658ccad9895700865aca23cc18b039e4f5c11681372e1614a4b0092750262008c054815508f2181431b86390afa04ec248804500923cf43f88957029205342b08d848afb182c30285f93066232c20b86d325d658cc24685d92b6656c49fb96d889231b4c2ec86a488f3062c9eb8605039e08b409d86370c720cec033813719b25f842ec85450ac23f0c7e3872f1ee505561f9818b039e18dc9eb9601045a49d4302815508f20174248857d064215dc7cb803f22d915de1a58103015218542bb457d884a107404a83e3177e5c9c8a2449189221b4a23cc1550316073c116810324ea5804054861503f207c48ec85d30da606dcb2a804908f20d2c1908f970aef0d945df80d70a8a504a23cc41d0c2e45141f18bbe82ab062c0e7822d020602a41da8599083a06741a5919d11b2206423c80710a8a055223cc18b039e0ed420e80a90b3206748ce88d311e2233c94193d703fa18540f8818911e608343a880d727ba1bc41a585450e820d94807434f8c2a4a14ac440a987e6062c05483d10376))) (q (ReplayFast.packedGroup 6 0xf413a876711ba234445085c5225a2b249f586bb201e0f2c1b4889c8f7b2c9c0428bef143a4f3c01e8bf88eff1be43bacc63010a2d8a34ec08516bd112e31287632bb2112c34e47738152259a3a9c9b3010a256a3a2cb19163a1a7c5914739981a305cbaf8c1088a718943ed91e908a51cc63968729207241ac13b8dd888a718943cd870908a616aa25bc0eb096e5a4238acb75010a2bf2388c04f012a2efa383d3a31ecd1c0690180bd24b60824b878d3f22391bbe1c58f268dcb3ce48a082cb1ecd1b4600296fc8d0f2b543438cc28d6b289c0aa46a785aa41fa352c68f23ed1a1e05e949a8d0b0c7418d96fa8cef3ce47eb82dd1c2519460e7950084eb1f5413a462fa9d2307a06ac38701a918a630a95fd29d22be22fec6230b55166629c8b3e8b2704a4c304579923e273c4d88a8a8abb1884a75958d0ab9126e30185fd2b624f82242c01b001a03e426a44778ba6215446386a70b5511b646396270629013e027875284033a9c10081430292379212cc1910b9a096222eced7204615d481644078e664352202ce9b25923a62048c0912ef902360468bc0830f068c0c343e3878206041dd43b991a2551c38a4391825e04d49ad43738b3e16cc0fc436595765bac8bc434d8c2660fa101c07b2521042655683f115c903366bf816c80f31c7c3e8404f8212033495f964107a210ac1e583e3009e01e405483f7015d01e61a680d504062b740fd85c50a7207242368718809f01e406692bf06e6013c4b183a6809f0f8cb01804e8213033403c837301e60f8c3849591054204244a04203abfa03520fdcae3155a171433b404f819a4afcb20804f16890426066807906e65644188829f223d03360848079019a59040ce810106e607ec10181930c421f6479690b123d2578c1f495df07e6091e5bc8b770fe654ec5bd4203ac82067408081bb16321f6485897c10da636449db8b1a83f7590408081bb2e0e1f6485897c115722aec36998b683771f64a55410980f20334b20819d06e606ec1e681fb079a590408083730c421f6479690b1262653ac8f495e307d2126c084820306ca064caef8247075e3b1a123c7d90c4204041b98f2d07d247a485887b10efe10142df8247170a2e5a1b2cae515b62b747e78ade8407040431085bf0c320f342b283f710365e741d786f11d8e064c10143598de235ea101caad15ba1a1c56d8adf0c5e072410141fbac82067454d81c30c421f6485891e92bc62cfc59e8485168106ee1dc80cd83762f5403c80cd037607ecb99837313b2277457186c10b9a1dec484926703860e9c0a7819d01de064ca028dc883f706ecb7f81fb18a62e7c57186c1286107ee0dd96ff019a0f3405741bb80f25bfc06681bb03f618542e28bd72c9e2dca0fdd36f019b2d1458a80792dfe0dcc027895f12c60fcc09283a70d821bbc0ce851f0af1013e03c8b03168e0fc497c8a9b009e2cf42e2888b0bbe2e1203cc0cd2c8603340fd80791256040431096ff17ae5c1c55b81c30fb24f1c98f875110421ec48fc92a10efe4f543dd94a316e61c341ac8bd083f70334b2181fa819b0d9421583cb019a0f8c1c895fb06990e465a280cd06ca173495f862514664584a0e88d10d6a2cf21b2c0cd03ae01e40fd83d914a22f540e1803d0c2a11dcabd818924422f3213ac78511a907ee03c8b14819b01e406683cb079a2ada066c07903f60f8c13a83d1019a0d36b0180ae819b171405480cd155909d603c81fb00f209d21a2d6ff015d09d65ea80a916e6564cb7f8bd683f72c541e88a9a80f30d140fd82752f321f6431083cd04e61b0498994eb2b1a126c42b807915b509d61a283cd03f609d451085cd2dfe1f641b2834d14850d96bc395d72bbe0624c50819c84eb07ec3ec8345079a09d41a6c365080907ee22e8345079a5bfc1c8834d03f50e461c8840714ed117622e83448af32d143088fee88bb0f345a28a331536171c3a292ef22c10d161b28344821309cc084407980f237721dcd70707b10d1613983d92dfe0d14b8383b8883f543c3bb43b987720f9605480ae877309cc1c883b907ca0d345cf43e58d8260643bd85c5015d0ee6629861507c90e4653b8a7906df564c521434584e60d141ec434d8b8a1b049b69160868b5c1cb7f83e3068a108c1f982c0868b5c1c20882c1039e58049eb95cd0bf204c409b85292e1656e4ba8819d168e2d145198b410b7e1514be642c1968e2d14ac98b0284eb2a6c5198c83160507eebcc8ae282a331cc0a88d79050e3cc20c6c1fb031a2dbc412418b83162c8212cd3a5236a5192123cbb100f62eda106d0e31ba6052473b41fb831a366c13a8da8831b36d45b79008831748a4591415198e60a0c1408d86824f2f24af48b20823b14b42a28a3a822f14a4094859282131b14c1240d581522ab4afd8b8c80af0b6c869403d80ae06742dd86150c7e233c8ea937f119a5bfc01e932f1815015e01e819d0b76185431f88cf23aa4dfc0548b8c807b06742dd86150c7e233c941811727fa5bfc0ce818d058216ec30a863f119e4a0c08b81ff01aa234c47888d9103223348fc88d1007a075c1da83870aca18a409389e313be0f94139836903925184aa088bf021204143f087dd11ce21143fb805717f6091c12782112cda3ffa02bc5450c2a035c1ab815700ae4dac22e811c824f0e4408bc151022e06742dd86150582) (q (ReplayFast.packedGroup 6 0xf86027821d047a5cfa07bc0f7135e103c20983e0885b19bc32e9708881f013c10e823d04723efc90e8239047e104421743e1809e087411e8239205e429490e82cb081e0f8207bc9af047a1c64027821d0472003411d842d2e160cfcab895b7025252d42868927283203dc2a289d8885b10b4027821d047208ec1b4899904865a1c810442d847a08fc027821d0472420c806842d04860da44cc442f8f363a6a07bc04f001a006c85880f6885b08e411f95fe883f17dcb0c4345acb2096c02287e083bb13940ba4013802a021c00981f0837f013c10e886506da107c0df83d12ba20274ab0832b004106fe1a2841f0dc608f4027821d10ca0db40df81dd2cb218942e9988d0e1631ec3698bc324b6414220fc345037e013c10e886506da0f740ee96590ad618942e9921d19d656dc3c8879b2c4e63a427585fc87bb003c1b6804f043a0f44ae8809d084e5ecc96489fd2fa200843d087910f3633acadb826b0e9e010ca24863b2d8d0d161b681bf009e0874432834507a2574404e956100420cac7df88df007a2caa1a2c04f043a21941b681bf03ba0d142e98ff71f7d0d16b7f973306da06fc027821d10ca07742e98ff717c634fc2e98625047a02f4b1383dd01fe31ec1a280bd0ba60b1c380865f0e8e21ea1a2cc550e360b1a0eec36d009e00f459a8b130c222fcc4458b33165e4bf47ea41bf837e2cdc0df8085068a30520dfc6212e0e175cb7095ef0c9247a42a88739010a2ce45978b33299e2cc2009c00f0022004a010c2b3290e0ab200ec94312423cdc12f4017803a003c00b401d839e085c0109537033a2cac3ad801c8043001c0e783cd095a069c3f485ec803b17143bb8909259a06743089553003a5ccc2a28a32803b36c4a7485450a5a2c2458384c11459005e4af814e801f258c0108625085a003c2e280170b561d4420f4017801e02a4010842d003a06244de8751002e585449f4017802e0084216801d031226f43b3875128c6003c30a80a9037e18949d789950c5218ba00ec02128c606fc00785c50c4a4ebc00e954f002e234450898e51299007600780a92af624fa00bd42f001f008431281bf275e19c42168a17001e264c00b93cf0ece50d44a589bd0b72062494f4017804218940df93af015d003e0108625037e4ebc3388587009e14a4007801d002e1f8c07b89350cd202bc3368137279e029c4e941bf804210b44cd8963010a264405486472dca4f9cb7081ab07c9045e30a886a81f7139460140d7809e087441284190ced008606b80850042151c08b8a0b01ae008401e89dc81af00842a3811713022554ac9897c804314a4216800f00420074331865b002e06fc2a4854d0d96035c4bb897312de20bcbe340d781ae14a40df85491f661f9c07d893081af021429481bf0a9a152406b89ed141a03ee3ec80fa81af021432d86630a5206fc2a686cb0a92251421686bf1f765ba4027821d0fb2035c73e41bf9f66151c61f8515066a0ca40ee81bf132202144aa41bf822e3ecc61f8515065214a4218842f2b5606fc0428685130106fe7d98515187e0cd419481dd001e00844fd875d0b7e06c40df41dd8202003c00e804f043a1f6407b8cfa837f30fc081896b0fce2064a3281ff032606fc0ee8ec48ebb3ecc61f8515065210b4331865b2e0e52ec3f386cb13da1afc2a190e922e61f74b74821d0e123d32342c3fd010a0fbc3f387c127fe437c49e8543297625ba336d57d0a51151e08b8529085a003c218801d0cc6196c336804f043a1a143f180f712c602a42c3893501ae19a4b318547141e1b2c7364669809e087406b80a90cd2196c509870b0eb91f8e0278529001e19a4010842f003a196c00b8b9d2d3a1c2c1b696d50fc51a163368671809e0874294800f0cd2008400e865b002e18843ec864d2daa152438581ac8cdb258c33686470ce214a429387e7001e008404289fb0d0a06c441488188ce314a40078431004219c42c591b89053064c0428101001e005c4f680a700ee35d2342c0850a52149c3f3842d001e00742eb8cbb2d1a03e44f8952313d919b60548962822f045c33686710cb61c7c00780210ce2162cb7d41178d0a20a44be8021002e003c00e89772dfe25ac3388955233a236444181170f824a02342c65b0a521f4c342881b0ea220a4007866d004219c4217801d002e25dc4b793ed12e61c7ca254829adfe02144e246858c42603a07dc5290c42040425f800f0cd2007432d804f2bc61c2c07d87b30d0a5c3c12f83690fc50d9e1b3821c904b013c56a821c90332524042893c8fe311ec6e847e79246021449747e3809e0874007865b0fc2229c1da82628d0b0874189868517c51f8671a8311862208723eec35706aa24ba3e0c96b06be248a17ac2f528551ef60028fa91eb2241c7b6431386262f3c10e43c7ac0a1e7c13ac0811e710996461882114010876593808517de5bfc5938265043a02ba132cb2701522e0459385c52a9e234445088cf2506233443881ff0c2a02145f7803d043a0724ac996ff17da57f455e8ac90ef64e1c46f86bb078e09949fa8bbf06d20f44157421d943a0ed4593808517de09d43de8b892dfe08745fe47bd943a09d43de8b27010a2fbc3e0808517de2b1c5df8e192f3229723e0c3f304a909d63de8b2711ba2344450808517de00f4054862504ea2aac9f588430ba22e0a13ac08517de) (ReplayFast.packedGroup 6 0x1220cc41508323e7a286c04f0a1915ee09380d5009e0ed4ba383e1009e08747cf84151efa0b6c70945479ad20b6c6da4529acce237ca3f45159dfe43f41c69136878b42f472a82cd2109035606a83e11fad0bce6f68ee4824f049c16ec04f10ca0872133c04f0437330c10e4127809e087416e82670436049c06a83b51db202541c083830e9a1eb431296d305e617bc1c7857a85bb099c10d812701aa0ed4027821d1db202541c083830e9a1eb431296d305ba0bce20a976885bb013c83e821c84cf086c093804f24c2199c76c83848437035406b412781aa013c10e81272d1e0354093804f043659fc0278ff10439086e027821d082a330a093c12704360b74133804f082a035410e96c9001e02f4930804f082a480c07e8ed905e6082470c83a7257d0bce1da911d2c0d099e10d841504cd0b7610d841501aa013c179821c8437013c10e80d504360b7418e831b240604041e243f799da33bc306421b809e0fdc18e831b24060db410d43f787ee133e027821d012a10921fbc127009e480c06a821d0812102c3d4879705ba0fdc2678ed9017a0fcc1048caf1ec1133e027880904390fde027920319c2338cbe7860d018e0fcc50a42dd87ee37e421f90c905ba390221fc2d72fcd0fdea6097ce84cf0354412421b82025d64bb184d51e5d049e027920301aa040410e8095024e18943d6970f0186086c20a831d0789049e1338df901aa013c10e80950be20ed40809667058e5c3c32b865f0f5a17cc1fb812708120f7eb5d83df087e398c1c58e1a87ef013c13383b52cce0b1c37492030202105418d83c586da5d64bb184d51f29049e0d98e5b084a049c0f681e703d64afcbf0865284cf013c10e809501aa38dc20a826704863b6c55f8e3084cf013c71b8415043a025413386250f5a0bce692970e84cf04041da8e37024f4afc0ce9351024d086e0278d250439035600783b500360404027821d012a1e643d587a710ca035410d86e313420bcc90197a30e165bfc91d80092eae40fc0a796671c6e10248908f2a8437013c10d821d012a0ed41e2841507a259642e5821b078a013c1e88409082a492c13380d5043a025408080fd07ee386489043f7876a013c853821c878b0ed4027924b06fe086c10e88650f4e025488083b50789099e027821d10ca1e9c3d58799076a18d438c96db06fe102413383c5ac46513cbbc4267809e087471b8895117a5b1a10dc04f043a21943d3924b076a086cb2c82670e325b6c1bf840907ed099e02783b50436596413380d5043a21943d3809524960dfc88081012242013c1da965908123caa10dc26701aa013c3d387ab076a040410e821b082a102495f8719078a389c8908e1e8437013c10e88650f4e025492583b504360e04710800b2ef25da210dc0d50436013c10e88650f4e1eac04a84cf01ba44041da95a32c460f143508dee899f04045a2426781aa099a1fbc04f043a38dc970889484cf0fdc1da8101015e2d120f0c09503c104263158b4681ab013c084819d01aa086c309821d10ca1d6c2cc983e8213003c02787a70f561e6410e8095076a006c2678ec9315e161437186dd021203f4a35826726861054af34109809e1eac3d38799043a02542678ec90b0a1b8c1e283b524960dfc027821d012a042443244cf809e1eac3d383c5076a492c1bf821d10ca02547158e272f460426027821d220210542e540d5809e1eac3d3803d078a02a410d821d01ba0ed4925837f10ca1bc429c85150e3203540ff98691e5620c441992ed114a1edc2678109086616aa06ac04f0f4e00f410e88650a5206242c480d48a53013c10d85390f1a087228ac04f043a219404a840922010f16b1198d884372cfc027821d10ca1e9c04a8101188a02a45cc81c92dfe311c1f8884104360f147ed450d86d205e226ac97909aa14b42988a9089ab25e4547854518f1130608092ba895316842d884a709be12a2256d0791c71121616a8e6488a706b410e401b81ee085400d89b308a6251c4b380a92bfa2632229c0f7042a006c3b9821501ee263400d85c51366259c0dc88dd13f2233c468928311424cb4c44858888633d9c79c82d11c2510be79c8f8d07163f6a216d5f522c10856042895e803710bc00d87d301ee08543a943a598c2087210ac2150749006e07b8431090a114c217842d003602144a880f70ea60d2c0808239047e5654c0d436386c6087200dc0f70ea602142568101069608f411c800d003619741d285cf23fe085451789750a9a32ec07c92e90f360c4a256c0f70a4e25d41d2984530d625b47e78970874b040411c801f001a08fc0db83a51119121607b848488a703dc2298485940e02144bf445381ee0fb4218c0af12cd10b607b823d047208fc3a9897b02020c34218888d0f3610b2218c101081e08e411e830d01ee19ac00f800d0cba596c7fe8cdb23fe13943858453090910be07b897a881f08f411c84d52b6e0872186c30d1f7e08721d2c66f0cba1daa07bc0f7074a0f86027809504390e9607b83e1082a013c10e8865047a08e42e594db1ace103c217900920fe0e2c16983a521ed10be11e823922de040411c801f00363fb4165879909ba33c467989d912be18340548208881f08f411c823f2026421c16590be87c303dc027821d10ca08f411c823f22021e9c1f0834b1946103c809908705a64442207c23b1f21)))) (q (q (ReplayFast.packedGroup 6 0x4ec21d3c00f30250e7e007945486e7003c9724365801e574a1a8c00f1bb50d1600797ea8673003c9444221801e088219bc00f2ac909f6007948a848f003c8934119801e04620f7c00f095507a600786c883c3003c38e41dd801e4f820e6c00f267d06fe00793328377003c47e418d801e46aa0c3c00f234903de00786728047003c01140a5a78631bc169852e807b003c1d3402186da00840528b4680430294b208021257e00f40dd8b19261622844558b1d0aa253aa01ec1bb014a0f8cb208021257e1b4c01e8f74814b013c10e80a506a20084b2093130baa4afc36980a50fb24eea052c1011e5a0fa4b2087d92626175485897c129d6154401092bf0da60674009804f06ca064caef8e19048d00f602783510439008608087d9084d004e00780a507a20dd4009804f043a219420e83e9084e02741b995d113065c1c0df87d50fd24f3c0d0819d0b2608840ba89eb019649e428f8021168a554c46788910c222cfc5a386f90bba1342010c00f014a027400981bf0fd257440d08375130608841e883730b2627ac01180bf279e05d493c8e8b0196013c10e8865084e1f54b83841d07d200f40ba851f06e6314c62286f92e9200842ad8c3d0e761472010d6f52f6a1aec98c8c4a802702941e8809d06ea574402783870042004c20e832b07ba19ac46f8afb033a013c41c821c80270294ae8838701aa0dd41e884cf0026174cb33859d009e189c10e8095013a008409383392e660cac19b8a1523ae05d426b84e50c1a1e5c07b972b1fe103de0f0819c8027003c05283d1002602741ba95d1009e00844c194e1039a0cdc93c91d6814b02940c681dd002e2bf4b7f8b2307e203dc94d87bf0bbe1c4c1b6888b163a3cd458c40f783ba029407b83cd037e06342e2801b1232247445092cd15264c248cd819d030e2c620eec0a5031a03dc01e96ff0b8a02a446e8155119a233c46892a1250622843bb877b0ea21cbc2c4818927fa4e243dd8b7e831b03dc1e680a52e0e06fc59096ff0ce103de052970717aa03dc01e80a5162903de05280f70e223e3a07bcfaf001e4f3c0df80f7009e237c2c28447031a035e3d380d6831b4f3c89e8588830f31ec58d40f781ee06ac45b415187d21b92052c36d0149049e2cd85a903f1033627b816909dd03260b28f80814b013c10e80a510ca090c06a81270dfa1eac3cc80c9079a09ccb2c8417019a4024678903d19e609f414391b11fd6366c1cf85ca824f03240528417009e087409385e301920f34052804f01aa105c0668273043a21e4b93825d0caa62441a88db5209a09fc8774127801e0324052840901aa0f3400d8273009e087445980eb024e027c0f581ef03d2059ca7c933f0ae21c643138cc309ea59bcb8f85890ebe061c1a38c550bfe1ada093c0c9079a029406a82731166013c20b8151019b006c13993010da6027c63d83f519b20632052c273009e0294369809f019a0774854855502ed0336027812701920f3413980a5260208745f180bd2f7e0b1a052c12701920f34139804f02f2003c09380c9079a006c139804f043a033405e83451a7e054404f933f0ae202942028bc304865a847f14405a04e292c86a40cd824e03241e6804f043a41440668273013e5c345e143e384e636421a2d25b024f03241e68273009e08741a28ceb2b6e0c340ee812714560e7e00783cd003609cc0278087014a33d42b892792d25049e027821d04e603241e683452b6e0c3409381dda46a42a4369846709d61394825412784e603241e6804f068a08743e596a122190326139804f043a049c213841d03ba0e7c3f4825f0cae1a5434783e3080a103423880c91846415c167904488e3013c84f440d809e1a843f0440588e2013c10e816723310f8e09381dd04e6013c1cf87e904be19543478cf5149d0776093841d009e08740ee830d17c602f416386570cbe02f411e82730656112436796f9268626dc0f8868524d9077609384270f36077420281be83bb049c21387a10f361e44139804f043a1fa445783e30776106c4a1859313ee198492592eb24ba1124adb8cf503b9049e139804f10e6133c20687a70b5e049c3138799043a21941218ce50e0e1c0c1da80130e16198413886cd08911c2e007801b009e087444a837f24f2491c0bf8e368b5f09cc2d78d2b26861b4a383d25d065633da206c273009e21cc267840d0e0e0cac82c4707809e08744328243099e1034139887320f918ee31d862e8be3013c2f84701866205d2350d0db058d06be0d781b3009649ba342c5b30b46500a338c387015d19be189831d17c519b65d28085161119ae0279077043919a63ac8c5b0a5631a2331cec11f3a0e3c79341159d820454793465ba06e569c540465399ca34bc1c58d148b5b169c2d692468c8f341c48a8ca48c77013c10e82b70b9608dc0ce8aa70596410c81a85751db518be85b8ee70aea42aa315c7071ef918a665b8d11059a326a2f8cfd3043917be17c82892d9917b6319855f09aa354a294c3e9009e1b9410e44138826102c027821d0a522444817452988164f2a0f0c75b230d035606a804f043a0ed409381e10a520124ba080048af721bc7b541e1809e0ed4093821d284215ec2f681e1033917b62bd804f076a049ca1089bc895b17b46f984ad0aea37aa2f6c2cf05aa391a2c2c04f076a049c12d800904ba195c06a821d058e) (q (ReplayFast.packedGroup 6 0x9f248bc6270ce6097c459841f2ea9245635c80f692231d64277490d8c6e3a34484c2390046103402684f088a7395c6fb838d1d090ba61a383490fd20ba2164c2c908a50976164825c83f70b240fd41ef859207ba483c2c92dd923f6164909e803b0b2400e446d859259da10ec46d0439239e1648ee091cb613410e44998932087223cc4790439013e027821c910b0b24442458f8b1e08720f2c2c903c9238e6e4821c91bf0b2478748d58592413a297c2c90a5d231e1648c36918b0b249f848c385925b3245fc2c9135122de16492ca91570b24ba248a58592297a44ec2c92935088e164822291370b24b1a44d789ae087223ac47504392266bb6821c895712ac10e446788ce0872223c4470439225e61d821c912b575410e488d859263a243ec2c928d521ee164972690f30b2476c48738592359a437c2c9122d21ae16494cc80d70b2403548698592474a432c2c92329215e164969290970b24a0a484185923d3a41dc2c92d8d20e6164918c90670b24911483185925d1a417c2c92ad1056616481589053617c10e482585925f2a40cc2c910f92026164971e8fd30b2492e47e7859221a23f1d39b04391f7616490288f970b24bd147c185922d823dfc2c91b3d1eee16492688f6f0b24980478da49a08723c5c2c92cd11dee1648d7c8ef30b249314777859230623b9c2c924bd1d7616494c880b30b2402c4759859250823abc2c91b151d4e164954a8e8f0b24b87473b85921de239cc2c92ef11c7616497b28e370b24925471185925eba385c2c92f011c2616497408e0f0b24854470585925b1237fc2c92d9d1b96164950a8d9b0b2480846c98592596235bc2c915f51a8616493968d0f0b2497046738592481a338c2c92405061e0c3821c8c771bfc10e45f18592463a182c30504390c1e183821c85f70bec10e425184a20872131c2c904c50bfe17f821c85ef0bdc10e430986120872181c30304390bb6176821c85e30bc410e42f985f2087217ec2fd043903d607a821c85df0bbc10e42eb85d60872171c2e304390ba6174821c858b0b1410e42e585ca0872161c2c3043903b6076821c849f093c10e425f8592097a12dc2c904b503fe16480fe858f0b241634315862a0872187c30f0439162e382821c84a7094c10e430b861608721f3c2c907cd0dc61b8821c81d303a410e40ef81de0872286ca050439130e384821c832f065c10e40f381e60872256c3e92f2100f61b6803d2f2112161d183a10101114e30285ff0c1602ec8c681e503e10f6630686df097907d60e783cf28ae07d404681a10b160f167db80228753054c35f8b5885e732dc68182cb19d109760b281e4848718843da41fbaf96155476c41ef876e3b820c5c2a1053e0a2c1e592bf059250847d38d830ae63e8c21e8887242608cc7a14095812a00047c74179898645d46eb9069230245f208ad7592ec613547d24095809e2d8490396ed137a00045c940819ac25cbc61282cd1dc615d484c4001876a035c08a80d70002013c10e809510ca0404040801302f207bc21283e92dfe062c0fd901716e507be0408013076a0f620bcc04f043a219412194268103035c00083b5009e08740bc8081196232bc79281ef15aa5e3c7e941ef995e32c4027821d10ca03544d481ef0c4e3adc42587a70f2e5e946614179809e0874b8f837d2f963f4a040c0d7009e087443280811ed20e2c1c48f7b1d7a1e9c0bc4081809e087443280d70002025416b8081009e08740bc87990f5607bc7e98c8f191a49720f7c1790f32013c10e80d5135222f492d96d1248d05e6027868704390456027821d2cb259dc0bc962481af09740f78115082a013c10e809510ca035c880425d83de1054027821d10ca0ed410d87492592198a10dc3b506fd07be08a83b5009e097412d98cf075104561b683b5009e59dc20a821d10ca5f2c0f780430cc60e0c08a41ef809e00044d48a592f96035431383b52cee105400d821d012a21946918023017e0df40f7804f08a507be1da87990f4e13ac91d8e3724de595207ec0f1023100060f783b50036053c02183f3009e59dc10e886500021054a4481148003086c0f78001009e386407e8627076a006c0a78043008e59dc10e80950f4e08dc31d819c843707bc000804f076a59dc10d4001876a006c0279261017a053c70c865f2936001c138800083df0ed417983c5063607bc65c43c585e610541da840b2912013c10e8095075221941e287a722010f1617983b508165224027821d2d1e0ea620a804f043a025443283b524ee1434b2c97451c7a121428a42f3809e087443283b50be2481cb2c825d04b65d14b418179137a1964005819d070212b41d483c505e6565c1c682cd1be517c62f8804f043a2b5402783f3044507be00d840b2c0208ac0f7822d0bf2182402585a3039e06bc3d384f701a90b668a8902505b2434a335c04f09360872328d6c30495126e7d48f2905b23db2007c00f0935177600786508b5f003c4724391801e0e422c9c00f2b3112660078498829f003c0a743c3801e0f0a23cc00f08f1163e007858e8b0b003c7114197801e065a297c00f181113d60078a6489af003c3ab4475801e11d2267c00f30e112ae007932a88e3003cb0e4467801e5fc2223c00f17e1103600792788813003c3c54405801e37ea1fac00f11350fc6007961e87c7003ca7943dd801e) (ReplayFast.packedGroup 6 0xed4418878b007e1dec2bd828b0542151c8798877076a20c43c5803f0ef61e9c2bd828b05421e7c2a3875921de201c8734877876a20c43c5803f0ef61e9c2bd828b05421e7c6da854790ee151c6ef4877876a1d6443b8e81029241c48c190dd22f521de16d8e7d1cf20b6c43ac8f91c5920ae6858d0d0c19201e47c904c8e9338fc1678e808e7f15ec1da8831082e1e9c377ce131fae0b6c7be457b876a20c43d3857b1f311ace649978d1a5907de2cd81f68d5f0a7c43d41d5810a075459043ff86ea00021c5cd310716339a031c06307fe029a031c05d00c5196e0ff8615196a0b72329c3d507ae07ac1584031908a00c231dc74900a1162e8048ef1071e43da17fc2ff05b915e67258ebf1d9914ee57e84f5162d1426a14865281cb3e743778f7e806700cc02792250aea21dc40380e5010a142463645079ab61cbc6ab4447876a111a27fc3b507a9127667982491a9d119e1da804f07a9111e02783d68257130c095442f876a06141be43f78e7e3bc21ecc21330290c2613a82dc860b10bc16e412b861204ac18283b500360b7402787a70f460f6410983fb22e240cc1c5910a87b3162c27c8446867b1aa43578340861304ac18283b500360b7402794292e6e0df4964837f003206143a687ab0f460cf410983fb06110cf631a84470e460f62184d17120660e3c78942ffab823ce2095c58b076a006c3d184cf0c761eac3cc87a70a0e02a419e830506120bfc02789cb025604942338b3b10ea2a6a095c0a9020204ac09b83f70ac628cc05489cb115a125424e926f09fe4cc459d412b876a14ec05489cb05ba04042af857902560fde519813f9ee6382c09f8e96825718dc0958225097a0fda2bcd16b20620e2c884453b8c6e50a41be8019040a570c0e94523820205ba283c101009e05ba1fbc60d07ee34741c58d50867b040402785230a761dd42bc853b0cb613d4283833d0a3e040402785430a621acc4158503175d1ace042810130a22d9a2bcc53b0cb6021428386b28a7714ec32d80850a0e047229dc507067a147c080853b237604dc50485788a77148c32d84f50a0e0cf448985030a8a2922291c65b09ea141c19e851f009e239448d853b0a4646ec52245239236148c29d865b010a141c51d491b8cb60214283853d0d65239632d80850a0e0404472891b0a6e2d6a48dc5070cb60404472808514792396027853b0a6629ea32dc04f02020cf42838577912615dc32d48938a7214f454045779126225428185769127318c28188948a0f141c4728507067a040402784bf1236021427a85250a6a224c0928b672fd22d6a449c51f0202224cbbb8bae9237141c080804f123614d462d491b8a0e0cf428f8101009e1494bbb8c68921b2d3427a8b0a8a0f0cf428f804f098614e429f88bb0a0e04a48f28b54867b013c19e890d0986141c2cc49138a8a14fc523490d867a2396080804f09861dd219ec8e5067a147c29c853d06120bfc2c397750d65239619e84c3009e239445dc5390a5a1a7445d48e582021dd42c3852516cd0cf63d1833c912b22546348531150122562a2852d14fd20ae44a8531105519a6334808511c9224e4498525112922ee29c852d18bd0cf62c58723076a006c204833d1175238e5d5852d174d22ee28f830905fe0404261817309a922560808bb909ea31a2449c101176a13d4631482986d220a2415c101149a13d45404809876a2022414c3e705f91ffe1da83d68fbf0dac1ea47418b8a10b236bc18911250b5e6588cbf05ae323a359c101147915fe0d1802289eb0214080890516890c46361874085bb0b741da824392262caa0e6c6e9058d05be6198085168903f61cf89d5004501ae0e981cc801f03f4ae3800f0c4e03f409d8637097e13d4042806b098603cc414816f06220bdc2bf885509ee1acc3ef835b000641fc87990e7100e1fbc121457f80d603f4007816f06220bdc41480f3098613d4042813b097e20ac2bf8e4f21e62724001457f84e6021409d88951d02000c05a87ff24160afcb5286d7231215fc39248958e6a04ec09288951cfa3acc001921100d9225696d88e2905741fc85987370e6a1cac85690af216a155435246b381e618dc25f84f70c0218243ef86b320fe42cc39a872b215e4e3485a46b3810a04ec00187ff241602d43598cdf22f51f7e30486011c9e3a0439a872b1cfa4e3474146b38c12180409d8637000600cc3ff88070fde090c87988bb231247842bfc6b3024a41c415e8eb4848719fc91f406b80d6090a0b7c3b502dd0c4626180f3112a0c44576837110a913d627a806b01fa2d442c38fae89eb01ac0548b3a82df130c079889502de1eba171d2d31ede1f7a007c06b001e090e1f380fd1f5d05be30386270f2a1d9c27b882b103d003e092862700d603f411c84c301e60bac17182c30f5e22547f386990c0e2bb479d882b009a207c1cf84f50ece15fc007833307ae44ea035c23900d503f611c816f00d7013c1f9814f06da03f4035416f8486011401f87db0aae05ba472c8e516ce14ac5ad48e58a7e14b45ab42438c4e090c8f487da87471a5412f424392361f6c31385570c92168c95588e504861a543c8825f0746022448643a38b461824706424391ca155c31386490b46040411c84f309de107c121860910621adc1d18227287e047c20648e58986239248dc81f30d61f6a48cc65f096a))) (q (ReplayFast.packedGroup 6 0x129c146c2a107a904562cd85a5094e128c9f7825302c20454239848505d632dc8e1812b05ba15bc2b88381051a0f4c21d86d90df5121634782630f6e3bbc35989a10f4618a221dcc8b19320e3464843d3995a35641c68d1e851b3534655838d1a35094e2b58571319616942cd8253094e1d5c14e804f05ee0a341ea81f6851b013c1e98d2084a722e466441b5842634ca019cc8d19a63334264803282c3568c2d2859b036a129c3478753060615ac2b78160836b568c08a856f0ad616942cd92db0942059cb448303036a094c0b0c76b02c106d62d2859b25b612840b381152d12568c18197e302c3180c2f987b4822b08e42b585710b4a166c21d811502c20114ad1883108da1d4c34784a72f121b340518023036a02f465b828d033a104a146cd4b059e191a0b0c115087608e4300856f0b4a17cc2cd84f70e721b2401f84a70dfa07a208ac43b090a154c2aa84730c0216942d385f30b360ed427884f70d2a045425389d7118a12ec051829f051a32dc2b686b902c20ccc20e4115876a157414e8115138d157634a84bb196e15b4363855b84be00243e544f1876a10ec242855509ca13c437f829d0ab513c624284e5076a10ec2aa85a50b36129c278855b978a246a278c3b50536271c4ac8d4689df32dc25dcc95059a340a019c56b191a333466b8ca1016a00ca21dc6010be610ec26184f688770c0c6644161999a12fc11c856b0ae200fc0b081b1199e328433c80370876221c905841309760c1c5e282f9249e334c65b8cbd00da327225dc6010be613dc0958cc8890b18042d285f30b3613bc27884a309421c141834427809a01146468c7d199a331414c828b054232f46598ccf0847052486e4421876a3322209c3e719910dd677182d11dad0db629c89e0822b25647d740ab876a1214185406780ce0dd406a80ab009e2684209842308420c6c464831d06da0452210c31b01aa013c46496ff261e00842ae859f063a1472209c04f06323f721bac04f00ce268406a80ab12b2268a0f7c9a3009d01f602782630796097a033c067009e1f6405580d500fa24cc010852880fb0c2c213842300fa0252033c413009e215c38d871101aa02ac1ba830b19f61a5404a87a10f221e6c07b875d0dc212eca6e87d70102098c1e5806708410206185804f0daa013402480810339019e02794dd01aa0c2c131806703de0f8e0c2817f077907be06a830b009e07bc0ce81b1010107be1f181ee80cf5994a19816d0566019c12343e38b3e17442ad83e30a391f5e02780ab01aa325c38d871110ae0c2c34a80f70dc21b7c88e8571033a5f249d6808088431c6c388885706161a5407b86e10eba05cc0bb805d007e02841318247084248544da42478182091c3c5c78b041112ee027837500265372210cd391a6e1b7a1bac04f01aa02ac4ac83752ce5104e06a80ab082625540c5c18b0129104e25d895901aa02ac21084130976256402780ab06eb02541ba85298cea384a25dc0d501560c2c04a818b306102ae02788730a5200ec0a7804f2d1214a40b388df02ca03547d280ab01423dbc48840ab809e14a401d80ff2d12004c05585bd02ce53ac05f815902ca21cc06a8879136a12ec31985190b3e16943ae89630d22109c93792be8a53013cb44893f0a523dbc1ba87d7008a03fc43e869511ae03543ae8faf02ea20ec2ad8343051e50044b18d43197e1cbc668483b817618cc8e385a512d914a692d804f2d12004c06a88790a5233ac17989570f421e443cd883b12d5255e027852901aa4872294c0d512b214a449fc93f2a72013c06a925b26c12446133921c8a5314a421048858e72244225dc51f110a0fc425d80eb13691ef645f924684cf099c3cd8959009e0f844ad826706161e844ab82f319d61ef43c8883892db1e8436f896706f51ef61e087bc92b7013c133895907c20c2c3d0895705e633ac412895b079a1e4441c896b846e1176185988708b9255e4ac83e104ce255c4ac83e10616010c02782f319d6099c4b180eb142a259e3c8924692c71e843c8888c92b725641f087bd009d255e3d0830b046e1176185804f033a115cb978c4f05961172133c95904cd2556601804e92a3128c15484a092971ccc396915e823b252c08e853116cd25366668ca10aea335a4a5c11d147921ee2d485a50ae221ea4a4c59f0b4601ba4a3d3f92d1125165588eb0927f0db4b44804e927b31246f14939ad12127c2768791232124de34a804904bd24ce4998718926b1a443ae47d7820200843eb842692670c9c4e848c98dc22324348837a92630ff4596492f8dc62472495c4e52d11249e0048068924702f40f2492187fa02bc59644cf8d22133a1fec3fd0485246632b8918914b2294027415582aa59220c5c18b009d005e054801688971c0c225491f8ce2013a453c8a7061d2476163804e861756dc185441b8836006a1fac08527d10a8e00d83f482c30a8c0b048198ae2206218acbe30629246e65b8d03059e34f2117c333045d244e0d883be91cb054c5a140638966187c031487b80de008a1d0c3a10e390b4e0808e991d3606cc0c0963e846323f433886572db9053607b90670045051e65b8d3d05a633a209fc13f028e37840a68e8e828f051c11848779ad63dcc74b81431b09201e58288fb021a2e3a15ac3d705691e2e0c283bc8ef71f2c177457b898613ca2a3c79f0f4e) (q (ReplayFast.packedGroup 6 0x6561a582db059a458c85982dd0a8e462c211804907360652211c2db22c60ed43ac917b04c6096c347918322721abc1458ddf084641c21e8c2dd00920f4221fc2dd076a096c3dd83d18736114a1d9c05b0fe5047608e808511290d0e608853114c50cfe21f9782867b0b743ad819c8673398c1c68e50865b0a843db426985ba243c0a941b985ba04045d58b05037223ea10ec10116d62d3c3a08a7483d3151c41887e0829b29ac3e44147818e47c2032c63502421e1403281e906c60a641b5814d028e0c6418e943b0fa21e742d38839124905360909734828f0c4c0a38841113901961d783d506721e6c1d78121067a01940d981eb03ce07b40a6830d062a010cba9821d04d20ac41978fab1f4e1cbc7b64269ac0e18d434595b12fb6594c241878d10ee3a1a10ec3af2c0e0cb403786530d16594a0a6c339067a0ebc03281b303da079c0f5801b2c0e396cb33879d0fa61e6c3c2863502421a641d9828b0092594c0db952b0b6e05fc306814d2fae0874288813901e612f210ec343241a0cfa0a6c7e100de05b44568e8680df0cc419a951c80cb0ce43ce879b075e006c31a81210ad61d8c2c0875f043a0f5c0f581e7034601bc14580650fc20b1416181bf029901961d7801b07ae068c3b1875f0e3e15ac3e986352fae5cec1a0834300461b9c032406f8c6a006c1868315017a0b1401181bf01ee09a4237806500dd0cf63ce879b075e048435b830d062a02f4021889d2ea60f5ca118a150e150ce60908fae83d30ebc1ea4121839a0ebc1ea81cd07ce1ea43cf87a702020ebc00d836302420bac17882c50672160c3b185810ebe03dc135856b00360f5c32981eb03ce068c0d481e92b6208846ea85ec867306240a18b4305ba04047c3816e840f0b740808b511f0e2d3a0a1c83505b904860e683e706c61ea43cf87a70f2e0ebc09081b303d6050c0218049061d050e0d98189036e05fc0a18f3b00b605e616e81010a423e1c47d4143836e05fcba98e5b2cce0f9c1b182730036050ca9583e516762bdc7be41439efa33747eb8f671b1a183436c81791d3a050c63a885a82f304e42858513263504860e683e70f521e7c3d387970ae615ac2c1812101623f0466e8fd71ece464466f85871c2504860e683e70b021e9c1b187a911320ce40d1875f0ec61e7c08083af0036008c103826902f2163c38f83430242157c26a4179839a0f9c2c087a706c61ea444c833903460ebc00d802304d2081c0f381eb0ebe1d8c2c1856b0ae61e7c08083d10cd20cf41588303044215840bc433dafb61b2c31b83fb06790f461d7801b0046081c0f38273039a0f9c3cf81012a425e24a9683510abe58cc6108065097e127219cc5af039b1e7c3d383af0036013c20a873f0002178c95f83d1117a010c343924128fe1f3c4128339035a0b1c0e689191b02141c68944d589aa3f2a2d7c3af07ad161e42c88da8abb2f7c0428b208ab759542fe924089e308fc006801f1225132685182d11ce512ee1b183d489470d5c1aa8a6c819f0efc0678384890b021495c8531161511b695c8a44887b14c42a18c56887716bcbb8802283eb175c0fa4429858e0d9a213c7d32edd108601f986687531d2c1d443d387b624a20a0ce9d0282384a1d4ca3501b62d2a1ccc1cf044e0c949eb436f850a09e46d242fb84263e8211ac045122d07de004825e8337042c6344195a2220e3478d40ad815a2a0c0428a3e82f7409c8a4915b1e12223c8ee407d808a01f208ac1692d1103468688daf21aa4604824405d80ba008a056c0ad146602a41b740ad82021ee42c38a3c806f00dc01980ad0ad60ea466740ad806601ca01bccc9006e275c1da80d10d2a0bec213826280e70a743694037806e34b42b58571015a012403983b5036d02b601b80ad11723482056c0ad0c0217cc2b58033103e13dc08a82f700e5045601b81f70ad600cc40f8d21076a0b743ab8d271926321c6538d29099211fc0ca8af2815b01cc41488b280e7348401bc073053222cc17c80451ede1dcc69e807305f20a64022825f0cae22cc236839511fa32dc3e097851f1215ac019881f14ae351468c8ca91a76327c0bd8d35073200dc0eb80ad191100de2148037087a1d0c4434073853201cc068811505ee49dc45582dd0ade15c41c08a8707a610ec16a8cb6822b01cc2b585710336632c08a419b8ade15acad44115853201cc08a80d18d920bea039c2990ad600cc40f8387076a0eac1ca83ad022a0bec0cd8cb700e602146a28d3514ae325468c8ca90fce1a0c0ce8bdd01ba05ec62c807b01a1066e34a855b05f501ce34a825f004a15ac019881f046a34d452b8c951a3232a43f3842916b22c7c05a817b00e601ec0cd41158be615ac019881f0c0213dc08a4033884215c42b58cc9076a00cc0268759036e15bc1c097c9060604aca4b804f05ba040434d82390c061dac44b83d30fb61c7c6aa44218ae215ac66483b5006601343ac81b70ade0e0417b82dd194a33f41c68d0f0f3e34421d9c56b0ade46a2129c56b196e246c22b84ba82c301b40a18053101e217a019c4210065045669e856b022a295c6214115a9863252019c16104a6045401f80330e721abc359403382c233241758cb702560ecc08093ef0065045608a84a3009e1212251c59b0b4a129c34784a327de058413187b71dde3482242c485022a3482242c59b0b4a) (ReplayFast.packedGroup 6 0x2c0ca1180dc840f1e7c2c488e483970f840414111810a2d0a084c19902a5039e08882dc80c739fc27a8b48807b0a944e34017802e2cec5a389cb3175008600b87411675005eb7f8021168a17145a380171466004c54d8109007a018c5a087130a5a1794a128b3d0ea24b540ce861126a22fcc95182dd095a2c5201ec0d5167e16643098fef0d822c541f9803c802f00845a2813b0582005c1038a9b033a26e4bcc8b3d162a49cc1b480e6825b55642f0812c80c70fcc0e540218fb208740108a33009e0d5c5a391b7167a1a7c5a085492402018a10ec021009e019c59f967b2d126042073ca33009e019c59f96892f55018e0108a330202013c4af819d0c421f64b838063301e1d4459e87af0eee1afc2a18067031a039c2a486a922f9018e54d8a330c421f64c078b3d27da150c03b8b3f0a92018c6eb4207968a18442e28a33002e2a6c8b097991fe62c54595842b06d20ee20bcc0dd02dd04463e9816f120a0444a0e8e7e822302143e9816f120a254c4a7851b161614b4088958511f5044629685d90b8a04ec1c3801b18f619b4309919b1b6212bc7f788cd119e1d443aa86bd1152224493784332816133439386f70a02141440584610166044206ec7411d0d020e08087db07f204043d2879f040e16ac219813b241a0fa40eb800305ba05e43b8805b0a42263c4c586150b8a222c73f940d2c2e027c4718ba70cda3fbcc1f863d17e61af43aa88cf0e2a22448e4940b01ba1c9c39a86f706e236cc3fc808282f304043d2879f0b5610cc2c481890006021427a85210b8a507473f940d2c2e05e4486866d0c26466c46788d91122220c9f1940a840f0fa408083d1040e13d4147420787a206e413441e7a6a22d3a0d4ca33034704040b7941d167a174496a851b117657743214197953a02a4577418380063e7a0a1ce5d167504360d4857e81cb0a9c4e34051808a1a3c1314003800603941f0821d076a04043ed8785021a01e402888ff03060e74330933d0d9504361f080e5043a000c35486cb076a0f5c9648183267901be1f083e680070f841f383b5043a0f8407281010fb60e6c00183d5052a01bc1fc819680df087408083e10fb60ed43cf801b09f1000e072814307c201bc08082dd00061e7c2bc81e703da1e941da87db0f0a5a9c3d1821d00361aec83684f907aa0a540cb86e7018a0d7c59d810d02a615acba881a3028e605cbed4197876a006ca8e82a10681050e07283e10ffd01be1da83e101ca0f5c1f081012d4e1f6c3d180e50006087416281eb03da079c27f82a702861b2cbed86ab117a229c037816c828703941f082c509fe0a5415381e703d61e941da879f00361aec19f8143057e5d440d185ab25aa124c3508196828706241da801b065a050c103433f831204043ed808509ea508c0bc432da5565d440d183c282f304040bc852125aa00bc5f38b08858b0f84080879f0b121f6c35d84530202054c5b583f5169d0afe1da82be84d30b740808269169d0afe02d880681cb1e7c07283b500064b2420b4147a322051c18740e58f3e000c07242a1858a06fa146c2dd076a1422017c5210a7219b2001c02f00060ed4bae800b25d60e02017c02f04c1086e39286330a1e1832062ca4509ea29b2017c21b0f8e1f0c1da87850c6a0cb4150827300060bdc181812b05d64b6c1f086a50f4a00cc1468183091a10bc27980c5005d0a3610e83b504361aa400186350d4a00cc3e181830905086e1da87850c6a000c1f0821d020250a403c86e7051a060c24186610436000a147c521255223ea146c3e1065a000c1da82a104e60bdc18182eb25b60ed43c2807907f200ba03ccbc70fa100be095817700f221fc27a8a4480070cb41da802f00925d741478273043a4d9c17b830305d64b6c1f086bb0256000c04280799ed63e647018f5710fe0a32001cb3b076a1e7c08087db25be1e4c00d833f00064f641f48078800704040958b450b8a10b41b080031c8236b482382bf20e5000e2e2842d00050d868478e5f1b7a415c15fc0b5004e0154400400382021f6c3cf83b500361cac39b82bf000613e473042bf82021f6c1da801b09f24242001c6d9016a0afc42f880517ce000a19fc7c50f860d02146c6d92f1500be1f083b5051a00ba134d35116a109861f081010fb503861478260805f0cb43cf82f7060604ac17583b525b60b7413485151c7a02d436c8cdf10be218490588050fde00bc6b98f011dd2009c0a4867d01c23be425f84c713b63bea017c2dd05d638f41818269016a04ac28a91cd05ba0c0c134802f025614541758e3d0db202d417b83b525b60cfc6df90cb2246052407084bf098e276c894433f805e02d417b83b525b60b741c690b921f636dc42a814904e6037c0428360865b087416e83b5065a1d5c41982630ea6151c3d180091c763fe428a826905b64ada19cc33f2f9d09a619c8dee837309a40dc44178cc60b7210ec68d0d160ed408086bb0846105c1eb87db0f4a16ac10e845385ba114c8ce88d1114260f2229c10102862d1210ec15316d62d3c10e83f5a8460fd2086c10d05b9108e345868f0cb20ed42118e2101c90e2e1c58d16887f0f9458a44238d1e0b743458e370cb2086a1e8c1012a69039607282dc8737256415383d4832b0d2cb8081950e923a0473a83b50a8e1d6421f83d11cf2098c3478e7d1cca1abc14588751ad1))))) (q (q (q (ReplayFast.packedGroup 6 0x17e49a4414f829e373c8b2847f22d1053e0a78dcd0902459a0a7c47d0fe1047e14f88c481ef1d7c3b180f6822302e4372811f004502060408737080d02068a7873521a501f61df801a8027011449c400f8102044492d814f0102044405e823d12b2013c001849b1992011446b882f0026003c665807d02fa107448e81730dd61bb40c2988702fe4b7438041858c460694b4a417d809e02f402283ab0e1101f6040811112b2000c027849b11ae01140c288a500fa19cc12d890702fa2e4a0c2c003009e332c0408111017a256424d882f11ae0114664814f083a247432b86670dd6098c0c583bd066205d41c2818525b9062e027808112b2000c24d8111017a107448e86571186197c665823d11ae0114417800f1992053c48c832b06620824159817503f646b20bccfcd1f7a36248c08f4a82e7013c497891d0be2126a0a7c00312b20444040804f029e496c24d414f822202044ac804f017a2474382925b0dd22502088c08112b2013c00189ab24d63ca4a9c8f8e810325640278003012a013c4ac8003028e019c48f8ccb0102268c34a877b0012030c063873904be095419987d90f224f143d080ab818e00243068111006615840734081809e25640018147134602044ac8003009e0256b7b8f6c810302ac03389590006247c04a87a10f221e6c0a784df02e6020439c417380260f2c1de892f2d3e031c91d83b6829f05cc061892e828f3ea47b682db1c090376be493f9103d003e1b2800e815702ac02780dd00ce1e6c1d084ed046e067403384eb00063eb2088c4d909be219c88e803329e102ae055800312b203740c5841c8157037402783a10156013c06e800312b21e6c3d080810e721e444fb88af0fd10206004892f010102ae3d0804f01ba019c3cd89590006020439c8147022202ac0ce4147809e03744ac80670f36000c3d080810e721f542778c9708220fa43c880950fb2137c4338185029e0fcc10480c1028d053e9af971d103d051e0b9813f14425afc53b92fb06f22342088c6232409037606e879b12b2000c33540dd81ba019c0a386230ad604444ac804f0006053c13381a3259e05e42ce8ad10e9a1fa20d1c4eb134505e6311858d03020e5c92089a2829f019c311804f029e04341f9822b04520dcc2d1844d259d053e0338623047e0c2c11b8043029d051e06e8959009e000c0a3817924b6400a0bcc0dd028e05e492d826682f3104406e814702222564001960124b611720a3c959000607ba088c003022225640f7411181ba496c033811112b2013c0018ceb05e6259a088c01312b2013c00185f9030a043418582c9079a0df2086c60b0bfe18142fc87e881cf02f4a3840dd8006013c35a895900060c3418a804f11fa199c5684083807e1ce203cc16d115a0312037c52d17b5018e7a48d990e4e0dbc79940498092229a00bc5a50ade2452001c01702020f840cd83e116760f84080816f07c2037403783670005005e00b808500de13d40808b0f00060f842e2842d06ce291200bc26907c2148c14783e1002e148c04181430f3e399c51088dd1d122344b228fde802f0f84080816f07c209a43cf80830b120624aae81da80070f840738b3b00f2039c037801705e20f843d187a50f3e000c08084f5161e17142168a4502022c3c16e894126a20cd447d816d02e6507403185d1092a4b3a03cc06f00f204341f0801701ce2cec4e582f1076a006c08881a8821b039c1f08079043a2cea03cc06f002e0bac1f087930f3e0ed408683d7028e0b741da83f92c0201e4a8e8e370b4206ba0a3c06f002e0bac08683b507c2000c1eb80e7065e11241578b14821b01bc00b82f107c20ed400d8101021a01ac0bc410d81ce0f8416e810116a2079c037810107c2039c5a88637002e0bac3d187930f4a1e7c1da801b0ad616240a3810d283a2d249b982a12f4d039e1f080e70202066e054816e81cf02141f083b50372066c05780e715b1066e1f081b90f461e943cf80030106068c96b85b90ba2076c080808505ba066c30a865b0c7e638c57341a38f460f8408081b9010a000c16e818903b6066c32d81a283370214577825900b625045368723033506e61f0879f0202020c2c4818903b655740b74083810a06e200bc0830396005c06583e105ba040441b82070312082c94188cf11ba05ba00bc3e1002e2cea0e5c0170106032c1f08269039602a430a81432b0d072e06582dd02022bbc2e681910b2d039e1da83e5051d005e041801701cd066627a8e9081cf01bc18183e10f3e0b741da83d70dae105a00bc08300de0f841da801b002e06640e580e701de04620ccc3e1020205e2088c2bf0f3e06649548110802f0afc04280168107020c13041a9815a01ae0e78125255601ac0b64199810a0f2420088812b6a4b345b294b725aa2d72041c29503321e8c037830f057e02141f087a50f3e0b740418a9b1f0e00840d48110810713d40428b0300de0f841da801b01ba020c08c803f009209449cc42bf87c2148a14ac19907c20404134816f015255745ca428f8cb62e520d1c3e10202065c557955d15dd06661f082dd0332068c265826987c22cea0d1c1a307c21e8c3cf800305ba0ed43ad83d72261068e04283e10f4a1e7c080821d153623940d18178843b02140808769168906660c483e105ba081c0cc8b3b05ba0624103819902020f843ed84f5168a) (q (ReplayFast.packedGroup 6 0x3bc0248189009e00c405b83d709fe4e540578118816f025c0368003042e000484a8067025644e40188dc1016b02dc0928ea8814b019c036813b006200040018dc1212a433417e82f71cca060c80f80b513ca44ca024c0a5018a025c10b8067025601b401880010006012489c8dc1212a0d9c09290cd1d5202de05b816080930ed4964812b009e006c00183d709fe07b479d837102e605fc0dc8405009103160018ece815f3cec102822513d612aa052c067009e025c03683b5014a02ba024c001076a595402481b6815f025c03680031e060ed400d800308e2508c0d940ad812e0ed4033804f00da0296a1183d6812f025c5818067009e025c27a8b3a812f019c027810100da021404b805b1755025e0428067009e2e5416e88dd119e47549bf808500ce013c61885c525a20624033804f00da159c46e88d1114215f2033c3e701aa025c0008003035a01b40008003076a0ffc2e580670a8e1d6438e97d3033a2a9c31782cd067a3a12051c2991f3d01b600080031ece01b470980a3009e0b340aa40a380da000c70980311b1a0f9c0518e9d027a3a1a051c031000636340368e1301460bdc7be8149015a1e1405287cd07f20312052c0310006363417b8f7d029204ac7eb802700023d9c08080a5097e131c05740a5816a3572051c00302563f5c0188d8d00023d9c0368e1300d23ce40518fd9014a12fc3f588e11092330419d98b2814b00c40018d8d00da384c080958b1f96052c2638bea81471b6c1908f5080db00c400080030202028c05283e705fa04ac7b38d8d1e723df4c198fd71c0e2114427920b0fde01b43f58e9d0e561cdc25f8fd9015f57dc7e540a587ce0c0a051c04f012f000400183b5035a568c04b8f9e806300c40d74097882a000400180799ece3ce41658f7c80bb00ec05c805c806300c4051809700f2000c16e83b52e6e09d2051c031012e01e40c54097876a6102018c03104a901a6000800300d101e60f583b507ae0ed40008003009e1abc7b3976702a901a62e580a2806300040658031025601a418781af054a119a018c003019601a400085cb0062029403c82a505ba0ed43d3821c80f3035c4e34031806204ac00180791fad00c60188069019600041da801b0006172c052815f05521a240f3829706921b7445b86a9256a4da49714031812e01a4001803105a23ce2018c09700f201a40658001000604ac18787e32082460c0af917f0cf63ad43969189064641c413c82bd0061028e095830e812f01e403480cb0002000c8598431025501e6034800101961bc44538003014a0d9a034c03f076a032c45c806702564b6c00181db1fad019e1da87390002000c0ca90f30d4e393a000c0670002013c1da83d500ce01e400082eb05ca060c224832f0241019e033806900020bc4172804f076a006c0018101014605f404b8183055606a445683310419025e03480a3039e025c09040a38332028c1da8067015e1854000804f028601a4175800305ba4d2c46e8c31119e4a0c10781890b125cdc1ec40a38002013c59d40798002013c03c8bcb010a14ea03cc067076a10fa033c06900ce01e40e78097866a0ccc1164079834a066c32a814d00f2000417582e5009e0ed404b80e307aa112204bc1a5033619540a6865900f20004033833500d20bac09582f105ca013c1da810105620abc1bf809703d6027405181a3018a53dc3d4886d027d069619780668337019c0018a6a81c7000402782dd0e2a14ec27a81ff26962f7203cc0790002119c0c1407981c600040c18067066a0bc4172804f055601e2071c0030002038c095817300d2019c19a81cf045d038e03386e90f0a0ed400d80030d16038a0a6c0670dd2000409583b50036000c07b88b080cf0ed4001878500021f3417882e5009e019c1ea814d05560fe4198820102da03120a6c3b500061e14000804f00ce1f243b6837f0f9a0bac17282dd0656194c13a40678006000409582e50306019a090c00102560b94001806680d30004175812b00060ed403481b30c4a06bc09087ad0f0e5e540cd40e3837e0532034c06900020bac02783b52e6e0f5c114406980020bac0e54067841646148c1872b21dd00061f3841907ce038c92d80e3076a1e640008067124e1dea033c0e305ba1eac3d3828d0fd220241c5400180ce4afc000406781c60ed4034871d05ae038c03386230ad61e643f4406980024afc0d280e300ce0ed42a397d300d1069640481ca81c7035400081a5257e18944048003076a038c12d80bd24c259bc3a3865f26ea0734b1591ad040d096e1da862501c62b520d2c00100060ed421280d50c4e038c12d8261003206941c1884b0f59069616e83b507be069419c426181aa189c33880010006109412d84f7076a038c16e8747058e4dd440486570cce1dac2c1833884b70ed431380e30ce2000c05e92610e8e195c32f866706564dd415782ad0ed61efc9d591ac81c719c43ac80e309ee02f438442558006384a114c00305ba0ed410ed10125925da2103c00305ba081c105910f071240f2105c48f21e61c9c39a90f4840f3c6c78e87271e3107ee330865903ba14320f7c5a12a11079e20583e706cd076e7e887351ef9072e001830883730ed400d83fb0242164a0d7c0031f3d069600c96672466545a0d1c57905b9066e00183048317000c17f4185842605f60cd89ca82e7) (ReplayFast.packedGroup 6 0xae03e802b009e04843ed862730860f5a0a8d3690baa1ac43924139adde1f6a015c00100561e6c0478e991d36060409c84eb0ab504e60008929000500ae0008003061a01f40158ab301ca2b5a015c001000604840158a72826710f453641218002000c0909076824f0004095816123022a12090c00101f6000a08bc0010616139418640a780fa029a07ac001181d03b623583b0811f01f40478069014f013c3ed408f80fa013c31c8920801f003c7d7407d801e01a2032c00120ee000a027c04f0e32000c3ea8150809f013c0528002809f01943ef80030c6a1e140278065000224a456b816501e203ac0f88127054605fc92340658002000c25f89c7035e00f4153829120ee300c2758c1c809f0004c2440218f0a008201ac001180500863e9812113a1000e00084c3062600d400187d30f0a1434079804f0ea23a1c0b78117004101860548020806308fc03e40038002130c1868363035e013c1ed8001009e00d43ed80310006130c18981a903e659d49fc94f880bb2f2c0428b14806b00042618003097e429400087af1e2204ac81786810fd600d44708849049a0e1cb9b8996806301a401883f90002000c02e84c3061a0c4c0798031011e032c313818b27f2065449d800107d20d2c0278363064a018403290cf03e6610c9ee80710a3e1d4405384031d0d029e536815710262284c054061809e0182047c04f0fb500c6000804f0986017418980ed061a023c05387850f8e00c428683250c4e537c4f9846b0412007c1d340a78fb6152419283271411023e000804f09860174186831301e6023c1fd804f02860c9c1f4834b01e6032c26187d30f0a15dc38780a701ea2a049588a7481eb0fa48fd810b185d029e0278b050a4223ec30c836327ea1c52047c001061a0c4c0658085160602141f4834b009e3a1c5a0853102163714408405d8002000c261830d0626023c07980cb0986013c02e815507f5017600083e90696013c90687db0f0a14343a8805d2e6e581202ec93107fa017460a85030c2a53a4606408f809e090c00084c3061a000c000819506fa5812046d737078d01963a2808517c22f6434f8bda80c70004664405d92620ff45318b8f18220d0c0ff987c80571ccc0954015837e5472001c0010006130c18680011f1e013c25d40038002000c0cd84c306260c340278015005601741d793dd073201861b183da80bb03d402e80010322069202ec00109860554027849903120d2c2eb8dff035602349fc818b00ba018436990cf27ba1d4403180851f2e1d12031d82d1676054c30c899c8057013c10a89c0802b0004001819b0312130c186831301ea03b4079804f02721d443b387650ec200ac00a849900ca0474031816f015245745a7406380c605ba032c13303c24d4a031c08511e62d0a00ac01512f602a447989768057000402787db074a03d41cc81908007000402780030a1a1e140cc40038002130c189819b0056126402780f50322074403181b72ea6174c225875f011e18d43c2871f00ca1bd400181f8811f013c0d6819680c70004261831301ea066c0c88751005612641d787650ec2023c34b80630002130c1b1830c80c7000445784c30626066c0158499009e03cc0d6818901da0c3425f86d3032e1e1438f8479063e285437a9549002e3e5c96e81a2805700042618313035a066c053802b0a3e013c4bd801b002a062407a80ed036606ac09c875122ba018a09cc0010986013c09c41b3800203d4261804f032204e63d794730a19029e00081ad009e25ec00a84c3062603cc0cd80f501da04e40c881b125aa029a09cc01b002a06240d581eb08361d44479806382a625da015c4c3035a000411d86650cba0054027831301e603b4186802b02720d8c9b4832913321b3c031402b92f600ac29f811d0a8a46fc53d402b80360e1c11d8fc51eba3cbc74b8d8500563d1a0d7c0011f1d06960d283ba835b130c0aa81a9809e06620d2c1fb15a106768ff9843310d034e1bb8a6c805700ac069419b8002130c0cd8155061a013c0ca8198833700040cd8785033a14320d1c04f0aba04744798f2f04923ee20cec001009e01947c7419b809e065a0ccc00107f60bea0cbc0012ef506560e983252c0106469f281b0831715242599713030732ec19498be82fb2a7c551869f155105ce0b388c682c30004538415580021884213414d8532271c17c4149a3220792089c4fd022504fe0428b54825700047d441218002571c31084c1126a109a08cc0011fb904060008ace81c700044d140d7800202f405d8ceb05e6491a06ac0010c4a447491d88af11ce33aa01cc00119d234d464f8d41007233e2066c0011a8d03160ad8165129102de0008d36816b00048aa40af80023e9a028c00100a23e9a056c001135502960009360812f000488c406d80022492035c001093501a60008fae80cf0004b54405f9aee3c5478b91811db9012625a80cc80631c5c25c4003837e017a000c067009201b404b8001076a006c17b830300d50006033804905ee025c10b812b00da00c4000800300d2433489c8dc1016a4252034c067088d01260348067009e0ed4056804907ae0292024c06900ce01b41b38031009206240f8800305ba0fdc31d858a815b012404b8067009e01b41da801b05ba040404283e50322042405685dd032d01a604b806d00ce0d2c03483b50036))) (q (ReplayFast.packedGroup 6 0xc32145c81b0c421f4c26782e4819f0fe43e883470516033a186c5e900fa30aa132c3ef04c9017603e805c8617210c45143098fa6193a182c07d169602a43ba413f80fa634c29c853f027d0c0e03e8668832f01f40cb400380fa08e411e800284071b0c1014081a66a219a000c00101010bfe0008c66812b000404a41478002051a17ec00109150bee000837485ef000449442f38002269a068c00101a1094e000825282f700040bd42f180025ab2175c00109910b96000842685bb000460342db8002246a16cc00115890b4e000894a859b00044ff42cb80022aca164c00114e50b1600082f28583000443242bf80020b6215ec0010cdd0abe0008a88855b000420742ab80022eca154c00118810a8e0008c28854300045c842978002294a14ac00113a50a3e0008fac851b000475d427980023f2213ac001062909b6000894484d700046ce426980024142133c0012c790986000830a84b70004714425580023f8a126c00119f109260008e6c847f000482f423b8002409a117c0011ce508a600087b0844b0004734421d80023aaa10dc0012225083e0009098841b0004868420b80023e8a104c0012291081e000905a840b00043da420180021eba0fdc0010f6507e60008eac83e300048a541ed8002454a0f3c00121b107860008dca83bf00048ac41db800239c20eac0011f5507460009062839b000467441cb800240aa0dfc001204506e60008312836f000479441b580020c320d9c0011be106c60008e52835b000488141ab800244fa0d4c0011911069600090ba834700046e341a1800243520cec0012229066e000902c8333000482441958002434a0c8c00120b9062e0008e6a830700047024181800240920bec0011e1105860008ea0829f00047a141398002414a099c0011ed904be0008d8282430004721411780023aba07ec0011d3d03ee0008de281eb000484d40e580023a8a06bc0011eb1034e00090448117000485140658002422202fc00120e9015e0008d6c8073000474a403180023962015c0011d49007e000812b1dc60b3c77540178256000402b8e6a801f0004007800380ca1c0c0158003002e01a43cd8791003e00e427284eb01e203ac018805f25aa129404f808b09e2008a02fc001000600ac032870300d21e6c3c880390062017c00b84e501a63e9406b840d10de19a2018c8af0ae200c44b640d792f6016c29f8e7e81a71394027866909f62d4a044c571040a25b2037c001229d017e00b803901d603c403284eb09ba139403487910f3600ac00186272bde5bbc2788649247600c4011819d107e02241ed4039800200e400f8003180e0c2c034801706d6017caf787db28460eca02fc0010616005c1b583d3000500e6000830b002e000c1b580392bde0f4a01cc0010616005c1b5800307a6000403487db002e4bf4185836b00061554b1e801f180e508c360855d03aa01ba00fc01f00ca005c01c836b246900e6000801f00d2005c032802b0006199402f86d31806155492c8703115e03c4075816502b600e443d896c80bf007c1b58016807b000449e401f8002019403487910f36005c01588af00060c2c179811701ae03c4923801f0062103401c86d32fde0fc413686ad01fa082201cc79b01e2007c3c88031081a13ac96a8039310e022c41f86852a420f6a018c8af02fe00c201cc8af06a20684018c819077d007e00f97d92fba00c420d987f079e06c200bc003006a005c03480650f2200ac457800309ca00e420987bc807300043ed9107023a3e9200bc627002e1934000801700ca048400140178002019400180fb0002189c032879b0056000c00b830b00be00e401e84d30776058432440398002017c00180170616271c03280390f3600ac0698609040a598c02580e50f0606c2072c3cf1bfd034e0008003002e0c2cb1e80d3064e122c3968c0701ca24a2069c0010fa60194001801701ea00ac457879110ce189c4b4830b2c7a301449480e5094a272c042813280bf00040018017061658f43e980650f361bf401583c101ca00f4603872d09160c9c0a88c05139602140a78a6c802f1f4c001862700ca1e4401c879b0e061bf401588af09d6209409c819d0782005c8c881e5014a00040f984a3097e271c0728291094a017cc28812f07d2034c042817d1d0e121c2ed8fa4825f07cc251812f01a7000425281331f49017e25281f309460c9c0978a6d26b2053c069805f03262b620a7c543185504be25280851396053c5ae81df153d005e00085a90b4e1814179801706524e0201cc001025e01943c8879b0e061bf401588af070e000c0c084eb030625b42d6856f05e6271c139801700861b94297826b0071005e4e383c10062039414880168307060445f8002830300d400141618bae173c726412f8002000c60180010fa604bc001816105e60c9c0da41618002000c01588af00ca13743c884eb09ca1f4c37e87250d52189c306919103fa079425184a51f4a04cc242846c825f5c4c00080650f2200ac001872102c220940c091e7065204bc1798209170d06064578791104a1f4c37e86270b3e16cc2d885a50436464410441618002152425981830615029e38f8014811f0004546402b800201a4015808f0006029caf7816115ae1e6c1694161805657bc0abc07d07ad029e0538068805700ac034412189ca59ca027c0011f49) (q (ReplayFast.packedGroup 6 0x17e35f82dc8023017c032803500020044045c36b0ce5004600080650022017c0ae80d10f0a034c19483250f9a1f443cd85a125ae022c3c2800106520c943e687d3070a00d411c80a481a70e1402f829481a30194008805f01161d9c0cb81830f0619d2052c2a1072248aa045c75900690196008805f0d26000418d96e309be1104186808b00ca0e12045c0110d260004b71844100020c5c1b586730115004602f869300020044186881f089e137c007831b062e01941c2836b01170174369808e80cb150c6c280d10a8607e201ec36b00b9009606982d104b5004602f86930022137c24998d12ec25f2401281b700025b8c16682dd08e619ec14280650366022c09d816300d200f43cd805305d60e3c328408b80025b8c16e82cd050a0444190825b0466214c21888470f364774175406585ba0b34239800105f60b44032808b0f3610c2032c2d1050a4774422884d24261fecb9880e502c601941bf82912ff5004600080a500d21e44008832b026201740bf831718fe06a4433417f8656003a098c0c100be0a841c24011802217fc30280a509ce01a43c887e9001d004634980a500d21e44222805f04be004413140d1828a04f40c540c186d60002048c0231292486a008c001053a12a414c8289047201a43cd83e301a20cb40c6874f074203040088091032a04c44a440d1800205fc068809082ff0004060c02301820dac088c295070903461948948814b017c34980010eba215c1bd96e32ec25f2437082fd04ce540c034879b0e5a0b7424b81990c720c2491a82a70cc60f041d7405f8d2613ac2de84570ba2215c388815d03ba01a41c0889a80030344000805f008e13ac349845710e603fc17a80bb017e215c0ee80d48113129c186405f8002034405295a3115e1a54022823900d21e8402f8089025e082c031896d0c1602ec44684e50202013c434847d061a1a141ee934302fe0652044c7a1011204440ba84e510d603fc3c892ff0761029600080d124b602920ccc39b072e14941b7808516cd06563cd878a80030654068806b008a0004372419580020a5c1c2417d86ae0e1207ac5fb115e2212000c12b00a200040f380f5066a05d207ac1a101a103860958195057e0b3c46b80f480a305f4095828301a201a4070827300a20cbc056417d81a206640d1855502fa01aa0d1c0ff017a06860da88691dbd0666068804500d505f6099812b0e561a940ea40d1828e034404a417b848e098a0aec7a100d1049e34a86e3058e1fa400488af04c503e64d0811881a305b406187ca8173189c3a3820480bf0e141ab813280870cc40b48825022a12fc180812b00b202e418e91e3004a010c02f808f034608fc0ef823b02fa05ecb55868110a6211c125838707120e0c0d640b98596049c16c402b8056014401b82f9008a02e45e280ac817313943d096970f22523202fc72703c2074447c81f0805701440ae8331008a0bb4183812b046e06840cc805f0d461b6415d802b0172309c06880f8846f01440ae8331060e0a1c095415d870a0d5c0ae40d1897e03420aed689097e1384068405182d2057407082b105660aac16b80510756095c1d682370aae138c2728253867e1e14102423780a222bc1aa804511ae03fc05d830f02561e844b6823704a625349ac430f859e59aa028c0450e720c3c02842d782d204ca155c2ed060e04ac14381a10332017c87c802a850f1cd4057428386b223a2140c12f015e11fc10541ed85ae18320b6c16d115a0e120f3c1ed0e6e079a0f6c1950e5607b20f3c72903cd038602e824d026603847b7828324ca0aaa070c24d026604ac070812f02ce1cdc027427b80b60e92070c24d02660174140828704f606dc05780e1029d09360b2812f00ba09340958169009e1ca40ea831d015a0d9a126cf6f036e0a1413b80af24ca053a0e6c05b11f506a60e681a904ee093202bc05702c209dc07e4283836e0a0c05743b183a60f1206ed1ff01b90e761ce837f0ce609240b48165094a0c341d883b308fa3eea1d9c39d06fe09240b48fc287630e741bf824902ca361a1cec2f9049109a69fc830d0d7e02ba0e0c7910c4247a4134800f0aae07043e54269a3d20c3435f863110ae5fbc16e82690fd20c6411182131a91055e19d824f02ad0de62ea830c86ef0e741bc854506ed069e2ea84a0829b07ccb0881a7004501f603e814c830b01f40c2402f80fa00ba1d7c07d1241050e03e8142875301f421e42f180fa0bc21d3c07d0751047603e811c856b01f415a416f80fa05ba1d2c07d0cd90e7603e8892873701f445d424380fa090a1ccc07d0fb90e5e03e8774871b01f43bf438b80fa159a109c07d04250e1603e8e86870301f4b53437f80fa271a1bec07d18bd0de603e8c6286ef01f453e437580fa2d321b9c07d185d0dbe03e8c6886d301f459d436580fa270a1b0c07d137d0d4603e8c2c869301f456c434780fa27021a1c07d16a10d0603e8b4a867f01f43ed433d80fa2e5219dc07d07b50ce603e83fa866701f461a433191960ac402e4315862a0c320bfc17f310d0cae3ac832b115e219a196d49d2489033633b80cd10cd0cae2b58033103d027e04f830c82030404191c4a506190c7e03e8b41010a30ba18acfd11f9611ec7e04155903605543e9869108110c4e7be8fcb02d2384a02dc07d00b50c3e39a812a821f043c72242e58d7e) (ReplayFast.packedGroup 6 0x296051801106d6017436080af0882516400040a380224da49fc811c80ff166c2d2895080fb1e543cd80cc80b7119400b91e50a2e1d7445b87230c0e1a4c34881a705e1011e18d831d23c90046008805b0a3e005c2ea86488023004400b91e88023066428f804728ea4794304832704560042023c1290331005e2fa86270c42005c02381992e3200ba023c07d0c4a189c02380170c420e1403f830d2d12147cbe48147011f0dfc14d829d094901fe2a08537072d01f631380470c4217d400b86950a3e1d740cc9503005d016e1c283770a7a02141b68396808f011c0358047002e147c31086270f42046403c968911be519c0cc4047802e147c31086270bea011c3d0805b033200bca8194750eba22dc0af826b0949016e1c2968908620c6c0a04047802e188431385f5008e5a2403640478a3e0664017950328ea056c15e402f861a04fc29a8396802f00bc065804700da005c02d8065800205ac14d837e80b700bc02380cb028d011e00b802f0196188431385f50f420004023869500af047c7cf4047823210c40b58064802f011c01780cb002e0bcc15780010e0a0c7413c402f8c4e00bcb44805b00ad01ce0b3800080b7189c01796890f4200040b2816701c1015e00081670169011e3d080b480630594000402f8c4a189c02b802f06fe384c70587a100da5f2414d829d008d00be02b834b005e188431286270c1e17d40188b4f06820d0caa986f9119e234c44888f109a23ddc39e84af061a1c34a8283748063015c1a580310c421894313838d0df2310c02b834b0c4a189c30785bb062601cc3d0879d03122074be4806c80af015c31386250c4200bc02d812a80e702a4aa9811b11ee233c1d285eb11225fda02dc38d0df20c141d28341188607fc9cf40578c4e1e8407c862a805f189c01783852d120d4c0908627005e5a2431085f506fe015c3d08e7b0abe016c051843080af189c01796890c4217d402b82af037201962af805b86360c74bac4057805e01561bf805185360002023c6210c4e17dc2fa855f133e0cfc39197590b4210da017c183005e05a4027404385323dba017c18306aa00bc3138043057e06d40b980508087189c46b80ac8063383c017c7a1062500ae2a6830c804b0a7c7b7401d8ef607dc177401180b600ba000c04300620004012801d00223e24080816906fe0a24139802b1651010e00e8001002200947c4810102d224aa018c011000200740128f89020200c434a84e50eb900c6000831d015900960128001062e00c2012c01d002200940218100804b0004012803d86fe0a9c0d74031803a00940079688804b00740328000803b007401a8183025e009400e803d01fa04f41c280010062011c378834b056e0b7c43188ed0dc60dac18b805d011e03443bc40478062060c0978025003a00f407e80b3002206fc6b28001030211f4262831d00d2072c3cd8113033620343419208807b015402e80c1007a00940c1812f12020e1201ec047004a060c0978011000200f41c2837f01a604f406d82a7052205848c08116807b00f402ac031008e1b8c0128183025e004400e8d65000209cc13b824506fe0c5c18e81bd011e015c10381d10ef202cc25f805500fa064202ac5553075011e0c1801d2ce100960c1812f00220074000831b0642011c0b1838506fe036c03982d1004a0154107407381b606fc12a8055a3020aa415382f6808f007401880010636060c09780110202099c0a5838506d6003c3834031803a01b2016c36b0da500760528011000200741128047005a040414e8757126e06cc0189573072a08bc38381b1097e240a023c001003a22241bf402d8a3e00041a58241014a1bc400e82e110c623b4097804704b601540088225005a04ec0b180fb0222092423f827f00fe1fdc90996a30e790076052977f014a0004097804701ca04c414e8707000200440978047014a039409880730eae22bc14e837f0d2a00dc34292eb09220cec00e413180220004080813106fe0a6409c819d070a036c8c0821a826304ec0b1821d022e43740b040e5825e011c0728131029e04f442880ae8263004414040e5825e04f41c280a501ca0446000829d069e1c1a072c12f027a51341c240d18a3e1554188830c814b04bc0238011014a000409580ad0502034411282070412034c09d885081a3034409d80e5015e43740a740e5849223e412d40d1863a03440ed87270491034618d838501a204f447c816081a70e1409e831b043900f601e800081a30e1409e831b022d0296000829d06fe004405280a7853a1b4cb4285590baa494a052c0ad00020a7418c868f047201a4048d2eb067e5efc053404780020c5c02380ac80fb11f4b078112808f0004144869504be001c008804700020a2434a825f000e02441bf805d0aaa01f4186409190ae09c203ec6c3052602ba023d6bd0201004602381830022011c00080a5070a0c6c14a4011802204ac16a8e14808f01f400080a501a61384023801123c60e1416c82c9028a1b94136407d814a01f44a3807d00d2034c270804709d203d434d80010bde1d647c480370472029406881ef00020cfc3c787610e3e20948c8951d064a024203ec759103e01f43b380d080fb0004052807d1259034e052968881a3004402640a580020194052404d8402013434d944104a50296000808b002201b2032c36b0499)))) (q (q (ReplayFast.packedGroup 6 0xc00281b500120004005833f001a0a7c7cd86af072a19cc1cc87c105fe4954106801f0aea054c87581a4801b000c76f4009800a000c00b80090582025a004c003000a1bba001c00b070a0014001800f0dc60b1c061819f0026003c37182c7018e0024338800d000a000c000800b002e1e4400a80830d2a097c09388af1342169c2b680ed0155005615181ec8027003c00180010016001400b863100261e443f482a30d2a047c0be8cfe8027005c0058001001e1b8c163864b0baa175c61c400f800a000c04a400d80060014000870501c5000e000800b1246000401d800b070a001400b800d0006003c27284eb09ba009407a801500260d5c86640158e0a1694019924f0a2e0c3400a8353075202da00ac6050c06341c684847b105500463c88b70801b5a24005c00d015a00340058011000a235c035401180020034002801100d6002c07880eb02ce08d405080ad002e1d1c38782308023002c00280f1001a03ac00a801101710056005800d000a005c0da81e90eb20814039841e80231cec035400d8016004407587cb0022002c38180eb000200ec0b3800d002e003c7b795a301ea00941f880690ae21e6c1f1896c8023002c0008167007603fc17a80110d2a3dbc05080050e0a0094b3e95a3115e005405d80bf10d621e40ac800d002e0c543c8879b232203542d49887076225340e64011800a005cb6882c523221e4403c400d800621ca005c005028e002c002801100c6003404a4015813a2312008c8af01060002006c00b0d2a001415680170fd21f2c00e87910012006402b82208017038c002c0110016003400a8005001e04541644005802200b4032806f000a0b9200ac00d00160122002c00d001600841bf8005053a003cb4481b8800b002c0068067002a00841bf800d0016045402c84bf001e0a6c144800502f10056010837f001a002c008801705e60b24047842111aa5a2424f803705360a2434d80f509b6464405d827d0f121e141968151067e02d2006c00d13ae0002006c011001a0c04027400d806a002e010837f00163e7c1528000801700540178021001600c40068301047a0c640aa8631070a0c6c18b831d002e1e44111803d2d020e9c06d839311e900f664682e8806300540168268805f0054016800d005e09a4b71402f86320054318802d00420dfc006831b062e0c7400880170d2601bc35f830d0baa01fc327879105d10056008804f00420c6400686e3063a08f4005855f0e0600540cb402d807a0086008804f02d60002006c00d00aa003418c831d06d601743398021005a09e411e80170d1e097c0048747012207ea016c0110d8201bc38280a680430194006c06d017a0974000400b801a002c1b5805d006200440b28169008a008418b8047005a1642010c031008a002c0b4836b00ba008400882c910ae00fc959830d0d860142006c00b06d60084017804910ae00fc959800b06d601740178049004200fc18686c30062003416e403f8252153c02d400d807e0002005c03106fe0044010800b001a026c000400d8ac6013a005c37f0062002c0068009008600f405740438d760cdc1724031804200440178031009a5a240218021005e00c40269689061a215c03e97ef00bd01f60188021005e0154026c30d00220dac02e86c3009a215c959805107460b72028c30100dd01360088049019605a416486d307390126008804385e601940dc4031805e008400880310252153c9a0805b01fe0bca018c02f00425a2401a802100621c44b44837f08ca00bc3198017006e1a5414c875d06f61b7c2b48137026a05ec3cd852880630084b44837f005e01440dc402f8ce20c6c18c8317063a008431980170a3a1694232830d005e5b8c34482e90f22573a017c021005e04540368065005d0086319801709664da401085490a9600c418e831706320c6c28e85b10b4a11ac02191e3009201f44368081009901f6001870303ba0ba2024c00300da1c0c086827c8087152400b80090e8e2e1c3e8810d067e07ea018c02100ca003a010c4b3002e00bc007802106d619cc1714021896600bc02a800e8023004418680210a860e12017c31d06361462010c02100220c3429a852b005e00c4293827a80631a741be40218042010c03e831d009200c4169828c8093147c01084b700fa02e40088017010213cc02482e680fb010c28f802100220c3400786d10022147c04080dd0099010e008802c8043004401680210f2201a2010c0210f36010c30495c70062004428f9663010201f41814081903e1d9c3ac407d801e0c74a3440438042000c28f80430c662e1cc6a84b30ae200dc206807d2cc5010e00880210f36571c1814021802e08a402180010022147c0b289d701020c0c010986b03810206319808125a5010e38180110a3e1824021816513ae598c0078041063a1154a3491ff0605010e3048011061a147c021800f063a0daca34831700ba0c0c36195452bde0cea021c0a30c121c0c008851f002e022c02195a30bde0f8c484886f018a4bdc181408b8c12147c0459662814718242ff8605002e147c8c880c72cc6022c00740118022028c1b5805d0d8202cc05292eb015d02ce1b586730002275c06440a581460dac02e80110006147c00b800f063a0c5c052818d096e110c05c8165245e1cc46cc40a58022003c051851f002e197c05280e70851) (q (ReplayFast.packedGroup 6 0x4e00385cf0c3a004cb72958f259d005e03280158bce0c7a009c013002a0c7c03291fe802b004c219800b005a010c00c91fe802710cc2e7861d000e01dc0098015063d004e01591fe8017505c47288eb0016006403580130065002e010828b0015005618594d8801700840aa8007005e002c1f495cb107a2284976801480170084003836902aa48e41f4848706f1001e018800b02de00d4018800b02de009c003861f001e610a003c0270062002c0b78017006600a4027802b063e001c5208368800f00c4005816f0066009c014804f00560c7c020802f039e1ee401085d72a3e01141f48585000e00dc0a683e4808b00c4005816f0066186c00b80d9004e00a4027802b063e010401781cf095e007c012826f02463d8c2ca846108be040c083882d113e089ca6c84d103fa10cc33f86f303c64d543c081890c2e5b9447240418062005c0e482191ea60da2014c0310a7a005a013c031001605bc00b8027008247fcb6f88e5006610d429b8fb900520112020c02700621ee400b83390426150c0d54027804e5d7c18f40278062002c0b787b90042005c2a4803300820da402381cf2a3e04dc4b281d3044e1914304804900ba0d74244802711ca5d4421d4049801605bc018802103ea0f92023c03106d2005c6fe802e8083002c0b787b907da010419c8816808300c400b800b02de0d7c2a480330042073ca8f813712ca074c11386450c12009c21d975111ca10d410580298082012c0f940278062002c0b79675064e1ff2005c0310016009c01795930059009e31c8026801718e400b8785009200bc00181c906d2185402685c5305e237401481030216233446887d1063e47e445085b12a52002ca6f8047006501363868723043e0c7a024c061002d011e1b481432b01010e22d852b0b9223ba01ec05b02d900e6000806d002e00c402d816d00f201bc28f8019040600ca014c16f07d20fe401781c9000618fc86b8368801b01bc03e400b83121714005800d048615f40844017805205bc00b802f004f02a40018368802f005c014816f007214e4096802c802f005c014816f025e0004036801f004a00cc037816d00fe01f40c18103063e147c01e8027224a170c22d88cd08c622a46cb9563038a071c2589250807312fc00b812f000201b40998043063e1c8c02f81d502da00e4395805500a604ac8a182f501ad010e014816f0a72184c32088cf2506233400b84af0006085c1b4814329aa084408180cb02d900a67ad80190bae48e4310802d0c925d7c032831e802f01cc014801700ca0c7cbaf8035adc200b200bc0350066005c02e807302de170cb9e88d111424e7201ac029002e0174039807100d6019c0b7831f08721b0c087402980865b7c00180432dbe00a41218369004200d40b78627002e06bc0f5802f097e55e4c2392d908ee0232021c0431eb605ba021c073006614cc027402980e6005c02e804300520da40b785c31ee2553a021c02900e6005c02e86c51eb60194035837300664f3c0389359294a56b445a81890ea20a3a01ac051009a00d2014c051009a00840148035839e016c1d840298006175c039801700ba1b1401783eb2472188402183390c920d6c03190e0800700d400181cf02de1d040348029067d000e018800302dd00d60b78905005d00a61fc805b0459000e3a0800303ae01b40408029008e09d4482802f00b6055ca0e803d000a01245f2803f28b100a62e3803323362364c0f81d70c721d04040800300da070c0198613010a16648c9807100fa171c8cd88d11142233443892f10052062401083e907d6061401787852a4e016cb0096b526c60d349f5805d0ea21aec2da880310ba00d4011825104c20ad449d82b1065e033a01ac06d01620b0c06f82b904c2055c7194023873e00d4011408180421d0400185c70386021402a806f00ae00cc2cc919b0c26464c4688071114202041f483eb005e016c1cf81bb26c6507402e8035806a539a040c5c7000601bc01992a7233501fe033805f000901f60bb838480f305d41c2403d807a0e12039c09f070901be079838480db0d9c1c2406b8aae0e12033c54b070901962a8838480c705ac1c2405f82520e1202dc125070901661b8838480af03a41c2405581de0e12028c0870709013604983848093000c2bd40478006130a022c47308a1010e23986d2807f1104186403d8aaa0c3201dc6c7061900de04c830c806b11a418640339b420d42018cd63069100be748833c805b370c199402586c202144ae4021842a0d1a00fc365010a258200ed2fb11a24bb445088cd10e231340e486150fda0e2c0c78385020a1f9200dc30d23d20e1200cc30d0ab20e1200bc09d070900563be91a32e065832009d3ed0ea2206a007c553061900369e781530fa61e14042816f01520cf40a1919d119a47e4006800f2c9a1f42007d3cf02a61f4c0b780850152467446888a1119a0cf42df80030e1a003c9b1805d0e4611d418f88c10709003e0428347068900369e781530fa605bc042919d11a222841a385bf00061dbc3b6936300ba0f3c127836309ae250a005c08507d2000ca0f943b0ede1db40058347030e0d14100400b8eda1dbc001801b030e4cb41004009810a2d1cbdb8b02800b05c41c24003800a000c0a38009017a000400581e48013000c00282db001200040058017070200343c28148801b) (ReplayFast.packedGroup 3 0x1c00288e50b8201c4000802100b200440ec9295005e00f402d800d00aa015c0e980790066005c01140118012001447280710002188400680331e3e006a006c06b0019002600288e500e2002c016862d000e01dc1bc8009152e0da2004c565000e070ca5e928b10421fd42199271121611649f586bb0111001603880010042001c0098033002a01b4035806f240200f400284c3005e002408180110e1e0da412c8242802b173c30e807100ee01d4007803f00ba4b3c191803b0986525407b4013801600b400385cd0026009c8ff801900ca070c00a4009801600b4003802f00125c0c132402786d2002c0168a97000d))) (q (ReplayFast.packedGroup 2 0x224440a85df01b24ef439a84d0801300141bc8f54800b0004a41800680030014000802e800b002c016800511ca001c008956f06d100060388001001200441b4806d001a00cc003800511ca064c0108039007a016c02e805500ae074c78f802280230024003801100ba01ec1bc80191ea90046005802d0012) (q (ReplayFast.packedGroup 1 0x4003816f015200bc00f802503ae0072000c0050016000401680070012147c00c800f005600cc18f948128de12bc3898a411042208c413945d06d2) (ReplayFast.packedGroup 0 0x800306d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38370 : (runProg 6 (evenMask 217) (s38370,get4 s38370 0) p38370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h28 h29 h30 h56 h60 h64 h78 h80 h87 h91 h93 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38370 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,Z7426,(R u1 Z3 1)⟩,⟨(R u45 Z625 45),Z4571,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5599 u29 29) u93 93),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2322 109),(R (R Z6921 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z165,Z3618,(R Z7578 u28 28),Z165⟩,⟨Z1001,Z4863,Z1001,Z1001⟩,⟨Z1856,Z5972,Z1856,Z1856⟩,⟨(R u49 Z2529 49),(R Z7033 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3859,(R (R Z7696 u28 28) u64 64),(R Z299 u78 78)⟩,⟨Z1137,(R Z5060 u78 78),Z1137,Z1137⟩,⟨Z2017,(R Z6456 u28 28),Z2017,Z2017⟩,⟨Z2770,(R Z7255 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z440 65),(R Z4188 u78 78),(R Z7841 u64 64),(R u65 Z440 65)⟩,⟨(R Z1304 u91 91),(R (R Z5211 u29 29) u93 93),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2197,(R (R (R Z6769 u16 16) u28 28) u80 80),Z2197,Z2197⟩,⟨(R u45 Z3117 45),(R (R (R Z7344 u16 16) u30 30) u80 80),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3432,(R Z7453 u30 30),(R u65 Z32 65)⟩,⟨Z750,(R (R Z4740 u29 29) u93 93),Z750,Z750⟩,⟨(R Z1674 u80 80),Z5626,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6939,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z186,Z3672,(R Z7602 u30 30),Z186⟩,⟨Z1030,(R Z4913 u78 78),Z1030,Z1030⟩,⟨Z1884,(R (R Z6170 u16 16) u80 80),Z1884,Z1884⟩,⟨(R u49 Z2578 49),(R Z7086 u30 30),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u87 Z332 87),(R Z3978 u78 78),(R Z7746 u28 28),(R u87 Z332 87)⟩,⟨(R u87 Z1180 87),(R Z5083 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2050,(R (R Z6534 u28 28) u30 30),Z2050,Z2050⟩,⟨(R u87 Z2832 87),(R (R Z7294 u16 16) u80 80),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z488,Z4292,Z488,Z488⟩,⟨Z1341,(R (R Z5267 u29 29) u93 93),Z1341,Z1341⟩,⟨(R u107 Z2229 107),(R Z6797 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z3198 126),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,(R Z7485 u64 64),(R u65 Z65 65)⟩,⟨Z883,Z4769,Z883,Z883⟩,⟨Z1768,(R (R Z5725 u29 29) u93 93),Z1768,Z1768⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6972 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z231 65),Z3719,(R (R Z7643 u28 28) u30 30),(R u65 Z231 65)⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R Z4955 u29 29) u93 93),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1950,(R (R Z6250 u16 16) u80 80),Z1950,Z1950⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z357,Z4060,(R Z7772 u30 30),Z357⟩,⟨(R u87 Z1196 87),(R (R (R Z5141 u29 29) u78 78) u93 93),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2067,(R Z6590 u30 30),Z2067,Z2067⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R (R Z7310 u16 16) u28 28) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4514 u29 29) u93 93),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1359,(R (R Z5341 u29 29) u93 93),Z1359,Z1359⟩,⟨(R u43 Z2246 43),(R (R Z6847 u28 28) u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3237 u59 59),(R (R (R Z7382 u16 16) u64 64) u80 80),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3525,(R Z7535 u30 30),(R u65 Z117 65)⟩,⟨Z933,(R (R Z4827 u29 29) u93 93),Z933,Z933⟩,⟨(R u43 Z1802 43),Z5762,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2512 113),(R Z6998 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z270,Z3813,Z7662,Z270⟩,⟨(R Z1121 u30 30),(R (R Z5006 u29 29) u93 93),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1982,Z6302,Z1982,Z1982⟩,⟨(R u113 Z2713 113),(R Z7217 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z386,(R (R (R Z4147 u29 29) u78 78) u93 93),(R Z7792 u30 30),Z386⟩,⟨(R Z1222 u23 23),(R Z5166 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R Z2100 u120 120),Z6719,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u126 Z2979 126),(R (R Z7328 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4550 u29 29) u93 93),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u126 Z1558 126),Z5381,(R u126 Z1558 126),(R u126 Z1558 126)⟩,⟨(R u45 Z2301 45),(R (R Z6885 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3321,(R Z7401 u28 28),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,(R Z7433 u64 64),(R u65 Z20 65)⟩,⟨(R (R Z665 u78 78) u93 93),Z4587,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1652,(R (R Z5603 u29 29) u93 93),Z1652,Z1652⟩,⟨(R u109 Z2326 109),(R (R Z6925 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z173,Z3633,(R (R Z7588 u28 28) u30 30),Z173⟩,⟨Z1016,Z4870,Z1016,Z1016⟩,⟨Z1863,(R Z5994 u30 30),Z1863,Z1863⟩,⟨(R u113 Z2549 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z305,Z3863,Z7706,Z305⟩,⟨Z1141,(R Z5065 u78 78),Z1141,Z1141⟩,⟨Z2022,Z6470,Z2022,Z2022⟩,⟨(R u126 Z2780 126),(R Z7260 u30 30),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z459,(R (R Z4212 u29 29) u93 93),(R Z7850 u64 64),Z459⟩,⟨Z1315,Z5217,Z1315,Z1315⟩,⟨Z2204,(R (R Z6775 u16 16) u80 80),Z2204,Z2204⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7349 u16 16) u80 80),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3437,(R Z7457 u30 30),(R u1 Z37 1)⟩,⟨(R Z773 u80 80),Z4744,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5646,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6950 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z190,Z3680,Z7614,Z190⟩,⟨Z1034,(R Z4920 u78 78),Z1034,Z1034⟩,⟨Z1888,(R Z6198 u30 30),Z1888,Z1888⟩,⟨(R u113 Z2602 113),(R (R Z7136 u28 28) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4007 u29 29) u93 93),(R Z7757 u28 28),(R u87 Z336 87)⟩,⟨(R u87 Z1184 87),(R Z5096 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2054,(R Z6550 u28 28),Z2054,Z2054⟩,⟨(R u56 Z2843 56),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z500,(R (R Z4328 u29 29) u93 93),Z500,Z500⟩,⟨Z1346,Z5271,Z1346,Z1346⟩,⟨(R u107 Z2234 107),(R Z6805 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3203 126),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,(R Z7503 u30 30),(R u65 Z69 65)⟩,⟨Z906,Z4776,Z906,Z906⟩,⟨Z1772,(R (R Z5732 u29 29) u93 93),Z1772,Z1772⟩,⟨(R Z2483 u80 80),Z6977,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,(R Z7648 u28 28),(R u65 Z239 65)⟩,⟨Z1095,Z4965,Z1095,Z1095⟩,⟨Z1962,(R (R (R Z6258 u16 16) u30 30) u80 80),Z1962,Z1962⟩,⟨Z2670,(R (R Z7184 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z365,Z4084,(R Z7777 u30 30),Z365⟩,⟨(R u87 Z1200 87),(R Z5148 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2077,Z6610,Z2077,Z2077⟩,⟨(R u113 Z2928 113),(R (R Z7315 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4520 u29 29) u93 93),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),Z5347,(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6852 u30 30),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3258,(R (R Z7386 u16 16) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3555,(R Z7556 u64 64),(R u65 Z127 65)⟩,⟨(R u87 Z968 87),Z4833,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1819 107),Z5769,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2516 113),(R Z7002 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z276,Z3823,Z7673,Z276⟩,⟨Z1125,Z5013,Z1125,Z1125⟩,⟨Z1987,(R Z6314 u30 30),Z1987,Z1987⟩,⟨(R u113 Z2720 113),(R Z7228 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z395,(R Z4151 u78 78),Z7803,Z395⟩,⟨(R u87 Z1232 87),(R Z5177 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6730 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2992,(R (R Z7332 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z599,Z4554,Z599,Z599⟩,⟨Z1572,(R (R Z5432 u29 29) u93 93),Z1572,Z1572⟩,⟨(R u45 Z2309 45),Z6902,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3325,Z7408,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3392,Z7440,(R u65 Z24 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z4620,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1658,Z5610,Z1658,Z1658⟩,⟨(R u45 Z2330 45),(R (R Z6930 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z177,Z3641,(R Z7594 u28 28),Z177⟩,⟨Z1020,Z4878,Z1020,Z1020⟩,⟨Z1873,Z6058,Z1873,Z1873⟩,⟨(R u113 Z2553 113),(R (R Z7057 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3875,(R Z7729 u64 64),(R Z321 u23 23)⟩,⟨Z1145,(R Z5072 u78 78),Z1145,Z1145⟩,⟨Z2035,(R Z6490 u64 64),Z2035,Z2035⟩,⟨(R u56 Z2793 56),(R (R Z7264 u30 30) u64 64),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z471,Z4216,Z471,Z471⟩,⟨(R (R Z1333 u28 28) u30 30),Z5238,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u43 Z2212 43),Z6781,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z3186 126),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3454,Z7462,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4755 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5711 u29 29) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6960,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z194,Z3688,Z7628,Z194⟩,⟨Z1038,Z4928,Z1038,Z1038⟩,⟨(R u45 Z1905 45),(R (R Z6236 u16 16) u80 80),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2613 113),(R Z7141 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z343 87),Z4020,(R Z7761 u28 28),(R u87 Z343 87)⟩,⟨(R u87 Z1188 87),(R Z5119 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u56 Z2059 56),(R Z6564 u28 28),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2850 56),(R (R Z7302 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4428 u29 29) u93 93),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1350,Z5284,Z1350,Z1350⟩,⟨(R u107 Z2238 107),Z6824,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3207 126),(R (R Z7371 u16 16) u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨Z88,Z3498,Z7516,Z88⟩,⟨Z921,(R (R Z4788 u29 29) u93 93),Z921,Z921⟩,⟨Z1779,(R (R Z5742 u29 29) u93 93),Z1779,Z1779⟩,⟨(R u49 Z2495 49),(R Z6982 u28 28),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z256,Z3760,(R Z7653 u30 30),Z256⟩,⟨Z1101,Z4983,Z1101,Z1101⟩,⟨Z1967,(R (R Z6276 u16 16) u80 80),Z1967,Z1967⟩,⟨(R Z2678 u124 124),Z7189,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4122 u78 78),(R Z7783 u30 30),(R Z374 u16 16)⟩,⟨(R u56 Z1214 56),(R Z5152 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2084,Z6666,Z2084,Z2084⟩,⟨Z2946,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4528 u29 29) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1456,(R (R Z5366 u29 29) u93 93),Z1456,Z1456⟩,⟨(R u107 Z2270 107),Z6858,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3263,(R (R (R Z7391 u16 16) u64 64) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z141,Z3572,(R Z7563 u64 64),Z141⟩,⟨(R Z986 u91 91),(R (R Z4851 u29 29) u93 93),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1833,Z5782,Z1833,Z1833⟩,⟨(R u113 Z2520 113),(R Z7006 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z286,Z3829,Z7683,Z286⟩,⟨Z1129,Z5020,Z1129,Z1129⟩,⟨Z1991,(R Z6346 u64 64),Z1991,Z1991⟩,⟨Z2734,(R Z7237 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z402,(R Z4158 u78 78),(R Z7817 u64 64),Z402⟩,⟨Z1239,Z5195,Z1239,Z1239⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6748 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3047 u91 91) u124 124),(R (R Z7336 u16 16) u80 80),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4560,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u27 Z1591 27),(R (R Z5455 u29 29) u93 93),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 Z2313 109),(R Z6908 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3335,(R Z7413 u28 28),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3399,(R Z7448 u28 28),(R u65 Z28 65)⟩,⟨(R Z746 u16 16),(R Z4733 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1666,Z5617,Z1666,Z1666⟩,⟨(R u45 Z2336 45),Z6935,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z182,Z3654,(R Z7598 u30 30),Z182⟩,⟨Z1026,(R Z4908 u78 78),Z1026,Z1026⟩,⟨Z1879,Z6094,Z1879,Z1879⟩,⟨(R u113 Z2557 113),(R (R Z7064 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z328,Z3883,(R (R Z7739 u28 28) u30 30),Z328⟩,⟨(R u87 Z1176 87),(R Z5079 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2046,(R Z6498 u30 30),Z2046,Z2046⟩,⟨(R u87 Z2828 87),(R Z7286 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z478,(R (R Z4270 u29 29) u93 93),Z478,Z478⟩,⟨Z1337,(R (R Z5260 u29 29) u93 93),Z1337,Z1337⟩,⟨(R (R u43 Z2225 43) u59 59),Z6790,(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨(R u126 Z3193 126),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,Z7479,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4760 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1744,(R (R Z5718 u29 29) u93 93),Z1744,Z1744⟩,⟨Z2435,Z6964,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z221 65),Z3712,(R Z7633 u28 28),(R u65 Z221 65)⟩,⟨(R (R Z1063 u23 23) u29 29),Z4943,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨(R u109 Z1930 109),(R (R Z6244 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2626,(R (R Z7174 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z348,Z4048,(R (R Z7765 u28 28) u64 64),Z348⟩,⟨(R u87 Z1192 87),(R Z5126 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u56 Z2063 56),(R Z6580 u30 30),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2859 56),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z511 u78 78),Z4466,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1354,Z5293,Z1354,Z1354⟩,⟨Z2242,(R (R Z6839 u28 28) u30 30),Z2242,Z2242⟩,⟨Z3211,(R (R Z7377 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3517,(R (R Z7530 u28 28) u64 64),(R u1 Z100 1)⟩,⟨Z926,Z4798,Z926,Z926⟩,⟨Z1784,Z5755,Z1784,Z1784⟩,⟨(R u113 Z2508 113),(R (R Z6992 u28 28) u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z262,Z3764,(R Z7657 u30 30),Z262⟩,⟨Z1108,(R (R Z5002 u29 29) u93 93),Z1108,Z1108⟩,⟨Z1975,(R (R Z6288 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u49 Z2688 49),Z7198,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z380,(R Z4128 u78 78),(R Z7788 u30 30),Z380⟩,⟨Z1218,(R Z5159 u78 78),Z1218,Z1218⟩,⟨Z2093,Z6694,Z2093,Z2093⟩,⟨(R u60 Z2961 60),(R (R (R Z7323 u16 16) u30 30) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z567,(R (R Z4534 u29 29) u93 93),Z567,Z567⟩,⟨(R (R Z1463 u91 91) u124 124),Z5373,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u107 Z2277 107),Z6874,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 Z3306 126),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨Z160,Z3614,Z7571,Z160⟩,⟨Z993,(R (R Z4858 u29 29) u93 93),Z993,Z993⟩,⟨Z1847,Z5818,Z1847,Z1847⟩,⟨(R u49 Z2525 49),(R Z7021 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3847,(R (R Z7688 u28 28) u30 30),(R Z295 u78 78)⟩,⟨Z1133,Z5028,Z1133,Z1133⟩,⟨Z1995,(R Z6366 u30 30),Z1995,Z1995⟩,⟨(R u56 Z2750 56),(R Z7250 u28 28),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z406,(R Z4168 u78 78),(R Z7826 u64 64),Z406⟩,⟨Z1254,Z5200,Z1254,Z1254⟩,⟨Z2177,(R (R Z6764 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u60 (R (R Z3076 u28 28) u59 59) 60),(R (R Z7340 u16 16) u80 80),(R u60 (R (R Z3076 u28 28) u59 59) 60),(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩⟩,⟨⟨(R Z616 u80 80),Z4566,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u87 Z1618 87),(R (R Z5459 u29 29) u93 93),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2317 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3352,Z7421,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,Z7429,(R u1 Z4 1)⟩,⟨(R u45 Z627 45),Z4572,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5600 u29 29) u93 93),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2323 109),(R (R (R Z6922 u16 16) u28 28) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z166,Z3619,(R Z7579 u30 30),Z166⟩,⟨Z1002,Z4867,Z1002,Z1002⟩,⟨Z1858,Z5976,Z1858,Z1858⟩,⟨(R u49 Z2530 49),(R Z7035 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z3860,(R Z7700 u30 30),Z300⟩,⟨Z1138,(R (R (R Z5062 u29 29) u78 78) u93 93),Z1138,Z1138⟩,⟨Z2018,(R Z6458 u30 30),Z2018,Z2018⟩,⟨(R u126 Z2777 126),(R (R Z7256 u28 28) u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4190,(R Z7845 u64 64),(R u65 Z446 65)⟩,⟨(R Z1305 u93 93),Z5213,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2201,(R (R (R Z6770 u16 16) u30 30) u80 80),Z2201,Z2201⟩,⟨(R u45 Z3119 45),(R (R Z7345 u16 16) u80 80),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3433,(R Z7454 u30 30),(R u65 Z34 65)⟩,⟨Z761,Z4741,Z761,Z761⟩,⟨(R Z1675 u80 80),Z5631,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u109 Z2360 109),Z6942,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z187,Z3674,(R Z7603 u30 30),Z187⟩,⟨Z1031,(R Z4914 u78 78),Z1031,Z1031⟩,⟨Z1885,(R (R Z6172 u16 16) u80 80),Z1885,Z1885⟩,⟨(R u49 Z2579 49),(R Z7098 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z333,(R Z3980 u78 78),(R Z7752 u28 28),Z333⟩,⟨(R u87 Z1181 87),(R Z5087 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2051,(R Z6538 u28 28),Z2051,Z2051⟩,⟨(R u87 Z2833 87),(R (R Z7295 u16 16) u80 80),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z489,Z4294,Z489,Z489⟩,⟨Z1342,Z5268,Z1342,Z1342⟩,⟨(R u107 Z2230 107),Z6801,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3199 126),(R (R (R Z7363 u16 16) u30 30) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,(R Z7488 u64 64),(R u65 Z66 65)⟩,⟨Z894,(R (R Z4773 u29 29) u93 93),Z894,Z894⟩,⟨Z1769,(R (R Z5726 u29 29) u93 93),Z1769,Z1769⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6973 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3721,(R Z7644 u28 28),(R u65 Z232 65)⟩,⟨(R u87 Z1071 87),Z4958,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1955,(R (R (R Z6253 u16 16) u28 28) u80 80),Z1955,Z1955⟩,⟨(R u56 Z2647 56),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z359,(R (R Z4078 u29 29) u93 93),(R Z7773 u30 30),Z359⟩,⟨(R u87 Z1197 87),(R (R (R Z5142 u29 29) u78 78) u93 93),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u56 Z2068 56),(R Z6592 u30 30),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2893,(R (R (R Z7311 u16 16) u30 30) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z4515 u29 29) u93 93),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1371 27),Z5343,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u43 Z2247 43),(R Z6849 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3242,(R (R Z7383 u16 16) u80 80),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3528,(R Z7536 u30 30),(R u65 Z118 65)⟩,⟨Z934,Z4828,Z934,Z934⟩,⟨Z1807,Z5763,Z1807,Z1807⟩,⟨(R u113 Z2513 113),(R Z6999 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z271,Z3817,(R Z7666 u64 64),Z271⟩,⟨Z1122,(R (R Z5007 u29 29) u93 93),Z1122,Z1122⟩,⟨Z1984,Z6304,Z1984,Z1984⟩,⟨(R u113 Z2714 113),(R Z7218 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z389,(R (R (R Z4148 u29 29) u78 78) u93 93),(R (R Z7793 u30 30) u64 64),Z389⟩,⟨(R u87 Z1228 87),(R Z5167 u78 78),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R Z2101 u120 120),(R Z6722 u30 30),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u126 Z2989 126),(R (R Z7329 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4551 u29 29) u93 93),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u126 Z1560 126),Z5384,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u45 Z2305 45),(R Z6892 u30 30),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3322,(R Z7402 u30 30),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,(R Z7434 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z692 u16 16) u30 30),Z4588,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1653,(R (R Z5607 u29 29) u93 93),Z1653,Z1653⟩,⟨(R u109 Z2327 109),(R (R Z6926 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z174,Z3635,(R Z7589 u28 28),Z174⟩,⟨Z1017,Z4871,Z1017,Z1017⟩,⟨Z1864,Z6034,Z1864,Z1864⟩,⟨(R u113 Z2550 113),(R (R Z7054 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z309,Z3864,(R Z7711 u64 64),Z309⟩,⟨Z1142,(R Z5066 u78 78),Z1142,Z1142⟩,⟨Z2026,Z6474,Z2026,Z2026⟩,⟨(R Z2783 u120 120),(R Z7261 u30 30),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z460,Z4213,(R Z7851 u64 64),Z460⟩,⟨Z1316,Z5221,Z1316,Z1316⟩,⟨Z2205,(R (R Z6777 u16 16) u80 80),Z2205,Z2205⟩,⟨(R u109 Z3143 109),(R (R Z7351 u16 16) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3439,(R Z7458 u30 30),(R u1 Z38 1)⟩,⟨(R Z774 u80 80),Z4745,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5708 u29 29) u93 93),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6954,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z191,Z3683,(R Z7617 u64 64),Z191⟩,⟨Z1035,Z4922,Z1035,Z1035⟩,⟨Z1889,Z6206,Z1889,Z1889⟩,⟨(R u113 Z2603 113),(R Z7138 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4008 u29 29) u93 93),(R (R Z7758 u28 28) u64 64),(R u87 Z340 87)⟩,⟨(R u87 Z1185 87),(R (R (R Z5116 u29 29) u78 78) u93 93),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u56 Z2055 56),(R Z6552 u28 28),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2844 56),(R (R Z7299 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z501,Z4350,Z501,Z501⟩,⟨Z1347,Z5272,Z1347,Z1347⟩,⟨(R u107 Z2235 107),(R Z6809 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3204 126),(R (R (R Z7367 u16 16) u30 30) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,Z7507,(R u65 Z70 65)⟩,⟨Z907,Z4777,Z907,Z907⟩,⟨Z1774,(R (R Z5733 u29 29) u93 93),Z1774,Z1774⟩,⟨(R Z2484 u80 80),Z6978,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z247,Z3756,(R Z7650 u28 28),Z247⟩,⟨Z1096,(R (R Z4980 u29 29) u93 93),Z1096,Z1096⟩,⟨Z1964,(R (R (R Z6260 u16 16) u30 30) u80 80),Z1964,Z1964⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7185 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z366,Z4104,(R Z7779 u30 30),Z366⟩,⟨Z1201,(R Z5149 u78 78),Z1201,Z1201⟩,⟨Z2079,Z6638,Z2079,Z2079⟩,⟨(R u113 Z2934 113),(R (R Z7316 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z4522 u29 29) u93 93),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1450,(R (R Z5363 u29 29) u93 93),Z1450,Z1450⟩,⟨(R u43 Z2251 43),(R Z6853 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3260,(R (R (R Z7387 u16 16) u64 64) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3557,Z7557,(R u65 Z128 65)⟩,⟨(R u87 Z969 87),Z4837,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1827 107),Z5773,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2517 113),(R Z7003 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z277,Z3826,(R Z7677 u64 64),Z277⟩,⟨Z1126,Z5014,Z1126,Z1126⟩,⟨Z1988,(R Z6316 u30 30),Z1988,Z1988⟩,⟨(R u113 Z2725 113),(R Z7229 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z398,(R Z4152 u78 78),Z7806,Z398⟩,⟨(R u87 Z1233 87),(R Z5178 u78 78),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6732 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2996 u124 124),(R (R (R Z7333 u16 16) u28 28) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z605,Z4555,Z605,Z605⟩,⟨(R u27 Z1578 27),Z5438,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 Z2310 45),Z6904,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3326,(R Z7410 u64 64),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3394,(R Z7443 u64 64),(R u65 Z25 65)⟩,⟨(R Z696 u30 30),Z4632,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1660,Z5611,Z1660,Z1660⟩,⟨(R u45 Z2331 45),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z178,Z3642,(R Z7595 u28 28),Z178⟩,⟨Z1022,Z4884,Z1022,Z1022⟩,⟨Z1875,(R Z6062 u28 28),Z1875,Z1875⟩,⟨(R u113 Z2554 113),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3880,(R (R Z7734 u28 28) u30 30),(R Z323 u23 23)⟩,⟨Z1146,(R Z5075 u78 78),Z1146,Z1146⟩,⟨Z2038,(R Z6492 u64 64),Z2038,Z2038⟩,⟨(R u56 Z2795 56),(R Z7271 u64 64),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z472,Z4236,Z472,Z472⟩,⟨Z1334,Z5246,Z1334,Z1334⟩,⟨(R u43 Z2214 43),(R Z6784 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z3188 126),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u126 Z3188 126),(R u126 Z3188 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3455,(R Z7467 u64 64),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4757 u29 29) u78 78) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1731,(R (R Z5712 u29 29) u93 93),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6961 u28 28),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3707,(R Z7629 u64 64),(R u1 Z195 1)⟩,⟨Z1040,Z4930,Z1040,Z1040⟩,⟨(R u109 Z1918 109),(R (R Z6238 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2614 113),(R Z7166 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z344,Z4022,(R (R Z7762 u28 28) u64 64),Z344⟩,⟨(R u87 Z1189 87),(R Z5120 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2060,(R Z6570 u30 30),Z2060,Z2060⟩,⟨(R u56 Z2852 56),(R (R Z7303 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z508 u78 78),Z4430,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1351,Z5285,Z1351,Z1351⟩,⟨(R u107 Z2239 107),Z6826,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3208 126),(R (R Z7373 u16 16) u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3500,(R (R Z7522 u28 28) u30 30),(R u1 Z89 1)⟩,⟨Z922,Z4789,Z922,Z922⟩,⟨Z1780,(R (R Z5746 u29 29) u93 93),Z1780,Z1780⟩,⟨(R u49 Z2505 49),(R Z6983 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z257,Z3761,(R Z7654 u30 30),Z257⟩,⟨Z1102,Z4984,Z1102,Z1102⟩,⟨Z1968,(R (R Z6278 u16 16) u80 80),Z1968,Z1968⟩,⟨(R (R Z2679 u120 120) u124 124),Z7190,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4123 u78 78),(R Z7784 u30 30),(R Z377 u16 16)⟩,⟨Z1215,(R Z5156 u78 78),Z1215,Z1215⟩,⟨Z2086,(R Z6672 u64 64),Z2086,Z2086⟩,⟨(R u60 Z2949 60),(R (R Z7320 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4530 u29 29) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1460 u91 91),(R (R Z5367 u29 29) u93 93),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u107 Z2272 107),(R Z6862 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3293 126),(R (R Z7392 u16 16) u80 80),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨Z151,Z3575,(R Z7568 u28 28),Z151⟩,⟨Z989,(R (R Z4852 u29 29) u93 93),Z989,Z989⟩,⟨Z1837,Z5789,Z1837,Z1837⟩,⟨(R u113 Z2521 113),(R Z7007 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z289,Z3830,(R Z7684 u64 64),Z289⟩,⟨Z1130,Z5021,Z1130,Z1130⟩,⟨Z1992,(R Z6348 u64 64),Z1992,Z1992⟩,⟨(R u56 Z2737 56),(R Z7238 u28 28),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4160 u78 78),Z7818,(R Z403 u80 80)⟩,⟨Z1241,(R (R Z5197 u29 29) u93 93),Z1241,Z1241⟩,⟨Z2155,(R Z6754 u28 28),Z2155,Z2155⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z7337 u16 16) u80 80),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4561,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u87 Z1606 87),(R (R Z5456 u29 29) u93 93),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2314 109),Z6913,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3337,(R Z7414 u30 30),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3412,(R Z7449 u28 28),(R u65 Z29 65)⟩,⟨(R Z747 u16 16),Z4735,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1669,Z5619,Z1669,Z1669⟩,⟨(R u45 Z2338 45),(R Z6936 u28 28),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z183,Z3656,(R Z7599 u30 30),Z183⟩,⟨Z1027,(R (R (R Z4910 u29 29) u78 78) u93 93),Z1027,Z1027⟩,⟨Z1880,(R Z6098 u64 64),Z1880,Z1880⟩,⟨(R u113 Z2558 113),(R (R Z7066 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3884,(R (R (R Z7740 u28 28) u30 30) u64 64),(R u87 Z329 87)⟩,⟨(R u87 Z1177 87),(R Z5080 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2047,Z6506,Z2047,Z2047⟩,⟨(R u87 Z2829 87),(R Z7289 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z481,(R (R Z4272 u29 29) u93 93),Z481,Z481⟩,⟨Z1338,(R (R Z5261 u29 29) u93 93),Z1338,Z1338⟩,⟨(R u107 Z2226 107),(R Z6792 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3195 126),(R (R (R Z7359 u16 16) u28 28) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,Z7480,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4761 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1754,(R (R Z5719 u29 29) u93 93),Z1754,Z1754⟩,⟨(R Z2456 u64 64),Z6967,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z225 65),Z3715,(R Z7634 u30 30),(R u65 Z225 65)⟩,⟨(R (R Z1064 u23 23) u29 29),Z4944,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨(R u109 Z1931 109),(R (R Z6245 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2628,(R (R Z7175 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z353,(R Z4050 u78 78),(R (R Z7767 u28 28) u64 64),Z353⟩,⟨(R u87 Z1193 87),(R (R (R Z5138 u29 29) u78 78) u93 93),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2064,(R Z6582 u30 30),Z2064,Z2064⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7307 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z512,Z4467,Z512,Z512⟩,⟨Z1355,Z5297,Z1355,Z1355⟩,⟨(R u43 Z2243 43),(R Z6843 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3232 u59 59) u64 64),(R (R Z7378 u16 16) u80 80),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3519,(R Z7532 u30 30),(R u1 Z104 1)⟩,⟨Z930,(R (R Z4802 u29 29) u93 93),Z930,Z930⟩,⟨(R u43 Z1789 43),Z5756,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2509 113),(R Z6993 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z263,Z3767,(R Z7658 u30 30),Z263⟩,⟨Z1111,(R (R Z5003 u29 29) u93 93),Z1111,Z1111⟩,⟨Z1976,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1976,Z1976⟩,⟨(R u49 Z2694 49),(R Z7201 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z382,(R Z4138 u78 78),(R Z7789 u30 30),Z382⟩,⟨(R u56 Z1219 56),(R Z5160 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2096 u120 120),(R Z6708 u64 64),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u60 Z2962 60),(R (R Z7325 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4535 u29 29) u93 93),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R Z1464 u91 91) u124 124),Z5375,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2297 45),Z6875,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3315 u120 120) u124 124),(R (R (R Z7397 u16 16) u64 64) u80 80),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z161,Z3615,Z7574,Z161⟩,⟨Z995,Z4859,Z995,Z995⟩,⟨Z1849,Z5856,Z1849,Z1849⟩,⟨(R u49 Z2526 49),(R Z7026 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z296,Z3848,(R Z7690 u28 28),Z296⟩,⟨Z1134,Z5042,Z1134,Z1134⟩,⟨Z1996,(R Z6416 u30 30),Z1996,Z1996⟩,⟨(R Z2759 u62 62),(R Z7251 u28 28),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4170 u78 78),(R Z7829 u64 64),(R u1 Z414 1)⟩,⟨(R Z1279 u29 29),Z5201,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2178,(R (R Z6765 u16 16) u80 80),Z2178,Z2178⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R Z7341 u16 16) u80 80),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),Z4568,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1621 u91 91) u93 93),(R (R Z5463 u29 29) u93 93),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u109 Z2319 109),(R (R Z6918 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3357,(R Z7422 u64 64),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3378,Z7430,(R u1 Z18 1)⟩,⟨(R u109 Z657 109),Z4585,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5601 u29 29) u93 93),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2324 109),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z167,Z3620,Z7584,Z167⟩,⟨Z1005,Z4868,Z1005,Z1005⟩,⟨Z1859,Z5984,Z1859,Z1859⟩,⟨(R u49 Z2531 49),(R Z7036 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z302,Z3861,(R Z7703 u30 30),Z302⟩,⟨Z1139,(R Z5063 u78 78),Z1139,Z1139⟩,⟨Z2020,(R Z6460 u30 30),Z2020,Z2020⟩,⟨(R u126 Z2778 126),(R Z7258 u30 30),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4209 u29 29) u93 93),(R Z7847 u64 64),(R u65 Z449 65)⟩,⟨(R (R Z1306 u91 91) u93 93),Z5214,(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨Z2202,(R (R Z6773 u16 16) u80 80),Z2202,Z2202⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z7347 u16 16) u80 80),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3434,(R Z7455 u30 30),Z35⟩,⟨Z764,Z4742,Z764,Z764⟩,⟨(R Z1676 u80 80),Z5633,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6945 u64 64),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z188,Z3675,(R (R Z7604 u30 30) u64 64),Z188⟩,⟨Z1032,(R Z4915 u78 78),Z1032,Z1032⟩,⟨Z1886,Z6186,Z1886,Z1886⟩,⟨(R u49 Z2588 49),(R Z7109 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4005 u29 29) u93 93),(R Z7754 u28 28),(R u87 Z334 87)⟩,⟨(R u87 Z1182 87),(R Z5089 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u56 Z2052 56),(R Z6540 u28 28),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z2834 u120 120),(R (R Z7296 u16 16) u80 80),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z495,Z4320,Z495,Z495⟩,⟨Z1344,Z5269,Z1344,Z1344⟩,⟨(R u107 Z2232 107),Z6802,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3200 126),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,(R Z7492 u30 30),(R u65 Z67 65)⟩,⟨Z896,Z4774,Z896,Z896⟩,⟨Z1770,(R (R Z5727 u29 29) u93 93),Z1770,Z1770⟩,⟨Z2475,Z6974,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z233 65),Z3722,(R Z7646 u28 28),(R u65 Z233 65)⟩,⟨(R u87 Z1072 87),Z4959,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1956,(R (R (R Z6254 u16 16) u28 28) u80 80),Z1956,Z1956⟩,⟨(R u60 Z2648 60),(R (R Z7182 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z360,(R (R Z4080 u29 29) u93 93),(R (R Z7775 u30 30) u64 64),Z360⟩,⟨(R u87 Z1198 87),(R (R (R Z5143 u29 29) u78 78) u93 93),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u56 Z2069 56),(R Z6594 u30 30),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u49 Z2902 49),(R (R Z7313 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4516 u29 29) u93 93),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),Z5344,(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6850 u30 30),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3244,(R (R Z7384 u16 16) u80 80),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3546,(R Z7545 u64 64),(R u65 Z125 65)⟩,⟨Z936,Z4829,Z936,Z936⟩,⟨(R u107 Z1815 107),Z5767,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2514 113),(R (R Z7000 u28 28) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z272,Z3820,Z7669,Z272⟩,⟨Z1123,(R (R Z5011 u29 29) u93 93),Z1123,Z1123⟩,⟨Z1985,(R Z6310 u28 28),Z1985,Z1985⟩,⟨(R u113 Z2718 113),Z7223,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z391,(R Z4149 u78 78),Z7797,Z391⟩,⟨(R u87 Z1229 87),(R Z5171 u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6724,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 Z2990 126),(R (R Z7330 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4552 u29 29) u93 93),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u126 Z1563 126),Z5385,(R u126 Z1563 126),(R u126 Z1563 126)⟩,⟨(R u45 Z2306 45),(R Z6900 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3323,Z7405,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,(R Z7435 u30 30),(R u65 Z22 65)⟩,⟨(R Z693 u16 16),Z4592,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1655,Z5608,Z1655,Z1655⟩,⟨(R u109 Z2328 109),(R (R Z6927 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z175,Z3637,(R Z7592 u28 28),Z175⟩,⟨Z1018,Z4875,Z1018,Z1018⟩,⟨Z1866,(R (R Z6038 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u113 Z2551 113),(R (R Z7055 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z315,Z3866,Z7718,Z315⟩,⟨Z1143,(R Z5067 u78 78),Z1143,Z1143⟩,⟨Z2032,Z6476,Z2032,Z2032⟩,⟨Z2787,(R Z7262 u30 30),Z2787,Z2787⟩⟩,⟨⟨Z466,Z4214,(R Z7852 u64 64),Z466⟩,⟨Z1317,(R (R Z5236 u29 29) u93 93),Z1317,Z1317⟩,⟨Z2206,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2206,Z2206⟩,⟨(R u109 Z3145 109),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,(R Z7459 u30 30),(R u1 Z39 1)⟩,⟨(R Z775 u80 80),(R Z4751 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5709 u29 29) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6958 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z192,Z3684,(R Z7622 u64 64),Z192⟩,⟨Z1036,(R (R Z4926 u29 29) u93 93),Z1036,Z1036⟩,⟨Z1890,Z6218,Z1890,Z1890⟩,⟨(R u113 Z2604 113),(R Z7139 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z341,Z4010,(R Z7759 u28 28),Z341⟩,⟨(R u87 Z1186 87),(R Z5117 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u56 Z2057 56),(R Z6554 u28 28),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2846 56),(R (R Z7300 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z505,Z4352,Z505,Z505⟩,⟨Z1348,Z5276,Z1348,Z1348⟩,⟨(R u107 Z2236 107),(R Z6819 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3205 126),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,(R Z7511 u64 64),(R u65 Z71 65)⟩,⟨Z908,Z4779,Z908,Z908⟩,⟨Z1775,(R (R Z5737 u29 29) u93 93),Z1775,Z1775⟩,⟨(R Z2485 u80 80),Z6980,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z249,Z3758,(R (R Z7651 u28 28) u64 64),Z249⟩,⟨Z1098,Z4981,Z1098,Z1098⟩,⟨Z1965,(R (R Z6266 u16 16) u80 80),Z1965,Z1965⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7186 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z369,Z4120,(R (R Z7781 u30 30) u64 64),Z369⟩,⟨Z1212,(R Z5150 u78 78),Z1212,Z1212⟩,⟨Z2080,Z6646,Z2080,Z2080⟩,⟨(R u113 Z2937 113),(R (R Z7317 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4524 u29 29) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1451,(R (R Z5364 u29 29) u93 93),Z1451,Z1451⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6856,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3261,(R (R Z7388 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3559,Z7558,(R u65 Z130 65)⟩,⟨Z972,(R (R Z4849 u29 29) u93 93),Z972,Z972⟩,⟨(R u107 Z1828 107),Z5774,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2518 113),(R Z7004 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z283,Z3827,Z7678,Z283⟩,⟨Z1127,Z5015,Z1127,Z1127⟩,⟨Z1989,Z6326,Z1989,Z1989⟩,⟨(R u113 Z2726 113),Z7234,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4154 u78 78),(R Z7811 u64 64),(R Z400 u80 80)⟩,⟨(R u87 Z1235 87),(R Z5182 u78 78),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6739 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3037 107),(R (R (R Z7334 u16 16) u30 30) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z607,Z4556,Z607,Z607⟩,⟨(R u27 Z1579 27),Z5442,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 Z2311 45),Z6905,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3327,Z7411,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3395,(R (R Z7444 u28 28) u30 30),(R u65 Z26 65)⟩,⟨(R (R Z697 u16 16) u30 30),Z4676,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1662,Z5612,Z1662,Z1662⟩,⟨(R u45 Z2333 45),Z6933,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z179,Z3652,(R (R Z7596 u28 28) u64 64),Z179⟩,⟨Z1024,(R Z4904 u78 78),Z1024,Z1024⟩,⟨Z1876,(R Z6066 u30 30),Z1876,Z1876⟩,⟨(R u113 Z2555 113),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3881,(R (R Z7736 u28 28) u30 30),(R Z324 u23 23)⟩,⟨Z1147,(R (R (R Z5077 u29 29) u78 78) u93 93),Z1147,Z1147⟩,⟨Z2043,(R Z6494 u28 28),Z2043,Z2043⟩,⟨(R Z2813 u23 23),Z7272,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z475,Z4252,Z475,Z475⟩,⟨Z1335,(R (R Z5258 u29 29) u93 93),Z1335,Z1335⟩,⟨(R u43 Z2216 43),Z6786,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 Z3189 126),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,(R Z7473 u64 64),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4758 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1742,(R (R Z5716 u29 29) u93 93),Z1742,Z1742⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6962 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3708,(R Z7631 u64 64),(R u1 Z200 1)⟩,⟨Z1041,Z4936,Z1041,Z1041⟩,⟨(R u109 Z1924 109),(R (R Z6240 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2616 113),(R Z7169 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z345 87),Z4032,(R Z7763 u28 28),(R u87 Z345 87)⟩,⟨(R u87 Z1190 87),(R Z5121 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u56 Z2061 56),(R Z6574 u30 30),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2853 56),(R (R Z7304 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z509,Z4432,Z509,Z509⟩,⟨Z1352,Z5287,Z1352,Z1352⟩,⟨(R u107 Z2240 107),(R Z6828 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3209 126),(R (R Z7375 u16 16) u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3501,(R Z7526 u28 28),(R u1 Z91 1)⟩,⟨Z923,Z4790,Z923,Z923⟩,⟨Z1781,Z5753,Z1781,Z1781⟩,⟨(R u113 Z2506 113),Z6988,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z258,Z3762,(R Z7655 u30 30),Z258⟩,⟨Z1105,Z4986,Z1105,Z1105⟩,⟨Z1969,(R (R Z6280 u16 16) u80 80),Z1969,Z1969⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7192 u28 28),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4124 u78 78),(R (R Z7786 u30 30) u64 64),(R Z378 u16 16)⟩,⟨(R u56 Z1216 56),(R Z5157 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2088,Z6678,Z2088,Z2088⟩,⟨(R u60 Z2950 60),(R (R Z7321 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4532 u29 29) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R Z5368 u29 29) u93 93),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u107 Z2273 107),Z6869,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3294 126),(R (R Z7393 u16 16) u80 80),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨Z158,Z3578,(R Z7569 u30 30),Z158⟩,⟨Z990,(R (R Z4853 u29 29) u93 93),Z990,Z990⟩,⟨Z1840,Z5791,Z1840,Z1840⟩,⟨Z2522,(R (R Z7008 u30 30) u64 64),Z2522,Z2522⟩⟩,⟨⟨Z292,Z3831,(R Z7686 u64 64),Z292⟩,⟨Z1131,Z5022,Z1131,Z1131⟩,⟨Z1993,Z6356,Z1993,Z1993⟩,⟨(R u56 Z2738 56),(R Z7239 u30 30),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4162 u78 78),(R Z7822 u64 64),(R Z404 u80 80)⟩,⟨Z1244,Z5198,Z1244,Z1244⟩,⟨Z2175,(R Z6755 u30 30),Z2175,Z2175⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R Z7338 u16 16) u80 80),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4562,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u87 Z1607 87),(R (R Z5457 u29 29) u93 93),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2315 109),Z6915,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3339,Z7415,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3417,(R Z7451 u28 28),(R u65 Z30 65)⟩,⟨(R Z748 u16 16),Z4736,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1672 u80 80),Z5620,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u109 Z2356 109),(R Z6937 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z184,Z3660,(R Z7600 u30 30),Z184⟩,⟨Z1028,(R Z4911 u78 78),Z1028,Z1028⟩,⟨Z1881,(R (R Z6106 u16 16) u80 80),Z1881,Z1881⟩,⟨Z2574,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z330,Z3885,(R Z7744 u28 28),Z330⟩,⟨(R u87 Z1178 87),(R Z5081 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2048,Z6510,Z2048,Z2048⟩,⟨Z2830,(R Z7291 u64 64),Z2830,Z2830⟩⟩,⟨⟨Z483,Z4282,Z483,Z483⟩,⟨Z1339,(R (R Z5262 u29 29) u93 93),Z1339,Z1339⟩,⟨(R u107 Z2227 107),Z6794,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 Z3196 126),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,(R Z7482 u64 64),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4763 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,(R (R Z5720 u29 29) u93 93),Z1755,Z1755⟩,⟨(R Z2457 u16 16),Z6969,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z226 65),Z3716,Z7639,(R u65 Z226 65)⟩,⟨(R Z1065 u23 23),Z4946,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1939,(R (R Z6246 u16 16) u80 80),Z1939,Z1939⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7176 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z354,(R Z4052 u78 78),(R (R Z7768 u28 28) u64 64),Z354⟩,⟨(R u87 Z1194 87),(R (R (R Z5139 u29 29) u78 78) u93 93),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u56 Z2065 56),(R Z6586 u30 30),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7308 u16 16) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u43 Z516 43),Z4468,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1356,Z5298,Z1356,Z1356⟩,⟨(R u43 Z2244 43),(R Z6844 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3234 u59 59) u64 64),(R (R Z7379 u16 16) u80 80),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3521,(R Z7533 u30 30),(R u65 Z115 65)⟩,⟨Z931,Z4808,Z931,Z931⟩,⟨(R u43 Z1792 43),Z5760,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2510 113),(R Z6996 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z267,Z3771,(R (R Z7659 u30 30) u64 64),Z267⟩,⟨Z1114,(R (R Z5004 u29 29) u93 93),Z1114,Z1114⟩,⟨Z1979,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1979,Z1979⟩,⟨(R u113 Z2708 113),Z7209,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z383,(R (R (R Z4145 u29 29) u78 78) u93 93),(R (R Z7790 u30 30) u64 64),Z383⟩,⟨(R u56 Z1220 56),(R Z5164 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z2098 u120 120),(R (R Z6715 u16 16) u80 80),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z2971 u62 62),(R (R Z7326 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4536 u29 29) u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1465 u124 124),Z5376,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2299 45),(R Z6877 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3317,Z7399,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z162,Z3616,Z7576,Z162⟩,⟨Z996,Z4860,Z996,Z996⟩,⟨Z1850,(R (R Z5966 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u49 Z2527 49),(R Z7030 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3854,(R Z7693 u28 28),(R Z297 u78 78)⟩,⟨Z1135,(R Z5057 u78 78),Z1135,Z1135⟩,⟨Z2006,Z6450,Z2006,Z2006⟩,⟨(R u126 Z2768 126),(R Z7252 u28 28),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4172 u78 78),(R Z7836 u64 64),(R u65 Z434 65)⟩,⟨(R (R Z1301 u91 91) u93 93),Z5202,(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨Z2179,(R (R Z6766 u16 16) u80 80),Z2179,Z2179⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R (R Z7342 u16 16) u64 64) u80 80),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨Z618,Z4569,Z618,Z618⟩,⟨Z1625,Z5502,Z1625,Z1625⟩,⟨(R u109 Z2320 109),(R (R Z6919 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3359,(R Z7424 u28 28),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3380,Z7432,(R u65 Z19 65)⟩,⟨(R u109 Z659 109),Z4586,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z5602 u29 29) u93 93),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2325 109),(R (R Z6924 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z172,Z3632,(R Z7587 u64 64),Z172⟩,⟨Z1008,Z4869,Z1008,Z1008⟩,⟨Z1862,(R Z5990 u28 28),Z1862,Z1862⟩,⟨(R u49 Z2532 49),(R (R Z7037 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z304,Z3862,(R (R Z7704 u30 30) u64 64),Z304⟩,⟨Z1140,(R Z5064 u78 78),Z1140,Z1140⟩,⟨Z2021,Z6466,Z2021,Z2021⟩,⟨Z2779,(R Z7259 u30 30),Z2779,Z2779⟩⟩,⟨⟨Z455,(R (R Z4210 u29 29) u93 93),(R Z7848 u64 64),Z455⟩,⟨Z1307,Z5215,Z1307,Z1307⟩,⟨Z2203,(R (R Z6774 u16 16) u80 80),Z2203,Z2203⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7348 u16 16) u80 80),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3436,(R Z7456 u30 30),(R u1 Z36 1)⟩,⟨(R Z772 u80 80),Z4743,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1677 u80 80),Z5637,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6947,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z189,Z3677,(R Z7611 u64 64),Z189⟩,⟨Z1033,(R Z4916 u78 78),Z1033,Z1033⟩,⟨Z1887,(R Z6194 u28 28),Z1887,Z1887⟩,⟨(R u49 Z2591 49),(R Z7117 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z335,(R (R Z4006 u29 29) u93 93),(R Z7755 u28 28),Z335⟩,⟨(R u87 Z1183 87),(R (R (R Z5091 u29 29) u78 78) u93 93),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2053,(R Z6542 u28 28),Z2053,Z2053⟩,⟨(R u56 Z2841 56),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z499,(R (R Z4326 u29 29) u93 93),Z499,Z499⟩,⟨Z1345,Z5270,Z1345,Z1345⟩,⟨(R u107 Z2233 107),Z6803,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3202 126),(R (R (R Z7365 u16 16) u30 30) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,(R Z7502 u28 28),(R u65 Z68 65)⟩,⟨Z904,Z4775,Z904,Z904⟩,⟨Z1771,(R (R Z5731 u29 29) u93 93),Z1771,Z1771⟩,⟨Z2482,Z6975,Z2482,Z2482⟩⟩,⟨⟨(R u65 Z237 65),Z3724,(R Z7647 u28 28),(R u65 Z237 65)⟩,⟨(R Z1093 u93 93),Z4961,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1959,(R (R (R Z6256 u16 16) u28 28) u80 80),Z1959,Z1959⟩,⟨Z2664,(R (R Z7183 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z363,Z4082,(R Z7776 u30 30),Z363⟩,⟨(R u87 Z1199 87),(R (R (R Z5147 u29 29) u78 78) u93 93),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2076,(R (R Z6598 u30 30) u64 64),Z2076,Z2076⟩,⟨(R u113 Z2921 113),(R (R Z7314 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4518 u29 29) u93 93),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R u27 Z1384 27) u28 28) u59 59),Z5346,(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R (R u27 Z1384 27) u28 28) u59 59)⟩,⟨(R u43 Z2249 43),(R Z6851 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3246,(R (R Z7385 u16 16) u80 80),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3553,Z7552,(R u65 Z126 65)⟩,⟨(R Z959 u23 23),Z4831,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1818 107),Z5768,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2515 113),(R Z7001 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z273,Z3821,(R Z7672 u64 64),Z273⟩,⟨Z1124,Z5012,Z1124,Z1124⟩,⟨Z1986,(R Z6312 u28 28),Z1986,Z1986⟩,⟨(R u113 Z2719 113),(R Z7226 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z392,(R Z4150 u78 78),Z7798,Z392⟩,⟨(R u87 Z1230 87),(R Z5173 u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6726,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u126 Z2991 126),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z594,Z4553,Z594,Z594⟩,⟨(R (R Z1566 u78 78) u93 93),Z5391,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u45 Z2307 45),(R (R Z6901 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3324,Z7406,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3388,Z7438,(R u65 Z23 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z4604,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1656,Z5609,Z1656,Z1656⟩,⟨Z2329,(R (R Z6928 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z176,Z3639,(R Z7593 u28 28),Z176⟩,⟨Z1019,Z4876,Z1019,Z1019⟩,⟨Z1869,(R (R Z6040 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u113 Z2552 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z318,Z3868,(R Z7726 u64 64),Z318⟩,⟨Z1144,(R Z5068 u78 78),Z1144,Z1144⟩,⟨Z2034,Z6486,Z2034,Z2034⟩,⟨(R u56 Z2790 56),(R Z7263 u30 30),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z470,Z4215,Z470,Z470⟩,⟨Z1327,Z5237,Z1327,Z1327⟩,⟨(R u43 Z2211 43),Z6779,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u126 Z3185 126),(R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,(R (R Z7460 u30 30) u64 64),(R u1 Z40 1)⟩,⟨Z776,(R Z4753 u78 78),Z776,Z776⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5710 u29 29) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6959,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z193,Z3686,(R Z7626 u64 64),Z193⟩,⟨Z1037,Z4927,Z1037,Z1037⟩,⟨(R u45 Z1892 45),(R (R Z6234 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2605 113),(R Z7140 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z342 87),Z4012,(R Z7760 u28 28),(R u87 Z342 87)⟩,⟨(R u87 Z1187 87),(R Z5118 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2058,(R Z6562 u28 28),Z2058,Z2058⟩,⟨(R u56 Z2847 56),(R (R Z7301 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4426 u29 29) u93 93),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1349,Z5280,Z1349,Z1349⟩,⟨(R u107 Z2237 107),(R Z6820 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3206 126),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨Z87,Z3496,(R Z7513 u30 30),Z87⟩,⟨Z920,Z4783,Z920,Z920⟩,⟨Z1778,(R (R Z5738 u29 29) u93 93),Z1778,Z1778⟩,⟨(R Z2486 u80 80),(R Z6981 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z255,Z3759,(R Z7652 u30 30),Z255⟩,⟨Z1099,Z4982,Z1099,Z1099⟩,⟨Z1966,(R (R Z6274 u16 16) u80 80),Z1966,Z1966⟩,⟨(R Z2677 u120 120),(R (R (R Z7187 u16 16) u64 64) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z372,(R Z4121 u78 78),(R Z7782 u30 30),Z372⟩,⟨Z1213,(R Z5151 u78 78),Z1213,Z1213⟩,⟨Z2082,(R Z6652 u64 64),Z2082,Z2082⟩,⟨Z2942,(R (R Z7318 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4526 u29 29) u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1453,(R (R Z5365 u29 29) u93 93),Z1453,Z1453⟩,⟨(R u107 Z2269 107),Z6857,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3262,(R (R Z7389 u16 16) u80 80),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z139,Z3570,(R Z7560 u64 64),Z139⟩,⟨(R u87 Z981 87),(R (R Z4850 u29 29) u93 93),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u107 Z1830 107),Z5778,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2519 113),(R Z7005 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z285,Z3828,(R Z7681 u64 64),Z285⟩,⟨Z1128,Z5016,Z1128,Z1128⟩,⟨Z1990,Z6328,Z1990,Z1990⟩,⟨Z2731,Z7235,Z2731,Z2731⟩⟩,⟨⟨(R Z401 u80 80),(R Z4156 u78 78),(R Z7814 u64 64),(R Z401 u80 80)⟩,⟨Z1238,(R Z5186 u78 78),Z1238,Z1238⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6747 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3042 107),(R (R Z7335 u16 16) u80 80),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z611,Z4558,Z611,Z611⟩,⟨Z1582,(R (R Z5454 u29 29) u93 93),Z1582,Z1582⟩,⟨(R u45 Z2312 45),(R Z6907 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3328,Z7412,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3397,(R Z7445 u28 28),(R u65 Z27 65)⟩,⟨Z724,Z4708,Z724,Z724⟩,⟨Z1664,Z5616,Z1664,Z1664⟩,⟨(R u45 Z2334 45),Z6934,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z181,Z3653,(R Z7597 u30 30),Z181⟩,⟨Z1025,(R Z4906 u78 78),Z1025,Z1025⟩,⟨Z1877,(R Z6068 u30 30),Z1877,Z1877⟩,⟨(R u113 Z2556 113),(R (R Z7062 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3882,(R (R Z7737 u28 28) u30 30),(R Z326 u23 23)⟩,⟨(R u87 Z1175 87),(R Z5078 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2044,(R Z6496 u28 28),Z2044,Z2044⟩,⟨Z2827,Z7278,Z2827,Z2827⟩⟩,⟨⟨Z477,Z4262,Z477,Z477⟩,⟨Z1336,(R (R Z5259 u29 29) u93 93),Z1336,Z1336⟩,⟨(R u43 Z2223 43),Z6788,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z3191 126),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,Z7474,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4759 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1743,(R (R Z5717 u29 29) u93 93),Z1743,Z1743⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6963,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3710,(R Z7632 u64 64),(R u1 Z206 1)⟩,⟨Z1042,(R (R Z4941 u29 29) u93 93),Z1042,Z1042⟩,⟨(R u109 Z1925 109),(R (R Z6242 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2617 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z346 87),Z4046,(R Z7764 u28 28),(R u87 Z346 87)⟩,⟨(R u87 Z1191 87),(R Z5122 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2062,(R Z6578 u30 30),Z2062,Z2062⟩,⟨(R u56 Z2856 56),(R (R Z7305 u16 16) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z510 u78 78),Z4465,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1353,Z5291,Z1353,Z1353⟩,⟨(R u107 Z2241 107),(R Z6829 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3210 126),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3505,(R Z7527 u28 28),(R u1 Z92 1)⟩,⟨Z924,Z4793,Z924,Z924⟩,⟨Z1782,Z5754,Z1782,Z1782⟩,⟨(R u113 Z2507 113),(R Z6991 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z261,Z3763,(R Z7656 u30 30),Z261⟩,⟨Z1107,Z4990,Z1107,Z1107⟩,⟨Z1973,(R (R Z6286 u16 16) u80 80),Z1973,Z1973⟩,⟨Z2681,(R Z7193 u30 30),Z2681,Z2681⟩⟩,⟨⟨(R Z379 u16 16),(R Z4126 u78 78),(R Z7787 u30 30),(R Z379 u16 16)⟩,⟨(R u56 Z1217 56),(R Z5158 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2090,(R Z6688 u64 64),Z2090,Z2090⟩,⟨(R u60 Z2960 60),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z565,(R (R Z4533 u29 29) u93 93),Z565,Z565⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z5372 u29 29) u93 93),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u107 Z2275 107),(R Z6873 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3300,(R (R (R Z7394 u16 16) u64 64) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z159,Z3613,Z7570,Z159⟩,⟨Z992,(R (R Z4854 u29 29) u93 93),Z992,Z992⟩,⟨Z1841,Z5797,Z1841,Z1841⟩,⟨(R u49 Z2524 49),(R Z7015 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3843,(R Z7687 u64 64),(R Z294 u78 78)⟩,⟨Z1132,Z5023,Z1132,Z1132⟩,⟨Z1994,(R Z6364 u28 28),Z1994,Z1994⟩,⟨(R u56 Z2746 56),(R (R Z7248 u28 28) u30 30),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4166 u78 78),Z7823,(R Z405 u80 80)⟩,⟨(R Z1253 u120 120),Z5199,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2176,Z6758,Z2176,Z2176⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R Z7339 u16 16) u80 80),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z615,Z4563,Z615,Z615⟩,⟨Z1608,(R (R Z5458 u29 29) u93 93),Z1608,Z1608⟩,⟨(R u109 Z2316 109),(R Z6916 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3351,Z7419,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3418,(R (R Z7452 u28 28) u64 64),(R u65 Z31 65)⟩,⟨(R Z749 u16 16),Z4738,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1673,Z5624,Z1673,Z1673⟩,⟨(R u109 Z2357 109),Z6938,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z185,Z3671,(R Z7601 u30 30),Z185⟩,⟨Z1029,(R Z4912 u78 78),Z1029,Z1029⟩,⟨Z1882,(R Z6134 u30 30),Z1882,Z1882⟩,⟨(R u49 Z2576 49),(R Z7073 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z331,Z3886,(R Z7745 u28 28),Z331⟩,⟨(R u87 Z1179 87),(R Z5082 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2049,Z6518,Z2049,Z2049⟩,⟨(R u87 Z2831 87),(R (R Z7293 u16 16) u80 80),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z484,Z4286,Z484,Z484⟩,⟨Z1340,(R (R Z5263 u29 29) u93 93),Z1340,Z1340⟩,⟨(R u107 Z2228 107),(R Z6796 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3197 126),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3464,Z7484,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4767 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,(R (R Z5724 u29 29) u93 93),Z1756,Z1756⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6970 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3718,(R Z7642 u64 64),(R u65 Z227 65)⟩,⟨(R Z1067 u29 29),Z4953,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1943,(R (R Z6248 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7177 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z356,Z4056,(R Z7770 u30 30),Z356⟩,⟨(R u87 Z1195 87),(R (R (R Z5140 u29 29) u78 78) u93 93),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u56 Z2066 56),(R Z6588 u30 30),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7309 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4513 u29 29) u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1358,(R (R Z5316 u29 29) u93 93),Z1358,Z1358⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6846 u28 28),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R (R Z3236 u59 59) u64 64),(R (R Z7381 u16 16) u80 80),(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3524,(R Z7534 u30 30),(R u65 Z116 65)⟩,⟨Z932,Z4812,Z932,Z932⟩,⟨(R u43 Z1801 43),Z5761,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2511 113),(R Z6997 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z268,Z3773,Z7661,Z268⟩,⟨(R Z1117 u30 30),(R (R Z5005 u29 29) u93 93),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1981,Z6296,Z1981,Z1981⟩,⟨(R u113 Z2712 113),Z7215,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z385,(R (R (R Z4146 u29 29) u78 78) u93 93),(R Z7791 u30 30),Z385⟩,⟨(R u56 Z1221 56),(R Z5165 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z2099 u120 120),Z6717,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u126 Z2978 126),(R (R Z7327 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4549 u29 29) u93 93),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1556,Z5377,Z1556,Z1556⟩,⟨(R u45 Z2300 45),(R Z6880 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3319,Z7400,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z164,Z3617,(R Z7577 u64 64),Z164⟩,⟨Z999,Z4861,Z999,Z999⟩,⟨Z1853,(R (R Z5968 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u49 Z2528 49),Z7032,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3858,(R Z7695 u28 28),(R Z298 u78 78)⟩,⟨Z1136,(R Z5058 u78 78),Z1136,Z1136⟩,⟨Z2015,(R Z6454 u28 28),Z2015,Z2015⟩,⟨(R u126 Z2769 126),(R Z7253 u28 28),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4186 u78 78),(R Z7839 u64 64),(R u65 Z437 65)⟩,⟨(R (R Z1302 u91 91) u93 93),Z5207,(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨Z2195,(R (R Z6767 u16 16) u80 80),Z2195,Z2195⟩,⟨Z3105,(R (R (R Z7343 u16 16) u28 28) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R u45 Z622 45),Z4570,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z5598 u29 29) u93 93),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2321 109),(R (R Z6920 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3372,(R Z7425 u30 30),Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38370 ok38370)
