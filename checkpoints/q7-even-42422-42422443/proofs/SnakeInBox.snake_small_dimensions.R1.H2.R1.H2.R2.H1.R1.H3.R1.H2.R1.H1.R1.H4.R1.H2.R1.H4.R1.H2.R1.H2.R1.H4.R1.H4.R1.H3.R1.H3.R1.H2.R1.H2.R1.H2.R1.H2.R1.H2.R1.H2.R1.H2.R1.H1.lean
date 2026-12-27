import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s40888 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375437) (lf 155653) (lf 155653)) (node (lf 12416524453) (lf 9297969756748374245422) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 1080990362460094566) (lf 1679437) (lf 1679437)) (node (lf 9224444023323630321834) (lf 8191327228716233981974) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812045835) (lf 3375481) (lf 1812045835) (lf 1812045835)) (node (lf 132503030849681) (lf 8043618184630142189620) (lf 132503030849681) (lf 132503030849681)) (node (lf 14698569923) (lf 91266109374502) (lf 14698569923) (lf 14698569923)) (node (lf 958515) (lf 114359947362364) (lf 958515) (lf 958515))) (node (node (lf 810731505810817156) (lf 1080962875541815348) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651925158) (lf 8412697182392592056374) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 140753059471464) (lf 121510733373595) (lf 121510733373595)) (node (lf 1040507) (lf 8560118009296671146032) (lf 1040507) (lf 1040507))) (node (node (lf 157231907782670) (lf 1035945568885194757) (lf 157231907782670) (lf 157231907782670)) (node (lf 8338874188302428700867) (lf 8486484170782192386124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 8560262105793049591822) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260685) (lf 122060556189790) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3408215) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 837765196256067630) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 78071969841166) (lf 130306155323533) (lf 130306155323533)) (node (lf 2072813) (lf 140747823611930) (lf 2072813) (lf 2072813))) (node (node (lf 1187981) (lf 3359103) (lf 1187981) (lf 1187981)) (node (lf 12282388643) (lf 8855401024664405458996) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 124809335210040) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056419) (lf 140750643003460) (lf 2056419) (lf 2056419))) (node (node (lf 1677910037) (lf 1026920779524898870) (lf 1677910037) (lf 1677910037)) (node (lf 101717040857256) (lf 9372026953419035902006) (lf 101717040857256) (lf 101717040857256)) (node (lf 8523604059) (lf 1153012773467504652) (lf 8523604059) (lf 8523604059)) (node (lf 1153060609606975724) (lf 972878680487854136) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10773132748219717271556) (lf 119855828107354) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12027664485213765386246) (lf 9372026965513663807564) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66528037642343) (lf 120957017686036) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522847) (lf 990910678565584966) (lf 3522847) (lf 3522847)))) (node (node (node (lf 122887) (lf 3490145) (lf 122887) (lf 122887)) (node (lf 26941189316623) (lf 8412697177994545545262) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966939847) (lf 1022424877619511318) (lf 14966939847) (lf 14966939847)) (node (lf 2089199) (lf 972867690203643940) (lf 2089199) (lf 2089199))) (node (node (lf 5435957261) (lf 918829990421299246) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740181) (lf 1035926878395613236) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068439) (lf 17180680252) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852564533) (lf 1044957170078908510) (lf 7852564533) (lf 7852564533))) (node (node (lf 7969822190145161576596) (lf 981886982274367546) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126004372998013082) (lf 963872582892437562) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 193520355442768) (lf 1153003977508569102) (lf 193520355442768) (lf 193520355442768)) (node (lf 140204310388927) (lf 1153043562746331192) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88858040197222780681601030) (lf 126451891093509) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028807) (lf 1035945570093285462) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110461640) (lf 990876590483390486) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3391797) (lf 999920078051590232) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1187975) (lf 3391851) (lf 1187975) (lf 1187975)) (node (lf 7010555477762724118670) (lf 9372026949020989390894) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7583965201) (lf 16845881504) (lf 7583965201) (lf 7583965201)) (node (lf 132507057856721) (lf 972874287273410608) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3422773267) (lf 95666572296238) (lf 3422773267) (lf 3422773267)) (node (lf 11437512780695877238806) (lf 9297996782744185028662) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311374549144) (lf 1022435875957178438) (lf 119311374549144) (lf 119311374549144)) (node (lf 7986667575) (lf 7231952430489609371686) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094669) (lf 963882479503720524) (lf 10403094669) (lf 10403094669)) (node (lf 139650796011694) (lf 9298194943326812946490) (lf 139650796011694) (lf 139650796011694)) (node (lf 107598678076773038304280644) (lf 1153012773601722382) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195139) (lf 140751984590908) (lf 3195139) (lf 3195139))) (node (node (lf 8486322024707295297670) (lf 1144046255808168048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638143177) (lf 9371981937213971415130) (lf 15638143177) (lf 15638143177)) (node (lf 614443) (lf 1153018271696814102) (lf 614443) (lf 614443)) (lf 3244349)))) (node (node (node (node (lf 286739) (lf 3490125) (lf 286739) (lf 286739)) (node (lf 15637881001) (lf 8043600166933097791534) (lf 15637881001) (lf 15637881001)) (node (lf 12248998395249496195084) (lf 1144040757646000230) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584194637) (lf 1153043560464629782) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476787339) (lf 3473785) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 837768494790950964) (lf 1466419) (lf 1466419)) (node (lf 5973254165) (lf 140752723427366) (lf 5973254165) (lf 5973254165)) (node (lf 811091) (lf 17181179964) (lf 811091) (lf 811091))) (node (node (lf 5838659603) (lf 1135006070465789957) (lf 5838659603) (lf 5838659603)) (node (lf 9076653868811560468630) (lf 9298140897932261146678) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 990873291277369356) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089211) (lf 140750240481328) (lf 2089211) (lf 2089211))) (node (node (lf 157236471185422) (lf 117655797940229) (lf 157236471185422) (lf 157236471185422)) (node (lf 6778626117) (lf 9371927886321861476428) (lf 6778626117) (lf 6778626117)) (node (lf 135805324288167) (lf 1153043559927758862) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178773) (lf 7674737355146901635140) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3539287) (lf 1597603) (lf 1597603)) (node (lf 11476967565) (lf 8043699246124900122670) (lf 11476967565) (lf 11476967565)) (node (lf 8707800064226900869260) (lf 124805308383252) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523751535) (lf 140750240301082) (lf 8523751535) (lf 8523751535))) (node (node (lf 3154255887) (lf 3473791) (lf 3154255887) (lf 3154255887)) (node (lf 1482805) (lf 8412697181293080428596) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 12751495228) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 972891879459455056) (lf 1859763) (lf 1859763))) (node (node (lf 5972893717) (lf 1080963973643681797) (lf 5972893717) (lf 5972893717)) (node (lf 101716906541208) (lf 7896125300132025040954) (lf 101716906541208) (lf 101716906541208)) (node (lf 1040479) (lf 140750240186380) (lf 1040479) (lf 1040479)) (node (lf 2089087) (lf 972881985465417784) (lf 2089087) (lf 2089087))) (node (node (lf 99517145063587) (lf 1035953265466703877) (lf 99517145063587) (lf 99517145063587)) (node (lf 12027736550504384708614) (lf 8412697199984778100822) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642341) (lf 1153011674492731412) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260709) (lf 140752253927494) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1171591) (lf 3391845) (lf 1171591) (lf 1171591)) (node (lf 11142328842871013425166) (lf 9298140893534214635566) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14966907023) (lf 140752723296278) (lf 14966907023) (lf 14966907023)) (node (lf 62129454063665) (lf 828753601639153702) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456911) (lf 981880385204600878) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025301) (lf 9298239976024551850036) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 14765506659) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443547829) (lf 7674638258362913259556) (lf 16443547829) (lf 16443547829))) (node (node (lf 6107389979) (lf 1035930177802911802) (lf 6107389979) (lf 6107389979)) (node (lf 8389107771) (lf 8486484160886587736122) (lf 8389107771) (lf 8389107771)) (node (lf 23623041104) (lf 792721504877281294) (lf 23623041104) (lf 23623041104)) (node (lf 9445881521099734106302) (lf 118760007204924) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 96218610196643) (lf 1135033558995271782) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973352521) (lf 9372026971011221946454) (lf 5973352521) (lf 5973352521)) (node (lf 1080992019110232232) (lf 104464343285782) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3359031) (lf 1153049062452035672) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1187973) (lf 3375473) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715618958) (lf 6863008549512073887796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432081) (lf 124809066578008) (lf 14027432081) (lf 14027432081)) (node (lf 141303419314385) (lf 140749300826160) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14161191059) (lf 1144009971924451374) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 8412634131997808754742) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564262040) (lf 124809335406672) (lf 14564262040) (lf 14564262040)) (node (lf 16577781975) (lf 8560118003799113007142) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832378005) (lf 1035940073541779532) (lf 14832378005) (lf 14832378005)) (node (lf 21475328056) (lf 9372026955618059157562) (lf 21475328056) (lf 21475328056)) (node (lf 134705812644037) (lf 1153022669206519822) (lf 134705812644037) (lf 134705812644037)) (node (lf 3514795) (lf 140752387293244) (lf 3514795) (lf 3514795))) (node (node (lf 3825541159) (lf 138547525812344) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 1135026961187274842) (lf 6107537483) (lf 6107537483)) (node (lf 2056429) (lf 1044917583901851670) (lf 2056429) (lf 2056429)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 3959775243) (lf 819750797746552878) (lf 3959775243) (lf 3959775243)) (node (lf 114912724082885) (lf 9372081028500401651824) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177957) (lf 104464343318554) (lf 16175177957) (lf 16175177957))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691405347) (lf 8043699249423435006004) (lf 3691405347) (lf 3691405347)) (node (lf 1531287650483863572) (lf 140754334122032) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 2023669) (lf 118760007794776) (lf 2023669) (lf 2023669))) (node (node (lf 118209782161559) (lf 1144013270325116980) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639543) (lf 1026920778652483638) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956382669815962) (lf 828750301762093068) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1711436586065756268) (lf 8560262124484747264048) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11208532131) (lf 1135024762902249558) (lf 11208532131) (lf 11208532131)) (node (lf 918844288368394372) (lf 9298185946023162839116) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394278) (lf 855768601528057876) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293461) (lf 8560226106682844512324) (lf 3293461) (lf 3293461)))) (node (node (node (lf 172037) (lf 3473755) (lf 172037) (lf 172037)) (node (lf 15906152589) (lf 9298077843139431333934) (lf 15906152589) (lf 15906152589)) (node (lf 14027415751) (lf 124804502355988) (lf 14027415751) (lf 14027415751)) (node (lf 8523735087) (lf 999920073890840602) (lf 8523735087) (lf 8523735087))) (node (node (lf 11745239183) (lf 126452897726469) (lf 11745239183) (lf 11745239183)) (node (lf 31339638464533) (lf 9298140896832749518900) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 108858295500860) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389599349) (lf 140751448309840) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416393367) (lf 100063611633669) (lf 12416393367) (lf 12416393367)) (node (lf 11585104750433446281242) (lf 8855355991966666555450) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 8523604055) (lf 140752253452300) (lf 8523604055) (lf 8523604055)) (node (lf 1720444884832075870) (lf 1153029269094957112) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 15369314469) (lf 125352379449351) (lf 15369314469) (lf 15369314469)) (node (lf 15503777987) (lf 9298140915524447191126) (lf 15503777987) (lf 15503777987)) (node (lf 108807751456828358694338600) (lf 1153022669609173012) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227943) (lf 8191327260602071187536) (lf 3227943) (lf 3227943)))) (node (node (node (lf 204807) (lf 3359079) (lf 204807) (lf 204807)) (node (lf 97318524477583) (lf 1026916380605972526) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071971074081079438) (lf 1022424877887946778) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 13577312605488242360368) (lf 972868789715271718) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14026940557) (lf 1035923578652311557) (lf 14026940557) (lf 14026940557)) (node (lf 1098979476296319124) (lf 9372080995515052818484) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777753) (lf 1022425980218163268) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 140748494700580) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698111115) (lf 102263507845178) (lf 14698111115) (lf 14698111115)) (node (lf 105015911309487) (lf 9371927876426256826426) (lf 105015911309487) (lf 105015911309487)) (node (lf 811075) (lf 882793497424855054) (lf 811075) (lf 811075)) (node (lf 141304359002353) (lf 1044942872669356092) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 100617059360931) (lf 131949449314309) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027399367) (lf 8486529214475047567450) (lf 14027399367) (lf 14027399367)) (node (lf 893003) (lf 120957017702422) (lf 893003) (lf 893003)) (lf 3277113))) (node (node (node (lf 1253521) (lf 3482023) (lf 1253521) (lf 1253521)) (node (lf 3288719377) (lf 8412535051706494795828) (lf 3288719377) (lf 3288719377)) (node (lf 1080978823225868432) (lf 17181728928) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9445818464107210014928) (lf 936849888300892216) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013756563) (lf 837768495797583924) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 9298077847537477845046) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696389844702937114) (lf 124809335472216) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 66528305946681) (lf 140750240399398) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 120957017735316) (lf 112159246712908) (lf 120957017735316) (lf 120957017735316)) (node (lf 1597507) (lf 8043744298613848326220) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 972881982646845454) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211529) (lf 140750777466950) (lf 3211529) (lf 3211529))) (node (node (lf 3825606697) (lf 1144052852877934716) (lf 3825606697) (lf 3825606697)) (node (lf 13758980291) (lf 9298194966416557129828) (lf 13758980291) (lf 13758980291)) (node (lf 2056431) (lf 120959030968342) (lf 2056431) (lf 2056431)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (node (lf 1400971) (lf 8043618181331607306286) (lf 1400971) (lf 1400971)) (node (lf 130306155323589) (lf 76972458213388) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484325) (lf 999887088542007322) (lf 16980484325) (lf 16980484325))) (node (node (lf 1207006482449645572) (lf 3441021) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12550840499) (lf 9298077846437966217268) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 124807321944120) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007219) (lf 17181425824) (lf 2007219) (lf 2007219))) (node (node (lf 7896026202252887867526) (lf 981884780365135877) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94300641405253634983526424) (lf 1035927977907241014) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16980353229) (lf 972865489838211084) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347516) (lf 1153049059767681072) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12013854883) (lf 1035947767908483077) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878649892996) (lf 9298194953222417596492) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908841) (lf 87970862825492) (lf 1908841) (lf 1908841)) (node (lf 3293463) (lf 999920076709412932) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1220741) (lf 3375457) (lf 1220741) (lf 1220741)) (node (lf 129754184630412) (lf 8486466139891008454702) (lf 129754184630412) (lf 129754184630412)) (node (lf 14027382927) (lf 124805308399638) (lf 14027382927) (lf 14027382927)) (node (lf 16175194287) (lf 828752502127525924) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973581) (lf 819750798618968110) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 1026919679140855860) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976631447) (lf 15235514428) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566565) (lf 140751985180760) (lf 8389566565) (lf 8389566565))) (node (node (lf 14563877013) (lf 1144014369836744758) (lf 14563877013) (lf 14563877013)) (node (lf 105015911276699) (lf 8043744288718243676218) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114587351) (lf 1153002877996924942) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953151) (lf 1153040264211398712) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1368103) (lf 1144039658604183652) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1026938370838528086) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 999920073488187412) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457327) (lf 1044956073788506192) (lf 3457327) (lf 3457327)))) (node (node (node (lf 335897) (lf 3211625) (lf 335897) (lf 335897)) (node (lf 131403519221903) (lf 1035923579860729902) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 124806919094328) (lf 1712209) (lf 1712209)) (node (lf 141303419363537) (lf 828759099197292592) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1204243) (lf 1080959577141149742) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 8412553067204515938358) (lf 1499191) (lf 1499191)) (node (lf 729161) (lf 1022439174357893188) (lf 729161) (lf 729161)) (node (lf 8523800663) (lf 6789194543922755797030) (lf 8523800663) (lf 8523800663))) (node (node (lf 981886983751221386) (lf 1144016568860000314) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015844192430) (lf 9298185936127558189114) (lf 105015844192430) (lf 105015844192430)) (node (lf 1859779) (lf 999887087736700942) (lf 1859779) (lf 1859779)) (node (lf 141304291885296) (lf 120960238354492) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 6715398561535624495238) (lf 1135039055815114757) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564270277) (lf 9371972930014716657754) (lf 14564270277) (lf 14564270277)) (node (lf 909387) (lf 6494001593950499291158) (lf 909387) (lf 909387)) (lf 3440955))) (node (node (node (lf 1646745) (lf 3424627) (lf 1646745) (lf 1646745)) (node (lf 11216124826914795094032) (lf 9297978767246163886132) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107619411) (lf 124805576097828) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464106941382832) (lf 1044936279357980728) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10182836929063844724740) (lf 981883683739484212) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802505322663) (lf 8486466144289054965814) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610379350219) (lf 140752723837016) (lf 122610379350219) (lf 122610379350219)) (node (lf 13872496543863466033208) (lf 1153035864956862502) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1812127759) (lf 1144026464598868044) (lf 1812127759) (lf 1812127759)) (node (lf 14161584323) (lf 963882478497087564) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 1153030365788028942) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 140751448555600) (lf 3326217) (lf 3326217))) (node (node (lf 11879653543) (lf 8043591159733843034158) (lf 11879653543) (lf 11879653543)) (node (lf 1794251) (lf 9372026978707803340900) (lf 1794251) (lf 1794251)) (node (lf 1859755) (lf 1153030366324899862) (lf 1859755) (lf 1859755)) (lf 3211591))))) (node (node (node (node (node (lf 548869) (lf 3391821) (lf 548869) (lf 548869)) (node (lf 15637749925) (lf 6863008546213539004462) (lf 15637749925) (lf 15637749925)) (node (lf 44535388921869) (lf 9298240003512342544486) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 1153040261929697302) (lf 1941613) (lf 1941613))) (node (node (lf 1812062219) (lf 3408249) (lf 1812062219) (lf 1812062219)) (node (lf 16174686377) (lf 8412553066105004310580) (lf 16174686377) (lf 16174686377)) (node (lf 14698569875) (lf 124805710315558) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 118757993939004) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 98964972961844) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 8486484158687564480566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 140754334580840) (lf 122610245066907) (lf 122610245066907)) (node (lf 1007707) (lf 1153022671488221232) (lf 1007707) (lf 1007707))) (node (node (lf 1288081172219478030) (lf 1035945571099918422) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 1613893) (lf 8855419052257054507084) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 1153040261392826382) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293453) (lf 17181671614) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 9297996778346138517550) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 1022424877082640398) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941709) (lf 936853186433122330) (lf 1941709) (lf 1941709))) (node (node (lf 13758505101) (lf 3383707) (lf 13758505101) (lf 13758505101)) (node (lf 12282388627) (lf 963869284357554228) (lf 12282388627) (lf 12282388627)) (node (lf 103367511405016791359471638) (lf 140749837197368) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056403) (lf 972886381901316166) (lf 2056403) (lf 2056403))) (node (node (lf 3825410071) (lf 1026920777309929479) (lf 3825410071) (lf 3825410071)) (node (lf 101717040857240) (lf 1135007169977974838) (lf 101717040857240) (lf 101717040857240)) (node (lf 778331) (lf 1153018271025725452) (lf 778331) (lf 778331)) (node (lf 1153060609606975708) (lf 120958627577912) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10773348921001831055364) (lf 1135026961925505114) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12027736542807803314182) (lf 1135019264605880396) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129454243881) (lf 999887088139354132) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178789) (lf 8560262136579375169606) (lf 3178789) (lf 3178789)))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 25841409253391) (lf 8486484154289517969454) (lf 25841409253391) (lf 25841409253391)) (node (lf 13624729743) (lf 1022425977131155478) (lf 13624729743) (lf 13624729743)) (node (lf 17114718383) (lf 120957286219812) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436219409) (lf 918829990555516974) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 9298194940028278063156) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 17181728828) (lf 135804116066455) (lf 135804116066455)) (node (lf 958517) (lf 140752387833950) (lf 958517) (lf 958517))) (node (node (lf 1269787) (lf 981886982408585274) (lf 1269787) (lf 1269787)) (node (lf 1126002723126591642) (lf 9298122885732774887482) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 23623090264) (lf 720660612304289806) (lf 23623090264) (lf 23623090264)) (node (lf 140204310257855) (lf 1153049060304551992) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88859811084653856798556166) (lf 126452763656294) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416069) (lf 9298194958719975735382) (lf 5436416069) (lf 5436416069)) (node (lf 1080992019110461608) (lf 792721505414152214) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3424565) (lf 1044956074325377112) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253511) (lf 3441003) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715651750) (lf 1135002771931463726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716465226405969936) (lf 124807724400708) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057856689) (lf 120958091526192) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10134659219) (lf 1135002772535476270) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 9371783759039157452854) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564376728) (lf 124809335324742) (lf 14564376728) (lf 14564376728)) (node (lf 17114783975) (lf 7969822193439333613606) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832328853) (lf 981896877879017548) (lf 14832328853) (lf 14832328853)) (node (lf 4094107697) (lf 9371981919621785370682) (lf 4094107697) (lf 4094107697)) (node (lf 107598678076773038304280612) (lf 1153018271159943182) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227907) (lf 122060555403324) (lf 3227907) (lf 3227907))) (node (node (lf 1384489) (lf 138546787581957) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769540) (lf 1080983765390327898) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 109412288176133264657432618) (lf 828744798835245078) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3277117)))) (node (node (node (node (lf 548883) (lf 3539277) (lf 548883) (lf 548883)) (node (lf 8560118009301034123428) (lf 8412535048407959912494) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12249124497688531386380) (lf 9372081023002843512934) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389501029) (lf 1153049058022850582) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624270987) (lf 3506553) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 9297996781644673400884) (lf 3691421747) (lf 3691421747)) (node (lf 1531287650886631492) (lf 96763667513392) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 811059) (lf 107764891516996) (lf 811059) (lf 811059))) (node (node (lf 5838921751) (lf 1135006071070359604) (lf 5838921751) (lf 5838921751)) (node (lf 1515577) (lf 9371927874227233570870) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 1153002877862707212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056411) (lf 1153029268558086192) (lf 2056411) (lf 2056411))) (node (node (lf 10805772432) (lf 117656670634070) (lf 10805772432) (lf 10805772432)) (node (lf 97926681079912863791333380) (lf 8486529206778466173004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 1153049057485979662) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195157) (lf 8560181070686570725444) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879620749) (lf 8412634127599762243630) (lf 11879620749) (lf 11879620749)) (node (lf 8707854109071898132620) (lf 1022407285298987028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584210991) (lf 1153035864151556122) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154239499) (lf 3506559) (lf 3154239499) (lf 3154239499)) (node (lf 31339638579221) (lf 8486484157588052852788) (lf 31339638579221) (lf 31339638579221)) (node (lf 122610110881991) (lf 15235268668) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 120960239009872) (lf 1728691) (lf 1728691))) (node (node (lf 5973155865) (lf 1080963975053443126) (lf 5973155865) (lf 5973155865)) (node (lf 1531963) (lf 8043699252721969889338) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 990899679556829196) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544902529118) (lf 120959031246904) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12148056227) (lf 1035953267681312868) (lf 12148056227) (lf 12148056227)) (node (lf 14430052551) (lf 8486484176279750525014) (lf 14430052551) (lf 14430052551)) (node (lf 66527500738633) (lf 1153018271562596372) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309861) (lf 1153043563685855302) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1237127) (lf 3424613) (lf 1237127) (lf 1237127)) (node (lf 105015240155307) (lf 9371927869829187059758) (lf 105015240155307) (lf 105015240155307)) (node (lf 16040845455) (lf 140754333909014) (lf 16040845455) (lf 16040845455)) (node (lf 13577312605488510992464) (lf 91270203015206) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940559) (lf 981880385338818606) (lf 14026940559) (lf 14026940559)) (node (lf 134702322458773) (lf 9372026952319524274228) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 127558584090728) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 138554908639412) (lf 1153018272636338212) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 12550627475) (lf 1035930177937129530) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 8855419042361449857082) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859683) (lf 828750301896310798) (lf 1859683) (lf 1859683)) (node (lf 9445881521099733975230) (lf 127556100358204) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 100617059377319) (lf 1144040757645852677) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047094345) (lf 1135024762164019286) (lf 7047094345) (lf 7047094345)) (node (lf 1080992018976014504) (lf 882793497961725974) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3424567) (lf 1044957174105440350) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253509) (lf 3408241) (lf 1253509) (lf 1253509)) (node (lf 8781505959233624260750) (lf 7527091336166825705524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948553) (lf 15235514528) (lf 16174948553) (lf 16174948553)) (node (lf 141303419314353) (lf 101165807665208) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10403111059) (lf 819754097153851444) (lf 10403111059) (lf 10403111059)) (node (lf 135802505339063) (lf 8486421108292781178934) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 1044959922079203408) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 1153022670817132582) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832377997) (lf 1080976069681348684) (lf 14832377997) (lf 14832377997)) (node (lf 21475328048) (lf 1135009369001230394) (lf 21475328048) (lf 21475328048)) (node (lf 134705812644005) (lf 1044913185855340558) (lf 134705812644005) (lf 134705812644005)) (node (lf 3547567) (lf 140753058463804) (lf 3547567) (lf 3547567))) (node (node (lf 7046766631) (lf 139646903238776) (lf 7046766631) (lf 7046766631)) (node (lf 5167996939) (lf 1144034160576233562) (lf 5167996939) (lf 5167996939)) (node (lf 1941707) (lf 140747555176470) (lf 1941707) (lf 1941707)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 1433771) (lf 9297978763947629002798) (lf 1433771) (lf 1433771)) (node (lf 121510062301387) (lf 1144052852273938552) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980517101) (lf 936836693758705690) (lf 16980517101) (lf 16980517101))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 3959840803) (lf 8412634130898297126964) (lf 3959840803) (lf 3959840803)) (node (lf 1531287650886516756) (lf 101161714024504) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 2056437) (lf 14765506720) (lf 2056437) (lf 2056437))) (node (node (lf 118209782145171) (lf 1144013270459334708) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120639541) (lf 9298185933928534933558) (lf 8120639541) (lf 8120639541)) (node (lf 139103053766861) (lf 87970325954572) (lf 139103053766861) (lf 139103053766861)) (node (lf 14020088513050675347516) (lf 1153040263674527792) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11476967587) (lf 1144031962157006934) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 9371972922318135263308) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8781695141208057757862) (lf 738678309751390228) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162391) (lf 990910678431367236) (lf 3162391) (lf 3162391)))) (node (node (node (lf 303109) (lf 3490139) (lf 303109) (lf 303109)) (node (lf 96768433094796) (lf 9371864819434403758126) (lf 96768433094796) (lf 96768433094796)) (node (lf 14966989003) (lf 1022424877485293588) (lf 14966989003) (lf 14966989003)) (node (lf 16175194343) (lf 140752253567002) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 138547525812229) (lf 11745222795) (lf 11745222795)) (node (lf 33538661720085) (lf 9371927873127721943092) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 114355853721660) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131109) (lf 120960775880792) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563877015) (lf 100064484589622) (lf 14563877015) (lf 14563877015)) (node (lf 11585104750433446215706) (lf 918836586618650682) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 14967070935) (lf 1153043559793541132) (lf 14967070935) (lf 14967070935)) (node (lf 14093884496544902529118) (lf 1153035866164822072) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125906229469349) (lf 125353386246244) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044291) (lf 9371927891819419615318) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807751488355205487591464) (lf 140747420958740) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309863) (lf 8560262142076933308496) (lf 3309863) (lf 3309863)))) (node (node (node (lf 204805) (lf 3457383) (lf 204805) (lf 204805)) (node (lf 131403519221927) (lf 9298185929530488422446) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978771065159822) (lf 124805576917028) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13577312604388730732592) (lf 999890387479543846) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879587985) (lf 1035923580733145134) (lf 11879587985) (lf 11879587985)) (node (lf 9002839869819446395028) (lf 7527109351664846848054) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 729175) (lf 1022431477776384068) (lf 729175) (lf 729175)) (node (lf 8121147479) (lf 8560226089090658467876) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698373275) (lf 102263642062906) (lf 14698373275) (lf 14698373275)) (node (lf 140200551866551) (lf 8486529196882861523002) (lf 140200551866551) (lf 140200551866551)) (node (lf 811043) (lf 936836692953399310) (lf 811043) (lf 811043)) (node (lf 141304291885296) (lf 140750642249788) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 127005338427555) (lf 131950321795184) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270279) (lf 8855464095949909688410) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 999887088273571862) (lf 892971) (lf 892971)) (lf 3309881))) (node (node (node (lf 1384593) (lf 3506545) (lf 1384593) (lf 1384593)) (node (lf 7583703087) (lf 8486322028001467220020) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 17181925536) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014896) (lf 972878685319921720) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14161240211) (lf 918833288956182580) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 9371864823832450269238) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696388194831515674) (lf 999917871176597592) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 66527500640313) (lf 1153029267886997542) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 120957017735308) (lf 1135019265209892940) (lf 120957017735308) (lf 120957017735308)) (node (lf 4765294659) (lf 8412679180088710447180) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 999903580411117582) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227913) (lf 972891881472720976) (lf 3227913) (lf 3227913))) (node (node (lf 7046832169) (lf 6715425586424339398702) (lf 7046832169) (lf 7046832169)) (node (lf 14698520779) (lf 9371981942711529554020) (lf 14698520779) (lf 14698520779)) (node (lf 1958091) (lf 999903580947988502) (lf 1958091) (lf 1958091)) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 1335431) (lf 1335431)) (node (lf 11745452195) (lf 8412553062806469427246) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 1022424876948422668) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 1044923084815794202) (lf 15906676941) (lf 15906676941))) (node (node (lf 1207006482650996740) (lf 3473789) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 12148170915) (lf 9371864822732938641460) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 1022424879901212728) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 972885282389688388) (lf 2023651) (lf 2023651))) (node (node (lf 963870386017198214) (lf 981884780365135879) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101717107974313) (lf 9371981917422762115126) (lf 101717107974313) (lf 101717107974313)) (node (lf 138553297944780) (lf 120957017620492) (lf 138553297944780) (lf 138553297944780)) (node (lf 141304224719069) (lf 104465953161272) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12013887651) (lf 1035947770123173978) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 9371981929517390020684) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 104464343269396) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359007) (lf 140752253911108) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1351813) (lf 3408225) (lf 1351813) (lf 1351813)) (node (lf 129753781928076) (lf 8855401021365870575662) (lf 129753781928076) (lf 129753781928076)) (node (lf 16040845521) (lf 82470016352278) (lf 16040845521) (lf 16040845521)) (node (lf 17114718439) (lf 90170691387428) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473615) (lf 819750798753185838) (lf 3288473615) (lf 3288473615)) (node (lf 93091568007182266614972436) (lf 9298185932829023305780) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 118211661586583) (lf 122052435230780) (lf 118211661586583) (lf 118211661586583)) (node (lf 1024117) (lf 122060555944030) (lf 1024117) (lf 1024117))) (node (node (lf 12416458905) (lf 1144014369970962486) (lf 12416458905) (lf 12416458905)) (node (lf 105015911211163) (lf 8412679170193105797178) (lf 105015911211163) (lf 105015911211163)) (node (lf 139652943790294) (lf 720658413281001486) (lf 139652943790294) (lf 139652943790294)) (node (lf 141304358887647) (lf 999920075904106552) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 56628003282983) (lf 1144039658738401380) (lf 56628003282983) (lf 56628003282983)) (node (lf 4899528773) (lf 9298185951520720978006) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404841) (lf 140752253517844) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211569) (lf 140752254009424) (lf 3211569) (lf 3211569)))) (node (node (node (lf 598041) (lf 3309929) (lf 598041) (lf 598041)) (node (lf 96218744414351) (lf 9371981913024715604014) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436448841) (lf 10738229308) (lf 5436448841) (lf 5436448841)) (node (lf 141303419363505) (lf 96767761154096) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1543675923) (lf 95665565057029) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 8486340043499488362550) (lf 31339772698647) (lf 31339772698647)) (node (lf 991321) (lf 1044959921273897028) (lf 991321) (lf 991321)) (node (lf 8523800631) (lf 7674638259462424887334) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805797013) (lf 1144016568994218042) (lf 10805797013) (lf 10805797013)) (node (lf 1144019321196298414) (lf 9371972912422530613306) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1859747) (lf 1044923084010487822) (lf 1859747) (lf 1859747)) (node (lf 17249059056) (lf 140751447654460) (lf 17249059056) (lf 17249059056))) (node (node (lf 8486285992611741450374) (lf 1135039055815114759) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 8855473103149164445786) (lf 15638012101) (lf 15638012101)) (node (lf 909355) (lf 8560036930209727168534) (lf 909355) (lf 909355)) (lf 3473723))) (node (node (node (lf 1646761) (lf 3506547) (lf 1646761) (lf 1646761)) (node (lf 11879702697) (lf 9371765743541136310324) (lf 11879702697) (lf 11879702697)) (node (lf 14698602707) (lf 1022424878559035428) (lf 14698602707) (lf 14698602707)) (node (lf 9445818463007429755056) (lf 140749837697080) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10268876947) (lf 1026919680013271092) (lf 10268876947) (lf 10268876947)) (node (lf 135802505322647) (lf 8855401025763917086774) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610379350171) (lf 140754334449752) (lf 122610379350171) (lf 122610379350171)) (node (lf 13872496543862660726840) (lf 1153040263003439142) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6375563287) (lf 981902375571374166) (lf 6375563287) (lf 6375563287)) (node (lf 13624729795) (lf 9298122895628379537484) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 990906276760911886) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178765) (lf 120960776126552) (lf 3178765) (lf 3178765))) (node (node (lf 12416524455) (lf 8412526041208705155118) (lf 12416524455) (lf 12416524455)) (node (lf 1663115) (lf 1135032458745413732) (lf 1663115) (lf 1663115)) (node (lf 2056395) (lf 990906277297782806) (lf 2056395) (lf 2056395)) (lf 3260743))))) (node (node (node (node (node (lf 155655) (lf 3440973) (lf 155655) (lf 155655)) (node (lf 12416589993) (lf 7527091332868290822190) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 9372026979807314968678) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194661) (lf 999920073622405142) (lf 7584194661) (lf 7584194661))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 16174686353) (lf 8486340042399976734772) (lf 16174686353) (lf 16174686353)) (node (lf 981902380672499858) (lf 124807321796646) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974931) (lf 14765260860) (lf 974931) (lf 974931))) (node (node (lf 3691192343) (lf 98964099989511) (lf 3691192343) (lf 3691192343)) (node (lf 9076626847213796245654) (lf 8855419040162426601526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 720654015100207116) (lf 122610245001371) (lf 122610245001371)) (node (lf 1007675) (lf 140749300006960) (lf 1007675) (lf 1007675))) (node (node (lf 157236471218198) (lf 1080981567239487574) (lf 157236471218198) (lf 157236471218198)) (node (lf 6778560579) (lf 981896877006602316) (lf 6778560579) (lf 6778560579)) (node (lf 131407277777063) (lf 999920073085534222) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162383) (lf 140752388079710) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3473751) (lf 1335443) (lf 1335443)) (node (lf 11879669925) (lf 9371783754641110941742) (lf 11879669925) (lf 11879669925)) (node (lf 8707854109071898132676) (lf 140752723230734) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 972881983452151834) (lf 1957999) (lf 1957999))) (node (node (lf 1679501) (lf 3408255) (lf 1679501) (lf 1679501)) (node (lf 12550824099) (lf 9298122882434240004148) (lf 12550824099) (lf 12550824099)) (node (lf 122610110882003) (lf 140752723574840) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056371) (lf 999907979665588294) (lf 2056371) (lf 2056371))) (node (node (lf 5972893719) (lf 1035927976698888197) (lf 5972893719) (lf 5972893719)) (node (lf 833265998702641304) (lf 1144014369366933558) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8523604055) (lf 140746884087820) (lf 8523604055) (lf 8523604055)) (node (lf 1153060609606910172) (lf 999900278654730296) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 88255274414891845003001860) (lf 1144034161046044762) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 1144026463994839116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755017) (lf 140748226986004) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195173) (lf 1153040265150922822) (lf 3195173) (lf 3195173)))) (node (node (node (lf 319495) (lf 3539297) (lf 319495) (lf 319495)) (node (lf 11142328842871013457958) (lf 8855419035764380090414) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14966939791) (lf 1022435872735952918) (lf 14966939791) (lf 14966939791)) (node (lf 1958063) (lf 999889287967916068) (lf 1958063) (lf 1958063))) (node (node (lf 9731956877) (lf 963865986695086126) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 9371981916323250487348) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 17181925436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549861) (lf 140753058922600) (lf 16980549861) (lf 16980549861))) (node (node (lf 6107127827) (lf 1026922978548154426) (lf 6107127827) (lf 6107127827)) (node (lf 9224227823600260169882) (lf 9371909862027747311674) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 23623090256) (lf 990876589946519566) (lf 23623090256) (lf 23623090256)) (node (lf 140203773386943) (lf 107764890763324) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88859811120682653817520134) (lf 126452897874022) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286981) (lf 1080981566367072342) (lf 5973286981) (lf 5973286981)) (node (lf 8855486620552901755048) (lf 828750302433181718) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473717) (lf 140752254074968) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1384583) (lf 3457387) (lf 1384583) (lf 1384583)) (node (lf 8781442908838841073806) (lf 1144009971320422446) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432137) (lf 124807858618438) (lf 14027432137) (lf 14027432137)) (node (lf 141303419347153) (lf 999895885037682736) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10403094675) (lf 1135002772669693998) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 7896125297933001785398) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311374549144) (lf 1022439174492110918) (lf 119311374549144) (lf 119311374549144)) (node (lf 17114783959) (lf 990893084231794726) (lf 17114783959) (lf 17114783959))) (node (node (lf 14832328845) (lf 981896878013235276) (lf 14832328845) (lf 14832328845)) (node (lf 175925887434800) (lf 1080966173204283450) (lf 175925887434800) (lf 175925887434800)) (node (lf 107598678058756990325784612) (lf 828740400788733966) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3416479) (lf 17181671484) (lf 3416479) (lf 3416479))) (node (node (lf 2751782949) (lf 138547391594616) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 9298239996915272777818) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 990893083158052886) (lf 1958125) (lf 1958125)) (lf 3309885)))) (node (node (node (node (lf 548899) (lf 3178833) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 8486322024702932336686) (lf 1400875) (lf 1400875)) (node (lf 12249124496039062568972) (lf 1135039055815180400) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315693645) (lf 792721505682587674) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476885643) (lf 3539321) (lf 11476885643) (lf 11476885643)) (node (lf 3959857203) (lf 9371783757939645825076) (lf 3959857203) (lf 3959857203)) (node (lf 1531287650886631444) (lf 1022424879364341808) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 679987) (lf 108864403144774) (lf 679987) (lf 679987))) (node (node (lf 84023517546404981246148614) (lf 1135006070465789959) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655861) (lf 8486529194683838267446) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956933029609626) (lf 1153003977374351372) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056379) (lf 1153030368069730352) (lf 2056379) (lf 2056379))) (node (node (lf 1335331) (lf 117656804851798) (lf 1335331) (lf 1335331)) (node (lf 125907571876035) (lf 8855464088253328293964) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805189808295) (lf 720658413683654676) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227925) (lf 1153030369411907652) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 15906250917) (lf 8855355985369596788782) (lf 15906250917) (lf 15906250917)) (node (lf 8707854107422429315212) (lf 1022418280415428628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735143) (lf 8191327230915257237530) (lf 8523735143) (lf 8523735143))) (node (node (lf 9961448974183116652550) (lf 3539327) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33538930286629) (lf 8855419039062914973748) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653084887) (lf 107758783856700) (lf 135804653084887) (lf 135804653084887)) (node (lf 9224480056518695862450) (lf 999913477223727184) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893333) (lf 1080963973643681799) (lf 10268893333) (lf 10268893333)) (node (lf 33539064487963) (lf 8412634134196832010298) (lf 33539064487963) (lf 33539064487963)) (node (lf 6376087639) (lf 1153030365653811212) (lf 6376087639) (lf 6376087639)) (node (lf 1720444884832141422) (lf 140750240546872) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 15369281699) (lf 1080989263955099748) (lf 15369281699) (lf 15369281699)) (node (lf 127008023060679) (lf 8855419057754612645974) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738601) (lf 828743699323617300) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162407) (lf 1153049061244076102) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1368199) (lf 3457381) (lf 1368199) (lf 1368199)) (node (lf 97318524510351) (lf 8486529190285791756334) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071978771065159878) (lf 124805308432410) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13577312605488510992432) (lf 104464746020902) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715085) (lf 1026916381478387758) (lf 10805715085) (lf 10805715085)) (node (lf 828761849185206420) (lf 1135006070466347060) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798002144061472918) (lf 17181728958) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 990893084097576996) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 1080966174076698682) (lf 14698111123) (lf 14698111123)) (node (lf 8389107765) (lf 981886981401952314) (lf 8389107765) (lf 8389107765)) (node (lf 827491) (lf 87970460172302) (lf 827491) (lf 827491)) (node (lf 9445881521099197104318) (lf 17181425724) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 127005338443943) (lf 1144040758115811430) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047159881) (lf 1144031961552978006) (lf 7047159881) (lf 7047159881)) (node (lf 909421) (lf 936836693490270230) (lf 909421) (lf 909421)) (node (lf 3473719) (lf 140752388325470) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1384581) (lf 3441009) (lf 1384581) (lf 1384581)) (node (lf 1450033) (lf 7896026217641687826484) (lf 1450033) (lf 1450033)) (node (lf 16174948497) (lf 124809469231198) (lf 16174948497) (lf 16174948497)) (node (lf 132506789224625) (lf 104465953980472) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013723795) (lf 819754097288069172) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 8855355989767643299894) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696389844703002698) (lf 140752723771472) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16577650871) (lf 1044926379994873894) (lf 16577650871) (lf 16577650871))) (node (node (lf 14832279693) (lf 1080976069815566412) (lf 14832279693) (lf 14832279693)) (node (lf 21475295280) (lf 1144016568390189114) (lf 21475295280) (lf 21475295280)) (node (lf 128108474179749) (lf 140747018305550) (lf 128108474179749) (lf 128108474179749)) (node (lf 3383707) (lf 972885284402954308) (lf 3383707) (lf 3383707))) (node (node (lf 3825541157) (lf 139647037456504) (lf 3825541157) (lf 3825541157)) (node (lf 6107521091) (lf 9372081016405773746266) (lf 6107521091) (lf 6107521091)) (node (lf 1941675) (lf 936853186164686870) (lf 1941675) (lf 1941675)) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 7527109347266800336942) (lf 1400995) (lf 1400995)) (node (lf 114912724082829) (lf 16845135932) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177933) (lf 972865490777735194) (lf 16175177933) (lf 16175177933))) (node (node (lf 1206973497100812292) (lf 3391869) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3959840787) (lf 8855355988668131672116) (lf 3959840787) (lf 3959840787)) (node (lf 1761367) (lf 124806918275128) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 122058542678110) (lf 2007267) (lf 2007267))) (node (node (lf 819738705199775878) (lf 918834388602028086) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8120639529) (lf 9371972910223507357750) (lf 8120639529) (lf 8120639529)) (node (lf 14832853197) (lf 104464343203852) (lf 14832853197) (lf 14832853197)) (node (lf 1711436586065756220) (lf 140752253747248) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12013838499) (lf 1026940570734198874) (lf 12013838499) (lf 12013838499)) (node (lf 1026930679425286276) (lf 8855473095452583051340) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076843046387410583718) (lf 792721505279934484) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211543) (lf 8560262135479863541828) (lf 3211543) (lf 3211543)))) (node (node (node (lf 565253) (lf 3539291) (lf 565253) (lf 565253)) (node (lf 129754184630436) (lf 8043744282121173909550) (lf 129754184630436) (lf 129754184630436)) (node (lf 14027415695) (lf 124809334915092) (lf 14027415695) (lf 14027415695)) (node (lf 17114734831) (lf 1153043560733065242) (lf 17114734831) (lf 17114734831))) (node (node (lf 783705509597364358) (lf 139647037456389) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93089501971846011145191444) (lf 8486529193584326639668) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804250415255) (lf 118753900298300) (lf 135804250415255) (lf 135804250415255)) (node (lf 991349) (lf 999917875270238296) (lf 991349) (lf 991349))) (node (node (lf 10805780629) (lf 100063611633671) (lf 10805780629) (lf 10805780629)) (node (lf 94905178115550791936065562) (lf 9298077849736501100602) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140202699612375) (lf 720657313769357326) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358953199) (lf 990910677626060856) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15369412773) (lf 1135032459349426276) (lf 15369412773) (lf 15369412773)) (node (lf 15503909063) (lf 8486529212276024311894) (lf 15503909063) (lf 15503909063)) (node (lf 132506789404901) (lf 8191327227616722354196) (lf 132506789404901) (lf 132506789404901)) (node (lf 3326247) (lf 1153040265822011472) (lf 3326247) (lf 3326247)))) (node (node (node (lf 335889) (lf 3539303) (lf 335889) (lf 335889)) (node (lf 105015240155279) (lf 9371972905825460846638) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978771065127054) (lf 124805711134758) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507192074449) (lf 1044926383753330726) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14027071633) (lf 1035923580867362862) (lf 14027071633) (lf 14027071633)) (node (lf 1098977826827436180) (lf 7896044233139708969014) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901719) (lf 1022435875822960708) (lf 8120901719) (lf 8120901719)) (node (lf 8121147447) (lf 1153040262869221412) (lf 8121147447) (lf 8121147447))) (node (node (lf 120409073868947) (lf 1135009369605242938) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866543) (lf 8855464078357723643962) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876195) (lf 972865489972428814) (lf 1876195) (lf 1876195)) (node (lf 141304291885296) (lf 140750776483900) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 127005875298467) (lf 131949449314311) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012103) (lf 1026940569861783642) (lf 15638012103) (lf 15638012103)) (node (lf 909411) (lf 1044923084547358742) (lf 909411) (lf 909411)) (lf 3359035))) (node (node (node (lf 1646737) (lf 3359091) (lf 1646737) (lf 1646737)) (node (lf 7583703081) (lf 8855256909476329340980) (lf 7583703081) (lf 7583703081)) (node (lf 712787) (lf 1022418281489170468) (lf 712787) (lf 712787)) (node (lf 8892402629997261095088) (lf 120958628397112) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7748434236364146507923) (lf 918833289090400308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 8043744286519220420662) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825607806998102042) (lf 1022439175700070488) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872496543863466164312) (lf 990906278371524646) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 120956615032972) (lf 1135019265344110668) (lf 120956615032972) (lf 120956615032972)) (node (lf 13356277955) (lf 8486466156383682871372) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 140750240202766) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260681) (lf 120960239255632) (lf 3260681) (lf 3260681))) (node (node (lf 7046897705) (lf 6862999539014284247086) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 1080989262948466788) (lf 13758980235) (lf 13758980235)) (node (lf 1958059) (lf 140750240268310) (lf 1958059) (lf 1958059)) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3539285) (lf 1597575) (lf 1597575)) (node (lf 12550791339) (lf 8486340039101441851438) (lf 12550791339) (lf 12550791339)) (node (lf 130306960662733) (lf 124809334849548) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941733) (lf 140748227035162) (lf 1941733) (lf 1941733))) (node (node (lf 1155211) (lf 3506557) (lf 1155211) (lf 1155211)) (node (lf 12148170899) (lf 8043744285419708792884) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 972878681226281016) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023635) (lf 120959433703492) (lf 2023635) (lf 2023635))) (node (node (lf 963870385950048390) (lf 981884783385329718) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107974297) (lf 1080963974181027894) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826911) (lf 999887087602483212) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 882806686598266936) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8338730055520019054755) (lf 1080983766262743130) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 1080976068808933452) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 936836693356052500) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408159) (lf 1153049061109858372) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1613957) (lf 3440993) (lf 1613957) (lf 1613957)) (node (lf 129754184581260) (lf 963865985822670894) (lf 129754184581260) (lf 129754184581260)) (node (lf 14966988943) (lf 124804636573718) (lf 14966988943) (lf 14966988943)) (node (lf 1958119) (lf 104464611803172) (lf 1958119) (lf 1958119))) (node (node (lf 5435957263) (lf 837765197128482862) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025196665124454420) (lf 9371972909123995729972) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068487) (lf 127550328954940) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566517) (lf 127558114082920) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563942553) (lf 918836587625283642) (lf 14563942553) (lf 14563942553)) (node (lf 1126004372998078634) (lf 8486466146488078221370) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6376071249) (lf 6124994650483552600078) (lf 6376071249) (lf 6376071249)) (node (lf 141304358887615) (lf 1044956072177893432) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 56628003266595) (lf 1080990361923141637) (lf 56628003266595) (lf 56628003266595)) (node (lf 5436416071) (lf 9371972927815693402198) (lf 5436416071) (lf 5436416071)) (node (lf 132506789388489) (lf 1153043560330412052) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309873) (lf 1153043564356943952) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598057) (lf 3342697) (lf 598057) (lf 598057)) (node (lf 105015105904783) (lf 1080959576134516782) (lf 105015105904783) (lf 105015105904783)) (node (lf 7583965261) (lf 15235022908) (lf 7583965261) (lf 7583965261)) (node (lf 132507191877809) (lf 104465417109552) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812111379) (lf 95666438078510) (lf 1812111379) (lf 1812111379)) (node (lf 11437512781245968695334) (lf 8855274924974350483510) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 729113) (lf 140752723673156) (lf 729113) (lf 729113)) (node (lf 7986798679) (lf 8560081975002093977638) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805797005) (lf 963882476215304197) (lf 10805797005) (lf 10805797005)) (node (lf 139650796044470) (lf 8855473085556978401338) (lf 139650796044470) (lf 139650796044470)) (node (lf 1876069) (lf 140748226936846) (lf 1876069) (lf 1876069)) (node (lf 17249042672) (lf 120960775290940) (lf 17249042672) (lf 17249042672))) (node (node (lf 8486322021408760414342) (lf 1135039056553410672) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564335817) (lf 1035947769116541018) (lf 14564335817) (lf 14564335817)) (node (lf 811083) (lf 1153012774138593302) (lf 811083) (lf 811083)) (lf 3506491))) (node (node (node (lf 7379454317793767374980) (lf 3539315) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879702673) (lf 7527109350565335220276) (lf 11879702673) (lf 11879702673)) (node (lf 14430134467) (lf 124809335046180) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 12751994940) (lf 974965) (lf 974965))) (node (node (lf 12147925139) (lf 1035926877187244037) (lf 12147925139) (lf 12147925139)) (node (lf 135801968320663) (lf 963870383869182006) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439179) (lf 124809469722718) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872496542763149099064) (lf 1153043561538371622) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 6375563279) (lf 1026938371710943318) (lf 6375563279) (lf 6375563279)) (node (lf 14161600707) (lf 9371909871923351961676) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 1153035863346249742) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195149) (lf 999917877283504216) (lf 3195149) (lf 3195149))) (node (node (lf 15637749927) (lf 8855247898978539700270) (lf 15637749927) (lf 15637749927)) (node (lf 14698504387) (lf 1144039658134372452) (lf 14698504387) (lf 14698504387)) (node (lf 2056363) (lf 1153035863883120662) (lf 2056363) (lf 2056363)) (lf 3293511))))) (node (node (node (node (node (lf 155659) (lf 3457357) (lf 155659) (lf 155659)) (node (lf 15637815465) (lf 7896026214343152943150) (lf 15637815465) (lf 15637815465)) (node (lf 12249124497688531386436) (lf 1135033558257041510) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389533805) (lf 140752253534230) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 1080961229026295952) (lf 8855274923874838855732) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5973368853) (lf 1022424878693253158) (lf 5973368853) (lf 5973368853)) (node (lf 974899) (lf 122056528871484) (lf 974899) (lf 974899))) (node (node (lf 5838675991) (lf 98965107179572) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651826838) (lf 981884782378696758) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 7231790286609372577804) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072827) (lf 936853187909517360) (lf 2072827) (lf 2072827))) (node (node (lf 157236471218190) (lf 1080981567373705302) (lf 157236471218190) (lf 157236471218190)) (node (lf 6778593349) (lf 9298140910026889052236) (lf 6778593349) (lf 6778593349)) (node (lf 135805324288199) (lf 140752253468686) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211535) (lf 140753059168360) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 11879669901) (lf 7896125293534955274286) (lf 11879669901) (lf 11879669901)) (node (lf 8117504253868195217548) (lf 140754333843470) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211047) (lf 999903581216423962) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 9371909858729212428340) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 140749837393976) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 140750777221190) (lf 1859795) (lf 1859795))) (node (node (lf 3825410069) (lf 1035927978913873974) (lf 3825410069) (lf 3825410069)) (node (lf 101717040758936) (lf 9372080996614564446262) (lf 101717040758936) (lf 101717040758936)) (node (lf 778327) (lf 120959030886412) (lf 778327) (lf 778327)) (node (lf 1139548161054703836) (lf 140749836877880) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11342749859) (lf 1144034161180262490) (lf 11342749859) (lf 11342749859)) (node (lf 12027736550504451858438) (lf 9372081008709192351820) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 66527500754985) (lf 7231862348601457147924) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227941) (lf 999920076843630662) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581639) (lf 3375461) (lf 581639) (lf 581639)) (node (lf 11142328842871013457934) (lf 981880384332185646) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16040845511) (lf 1022439171270885398) (lf 16040845511) (lf 16040845511)) (node (lf 1974385) (lf 140748495519780) (lf 1974385) (lf 1974385))) (node (node (lf 10805715087) (lf 963865986829303854) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025317) (lf 1080962874669400116) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 124807724646468) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549813) (lf 6789149506826970382372) (lf 16980549813) (lf 16980549813))) (node (node (lf 6107127819) (lf 1026922978682372154) (lf 6107127819) (lf 6107127819)) (node (lf 4094124085) (lf 8412697184591615311930) (lf 4094124085) (lf 4094124085)) (node (lf 193520355442768) (lf 747685508603494414) (lf 193520355442768) (lf 193520355442768)) (node (lf 9445881521099734106334) (lf 114361960628284) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88859811120685952419553286) (lf 1135033558256893957) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047028805) (lf 9298239994716249522262) (lf 7047028805) (lf 7047028805)) (node (lf 1049465172316979368) (lf 87970997043222) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3522869) (lf 1153043564893814872) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646727) (lf 3285391) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715651726) (lf 9372080992216517935150) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948557) (lf 124808529707088) (lf 16174948557) (lf 16174948557)) (node (lf 132507057660081) (lf 1044931881311469616) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013707411) (lf 1144009971790233646) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 8043699250522946633782) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311374549144) (lf 140752723689542) (lf 119311374549144) (lf 119311374549144)) (node (lf 17114783927) (lf 8191183122324250886182) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805747853) (lf 1035940071326973957) (lf 10805747853) (lf 10805747853)) (node (lf 175925887434800) (lf 9298239979323086733370) (lf 175925887434800) (lf 175925887434800)) (node (lf 107598678076771388835266596) (lf 990893082621181966) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3449251) (lf 1044957166320730172) (lf 3449251) (lf 3449251))) (node (node (lf 3288670247) (lf 138546787581959) (lf 3288670247) (lf 3288670247)) (node (lf 5167996995) (lf 9372026973210245202010) (lf 5167996995) (lf 5167996995)) (node (lf 1941731) (lf 1153022669743390742) (lf 1941731) (lf 1941731)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959808043) (lf 8855256906177794457646) (lf 3959808043) (lf 3959808043)) (node (lf 12249124497688531337228) (lf 1144046255204139120) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389501005) (lf 828750302701617178) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624369291) (lf 3187075) (lf 13624369291) (lf 13624369291)) (node (lf 3959873587) (lf 7896125296833490157620) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063285182484) (lf 124809335144496) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 111830139851395718072385586) (lf 114361961283664) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 100615582834835) (lf 1135006071204577332) (lf 100615582834835) (lf 100615582834835)) (node (lf 66524279136309) (lf 8855464076158700388406) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224362949183415074970) (lf 855768600991186956) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072701) (lf 1153035865627951152) (lf 2072701) (lf 2072701))) (node (node (lf 2617548835) (lf 1135024762768031830) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 1026932873280389196) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 1153003977911222292) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277077) (lf 7969930296323065118788) (lf 3277077) (lf 3277077)))) (node (node (node (lf 106501) (lf 3440987) (lf 106501) (lf 106501)) (node (lf 15906250893) (lf 918829989548884014) (lf 15906250893) (lf 15906250893)) (node (lf 8707854109071898083468) (lf 81370504724500) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927727) (lf 1153040262198132762) (lf 7449927727) (lf 7449927727))) (node (node (lf 96216999387275) (lf 98964972404743) (lf 96216999387275) (lf 96216999387275)) (node (lf 33538930286613) (lf 981883682867068980) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881943) (lf 124807723647036) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 1044949473497514064) (lf 2007157) (lf 2007157))) (node (node (lf 10805780631) (lf 1080963975187660854) (lf 10805780631) (lf 10805780631)) (node (lf 11585104750433446281258) (lf 8486421110491804434490) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 8523604059) (lf 1153040261258608652) (lf 8523604059) (lf 8523604059)) (node (lf 1720444884832141406) (lf 990899682509619256) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 12148088997) (lf 125353252028516) (lf 12148088997) (lf 12148088997)) (node (lf 14430036163) (lf 981902374564741206) (lf 14430036163) (lf 14430036163)) (node (lf 108807456308923179341512744) (lf 990893083023835156) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211559) (lf 990910679236673616) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1630343) (lf 3506533) (lf 1630343) (lf 1630343)) (node (lf 105015240155303) (lf 8855464071760653877294) (lf 105015240155303) (lf 105015240155303)) (node (lf 999913480043151502) (lf 84669039607834) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 13577312605488510795824) (lf 936839992696242214) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456909) (lf 1026916381612605486) (lf 11879456909) (lf 11879456909)) (node (lf 1098979476296319140) (lf 1144013269855305780) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798001593970114710) (lf 17181925566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523817079) (lf 1153022670682914852) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550627467) (lf 1080966174210916410) (lf 12550627467) (lf 12550627467)) (node (lf 1423205656064114740) (lf 9298140900131284402234) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 843875) (lf 104464343220238) (lf 843875) (lf 843875)) (node (lf 9408965512754617893054) (lf 120959432949820) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127005875314855) (lf 1144040758250029158) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490512069) (lf 9372081014206750490710) (lf 13490512069) (lf 13490512069)) (node (lf 893027) (lf 972865490509299734) (lf 893027) (lf 893027)) (node (lf 3522871) (lf 1153049062854688862) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1646725) (lf 3457393) (lf 1646725) (lf 1646725)) (node (lf 3288719401) (lf 8043600170231632674868) (lf 3288719401) (lf 3288719401)) (node (lf 132505178579145) (lf 127558583844968) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419117745) (lf 882806692772347960) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14161207443) (lf 837768495663366196) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 918834387595395126) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696389844703002650) (lf 140754334384208) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 66528440295481) (lf 140748628918310) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 87971266199692) (lf 112159112495180) (lf 87971266199692) (lf 87971266199692)) (node (lf 175925887434800) (lf 9372080998813587701818) (lf 175925887434800) (lf 175925887434800)) (node (lf 134705543946405) (lf 936853185627815950) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178761) (lf 120959433949252) (lf 3178761) (lf 3178761))) (node (node (lf 7046766629) (lf 1144052852743716988) (lf 7046766629) (lf 7046766629)) (node (lf 1679563) (lf 1035953266674679908) (lf 1679563) (lf 1679563)) (node (lf 1958115) (lf 972881983183716374) (lf 1958115) (lf 1958115)) (lf 3522881)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 1532075) (lf 7896044228741662457902) (lf 1532075) (lf 1532075)) (node (lf 121510062301381) (lf 124805308317708) (lf 121510062301381) (lf 121510062301381)) (node (lf 1974509) (lf 120957017735194) (lf 1974509) (lf 1974509))) (node (node (lf 9887797105876965343236) (lf 3416479) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282405043) (lf 918833288083767348) (lf 12282405043) (lf 12282405043)) (node (lf 52232775721031) (lf 104465953480760) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007251) (lf 127556100817000) (lf 2007251) (lf 2007251))) (node (node (lf 963853893275631750) (lf 963870381587218439) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8120639513) (lf 8855473083357955145782) (lf 8120639513) (lf 8120639513)) (node (lf 16980353243) (lf 936836692819181580) (lf 16980353243) (lf 16980353243)) (node (lf 1711436586065690684) (lf 1153043562209460272) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 11476983971) (lf 1026940570868416602) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878448541828) (lf 1035940072535146572) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 828750302298963988) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277079) (lf 1153040265016705092) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155205) (lf 3318163) (lf 1155205) (lf 1155205)) (node (lf 1062946280492531852) (lf 8412679163596036030510) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14966988999) (lf 140752723279892) (lf 14966988999) (lf 14966988999)) (node (lf 1974511) (lf 792723705108496420) (lf 1974511) (lf 1974511))) (node (node (lf 1187857) (lf 810743599364210734) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 8855464075059188760628) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976631495) (lf 14764761148) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131061) (lf 1044953871544025176) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416393365) (lf 100064618807350) (lf 12416393365) (lf 12416393365)) (node (lf 11585104749883086422042) (lf 9371864826031473524794) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114587355) (lf 8191020979543525720078) (lf 17114587355) (lf 17114587355)) (node (lf 141304358953183) (lf 8191327247407931654200) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 8412526037914533249156) (lf 1135032459483644004) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 8855464093750886432854) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659657) (lf 1153040261795479572) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359023) (lf 999920077514719312) (lf 3359023) (lf 3359023)))) (node (node (node (lf 598033) (lf 3178857) (lf 598033) (lf 598033)) (node (lf 131404458762415) (lf 8855473078959908634670) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071978770662473870) (lf 124806382223408) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192074417) (lf 140748629737510) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027202705) (lf 1080959577006932014) (lf 14027202705) (lf 14027202705)) (node (lf 1098979476296204436) (lf 8043618185729653817398) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8120901719) (lf 124809335308356) (lf 8120901719) (lf 8120901719)) (node (lf 8523800679) (lf 1044956070835716132) (lf 8523800679) (lf 8523800679))) (node (node (lf 120409073868939) (lf 1135009369739460666) (lf 120409073868939) (lf 120409073868939)) (node (lf 140200551833775) (lf 1026922977675739194) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892579) (lf 120957017636878) (lf 1892579) (lf 1892579)) (node (lf 17249059068) (lf 972891874627551292) (lf 17249059068) (lf 17249059068))) (node (node (lf 127005875364007) (lf 131950456012912) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399365) (lf 9298185953719744233562) (lf 14027399365) (lf 14027399365)) (node (lf 1007727) (lf 140748227002390) (lf 1007727) (lf 1007727)) (lf 3391803))) (node (node (node (lf 1384601) (lf 3391859) (lf 1384601) (lf 1384601)) (node (lf 7583703057) (lf 819754096281436212) (lf 7583703057) (lf 7583703057)) (node (lf 745555) (lf 90166597746724) (lf 745555) (lf 745555)) (node (lf 9445818464107209818288) (lf 999900283084193848) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1220629) (lf 963869285229969460) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 8412679167994082541622) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610379350227) (lf 140751984681048) (lf 122610379350227) (lf 122610379350227)) (node (lf 13872496543863466164280) (lf 8560226090190170095654) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 120957017686156) (lf 1144026464464650316) (lf 120957017686156) (lf 120957017686156)) (node (lf 13624713411) (lf 8855401037858544992332) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 1153029266276384782) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293449) (lf 1044949475510779984) (lf 3293449) (lf 3293449))) (node (node (lf 11342766245) (lf 7527082325669036064814) (lf 11342766245) (lf 11342766245)) (node (lf 1663171) (lf 9298240002412830916708) (lf 1663171) (lf 1663171)) (node (lf 1859787) (lf 990900779739562006) (lf 1859787) (lf 1859787)) (lf 3162439)))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 8855274920576303972398) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301325) (lf 124805308334094) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484301) (lf 1153018271965249562) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758472331) (lf 3539325) (lf 13758472331) (lf 13758472331)) (node (lf 12550856883) (lf 8412679166894570913844) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151174) (lf 120958627897400) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023603) (lf 999906880153960516) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 1026920777309929477) (lf 1253401) (lf 1253401)) (node (lf 833265998702641304) (lf 9298239977124063477814) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6376087639) (lf 140748226920460) (lf 6376087639) (lf 6376087639)) (node (lf 9445872513900345131228) (lf 936849882932019256) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1351717) (lf 1080983766396960858) (lf 1351717) (lf 1351717)) (node (lf 56630687883331) (lf 9298239989218691383372) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273498665) (lf 972865490375082004) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490079) (lf 990906280519008326) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3473761) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 9298122879135705120814) (lf 1433647) (lf 1433647)) (node (lf 16040730767) (lf 124807321665558) (lf 16040730767) (lf 16040730767)) (node (lf 16040911023) (lf 936838893184614436) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 837765197262700590) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740197) (lf 8855473082258443518004) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976533143) (lf 127558583386172) (lf 122609976533143) (lf 122609976533143)) (node (lf 958565) (lf 17181671584) (lf 958565) (lf 958565))) (node (node (lf 14564139161) (lf 963872583764852794) (lf 14564139161) (lf 14564139161)) (node (lf 1126004372998078618) (lf 8855401027962940342330) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 193520355442768) (lf 990874390923231246) (lf 193520355442768) (lf 193520355442768)) (node (lf 141304358756543) (lf 140752253812792) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 56628540203047) (lf 1080990363466727526) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286983) (lf 8855473100950141190230) (lf 5973286983) (lf 5973286983)) (node (lf 132506789388457) (lf 720660612841160726) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375413) (lf 1153049061915164752) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760605869320014184452) (lf 3359083) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015105872015) (lf 9298239972726016966702) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448785) (lf 15235268768) (lf 5436448785) (lf 5436448785)) (node (lf 141303419347177) (lf 936845490254381104) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1812127763) (lf 95665565057031) (lf 1812127763) (lf 1812127763)) (node (lf 11437512781245968695318) (lf 837769594302578742) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 14564376776) (lf 972886377807675462) (lf 14564376776) (lf 14564376776)) (node (lf 7986798647) (lf 1153018272770555942) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832378011) (lf 963882476215304199) (lf 14832378011) (lf 14832378011)) (node (lf 139650796044462) (lf 1035930176930496570) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731139018789) (lf 1153011674090078222) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162371) (lf 999917870841004092) (lf 3162371) (lf 3162371))) (node (node (lf 8486322024707362447494) (lf 1144046255673950320) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 15638077641) (lf 9298194960918998990938) (lf 15638077641) (lf 15638077641)) (node (lf 811051) (lf 8560081966206000955414) (lf 811051) (lf 811051)) (lf 3522875))) (node (node (node (lf 1006739467) (lf 3252619) (lf 1006739467) (lf 1006739467)) (node (lf 16174686383) (lf 7896044232040197341236) (lf 16174686383) (lf 16174686383)) (node (lf 14430134419) (lf 140752723410980) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 107762877497404) (lf 958547) (lf 958547))) (node (node (lf 12147957909) (lf 1035926879268028468) (lf 12147957909) (lf 12147957909)) (node (lf 7010591510958326464662) (lf 9298122883533751631926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439131) (lf 127558584336488) (lf 121510733439131) (lf 121510733439131)) (node (lf 1024123) (lf 1153049059096592422) (lf 1024123) (lf 1024123))) (node (node (lf 6375530511) (lf 1026938371845161046) (lf 6375530511) (lf 6375530511)) (node (lf 14161633475) (lf 8412697194487219961932) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 8191327224318187470862) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244301) (lf 140751985426520) (lf 3244301) (lf 3244301))) (node (node (lf 11879653541) (lf 810743598491795502) (lf 11879653541) (lf 11879653541)) (node (lf 14698504331) (lf 9372081021903331885156) (lf 14698504331) (lf 14698504331)) (node (lf 1663147) (lf 990910675344359446) (lf 1663147) (lf 1663147)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p40888 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22947c083ef21453e060ab833b1f01428e0ab870d067a1804312873d21d9408638690208b03428c0ab8581221a3f32888c841155d44360af8ec28b03428c0ab870d1d863da410b834106860a9414f8a7706423d041b18f1701a6421c0c58efd025e1602882c6350e99428e85191050eae1d7439e910ca21f225444b87eaa21b1c344838903042e185c1a186a9054a0a9c885d0f90c01442631b906ea20b428c38687570eba18d43a7869f067d428e0ab90a31f02057c74a50ed8e622b3a420c6ff114222943b68765112620b487647698ed22102851d0a30ead43b627884ef0ba219fc38850a3a146050c56681570e7a1d7487691030dfe055c27885d107d2441c54b889308ce1db4229879b014e061a876c82b105a1db43b288390f3a15140c384592209428e0a18acd0dfe055c1f28153155e13c4415876d11260fbc7f6ca970c1e1aec38847b781d604722c0c2db1c11138e26984a089bf137c03c84e282af085c0ab85271545055e28e870d0a462abc23d81570be6054c28841578a462abc2948acf0dca1474386874f0e8e0d541a9815713fd092644988950eda1d943db886b049219340dc81bf0b321644560415794ee11ec386890712060fe47f6850902ae055486490ed0c0243cc301871d15822b342a7862f0dbe1bfc88388930eda2144851839b0b01441e38886b921622ae2882c0a708a5440e0a98aaea20320ac3b688690c9d13363768308898f133434e84c6a1ff18c487ec7010db61cb287dc6370c0143e61fd83f7005543de380871121eb424487850f3876a1ba42cb8457089a097c06580b4a1e31c0436b862d0e5943b60dc81bf21da2b02877c5570c7a43b61da86e90b2d43ae1f790bca1d31d443a450e786aa1d22872c3570e91438e0fe81f70ae543862ab855b03b5217e415885f09da1a242f150df8eda217c2f148338ed220ca86ec70d0e4d436e44b882ca1b30ffc86bc3fd005543561fa83f10055434e395902da05a20b2868c6ad219f023c1bf80f3005543363108234a1971a1439550c98ab2156c01550c78e021cc2862c89b100f21c440350c38c9a430644a889710d542fe7ef8868a17b188c83750bb8c422b3285cc8a50eca20b4450876d11261c4433f84eca16f18a485ac7010e5942ce2aa86c50c3215ca858c5550c3a41ba848d09311411f5e36b86db1582073c53b47678e021ccc45387670f9622943b287d7041e0a3c848832f06c60b72857c20f04890c8e19185e2904b214c4388824a15b033c14350918e66424412250ab8bc620c44388864a153029411d50a7851e0cba852c20f051e0cda851c907098a133c850c1330229427e23a849ea13b11ec284472b8e021caa84dc82b1146200284cc13f0651425e10782730489425641590939146224a3dcc8710f7142463dc88711151423e0ec863f03b942360718100a11701340ec863f20991dd643387748b0b0a8c35680ef0605094e026858504a6076a844c03b03ee06440db42d785d20c7a166c2cd0d320b5a843c04d03f2093c0ec40e781d2039c356508585320cf2841c1150dda045a840c29706053f463758fd0a0ff1a7c35584c4895b129425686aca0fb41f475b83cb1d5141f61e683c91d5d41ee01c813700f941862c583d520c141e60268213042a076a83bce8d07823a5a83ad06f0c021c2c0ac507383f207dc11a50718c3618542e2506f8e1a085c300506d8c7a41ae1f78600a0c301348305069809a07ec03e506786b2190c1ae45058a0a1802832c2130c46418e1f98600a0c3077401483b6a0bf12f425b86aca0bb013c1ea807ca0b73b143248eb0a0b3369439f8da2a0af399439f8e68a0ab056c16a505382ce0b52828c8910f4941360fb904ca09f04ec0c5504d809a06440ee504b809a07e40ef504980be0e843b787f7911e1fda823c6ff208a13c4198882b0d021db44498718a08b1bfc3ea87dd0eda1da4449883309de13c433f85d10e31410e34684f2a083085c11d8165068540fe38386190d8a1c8281ec3df00f940ee81d871911261db43ea8875065e177c347503b8b9e174c347832f207321e444387d8a06f191422b503591461f52819c701051e1b6c19b90110e5940c680d853ea05f228c41c502d8eca22927e9cfd30a2140ae1868368a0530a6416a5027905611dc1c4876d1026122a812c4d30a7d408e2aa8570a0430cfc1a086990bda1c9a80fc6ed0d593ff67fe8c008ed71dac3f7501d82920cda80dcfdf107140660858184a02f1c2c23d853307f2142280ac70b08f614cc1fc8510a0271c04809500d8e0240343b68893200e1f5c3b288a520271cbc398867d0b9a1c4a803c3310d02401a808c8a5201f225c3eb500d8e021f5445083310d0e1cba805c28d065d40261898368a00f0ccc2e98712a00b0f6c2e450038e0220ac416876d0eca224c45287110b9a1caa800c21706813ffe0a4820f09de1a3419b4ffd980a3fee2948ff98d9e1c043978ff791421db441c8ff589b6150a7f9c3431fe30a7c1b04fef89b61be27f6c3f908f61442430c5e3114a0c8e44b886086430c8c03b83209fd7135c3698fe98d6e0c4c37c4fe78e063f9623b84ec9fc71c0c0a483329fc31fa47efc8a311413f7636d872e9fb71b6c7ecc8330e5e1da44554fd78a1e1aac1a14fd58a1e3f4e240848300553f462ab863f03ae165a2e1c6e70e9d17062e0807b0b85) (q (ReplayFast.packedGroup 6 0x1dc28b7c77310fe20428b6c28500f91e9e43f87a6a2c726e44dd807ca2c3032c03e51579fc20d9a8a9c13f00f944d613f863904cd449e7f386bb0ba21c42873c309060203ac0988116a13b0fe484e50a38e1619041fc874f0d3a1422817d14b0a1e18042418481043208540154fe5854e0a9486a4cfd8e12190c873485f8e060a3c0a4901d09de1f7e3ef87f1106920ae38486e30c761d2238cc7051fb91606817882a85c31b847f24157a1461c645448cfd155e055c566861f22a50926069818a82af33f455787030e322a243b28acf0b02055c85186030bda17a42f385e521760d4c1aa874314ee27fc30b8ac704e618ac30e862315722a5c35c83e90e2222644498249110e228c3e5882b10be13c4276824302f21a1434682e0a17744d43a450b7910e208a67ec71919fa2a2238cc71921751f5e29790c68e63035c03e472d8fe21f7a38cc7190a3a188c54b87050e5a2b3c8ab8893114620ac29b8aaf07d20524278472d8c2e2b1c31487190a3a1c148b187308e331c1438c8acf22ae224c45188a1224e1cb455787d70d0e0d248b047d78c2e42dc563472d8c2e2b1c31490c70a562a8c3eb872ca24f185c5638719159e188c54b91571126228c450882b0c521c142399127155e0fa4276852b22da1f5c55151278e0a11ec8938aa28faf1b5c56086cd0bce17941da916f0fae165a8b7c6170c3a17ac2f385e5076a11342c783df0b9545b630b8ac70e322b3c31487050e5a458e45088a31126455a38cc3490e311f363e687d590e2214a38cd0a30bd217943a3869d0dce29dc147912515461b3430e8ab90d721c1430185eb0e3240ec449847911462abc3ea91630a2145ae2698fc6a147188485186170ea545a645087d522cb1c043968687065d457638091278db21cb2851d0bb22ba2abc29b90a31512457455783490e0a180c2f485e522ca29dc2e1835713fe083c8b487d51146449a8b4c7050c0617ac2f48333065e050c34085110e2611ec44a8aa3112e149c26991679076150a8b2c705051e4584239847b15461b8435d903aa2c7050c19851618e0a17ac2f485110286455c198915fa06a224a8aed0a315121884566915722b7224c8acc8a30faa20ac1a49042a14f1c1485350438e0a05247f183310bc2410a8abc7050c061c4435c861d1571441e23c851f09d9440e38281490a4613c2851c5ed0b021cfc2f490a302860d02851c5ed19fa2abc2c08539154611e42f590a3159a1bfc0ab86030bca13bc883882aa14733f455787030eca2b3c2c081570e1a440c30f8613152e2b1c1f4845d21461cfc1a0814309e21db6415876d22ab20e42a251038eca2b3c2c0870d22aa1cfc39d9102a2ab1c34392851922a7428c54b51518e1a1c8434c833ca2071804354833c9fb3225c41d4cfd8b021d9429b8ace8ecb33f44168765114a440c4ff821d0e02055c3868fdd14ee0a7c1a8833c99fb1c040ab8fd919fa17648a88aaf09da1a1439751519fb23e04566858102ae14cc8918aa29fb33f6430185eb0bca3e0456687011142441e3b68893220d453e36b862d0e5545360eb8264a29717dc353850ea28f0fe430051279126449a7f6c26d06d53f9608582e09fb721048654fd99fb6440c4ff821d02ae1c3448389030296054c0a78aaf21923f627edd10313fe08740ab870d120e240c1a186a91fb644fc7ec8aae9fb7055c380910313fe0874386834106a229dc7ee83430d5222843b688931f022b343808fdb155e14547f64fdba20627fc10e81570e1a3f668a38fe69f03440c4ff821d0e02055c38686211fb20d041a186990e4e1c8428c8517152e2abc1f48f811fc93f6688189ff043a1c040ab870d1fb60cf41a88a770db63f64386910313fe08743108153155e240c483814b029e43248a381430e02055c23b84f4a28f0f948a0c6450c013f6e0a98aaf0c421c040ab870d0d320a7c3938a771fb645028a1c59b0c99444e1028328a207450c881914302861c040ab91130c621c040ab9146a293119c2285147914a1cc28a2c3db00f9450e11f87291fe71c3410b8ff30681450623b84ed07d2146454b513f8e1a3f541a18fd7054a0a9c86c513d8c261d6a3bac77500bd3f5638685ff0442088c7ea4cfd8e0233f23e9c8370fa544ee23c84a0a273162c2e351378c2a19c289ac69f067944ce314872a90cb21942f151318c6a1d1a897c617225b0fe487d512b8c72098a894c10b1c11449e35d8712a24b1b943a351238dfe1b6439750d78e1a1aac15282a721ae1442890c765112942e638183e90c1e42e288fc21d0c014476386821d06aa190c19e869f0e9d44663119118a237085c88cc0a50471445e451882aa1971c0c27884ef0bb2432a889c765105a11dc2774cfd82ae1cc22c0c5810e1a33f4557851702a6142c28686970bd61c9a67ec58102ae1c0c67e8a9707d2428c7f2858102ae20ac416876d0eca20e44529113158e445622e8544a2271d445678fdd0e5e43c4398863114ee1b6456089ff154643b61da8fd0a1470fa43818157207e2ae42a6860d1fca0e2435f882b0eda200442384070ac2116422e8599158e184c31b86709f03055c415882d0eda1d9441c88a50a8a11745638751159e3f743988a770c620d444ff4cfd8b021c3430f85190e4e1a6467e8217068533f638685810a32187c23b87270d321c940ab8cfd0e06050c277882d0eca) (ReplayFast.packedGroup 6 0x1340ec41db809a076a0eec04d03b9078602681e0876f013c1db474b8e121d2a3a4c7090e911d36384874c8e8f1c243a3474f8e121d3a2e1c7090b85077e02681de8a1b1c2c286450b8e16142a1a2c70d0689144638585108a131c2c284450f8e16143a391c7070e4506762ad819c870315641c045978aae165a08bc04b022d04660258118823b012c08e411b8096046a05ac0490169040601c8100822b012c08a45738aaa15ca2cac5570b29164e2ab85928b23155c2c8458f8aae163a0dbc03b036d0e4e01e8392872300f41c84397807a0e5a1cac03d07290e6601e8398867b1c3419e433f8e1a0cfa1a0c70d06810d0e38683428aeb15542ba45778aaa15da393c7070e4d1c9638387248e431c1c390471f8e0e1c7a00dc03b0035228630b91a090471c2c8a547a5809a43822b8cb1f0ae21e9458e8afb09ce149c26b8fc70a6e2c1430186ff0c3a188c5878aed0d720fa43889095220d1e9658b8afb0f4a2c742ce861d161d1e9658b8a0f0dfe2c843d288a11146220436e8b1d0d6237622b8cb1f0ae22c5c57d86dd163a1ac43208b2121e2228445188811bb22c5c5078b2121e2229c443882315f614c449489fd03be32424fecb1d18962bea494cb1d162e1674587859915f61b7449581b90af647b4120892900fa27f4379909e925306c410547a58a621cca2b8c929162e2bec36e8a0f0c5e153c58f86ff1256046c58e85710d6201cc67685c10aaa214c3d2857f1bb7214445188811bb3135437a4853963a2bec27384d71e251e9658e8b1715f61b74507862f0a9e046c12087a519de2c842988733114222a445188711102214c37a849b0af933be58e8afb0e12022c27384d71b0533b636e862f0a9e340c6808f191c16022c6c582411dfe15fc0f088510052228c1db88811f5a126c37a4c9186c23bc23afc75f001d24a64948afb12562c742b88c4b89ca2c5c2ce8b0f0aaa24ac49686f31df641340f090e31daa0094364810114ea0ac46db492d89aa3ce2494cb17037216644958b1d0ae2167410581b1161d1e966a08c491896022a2b8c5c91922077c08d807d0ae21e946008b1d14ba37645e247a58b9247b22b8c11b03be15c46008b1d14ba47845e2457199de046c0ef8571141e1e9477586f309ca3bea3d2cb170b3a2c3c2d28afb03e602dc12081bd13fa1bcc6ed87a5020e375a3d2c92d1252017c3b888910f4a33b26edc0c709ce360a676c9290626068453a81b51c8d27f66b480c71cf515c6677811b03be17246ed8ddf14ae33b42ce857b1bce31245278df9061e0edc4fe83750d9215c26efc1bf177e042c1888de69bb70c447754cef8236077c2e48cef18022c7452e8bc50216376a677c1df0b9233bc5078eff0482362c0638ec499df17248ee4ced821628ea648c1df19da377c6488cef025e416c7344ddf99da077c08d8cef1923284458c82731e32166c588855503be3b7c648857b1e1a0edc1fb8f090c02085c1ac4cef99de47946ef4cefa3c647947a182db1c1533b60ef91eb19da476c09e8e6899db01c48f391e323d216843248a0d19de33b41208d7d011702d4044808b0c0147a68f4813d1d8947be02f80f90f161dc28f4c27323d147ae0ef91eb23db13948ed51eba3ce47ac2d08273141947ae13984e723d3281c26b8fc8a3cf47748f2811b0266476c3248f330de63ed28f2d1e51dbe3c0c16d8de0a3cb478c3248f3305b637f28f1ceff0c923be26efcedd1e020b6c6ef51e1837e042c6ee4dd9821606fc6ec4ddb837e376a8efc5a123bb0c447a151db9e323c4c3798f02a3b3298c1398c0ca3af0edc2ac837d0d5947562fc822304421ab48e9c47d08fe00aa8e8c5f90bee024486451cf803e12128e6c049009a0992399c62f0dae1cca8e5c285237546a66ba82411de13e768d48f9c9c873a742af8e42a393085c0ae8238a38f0f4c1ec8380a38b18dc8e1c3ef08a5006e032801b036d4706025804d061146fe70b8dd102f2355a8dec63708ce19da8ddc63708da19da8dccfdf108d3f662a7862f0dbe46e244acfd9112946e60df857ea1271bfc84951b78d72182c389c6ff0e2546d610b8236a3673b446d982b11e4d46c601c803b186231e41588c949fc33f841b44ec7a0de0d6242ac28b061a153431786df037e3b1c16e85990f9e15fc3f88854a2d3083c85347158dfe1c52805c20f20153b861a98ee0a1271c4c8499168a35f14ac39551ad913e1dac1b350f58dfe43d438951ab894e1ab28d4cef30af63e328d3c28d056d46963e6919ea34700dc01d9198a34300dc01d827f042608da8cfc28b061a0b728cec5f50ced1fbe3f7868f0fe221f281cd0390d1d46268c4805ea337017c8c4809aa333085c11d4ee18c6a1d22763c03b007a3b1c774855f1dc1465e3198590a32b40d43f4509ba136101a8c9c29f06012136438884ca3231c24386825506bd1dce43f877300bd45be8b7805ea2e3017c8b881a0a31f212c4438898a31b04c403e518b849e076a3c9c88f0f2545f609d917c90ef225c43b868e8f1722443c551898efa1dc23e5c8870f95461e3608879910e21e434747c1912e1f023c2c88f0f0946163ea87da904b1b7424f88250af9460e384870b0a75203e407877d91221df28c0c35f060145fe09e917d81a601f28bdc0d500f945e60508238a2ef0d341a48a82a2eb0e0c2455173932e265403e5171a0a2))) (q (ReplayFast.packedGroup 6 0x135c8ff91e90a6e2c848fd9203963e47b6362861923d947ee8f28b17229e229489086b123f647ac57651e989ce2bec58e84d723ca2c1423c8cfb163e47a457683e922fa13b267dcb0509ae33e467d864523ca40bc57683ef0c3648061098600a3ff2c7458b8b0f0b8216747e451fd851a0cda8fdcafb09c2134c28a8fc4a3f3111c32291e5162e14e42998b21160a453c45290db163a47dc58f91e9203a2bb28fbc8a522421ac485c88410e222bb40a4860b07de2b748588b0ea3eb15848f9c48b23e3206c42751ed8a2e1c7a8f5c60f0e2147a658e84e909b6479e28c8fc4888f111c8f2c51d0a52149c59091e115f5466e3588824a05f1ac47d5c60f233642543884447888e2c5c7d591c523c240ba8f1cb1d09d2136c7e351e18c82420a8e2cb1d15f6139c26b8fc69f572c7422c8a0f087a3eac58f91c50a722c8439988ab0ed2477626d853ea38b2c7408d8afb09ce135c6c18e0302f23ae471780d502be47142384faba3ba2c8439988a52242436c7d551dd963a14e429b811b15f6139c58284d708f2360c701853f02f2472e41d90db09dd471e28c91c58c3e1c928dec4ab09cd46863b4853ea33711e48cbc3e909d9376e28e9126888f111c6ed918b8dca14e4893517da22e452e41c85428b8b081c2e250e98916439e40b882ea0971324820c0eb02293eae58e86b109d2209426d8fc515da225c28a8b049f4b2c742cc8f718d6a3bf626d86f49bb72c7427484db06c23dfa412c60f21ed1bc626384c508fe04522b8c6bf21c9111e58b8a0f0c5e046c2b88f71088e2c7c58e91310de2186458786b30b3a376a378c5711ee23e948988b1d15f6046c58b8a0f0c5e3bf47a18ddb0cfe1bc48be88249f4b15c47b88447163e2c5c57d811b141e18bc59087331152229c3ea885b163a44c487390410d5e1b1487491349ee3149c57d44478ae244c458e86b102362c5c507862f088e376c2ce8b0f0c3a3bf658b8b1d0b3a2c3c898904b1dfa3dc48988b1d15f6190427384d71f4a1104854914a9ee32c741cd857b1dd61bcc27391069dfb412c58b91271dfa1a442bd902321523eaa6edcb1d15f6382c7b88b1715f61b746ed857ca2fb2bec08d8e0b1ee3126c2738fc89923083c19b44478d62412c58b8afb0236283c3178b210e6622a44538c910faa216c81791350b3a15ec5878f71088e1104854861d2297155481185750d26089430051358dba15f437a849b1c1544c610385c8a24f19043a34f7186c23dc2677c0a92175113e2f9844e8ae324bc2b88621125e15c458e8afb162e33bc2cc859d161e1b148118573209a139485484d5220f3bec2bd8fa4a1e73d043798fc6a1530dd41db4cef925e42a43208b1d15f6283c42984e709ae33e47e485c900e607f467782411df542a64978571162e2bec36e8a0f164214c439988a9114e216c58e90e720821abc36290a9161d43a62ce8b0ea1cf2c744268b170c06186430f8b0f15da1acc2ce90e58712158285dc75f0ec542a62ce8dd8a0832c8457d85310e3e145c29d902f86c23e1280ec3e91fcd402e31e90f2a00f00bc8cd4fdd8e1640ba7ebc20106493f4e38690409dc31bfc81d408b8092022a412c54f1049228e8e090e6912f1bfc89348918e163f4a447c6ff200d221e38490ba910b1c347eb487f8e0a4072399c7010e6521f63848ee090f71c2487248758e0a402a438c04d231521be102917c90cf1c0c88342d782620b5a432c6232151214638490e890931c047ee43338e0a0cca2b0c54d0ac103e601880f88afb153c2be41a38066068a0d2c0330349068601981a0871700d41c54099805e026204ac02f0129025e0178096813700bc04d410d80860432056c0410159070e02281c2838b01140e241c1808a07020e3c045038d0e8e02383a2874b011c1d243a1808e0e821d4c04707510e9e02383a68e5f1c04397457f8a9e15fa401c8971005205644b88149087225c424477791461dda40fc8a310a11fee451881e8f93228c3e4479b91461e6a3d4c8670f511e0643387808feb219c3fd400f90fe003a3f8c87f0fe91ec643f87b08f1b21fc3c647cf8fe21f3a3e3c7f10f8d1e863f887a0904f210c413481b9086206a404c84310111e7e421879e90c721c4432485d90e221ba42dc88711091f0e44387c2902f221c40b484b910e212a3f3c7e710b91ffe3f387fe906f20dc42d47e5906e1f923dec8370f791ece41b87b28f5720dc3d5476191221d823afc88f0ebd1eb644787ac8d1f21f4347477990f61a3a3bbc8750d1d178e43185e280bf1de402f47718eee017a3b7c77100bd1d8e3b7805e801f1d8c00747618ec2003a892c3890c1a1afc20680930476067c2b3482d8a5e0524198868d0e020ccc2f086870bb61cac4528897105a13d2197c705065d0cde382833686631c1419843358e0a0cd2388c6ff0e211c5e37f871689e31c0c27844f58e0613d2276c70309d913be38184ee89e71c0c27945638a9a158a2b2c54d0ac9159e2a68566a237185c8e551058ab2471a850c04b2141438e2ab9196a1c3119c8e250cd8c2a46f2851c623223540063869000a13b1c2c84e508f842644d2846c7092209422e3849130a10b14dc85150838e124492830c04b2105094e0fc82529dff07dc8454ed5809a423a6efc55521c533b601c908c9897085c86647b780961eda4fec70d210924a60fe906083b3) (q (ReplayFast.packedGroup 6 0x4a9658e8a7506420c4c79d4fa789363e9a951c1b510c94a862a1929f8ed2222a94ec07108e14a6e14c82d0a53314542385297825e045284ec527213a2bea94ac1b50c3a15da949c07109d14a4632090bc888f1d74223528f8d7647ac84a901ca51b1744388528b82a644fa944c3f324bd4926924875b088d4a1e0a99278a50b1884393528382a64082940c475091549fe36c84d324fb1cbc80d8542a49314dc924527b842e0cf293cc3f30a2a143a937c2990d5949a635d84d324cf481438a524d868608741b05249a4d21abc58287030a3a111c9248b1f0d8e1b1458e8a75161e11dc26d854d244a2bb49338b210d9e0aac41788a724990aae40b885b10f2123415586f8a493111c38792490ea545be8b78462a4d31474934853b160a49bc5768b21203a20cc455914f1ffa1ba41da863d0b1e166458e925b8d6a136c92d526fa4de111a93bc8a522421c4293ac60b0d721c42937d26f163e49ce30f85190e4d49c627788351066445c3d088ab1072061c8a790c70a8a029c7fe862508b20ed4228526f8e1e1d4a934cb1d160a14749348aed24db136c935d17d203949a62239249163e499e39f8b1d09b614e426f85191ef549269248b04a4cb085c4fe5263835608d292ac6cf2497497480e51e788ee492a8f2c3b50899111e22391e70c7a47948fb8b21163a1ad426d8fc709be0ed4374858f0b32496a913c379072147de371863b0e8d479e22392270d2218f428e91f7163e1b1458e8b0f09b6479c59086cf24aa14cc57d84df248a3f142898aeca4ab111c91391f7163e1b1458791e7163a136c35786910c7a1474582853b08ee48941da8aed0b1e165c0fe85190b960f847e251e7963a136c28e85390a6e2bec26f8b05226a479c57651f7888e489c357863d0a3a2c749318b2123ee2c14299925515f5498e35786910c7a147429c853715f62c14921c4790da6135c44b88211106490a930c5990b1d497e31180a50855497641988ab0e5d492e35d8897200613b4452924aa4b71b3c37a925991023f7c39751f78d9e47dc397525789ae150a913d2270a6614dc57d8b2109a62c7426f86b524aa2c7c28b8fc4a4ab134c36c851d24a7150c928c83b107244847ef87110b9a1caa913c4470c7a14745828477244e2c8429d83b50dd2163c2cc8b1d0d9e136c35a86f51106220486d924f9fbe4936276924b8bb21caa913c51d0a722bec269922724922c7a921d2430de9489e23b9226a493147429c921f15f5491e8ba8428a48b0e2430686bf08ea122c40c8813109a1fec2b09243893e49062cc839b0b1d48fe41984eea463054c1a145958b1e16542f2863f1bbe48c40ec523da1221c4a91dc63f0b1d48e640d889ca46306442b9522f86420c4c79c5215a2be0cc2902c89d23ff1da42a151ed8c1a134c35f84750712122c20388071031466e4138778a26b1acc23c84d524493fde31d86e307a60f842c74fa58c761b8c2cb858f19f707f42e54b1783fa07623ead0db09d9111e3ea91e5163a111c90a8afa888f1f542238b1d162e478484e8b210a2e145458f919b15d91b7635d91ea888f47943ea844700f62c5c5828b1d19f6453c59091e115f61b7426b83e11f8d33ee8f28b17163a1b4445391ff10b63e923eac44700f23fdc08d8afb19f62c7c28e8b17240a14dc590862d229e22a445387d510b647b489a471f8c321b1438f52059fee33ec58f844700f61b7481f85c09fef147458b85390a662c8458286d7229e229c452881710b6436c8908b1d09b61ad4917920499f73fdc9188afb163a1474223807b00f201d449587090c8214dc58286dd205e0f7c2e0905d07c22bb42aa8cfb0c360fbc91bc08b08a148d637a9233903e2202918cb170a3a462c590914f114a225c2998b04a45f166437a522d9d723a9c24d8dd6a4571c04146872b10ee2292914c30b059d478e30c91e2a44f40fc3908b0f0c3e1afc5769225871243a2901c08701694716890888290a704c408a444790a6111c8f28b1d24062c848f08afb238a135c09f8fc6a44704fc27448538a3a111c4298b2124072c5c8a788a710b61b5c1858b1d244247a458791ff160a480c3588feea3ff229489090db114e216c40b9204a3d31acc2ce86f69df7085c1a148538a6e111c910853915f62c7426b8b170dba01dc10281fb09ce214c7e491ff1df6441c8f48449141e09046c152218412172290fc4d3243b225c8b3431f840a0c7a90dc21d0679486690384f09d6f39442bd8eb6a42f1674872c60d21c943a6874901ca42706d4167520da1b64072879d0f31f9d481e84a8712888f111c9038afb2426483290ac4d709be3f1a906d1e509a648347e35213a40e111c03b85c90dba14dc7fbcb21162e3fdc58e5211a2fa47ea36ecafb163a135c26f91ff1f921b7481f8b1e8dbb2c1423c84d7162e1b748f2889719f620840ef849f0736441a44bd0db2242225a907c38909a611d435f848aa40f47942238077163a17249038fcf21e6483609e8ec2a41704343c98762a40f479458b844700ee2c742e4918b1642453c452912121b6229c42d8817240d3fde8f28ff7229d48263b48ff4a40f14cc58292058da2136c35a8477203a1bd444b848b15da167458f83830c3e2c3c8f1c6c5204544d658e8b17161e1704359859d2269111e8f2844723c547ee1f48866a3f3190c3a64447888e47e457d8b1d09ce) (ReplayFast.packedGroup 6 0x4cd610e89fca61f2f9c29d914f1092431c5ed84470c620ed47e88a44a5fb22749a58be70a2a1b745d052c58d621c52687c47525b92ede14f8353067d15c65db85710a324c3c2b88d0f0292445c41c92c4a4e3134c2a14d0f906622ac5db85190ae2343c938875b207e4cb499a527189d614ec5b492711092453c8638441088e2d7431893409a1f445c41c88350e5a1e845db85190ae24cf439f92c5269e343a6c8c60d260d343e0c381851a1e38440b292fd26a23452687c16902be05ac6c88d0f26a3036c09080b900fe03e404a933f8f021e3a99ec8350e5a40fc99f86210e421abc363934f158e136c99e534f851a0d1c198533f96aa1afc99f534d80e20a1a9a3c351267708741a2526186fa121289dc3e9081915c689d8bb709d614ec2b892610eb64d12930d30b02861a6477d45718eb620cc4558831109a146481f93351092431c8a7872f088e173431286310d9a4bb42b8926114ad4bde367872ea4e31cbc3429270a5cf042c370934c910f0d54443513ba5a62edc381844725ee4c2c0a1851922761cfc19f82890a7211dc27683e916ee2e7435a92e6a2771c0c81f853908ee13b41f48b77171a042c37084d30d7e44ec973882105164cec99e85ed263d4c8e41e8542a5ef445c41c85390a8628b626984db178915c6527857114594bb614f835124354ae636c872ea55b052495c480f901e025a923c0eb022d2ede9238bb7255a2d9c0a4910309de17842ec86850d1a11e419b8bc70e5a14e4456872b18214ab65db84eb255a30449918769268d4ab695692d3853e0d4c93d52ad976e111c29c8bc709a6042c370913b1fb7150c3fd8838976f491c2758bb7255a14ec9698fdb088d4b4e9768b690db6479a956cbb7248e4c2c0a4921f25592ede9238bb7053e4c2c0a18efaa59b1a142ec84ec976f13ac22392d3176e1b6c966814325ee17d4322836106814bde27592f70a35491e275883326461d74923534d861a0a2c16f52ed82924bb2991c8ab0e5214ec9a5914f1092431c60184470c624c8a9a5c8ab113a431c39785cd0cfa1c42999c149111d4b8608582dea5730d2492452b58dce0d4c3a45247a22e20e492393330a85491e419889d25c214e4923814925722d9a923c4eb0a3614e41f78477256a21ec923488f8692223a923d117107220d4396882f102e4d2c5e38b6714be134c98b85410d0211640528623248d4d2e419889d25714d261078fe2a5731aec38a921f06922cfa95ad2b90d9a111c29c8477105e42dc95a8bc725ba3032962c54309b62d9295cc44709d6146c41a872d10622134417870308ee4ad45b392b9258a0a3c42f8643066208343a480a50c460d1c43282391592067c0d581b5210e2fdc35f856325a216642c88c02a56b1aec95a52ed86924bb295ac833113a1c4496292b4a5c313ac41790b725c24c3422392d325662f1a970c4eb222e20e437292e125a64d1e7fa8c0ca5c30a7c1a992e0a68b18843905343853e1ab2996c83510661cb4455932ca6833f4450f530f88ee407498784eea67f2d9426d8477166248945aa533d88ee2a549128ab6a6771c0c27784ed028617741f48343171a0a2435f8876a673067c2b153378c7a1ba41da858ea66b2e845fc84770d7e4894999c4db181d4ca62f083369fb74ccc7ed8149112e2294994533396d24cc60a4930aa65f2294807887ea65b431c995c72f0bb61a1c19b532996d2453c7fe83b51fa24c9450f5327869621d2992c631218d4c8e1da8fd114bd4c8635d8714a63f1b1c390531d86160c0a43dc6e70c8621ea98dc6d110f14c6615081daa62f083c43f5315842608e2133c21304cd4c4e36486aca623052419a530f82922cc2986c353053e1b9c970d2e10e914c2e23b84eea613190c1aa874ea60f0e242b35305836a0b52981c299249a4b3a969cbb725a54c063078a950532180c307860b171a4bfe0da8fd2a5fb058c0af8d9aa5f30a648ea89fc976f4be45db502b869a40aa97dd1eb0e2a0d3454a52f98286146c32092f787de085c311906f0d520d0a5dbcbb7088d4bd618886f8976f146c29c84770c820fbc277883510661e8444e90190d761c4430590b1176d4bce1f49102a5e33fdc27452138d92484a977c71121221cba930c3b524c14bb61479248a5d747541a151e58c7a4792974c61b0d92408a973c47702161b84269913b1042436c43b92e58bba13b2971c81510414b862fa833ca5bf18c452b52dd82164b6e26a84a0a007400c7ed52d9825a045296bc1b50ae54b5637485908f9b1b7c0df8fd90f9a0b72969cc0f22cf225c26d9166a5a3153c36f8878a59f0a6419f52cd90821cba965c5e109e14b262cc8590a58f0a3c0a483370bc2440a962c5d10ba60a3c0a483370fbe440a961c26d21450b8614782e0a58301ec03b84e89de306fc778519ba336128295fc10b0dc2138e23a84e2a57b1ac48f552bb821644ea95cca5f16ce083c23b885ea56f17fc11c52b588ee13bc41790b70a722cfc959c10b0dc2134c89d52ad8a722cfa952c28f066149268228330a13b04cc08d468f8f8e1a3a576c1fb03bd221e321821d110d111e2238aed2492148c58285172139434639e873921a241ba576d249088e4a9457692ad160a2c7426d85171f823aec958c13d09d24abe03a818aa55b49b458e52a5888e492428c92a525571b1c93952a9a12a13c2953c13b064d)))) (q (q (ReplayFast.packedGroup 6 0x3ae20d1cdfd23c2191c78c81a31aba05f40bf8e1d1bae1edc075887b022e3ef603b934c834737f40d18d1e9c8f10d43d8c6410c01068e06486471e660a1c10281f903fe081c0f18dfd01361dfc7628e471cae39ec3d387b1031e068a799c64304aa1d3278ccdfd1cd138ae09e818a9bfb3c648fb8fbd27724f0c799887b02be3efc0c5812f1bfa14f4717817b1c0537f6715817b1bf93efe323807500e6034c2e492a7277d3cce9dc8fbd1e3247848fb8647278201d403980d30b924ef47df82730c923ed49e38f33254e4f263739126a78f1bcc2938a3ca7834ee47de8f1923ee4eec9e053c5892e1bcc2bd8bc0a783191c0c5904f00ee172414393bf9f7e4ef43248f5b06c63cca9dcd1e109bd3ef68f08fbd255f04f495793b89f7b4f0478c91e1277e3ef47e38fcd08ba191c9e293bd04e628bc26b8a26a77f3ef47e6845d047e05ac9df53c581a60a1c0b48205040e07fc7b482cd1b7a3d047e782af0de62a5a9e0c6231e3247848fb80a527814f0e7dd853d1f894f0632083ef089a42a421453bf9f7a3f1c699846101363f343bf877b02d2057c3c687851ed236f471a80ad025203746c480f9018e0abc8278f40a513145494451c38c82470a7dfcfbf0a7a3f229decf171e2614f47874f19a3c247dc384864701aa1904893874d0d361b9c78c818b00f24ebe23883ef23b7188c9004f1981aa191c78c827323b64ef41ef93aea77b03549de93b91f8e062c09d852714714ef606a93bb80f2062a8edc0d50c8e4eec238807900f60f7c19391daa7770354323846527764ebe9d785c8a77703549d792a723b7134c51cca071472477c51e4f1981aa3c649dd84709e3301e403d83df07a20f7419381df050e3c647868f1323b63b7c78b857b092e2f029ddc3ef217a0d629dcc13d09cd4ede2cd8bc0a76b40d49d9c7e906d14ec60698287275f01dc0c553ad82da08ea0d1c1a30342166c18681c4a187181c86153ab80f60a1a887d02b221e4ea630386bd069a1c4a9d3c2d902164d4c70153a58dd618fc0eb8590a74717ac2ff8234a7431884210c6c70e4d105620a84210c010c1e0f680330086048c3ba42ff860e1a7c17f539f8252036c24d810ca73b0fbc215539b8c4610b283bc7ad038503c607886aca0e306540db4e8d8ad606da745c0f9000e025271ec4b3022d1e4617882e50d591e0e17a86ac80bb1eac3c1400d80ba3a4400683b909d11e1e2b683948337105c1c8405d877e3a3402783c51d160f2474783cd1d2e003402b84391a9e0174200841b08d234548a2807f03fa081c7268e5d048202b40cd809680bb0efc74683c51d160ee402e400d801a3a441df8e8d079a3a5c3c883c51d160f2474783b900e20dd43c384171d251e460068e91078a3a2c1df8e8d06ea0f2474783cd1d2e01dc1dc90a927420e423c3c4710b6a0e4a2bcc7ab0f21003600684de83371df43c3400d80e200349cf405d86ea0e42006c1331b9204e46cd80db027e39b403b93a31d16066c747800d20ee12ac21c93a51d290036233849500b601741dc93a10b92172c74685790aba15b471e82b101f21e243c787f70f520ea400681a483370fbc9d18e8b02663724031806b00ee0ee462f8c61077a0f2c7468e97094e12c42558375076a3a549cd90710b921ab431b90e10c0202240cd802b01e24e729d2c17f1a9d4e8e03b83b9078e0eec1e18e971d1a3a3c9d0c3b508ce17229cfc3b927464e849cf8e8ea7430ee41de83c327423a329d1c3b91d2e41dc1e393a1875e0e44745539f88e219a474c40ad80fe02b29cec17b1c214e6e2b48394a2cb3f7c81a9164a7331aa434d8304a72f1a0c3459395a16a4e4e808832ea723085c77d8299054a08e411d938f83fe06da861d0c30e214e3687c9340a7170a2c18682b6a713034c8275145807a45129c3c77500be1e5c3ff810d00160e829c2c56d07314e0e23d84c8a703122c40a8882a6ff2cf41a48bc2a6fb216c37b4827904e222a9bdc6d309ae147c24f53798b9a42d29bbc6d50da62bfa9bac77711014dce8c78560a6e31a1c1974da7806200d40198da6838f079c0e3536f826e0b529b6c0c904aa4644045536b85d2046a9b4c07300e20ca29b3c2e902620c9a9b2d1d309914d8e07a802aa6c3083c123535f810a02d29aec079064d42a61e790a8a6ab0854300530f90b6229a980c18f03414bee01e8037085115c698785150a2e13ec2b8935d26024d7c35d92fb11263f7c424935525da111a980c2a905320d0c10e930126bf49fc5e35301a6021aec93b9354a6bb14cc98752fda18e4b7680d85448ae34c3c28b92dd0ae2304497e87690a86134c2998bc8a6b7085c9ab9344a6b31c3414f901ea6af1a641a15355a64a4d529a3c29f268d4d568918a3aa6a704bc08d53518c7a07542cb530f8ae24b7498788ab0ed2150c26d8be2a68318f430052dda682145c96e52e382f2353a96ec57125c61cdc39f8be30d6a136c2a1883d216e216c96e853917594b8e2b893410a322e0c986903f088e2f4c35f83890a722eb4269847502161b8425092e309154d0629b9340a63b0a2c96852dd8da611d426a92dd0942111c37c8103053e4c729a0c57117ca14e49a0873f267a2eb4223810b2002057c3db8dc8a6832eb4986844702164d0410b834305320a9c556811d069a37aa9a0c15f0f6e375a7edc4d31fb6138a99ec29f24f5) (q (ReplayFast.packedGroup 6 0xe5278cc8370ee1362e120841c9af31b7c7ec81bf234935de1eb83929abf0a0c1048672883f034420f4cf5a112098a672c201036d311e6728cf50936311a6a0c27f0ce50cc641a872d066134e63a8908a984b1b1439349b182a2053401549298c521b3c85a49058d924b5a261c3d51e310b2e0218d41008a35840238d79098624a41768d69120a1b246138d8313620f541e78d8b059635da4d8c6c9008a35840238d791afa35dc78c8d8b059726c46af8489059634e2482c0471af224146138d82920b33b469c80471af212246bb83cf19da34e426180471af20dd44828d7c9253130c0238d79125212cc6c18c25227234e4a238d7706ea35f436489058ad224146c55447a27234e40238d79125212cc2448d82a27330940238d79125212cc6c184c3008a358467682cb05921b246af8d691afa35dc4d88d8b1e3307f489c49b18de6157c4d84d7d86ea0e52612c0471af224a42598d83097e36241e8853d1af924a60238d79184a360c4948079079e04646bb80e3091234e2494cc251b06011c6bc80451ac224a46c5811d0986009c0718d39120a1b241ca84891aed241626180451ac23c646b486f3120a12241588d771abe15bc1ca4c25808e35e40998c24984f04cc2598c2587a613922c6c3f908a5130e6ae812f008a35840238d79184e309426194470b1a512683b8114a88f01146b080471af2309c6129297004e009407681dd097601ec1db44c39aba04bc0228d61008e35e46138c2505ee0bf417a82ed0b0a045c25dc4bb09861ab2a22c1fb03b91e0e8308783022933b60968ceca6f711e49bd45958d3e1a6481183750b29510e152822106792c5e2cb8b170b1d51062bb8203204550fe30d838f0aed50f6311823aa79b1acc9e640cf819e035c214513f82a6145489f501b89b61b3c80d8542a877031c90154398cce197430050d78d56435aa1bc5ff0442088c448543586a6170a9f8c38927e150ce1f7846723c950c61f98508a85f00940db53d78c1616749eb542d8c264c7a33dc8810df119e633d85e50cf150ae0978116a8531aac27b85031faa0d12a13d09509e5509638891c50de9508e1da93372832133c2cb90a103fa00940ec54218a6a1d3aa0fd4030c955076098811aa1af14441ff90d6a83711ec2625419876a1ba426251af8db246baa0bc503227d505630e8238a82716a437a506d8aae41b2a08c3830ac14d0e38693428f771d44390427983e602fc04a82790efa1eeaa07d3cb0de950361c191f4a8171bd4919857ca8130a7407382d4a80f148c2a14487a16a176c19742b98f86216c43c82b9090e1be2a02c6f72807216c43651a78626469aa00c29f06794ffe20384590ce14ff62da86330ce14fee31a9082a7f34c3c85a468fa7160a2c34753f7a44e0e441ba84c4a7eb213441853f3a7de10329f8c561080e4fbe404884ea7db0f6c1cc53eb85161dda9f4c3db07254f9e419889d0e2d4f968ca8366a7c71c2437393e1852e1ab29efc80910e54f76314860908ba192a9edc6eb0d594f660c881d8a17f18a436785a9217e42d29ebc8a9114e213442d85630dee48a60cf9228a7ab09b49d753d38d3e0b3a9ded3bd11514f460da861d0469210e421886aa6fb4df445353cf8b52158c9e586f6a79b16a42b053cb9086220a9e4c84d26714f1e09e93c581aa062a9e1c29d01fa0b429e0c23d047206ac10c802aa77f166c2b053bd90ba1932951c21725454ee635e834b0e25406e80d872aa75f067c11a52d78c3a4b5a97cc70d25f142fe85f864aa69b1aec38851e188e2032c22b51db85620682883c11920ef03bc07686aca0d70fbc32291daa0b718fc1314e479c8e1d8a71ec1331c7910be2f285f30851109e21785eb084d4126152822106853f2630e85729e3304c40fd82ed06490e9e2bd81c3074e1ffc3da4ec7872a0e4430d906a9c8f1eb40e0823f016937f62f685ff085519561ef84710cc219543004a39858a04023dec6110b8d11563648576889f113c22a474d8c761d3a20ec7710f7a09e20d1cdfd03463b0a13ad0770f45068e6fe91e123ee191c0d18275083a3ac482d853d1d72391c2e4441da3c24f246fe8c7104ea1c24323841d0c864ebc03880cb02363c6220ed1e103464f2413a8dfd23ee19043a682730c8e28e423883ef18e23afc20e8ec6947301cc0388a390b92139c76293c71d7128e60398071064e39ea13ac1a31bfa09d4758905b0a7a0f8475c4275877201ec03c81a304ee09d46fe83dd07a20f5c51c887b064e39ec75c8ea71d423f24095804706e600d48244a3987a20f7c1ee81a304e637f48f08a391f933ae424b8ea69e6701ec9ae4a39a3ee449c03d80790dce0c9c51c41a39bfa191c0d1840108ba3ccc7e4807500f60a1c7344f339bfa478443d910700f2046c7348f331e333c646ae5107834611742008dfd0c8e3f267348eb1082b035c23841a39bfa47843238415034511868838fc8883f107c23844159cd2033c20a8eb10a7a3ae423082871f7f01ec723c07709c1118643d8f331aba3efc27381331e3110560678c710e1211846ae8e4710f6190c3a6824b082a11c47dfc07902363c660bf8dd69c8f033c3848287044e01ec320841508e11186384822f044e391a0d1cdfd23c247dc32381a3016e11847348d1f1d6202e46ae8f33050e01ec03b820703f2081421c84e71d8a395c73d8ea7278a) (ReplayFast.packedGroup 6 0x49be386926eaa570a6c14e90f8aa53146421055279df641bca92c14f02964322a91c61507de438404cc0992a430324045551f89b61be4342848aaa3b4304327426984e61932130c2690bea0982123c62b048d546e24f817b0945437e2a7862721bd54665718a251fa22d8aa8bc7230e4a1b1c0ab55158c323092a89d27b0c421a64393551193fa1b1c2f68726aa1f06b40ce550d913621342b353bf8c0a4efaa85c47b0a6a1422a84c6072771541e10c8090aa0b18cc2c75503897e045aa80c13105d20452a7fc39129ae0ddc22654fd8c2215ca1d3c0b5047e0e9aa7dd4b1076d03c607980f0a9ef01fca7b54f980ee01cc0c554f78172025aa7ac03507861dd2a79c3d300f953c63ff805ea9df0f5c20d8390a9db100404b51bd87a604f48de54ab8efe025c2008390a31302040609189295553ae33085ca847b04f42744233846617b411e54e9845218021d0c7f7074152a609e94a8a7b700940ec81db05464f6aa73c56d0b8d3b560ee8ed50b1d162e2c581dca9cb04fc19354e386e60e82a70c3db0729537e1ea83b6a9bb04fca6dc3e109c953663fb83a5092a046a989c2972625535e1ba83cf072113861ec84e0a9570304a5554d58102025aa69c6e50a72528aa68c3bd0741533e104807ca99b04f4063818aa99741dc08b54c985e60bec35654c781c6045aa62c2eb05c61ab2a61c6e70e9553061048328a97f0f7427354bd8026006403e54bb8022005c03e42bf858e0afc3564e8b8efa3a2aa5cc07100ea13a2a5bc377072552d615f81b6a96708242e342c182020b0416486aca96318f42c854af87ba04cc25784e08f0f0f6c3c354ad80fe52ae2028096a95300dc066807c901f0f0c05e840500fe203c23154a7886a10fc30054a587ba11c2a51c6410e9d52861a38874a93f1ac438951578a724c2212cc6db061a455c85a424d86f20e5a04cc24d04b2180202ec09900ba4c02a4ec0dd056203e2a4dc0290762076aa4cc56b2111525e09984af022d52560148025072a01e4080549380ea01cc1ca8029036d524625c80ef022d523e07590a0a913008405a547d83ca063c0d247f5841208042b940038fea1dd400183a0a5af0b24194503d81ae40f20cdc3d7033531e636386c5036d31d604390c8985b012c0269398985730ac63a8c95056630b2636c64918cd167e3c487f70745002e31086950e421c9c34d86a70bf215542ab85590a320e5c005859f18c64b5c0b1816d189a08ec11c8c1728ee4edc040948918de0b1404a8c6718b202e43378415183e0f741e8843d18d2319463684c50de6125c63c52d78b3e002c31086950e4e14643908c2928fa15542ac839718c617e40b28239182e5224633866f082a0f7496b5489880a030404d547d8b3e05bc04e85550c421a5439385190ab20e5c2fc94710d4e1aa4a3e948901ea4324a46c06700c613a2a44c4df0bde17dc0998c27095e13a4a43c3dd089951f696b8c28a8b308049b3459f8c421a5439385f90d5205ac0b4823b04724edc069904f05a1002e31086950e4e14642fc94710e4215542ab877f0f1a51f4a43823b047207fca3b93b70016057c2cf400b8552521c2aa8559072e1aa42ab869518c6305c6268c6f02c60f1c61482d128b2021c60f80b92912002c96b8405027e13a41ee8c66a8b3523407c812128b230e2a46c0d901b643240258c38a90f05940b58c4ca8fb1dfc3c686210d2a1c9ca43816b013a05b462e8c2901ba51f462c948b855e049c07c547d828617e4a38948b19ca51f411a548b985203743bf878d0d521a5415482d5035e03e4a44c12118be4d9c61c5487a90e050c31085f90472305c2cfd3890b3d521e0a186210bf2024c11d8239276e167c162938902dd30c64d590f11375167e31085f9047208ec9db85570aaa1a54390947703fe1aa477d87270a3215641cb947105a24f0c0b480ff18c631bc62f859f1862474406482870ea20d7a618c5f9047208ec0ff806700c213a461882868b3f15542ab827f04aa51fc8e889ab136616844d6400b81361dfc3c687f101f200140059007071616b42cf8b96a90b04fca41c3dd09d151fe2ab947f07122e74a40c59b172d51fe2d4859d07122e52a3ec6a70d5208141948063026251be07a90c899d751bc66d83c319d551ee07c8009034151e61599300a8ef19ac2e0547585da0772a39c0c526bd51c601d8037047551560408094a76f15542ad938ea0fb04e42744c798aaa155c5e293b7177130c633582830cde09fc83e4c2b98f230c41568c2a98f30abc1588c78a0fb156c2ab81db0bee155462c8c6918c631bc633907d18aa04ac01a81f50de60114a2a822b036e305c21482a9018210143ba8b97145e1f440df8318a8ab317462c86a90aaa1a5462982cf055a51529b7c32126de0c9aa37c3cb078e334aa36c18f22e151ae98790f0a8d31dcc3b7877f1d171e2c745546788460e5aa32c0c904aa0a1aa31c2c519c95186a01864c9b1719246c5545f98d231b429e8c66a8bb04fc1e984e8a8b701e403d8328a8b3012c07590c8a17f181485f5457956e167455f54558abe2ae2a29c5550aae08242e38079065133962aa855b19c95146098869b0d4e132c21b84c8a89f0f842e3544d8e7e1d6a549c3131525512e2aa855b040606da8fac60d071247d2a23ccdd091233e296bcc63091231a28d2c51f08f213ba89cc5550ab2))) (q (ReplayFast.packedGroup 6 0x567ab16c5eb0bfe08eab15c3792c3158a62aa861d252a57b4b0c5627a76a4a92ae4d5c902b1589601d80370465588e35a83892b624f2c9e645c38c860d5c2e156218146027c05a561f87f21432b0ec1b90b21585e22a96170ae54c4e94a89052626586e1bc9616a5b71b4c96d5619a52a2414b0bc3db07214c160138158a0c71b249824c978c2a418a3f7cc970fdd530609894c0ac2b1ba487150aba15657e2b09c161047558467328e0d02f6370a6e5c1ab047535466a8817f1b95583e6e7817f1aa9371e6a68dc702fe3a1ab06c0eb2a01582e0b78e0f1cee028404e817d016a352ab04cb1f04e6284ab03cd571ba205fc75d56059cee37140bf8d4a9a6b36346d1817f1a69573e18881bf2b9d580e0398071064d5716ae28acd061a2c8aae2c3112b890d061aa821d06815806a1b90d70685142e285850d0d5617fc1a14bf7981a2fdc2ce8c02abff16a460355fd8d3a144299dc355267557c635f83892be257e623b95f8abf721344039124a79f18149e755f987d213ca6d6cdad1e42122478e55f78f922202a49c86503fe08ac143949301ae109aafac6050b524f34af9c8430c9957c69fa8566abdf540408a80ff05a157b61bb8600abd70ddc1cb55e9840a0c9aaf3c6bf0c0a16a423b838907d215849fa84f2abcb18ac326524d86ee0e4219fd24d067d578e36984d50df15776aee8acf061a2c92af0c04f076600aaaefc59b1815207e40f8868a46f17d42fc85ff246d416e0eb905a9e5f16845f94daf9e6a36bc2448f2eabbb0c4c1888a7a8b2b11dc27945838d561a7c2ca856d2bba160c1bd90b0abbb2c5c2f98380abb7535c81183d5288157661bf8484abaf01d405a55d5a0fe574e85084ceaba30e44a20d4410b92408aae7c6d10c4e16842bf92330ded5736213842b007a4352ae5c131065157260118484ab8f1c0c23b8876ab8b0c4c53c53c9864e0b4a1a2d43721ae0d12891c531224546be297872e8fab46bc23c852b0faa22929dec5a90d6618149de892904da22a49e48234ab870f542e555c18c2e19da9e9c69127a5498e10a9262ab7f0a5c0d595b4ab7b04c408b55bb84e64ef2adcc5a9282d56de31c827f0c2e19cc11a8599033e56caadac21b03a20672ad9c60b0d72158aad8c5a92add4366355829d21b21442a0bc62b282d0726ad78215053606ac0ce8357049e07249d1959b0a121a5c9b755afab5626c4285850d09060ffc01555ad83aa0672ad5c48107fa1422ad4c3f3014a4e6aab7c6d52add569e01d806d007201ac19382ccab4b0fa49549274ab474dbc16755a180520df4abb559f83560672acec2991df5566eacd86ab0a11566e28685090d2e120416781ab136156669de86cf06c6564aacbc6172b2b085c11a55938b524df69be8928ab23184c428958f8d221c827a5cf1b1e96516cac6c2090b954ef63148605125216a49de558b861a3c6a7ecc59d1fb156261a48713112640d436d90a70bb648f2ac3c639042609fc30b8263211208d2ab1c8930bb6558aac2c2130c2e18028a1c2732285560e38990911091560636085a92719442630b83f922114e3e311943d271e08e290cc3e924315016a02864ca2a3188410b9150a47b48f485a557fa772457c993557d8b363f629c6c30f0daa1bda975c5572719402e38692ea90c3155c80545fb8e022182047c5fb011d43f630390fc80030efc000405d83ca0172160c137058149fe292927ea3ab1c348ea51d7809e475a3b3c6310ecd3ffe3828ffeaad70d1cab552818d764a02a0bc60704d14f6e3d293da89ef13dca0b53978baa4e5a687c6e11a1d487e28f921ea1d311dc87452258d7e4892abbc63b2aed559e309956680070494001517b809645eaa4ec1272939025e05f8096a627155498954ad817a52b2a3cc1e528f14b5e09b92d69abf185c6af51db83da476a2b8c51d0ae155ee2948848a3d31b448f44c258c3630929c3c203270d551e10195469d1b080c74654bf827a52faa5ac2012969531e09694c68b1707f42c551578dca455a980c1e526014f3630293cc947304dc51c53fd8c224ff29a8c6eb26a102b605c80aca6d704c49b5487183f221c2428c63510a1429638290a490fb1b9c43e53d983ee4f62165c041059535f61e78d7caaf30f6489c474d8dc61d3294ac6c925293bfe0c88efeaaef1b8c58b55758b6a1d6a430c54f10c243c2047c0f1011e0562ab9c34704e655aaab8c34d04e646b49d4527786a6500287ed27721f954c614e95309fcb43547f2814b068555be18886f6a34f1adc8d34c258a323092ab6c751207d55ae9f294a0aad309fc98a55678ea21c92ab2c72d113e1c52ab1d035065d50fe36481b510ca50fc10c821500560a7407e82d4aac30fcc28a850caabf535c2c7555d8b9a174c9ca555b8dd6165aaacc3e109d1454e1029152aaaf18fc2c9555587be19b4a73c2070b954e1e1ed94e68007126c06f810c8003011c24d9387000600043cb810caaa7010c0928772aaa301ec03a86452a9f18dc143554d8bd6114aaa5c64508a14e161ed9384aa9308147de8326aa8f15b40db554582561dcaaa1c6170ce955060649202aa7f17d42ff8456aa7b1df4a7b553b9f4a1702a9cc25d0c0154de2f285f5046940f6103903caa6b023c0468600aa67106ca6b5531853600aaa97c63707de1854300415582aa00aaa96c60f07d2101a8bdc12f22f5) (q (ReplayFast.packedGroup 6 0x49dcaf3959d27220c8405096eb1e41579e10b927702ca058c11c917d06423c8478f80d7294945f610b927724ca4a6c1aa95489b5b136c10b92771b5a0c2c189831122fa5674b358a70a2fb050c0b195e7253629c26d6c45d042e49dc8be81432b3a4e4419080a11b5a5baea528f1eadcf445c41c9406adc3031c04556df842e1c24932873d2c5136b680093910e7a05b483795eb1b59160e3ae86210e1e1c242c187ef0dce5b8436293132dce2cac53e84db2dbd5b9e26d96e716962a1cb6fc3132dbd5ba641e9406adcf136c35a845d2c16205c8ba8313062e2a041a7854908ee1f8441d848d0f1a436c07c80dd2bf15b962cc9336adc35b845988b2b165a136c23b85a90c0a501cb71c6b5107e20f4426881710b6158c24686fd033e0ac407b830b059a29f2b70c4db2daa117426d85492cfb20fcb3e84771076436cb6ec523232d582e22e883d0a911fbe2c1875d0c421c24b0586c50fde190c109962928825b7459584db2dbf148c991d17526455b762c1960b0eba1fbc3218709042658a4a2086c50c425b723f7d60b0d8a188435a83592aee0c84a2096df16622cac50a8ad314fa1c0c23b82730daa0a2c3f7836cadbf5104b6ec4db22ea20f42a496db8a8611742918b4aa2eb1ad440b885b0dfa1be42cc868522ea408aabbd3a1252a24140da961929ae0f6c014957722624884b6cc2332daf05b4166560b8d6a582c5988b2b15a62cb426d8523254256c2b05c4db2c165b565aa8b4b2cd7148c912560b89b61ad422e8549107e20f4426885b2cd64bd636a92f4a44b11dc912544186260c445345223a8b6488a8bed5f90a46136c8be47b1811e03c40ac808d0f614406139862b2201160e2c18efb054e40041aa873d0e7e1d7410b92772b3a0c84b22800b0c42582ca20831314d629bc936c52324d95106a20936d1f7a04541249604ac171cf439f875d00161884188944126da3ef408a82492da5510611c816d02d6582a2c1c75d0c42085ca38800b0e12052c2c18643223a0d543008445288609ac02690f88b071d7410b86212c8a059411d823903fe058c0af814f02961c6c93b800b1f7a55041438115064e01d4030929b2daa111c10b947124ee160c39f94412c0a0c4c5354583842e49dc2c1864120dd51060a187090e7e0ce4b0290d1062606b453895e714dd160e10b947128860cf401581b70b060ddca2056d58eba591410b92770c42059411d823903fe3ef4193814b022a55040af83112da7581439f8e6cac8b1d7410b92770016188438493a12a2a1c9ca8983210d321cfc39e8355068618040a595eb2daa5914b698a6aac8b111c19096452da70c4cb69564594e2591453756d58c0257ac19083112da55186139862b28c15b4eb69823904763ef40ff9521022a0a1c0699604ada702840ae8161011636bca479604ac7b11d4b1e4e7f9a263a042028e7ea5b711d496d56d1852e484ab67c81709155b360a9821d2d515b2e089847f01e95b262da93a4a637153c98d56c789aa3764b52d6a50915592e0da84552c96418ab62c63906c15b0e2da8904ad830fbc31b8615089a43846be962108515afe37691d4ad7b013c8e984bb01e95aee1b0927aad7304c488956b7920a19acb2d56b5a9ae408ab59d09524e940ee1a486ff051e1b8481d56b18bee1ab2b4ec28f0d765a7286cc29b21b15abe31e858ead5b177c345832ead3b11d4b4e56ab833e09b411b56a985320d0ab53c59921c94b8637092e0ad4b16641c19022ad470d849324d8582f236124cec99d133e2ab4b178bd2ad430d248adc6bb22b61c52b4fc77f28a95a763708ee0ad3716649d25699809a013c2cb569784e60daab4ac2132c615a4e1888368ad232b1cb47d43f17395a3644c8714ad170c44af1568986260c4453a5687828613bab42c1532b395a0e0a1959cad030644182567f8322076ab3ecb47109a5942b3dc6e5283559e61a9926492832504540943f168d59de1099146aceb18742ba567381ba03e2b38c031006a1242b37c61b0ae959b650b9337143957b62aa9619252a187432182132bd959ae569965115b159a6b0e8244accf40d498855b5854256d2b32c1492bf257ce3ef934ea1bf1afc30495f321c921a686f8868acc703dc2465661841e0cca9f7d3ef227558d61a383132c6a0d9a3bcc48b10361de2b2fc47b0d59597688b90352085596e3649295120a06d483192130fea0f6c11980a120f559660858bceacaf11649ce5655854600aa6ecc6b51bb1594e2f08332abc71ad4af156418d6a59028a3c645228d59461c493cca34f0d1c8d3564f872a109ab26c6eb03ae0c12b25c38301ee12426ecc6d31bb1592603c964780ee172a8f8c6b507124f348f884909087210c3255339870621b4216884b267258b2b22c60508ee1ad41f483892bce4f340a1884f1012206c2068491012603dc0ba5643852e4a54482931324261fd43759004ab871644ae18596ab170d1cac555818206133aa30c6050b525184ac052c98f722174122864d03724b229f2c20f04e64f9419756418a9e1b44ae3559f8536567ab1fc63b0dc61642b1ec4d5091958ee1068862ac731c14417883510f21cb4b1bc5df066d58d636a8347051a0c4c38287ed0fd60ae480785df214d0ae635a82b8ac670f641c85631a87e58a2b17d43f262542ae382814907d242aa6adcec11ab605fc6ea559f842a) (ReplayFast.packedGroup 6 0x4ce413d96f515520c4c1a3828d2ae6290419186fd11061f049f582b6864716642d096f084f71d744f9933909b6187ca9485190b525bd49c586e70c3e54a428c832306ae187ca9485190e4e1a6410993912232422413d83012b960c22191c6050a9a1c142c1832313f14ce626d861f2a52146499c94030626187ca9485191eae168428c861f2a523d5c2cc86e70c3e54a428c80a526ea2d4ca20c63b2bca16446be90892c5a10b2a01d37515054ce626d861f2a5214642d4933927170c4c7ab533989b61ad42d486e70c3e54a428c8f5706164ce41ab861f2a5214643938699060242249c853398c3e54a428c80a526724dd44fa53398c0a16a4139862b1e8a4ce4afa4f579eae516c911958d1f850c8e10782730c5621acafa832307060f94052842ca6eb0d4ca8949f38eba187ca948519064227cc26d96f526ea2c0453785a906263d5a9bac61f2a52146435a92f511061f049ba8aa9068e58d49c580a504da067c1195375862216a47abd3751e6927ce3ae861f0a321ad426d89f30e4e187ca9486991eae45f4a208ad7168e1b549e793eb833e4e4610988649eaf3d5c5808a0914de16a430283130dfa500c7a24f5786224bd4444888d10ba1dac2c18f57148248a6139836c9eaf0c4436a9461279e28640cf821710c9160e55489f90b52160a4f9c75d0c3e146439384db0eba187ca9485190d6a1a644f9917d28824a4c9c849f386425b8c26d89f306263cd49f5922915b127ce26d8a7113e616a43028f56a7d716a49bacf3d2ab20f84b235229a146085ca49499d933a22028bec3552435267636a93ea8b0718147a243778b0626741bb96f517053d2e382828f0daa4dd497a43778b061d7438486b509b65bd47a586c50c3245f49148a91068e0a3418995731452190cabb86fd11061f0415b819f0aee15cca6b83db1fa257441bb9200aaef16642d093a5170148a635a84db22fa1b9c4b189650e1258ba8becae706224bd4446917d0ed655dc5484f4b8b061d74b7a8b7f0b525be4573922915220d1c189957314520d5c7a5522996fe18142d484db0d6a1b1c14b9229107a21b47a28a290b865bee28e8542a453212c42d856324521bf2b7cc6050b52136c35a86d506224bd49e78889111a18840cf885d0ed63d145148213046a5bde136836cadeb136c99856f3852e03fc18e82d0abcb18ec2c753318a4649ae9359406a64720ec936d0db26154806310800b240149ae41d9175a1b64cc27b7c4db280d3d5e7a2926b10e53d1613995e4933b3d5c3ae8f450c321b142ae91750b0649b4b7985c30a3a1b9c26d8709133a0c4c9914f45a2ea1d742c1926d2de6136c5e983891e893db61ec83989e8b0d5c2e186430eba1c24310800b04261804af5875d1ede3d147b6871b068e137c256829715595bce32184db0e121ad4582831125ea2224446884d100e1dac310800b042618041f2912517a645f45569577868e0da28bac58324da136c3ae8709148a55dc37396f30aba1b1430c917513395bce5228bd300160e2430686e709b61ad4b6d8aad0d8e0a5c9f184730916206440b884d107a439498385430b3216740cf851d17b60b3c3a6863b05ce1642b6dc34706265a9e9da94a0aaef291435a8b05051e1b5418892f51112220c440884d201e1f24a5082dd155a06e40df957717b62f4c31d86e32d4e16428bac313294245d43ec564390ba20fa8f8c76b2d2d3d5e2c1875d0e12188400584db08ba49b48f887ef2de61b14b2196db2dea14fc28e85c313f20d1c1898f56adeb1824384883f107a201c42e9175062627e432182130c020f94203840b0706024c81182390b3209b432956db88ba136c30496db2c895bce22e96f3107e1522b79c6090e12201c42e96451482190c109860107ca102c049823904da193c32986270b325bc69d28bd0ac8b09ccb2247ef89b61ad4b2885a90fde213434288890de947c6936875d2de245f48f88313062229bab78c45d09b6152435a883f107a213442d965125ea2c02b77c3132ae55bb629c85c2adc7136c35a95ed8daa0c44af656db90e61da42a456d589b659f6b73930aac8b18ac327560b807a00ec2bb55ed8df24a4e445926b8ed2501a8f8c75d0c321b1426d91752c1536b637284c48fdf1ad4b2245838eba1c2431085831b5a136c3f786e723e22cc45958477280e20f49358b2d0d8a4c4c8ba831314f949ae2d486052dc547c63f786e70eba160c6d684db0c421c248f8931325260c4c9358a80a5271d7436284db22ea20f4b6d8f579eae4a4a8f8c7ef0eba160c6d684db00165b54b3e830b062657b45a38a810d8e0a5c9f182d108e603dc8f8567d8fde1d742c18dad09b6002c35a845d25263d5c36393e308e657b45a39645871247ccb284f57a6d2516c91184711ead57b626d967d280d4e4637e86f90b521b5456c517d8e1257b4abb4dad8eba188410b964524ee1c6c6d684db272245f48ba96eb8fda0da29c8c30b06260c44b758a6aa2fb085c93b917d2b3a4e44190816b1cd545f610b927702be05940b1823922fa0c847354dad842e49dc35a84db1b5a111c36a83110df25b7e44695e78ed60da26d6c4db0eba591438d821724ee002c310845d1b5a5b7c190929306260c44537926b8a4649aa949cf211e3e52941ee92929b5b117426d821724ee36b4af3830b06260c4453796ebab3a058c94d55e7842e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ad47f757dd89b61ad497a57db9e5a3a64becd603209d5f5e31b8450afab116433a57d388ba182432757d18c52192a832c70b0aae18fc83257cfa66e2f7aa49c6332925504633a84250b325042928d2510a7d4de6441888122423f7c9bc510b8c6e442a994d32909e95f2e2a6860d2f955f362f9842caf971c14318820f10c51c8e3638722856f0adc3ec57c98566124a9c6c6b72719504e3599412add7216cb7557ab8e0e5eaab5ac6332d695f1e0858bb0af8b188498f57c38c8a099abe0c4d70a7d5efe18882deaf7b17fc13257bb8a42465a13ac18f04ea06929d9c31127655ee61da84cea3cf0a3c8f357b784260992bdac225045a18023bcc6330b250eb62dc86e90c660eb42c743f58a9a0e243bc409f813e0fd421544a38736128abd9d6510b5237645be5415842e505208cc12d02315b1e35a96c6ab370fcc28a959aae975d2c84157b1a57614b49068820af5f557491e57ad81ee0b32bd5c64524015ea61478336a5771b5426a852d257557f629b83f92bfa58babd3c6170ce55e96bd2832ea06f1c2c1fc8533202a451c12e821b206e0ebc4d857a5a2be1c4abd1c52d20715e860a190a4ac3b18ec371961caf3f0854aa342b78f860adabced5e10b2d58f635a963caf37181c3885799a1b611dc27985dd2b8d5e5e1d78380ad6b18442da96b4af2b13a4265579387e6144cac486970a115346a7894d0ad6b5ad42c95791899e5e3e0999558af1b184c362955eaf1741dc08e57898262046287ec62921f95e1e23d85332f0a4052b3dc21327a1503e29a967aa79b16a4a0793cca42f1ad490b57858dd20ed4a0c9783a91e133a81cc28f0e0a11dc0a4978309ea17842ee903910fd5e0e14781492c715e063679132a5f31b1c97c52e58e061cac45392e511495dfe2ab85c11a015abe37596aead8f11d4b6355898c3e5622bbec6330dd64902bbdd33703b55de63a8887ca72b18c41079394aeef21e441784eca1cf123487384ecaeeb548422857738dce5dc63208748aedf1874844576d8b3a3762bb5d01702be4052bb4c5f5047150c628a9430a04718448115379a6f21c42243cfdf206a121a1ffc15107fe1442bb3c61704715d9686d9121251a1652a2ec4c928ba133abb1c3f32a15490636984d508ea42dc42d849f24823762ad4c5152b5155961a59564aec34254985482b8eba20aabafc29f2e215d760a98efb0d524422badc6172ced5d6628b9566acab0a84b2a5757801618843859676a39b0d747a641c98c2e14d4109827f114208e48e681c902ca4052b67d6cf114d56de10995b6aeab1134ba9c0cb24054fb69f6839907ae19d2b9ac60d2e695d462ff83fd07fe51c4015574f8a2e4e82ba6c6c50ae55d2e2f99748ae8f1b943565647ac8e419c841573987ae11323a5c74b2e721d3a810c1bf1c99142e0a985172042142c39f87230d2e1a64ba3574988f614d4288574782a6145c1a185ff0a1d5d160a99014ae8700ec01c82d4a7cb0c4414793e4ae83145c80b573f8d8e145c89e573d8c865082b9dc537294550863729420ae7318d43ae573787f21442b9ac30b07121ad44258817260e43940cf86f3059a03dc249573382864052b96c3b50dd218f458b51afae5a46bab98c69f0e9d557e319955eae5f1884625866b0ae544f6391913d0e4d58ee403884d0a9a1834b1d9124a1a7434c80e572d914a436c297901ca37324a48dc9650ae5716d499b572984321802b93c4772e45557e2da955f20455c9614a82930ebe1e8c0d053f38c1a0e2430987070c7209fc900821307ca4e8c11c819f01264fcc9835723829214bc99684eea7ff18341c483e90c6a184c69c851d203a20c4426880727fe4392b90d3ed07320f5c33853ff8b324ffab8fc83320395c763a8827aae3708149534dbb9b763f142448f9aae330a640a9833eab13144c39352e590f2436c97251e7aaba5622295c52b23cd5c5e31890b4ae2b224c7ef8928ae271bac871571182a63beab87c1f703b55c361a48f4cae170524297900cae13083419957078a2a405a806c34920195c1613690ccae071d6c8e353978d9e1c049cb56eb8fb2229c243539786260a341a396eb0572177c9cb56eb868e0c4cb755565aaca21d288fc639223d5c067b08f532dff12246d956fd8a5e479aac2c6392b095be61ec84e8ade3548c86656c18e12190c88f56ad82a64b3ab44c3f30a2a542ab23c6e50a6a1d2a9d5c075275558d6373962f8a6e449aafac27b2315574628c8f349fab054c7ea50838a6a420aae5c4672d8155de8078705068e0a34b568876a92716d433a54618a2a3cd2a20c5370b85500e30a846727394fae3ef930aa7230a648be53818d6a4e0497a538b88ce14e4b60537588ce4ce61f78428a5e309fc7abc21322313cd62338abf87de497a4f9c299042e549c43281ab1fc926761eb839886ef04f4978427b8eba0ddc13d8c2509b62674373861f2a521464052937513e60c4c55f83471eba488c7914abf89b62d547ab85990b3a51045ae49f3955a4cc4543499d8c3e54a428c83212d12136c4ce89f3157e0d1c79149f38c3e54a428c87270d3227ca55fc6b516aa2b745a5854d0e0611dc2c149f3842e428c8be9492933b136cb448321156e3d5c79a85990b3a137c99b8abe84f71d74612827a8f8303c4a9a81588b07267497a4323aab24cda13dc75d0c3e54a435a89f309b6) (q (ReplayFast.packedGroup 6 0x51b61f99748a4bb497427853818cea19e43098756a33f0794a364e0f8192553ca904ca787b200f402480c922a532967508eb909123692651c7570ce5327e23b848a993b226499045838d6a0b641908311066e32743ab8ca71e4e328c26d8c9f1e72160c1a684df08ee2dbcba28bec993f32745688337151a1c3416c832106225f743ab8883194a448495e934d1536181c10b952f1595327619b8c9d151a24444898fd52dc62aca64ec2d90642327464f875b2fba222c3b4888321b62224426828b06220cdcae395150a2e383c5a8964123f62d8cb958b449c1f0cdc16c8321193a327c3ad86d506220a2cbee88831112213444587692b8e184c362960b0aaa22043e484db08021c1c35a8e0f08ee5904bcc938102860e0c82491e32aea085c77d89cf2f41383ea8a85170d8a184c14582172e5e467c13f823902ca05ac2a182df02f6383a8cfc2d914964f64b5a919f037e2f82ae3c81509b6100435a97930712571c78e8f6d1e415e4e5ad89b913763f547b78bd8ab8f0e24be48d90993f5f74441828b08021ad418883370daa0b6481f8f3f1946571c28b97eb16a22f645f3934527e61a64b5d4c9d85b20c84bf6828b0d6a0c4419b86d509b65f744418c9f166e25dc4bc8fd51712571cb20854d193a328c5cd97f11725327ebee888b0ed2220c26d828b0d6a0c4419b86d505b2146430f87250eb61c9c34c8c9f2b8e5fccb7d9792afe72d4497896baafe3137cb95875aafdb0cdc5468a9b1222244c7ea861f238e1464559875b08ee136c9c083832fb70fbc23384249fab221428b8fd4af430a9c885513788ce18dc89b5141843a4502bbfd5b3231e49d2ba8c85d0fb556b61a495aca7a3084c13f93d0ae530fa443156c389ae4bd2b52c75b2f8956b68079121214e174c389427583ca09d2ac8c5552efd447e386911ea60f1afc98351478e16451a64bc70b192d524e30894929b231afc6c853758c2a4dd2900c7072401439635f90e4a96b0a84ad652338ea256420cac1952969221628b815306861a6491988849c8f011472350d18e1a43429ebc6b927ad0aae35b82aa874f07ac1d3569580e6172ab3bc3e908154f2e9e591e8acb35f145484d398d2234e2af2c6e32bc9588e233844c956f16842ce8ab68bbf136c35a88770bbd477641c91dcaa17205c42d96c69d8f3b1c93a54498c32582aa0fc5172a15144e2899762a58f16d42ba52178b3a485c9e58f709d8f167476352338bd61c9a4c7c6270b42263a86cc6270c953b1e8e28f708b6f18ec2aa86e50e1214e499b83b52e5a508c2db8597005200840c881970d2e3b1c43085eb0aed41fe9198f709e9702941194cf38e121b9435684cf20fe04cca244cdf8c321b1426d86b5102e216c2a54aa7870626962cc91e2931f507c7b845df8eee220c409854bad4a3dc21fac75b0e3d0cde18884db2c460fd431a82d9154e137c19b8f391abe4a9c75c4337954e152c382828f0daa1ad4b119659258e5f7444197ed068e0d24b3b84df062222043e482dd03720b7c26d83f50c6a1c2416c83370e7e3ca4b01904f1d210cde30b83368a97137cbf68349068e136cb2c83110d6a0b641908aa5193a11d47a54337a01e1c14acf898f08ea21dc2a685df0a9633cc19b849d0286337cab0804f29ae4a544da83f92e5222424c7c103201e26444c795af2d2a11cc1ff90d9028614044d250d9a1b21442b4ad00f0e0a21dc2ef8cf302f60cdab3bcbb1156211d4b3b8876954f0c4414786d52fba22043e482df0206220c80783f52c465a54372853508f6133c26483d309d201ac29a86e508f6133c0278aa6ad2b0fd43728311051e1b54bee88810f920b7c0818883201e222442697ed06920d1c96384db2cb2588c35a8ab12cee3d2c239853928ba133c26483d309d204f407f82cd033e06d45eb8d91170e4bc40528a492f4205bab3bc54d0a9e2f5cb618bdeacb3588c1fa87510c261c843488d390a3a136ca94d2a12fb90fd6188832b05b20fd4a9450d9a1b25d4407e80f4aa531d5c1ae97da954f185c31b83f908f614cc80a83ff028626960a683372192083483a43f587ea588c309828f0daa5f7444097ed068e1ad438c87050a2e54542108abd0a9a1ddc23a9017154d0fd6b1186130e0e0a3c36a83112fba22043e482df02060b74445876911062054444884d2fda0d1c96384db0d6a1c643828ab32a522e241fa847308ea2eccb7d89a7134a18dcbdc8be1037e485c525969517b10fd624583f507064a545ec5637841e0cbab11c6b50daa0a3c38296370eba136cbee92c72fda220c1a496232316137c67b887708ea2ec45e385370345588e188828f0daa5f7444087c905be222442e97ed06924b1cb1b871917da304438596590a2a2e9cb11860908ba2ffcb2285550c3a59dc5335659a02e596290ac349242a1c52b1bc3110e321b5414782d909b65f7444192c72fda0d1cb1b97f10a2e5fcc8c584df1e725f1419057f3af8a2acabf8c28f0daa5f7444196370a2e5fbe13d875aafdb0c44b6fd6df2fb958debf4900f0d6a1c143ad827b07f214dc284850d08e6050cb1b8876a58f5f74441900f21b64b1abf5cbd92c462e22bf4c6210e495f8e13f835a8e335f8c2948718af731ba4bdc57e7af8a2ab2bf2c27f2a855f8e45397e190b65f721c9c21503b10dd61ba8392a653403c86d93289a83185c31c8d40afbf) (ReplayFast.packedGroup 6 0x2f44b888512a83f1474a18536d86c61932249c031006a124a93ed34d0a465d8289ac3af099d40c65e88b5d17a516964da85a51fdb136c4a5c523243916962d284db136a1b1c3ae86350422252c107834926422264449889d113e216c81a87690ed60cbc3438f710b3215241b584591e3309b4aa1494b8b4a26d4363875d136e376c4a586d10c2e14dc26d89b50c6a1b2436386970d2a1a443a59431165a1b7444c889d10b61da47b885490b3211641fc845326da19d26edd6ad0e7e2ed634c869702a60d0c2ff851094ab471436e49b7936a1b245a38995132e18d430b967916025f7444191210dba27cc5bf45a5936a084436486af0d22136c2d289b71bb62ed452a8f19168e21f4a948b009e3318d44da86c90d5e420c26f84db1f8a150c41e883b10b6448428a92f50dba2cb443e8ae8976b136c3038b5d03464d345e88535113a2ed4716c76924e12956b178bd2936f169426d89b50d921a5c348820f06924c84449889d113e40d43b4876b0666050c2a1836b0a3a09cc3a3908b0be614445e945a58d22376c26d921d1369084636484db042216945268a550da209e22d2c21109b626d436486af0b4a1b445ae89b71ff62fe43648e2d25da2d6a716c6c70eae136c4da8bbb86924c8444c889d113e216c3b4876b1ee216642a484591fda19e25afc349216a28de8489320936f1abc4da84db16ba1b2449189a58a52494a491cbf9162a5f7444191210dba4bc45c948cfa6f25f722d2c6c91ff62fca13cc52924f9084626d86c90d22084452682790b4a2c3443d851d0d8e248c3ae45a58d8e1a4419b89a519fa1d74bee91c5119d09e62e19309161a0cdc4d2421189b626d436486c70d5e1a5c34886d116ba16944db8a4f0c6a2d7c3a594351776286c29185270692290451b93212fda4054bb588991126227c0a1816510b640d43b583331a263dc41b5821104f12d7e26d86af0a3a2eec5af830b25421be25ddc35314360d24902932096bf147434c86910606040c59e8a4128423f6c51b4b3d8a3a459a4dbc5a509b61b1c43d85c30eba1474491d205119d247e25784de919f26d436486af0d321b7438a834922fa4bc459645a58d5e26d426d8b5d0da21b244678899113a227c42d87690ed63dc437c85a50b4e26dc26d8311062e4e4456c8349123e248c2a4836b1457030c20e49b7afba282a467c6af136a136c5ae86c90dba1c4438a86032b4e0d244db8a4f119e28ac50d863513e526de36489b50dba1a648be8b3d25e226da5aec6d10c0e1684a1249b796aa0cdc58749b596be1b243638b5d17fe2fec34889b52ee226dcb178bd6936f136cb3e9407029220f45ac885b06a65f7458949b58d8e1b245ae8bff0eba18d45fd8b5f09b61a444da874f24ca2d645dd81432cfa26da5ddcbfb09b62eecb3e8e2517ae14d426f4bbb829226de29b8bd6936b1b1c364875d17f62d7c5ae8bff09b61a5c39f89b5136e2eecace8b5897770524b9b8bd6936f38649588e2c936b1b1c3648bfb16be2d745ff84db136e26d40a1967d17ae2d8e0a186170c6a1a5c34a86930d225fb41fc86010a8608540af883913623ad43cd84df030a0ebcac04b5f8d921b1c5ae8bff136e26d434b86950a3a148c2938bd71776462c32083f9202a1d74b8383ff029a185c83a821513620ebc1c08f6d1b592d7636486c71ff62fea5a9c0c701692d2696790db2d0d2cf6596833715d12cbe2d0859b17f516ce78c85b2943b5e0422e90308a275fd4289854310723f7c4d28b630a264bdc5af49a58a26252c5b08a1d167a11d42698b2f0ea22d745af86d30a86269441e4b2f965e2d2450e8b3d09a6144c26f85371f8d2cbea0f8a1d167a11d4269851312962d845af84df0da63f1428c8b2f203a44d44178cdf16a5507e50e8b3d09a611d44a58b610ea2507c5ae8b5f107a1b4c4d255c7a03a4fd46c8541f9ede2d7a50ec94b16c2462c3a88b5f04f6252c5b083f9283d144e4a58b612b8e14a45b1875116ba2d7c291852709b62d2459e851329a62cbc304845d0a9220fc41e885d10b65914bee8a1cab8f149c29495c71679060e05381030305494e35d84db0d9e494a542c35929a5252ebfb8b3d2fe22cbcb838b490a46459c5af4949afee2cf4bf88b2f1292252c1a68a850c460294a1f8b5324ea224c44e91171fbe1da4be48b490a463f9c2a283e50bb2116421487d71afa2d8c29c97f98c821132be4c60b07e611ec28a92890a12116428e97c8afef5fc459786bb08ea134c938921f107a2d2440b848b2fe70e0cad457f18dba224c88b97f11692148c80e57f18dba22743b488930f360fe49388b3d202e14cc80a976b02ca5fc42948b632fe61524bfac4db16bd5fce3728641202e40540b2816302865dac23d853307f210044a4894b08b211342c694d7075e029c73f89b103020d340818a8528ba06ac16657f18802151468e845908ba10145ae8e9f0c6e535c22652718a4e49c2bf6c3f90a6e142285cd0b926961cbc41986852f755fae41d883921b63f7cbdd86850e5d5f2635c8711112a15128bcc61722f12b6e8609644943b2b6c1ab8a1ca99f0f7ca6757a186261adc37b57998a4a1b6489951e187ae4782bc9c21b228d5d2614586c310ed434e29090d2ac831484b05d0c7112e22924d2c6b5102e216c24594130dea0e0c4d28b52ab8f462c5b155759fbe5c5aaa7c3ab089d))) (q (ReplayFast.packedGroup 6 0x844302852b0d8e2fa49a6964791263f7c8634f9987123e6295ccbd10e521b1c60682110c164d344498fdf229e3ff42958be32c164ae45e2560b8c7a0fe436486970d2214ccbc383b523ca5064876935107ba252a295cbd10e52591cb05852b2dfa14845e286db0dae225c58e8ffd114a43b49928a5cac172f44297964717a218a4b05564797a208443638c0d0a42426cb238ba2a13718141c483e9203a117484d564797a21b1c2908c0d0c52591c603914f11522174acd56478c7a2f443638521181a084430284770d2a1a4c348906b181a18a453191d9218e22a445287b910ba436c7a284ed0b321784b3455c38d2a1a4c835559b8422181436386950d26450c8358a62a2b316642cd9337180d40e660096e521c914ae36c852a9fc718a48634bd1842240e43058bd11fc61b1c34a86910eba462cb179159175e4d34ac0c89524e1456693a88930c82487c8ac90eb16814ace29192b2a33711d4269919aa8831a5c943527d8ed21512933c8952049466e382828f02161b848cd50e98a2a5fb281cc6c71fc61d748748be9207247648c58bcb09be134c75c93b11e2543a6363875d1fc61a44b1750398d8e1abc348864319fa21ec3a38b6b1646147481c86e123162f2a5e8c6c717a208445d183891fc61abc348875d224e462cb17851d17962fa426990e895b72b6c8f54bd197a249f49338fe304221b2436386912c5e2e1428d838908ba3e6c4ce8fbaa4fb499c7f1869117c62f44b17526784225acc291901d2616050c0a4959d16653f8e10886c718263f8c5b6926717d6303c302968324f9499e7f18b6d0d2e4a1c1088ba507121b1c6098c0f0dba226c44c884d102e43942cc859b18124cdc5e684d3250145a6bb0934ca0cb43948c787129fc71b1c6098c0f04220d248db889b1126227c42691590ed65a5c5f58a651fc645a48328ba4a2d343942cc93a5266e2c94b4e8bcc9fc7303c3638c1304220d243ab86c9181217042cd8f6a936b166c86c47458286457a108d2671126084436491690e8a2c444da86c70d2e2ff4b3c8b571fc629442e1887b0a3a1d749789441171e4a3c5ea4fe3869240d45fe820f2cc2050c8af8fe317a9499e10886c922d22ff43a28b11136a499c1a4967916ad45a63648211136a1a648b48b572b02294431897112c822f52ac0c2110d9245a45ab874525da2c428b4c6c904221d1458889b5069245a45289581114a44849335581a24643c45dc90ed17dd45a6318820f22cb459499949f38db65bf23a2c6c9042226bc4d989b50d5e1a6434b869122d24994ace971102862f544ca9765171e1e7441d88a50c4627ccabd8523280e2ff40c2927109a21d1408184c917714cce4499320a2d308444da86c90d5e2d5c1a4916917fa479e36d91e6a2d31b2410889b516ae0d2416c86c724ce224c81a916914a2190cb4e8bb922b22f54b23973d03921d72933d3211369490e34b915f8a6e5cda7ffd117206a3ffa84ac3492cc2457ca4f50318d2a1a4c10b952e97a31b1c3ae4bbb8c72325a58bc349254908464da89a50421252e2cb858f162e073c2e5494787aa080c2e5488f8d5e1a4492145a5913a4cca108c5a5136a1b2435784db128e252c108851d0a6e0ddc5a348618c0e4d321bbc34924cd08462d2821123ee252c4a384db136a1b24363888f0b861d744308bbb0692572c28d8f5d06ee3a125ddd1f70d8e1d742e186910c765a644da869707f214445b184df177657942c883b103aa2f44337962513612f461fc8453240601a44d84bbb87f219a42299203018e0d247414b63a66e19a48f24861a3ee1b1c3ae874d0d2218ecb4c86c90d2e1a543498945168e0fe42888b630c2e149ca9a88611675223e4a5894709b6169410889b50d921a5c4478ad9168e5e1c1fc84df16761444293810b0f6e3802447c63b0d2e1a4419b8b012f0e0fe457b85110a4e050c92087d91132223a4a5c4db129626d24dbc0a526e9251e4a3851d0a46169410886c723ee1d741958bb5136d251e26d89b50b4a1b243579529243a150c41e885b25ea59e458049238c7a508a2d2c6c9128e16944da8b152fba220c890934d0c0e248c1b04997a7b206bcae149478d9226d434b89470fd61fa489086dd1726265c0a1959d24f22d6c8ac8bd8932f1abc890900f111e2d6ca94976517b1251e36482110b4a26d434c8693128e0d7cb88959d042e2f640a189951726188c8364995abf2425436e49478d9226d42d2835116b60d2410886af0d320dac1b4826d061659344a386dd0e262e4c30180a52629251e36489b50b4a0d445ad834904224e942cc8fd103ae18fc363875713721a5c34888991126216c8ac8dd917b22ef425f811102260ffcbce821b2b6a06a4132905d018e3a222d2c6c90b4a49945ad45a58d8e1d5cb8689b48423169410889b50d921b1c35784db0eae2f445ae8947137226ec5fc899516b6265c36e8b930c2e56024cbc5a5128e1b2435789b504221b1c3ab8bd109b62d745fc899516b622743b48997280e2f624cbc5430a3a2ed24cac4db0da22eea4a3c2110d9226d42d28bd10c5e1b44357899516be1b44b7e84db128a251c5a3882526f22cb437c830b2b36147492949958d9226d410885a517a21b44b7e84db0d5e5c5c45291210dba4d3430195292062265c4ca8b7f2b0318dc4f955298d325c425e8c69917e61b3c31896fd16be) (q (ReplayFast.packedGroup 6 0x5dac75049b781c249d41084877af720ed48f29351022643e2406cfe710664d2a3e9c6172b3a41bc0a183e50b290726863872f0bb64dc20c1c0e104221f4c1a491b7113e1dac0e4849f0c6a1b24363836b030620345c2851b0712185c13693ed1e9d203607082110fa60d248db889d0ed249c40e48183175e127c31a86c90d2a1a4c23383ef2a5e534c29c845304ba572a0c1c7d301c20d2410891b7113e1dac1b5826d112640d444d8807093e18d435786950d26060ca109015028659849528333041a325c30b86010e8a28bc1ab8aee8e8b0f942f5860b0712419420385992fa9060e3e980e1069208448db889f0ed60da4185889d0ed249c4449849f0d2e1d143cd90350d321a44b3092a5147a2bf41ab85c30606423c28e81828fa7072410880e10c16127c34b86950d261a443e98b4d2e765fb429b83f9269a226c44e884d0ed249c45a095850d2e0fe4288849f04221b2434883592b96058c5998d91033e0b34174945c8fa703840e4849f0c6a084430586ff0d921a5c34a86910fa64d3444d889d0ed249c45d7915729a614e452383532b96508c5c28bdd0c2e18bc83783e52c751f4e0a992428f3314dc1fc854182a614421f9d2751132205c44d880708ee0e24947952d0a7a122a0e4c0e1042207241f3c1492d66148c148c4ef0d1a4ab20e4c1c901c2127c36486950d26534c14885230a724a3c599952f2b960974870429181c2084429192751126445cb41930a8393072423b852301c20a4410841c981c2127c31a82110d2a185c29192751126445c7f383e520de0722148c1492d6613ba0e4d21f1681038636381c916d603841f38c130d22376cb1741c98d8e03840e4849f07ce304c31a89e513d21b2434b8695052214742938bcb07f24054ae58151029a185c83a821513620fb61d783811eda503a148c6c707ce304c24f832b01c2072431a82110d921a5c1488bcb0a6a50841ac83f3281e35f4bb583ed1d3d0fce16c849f0d8e0f9c609863501c22f2ca1085350d920aa434c86970d224ac41f9811f027e04cc09c83051cee133c6e990590986036c0868ec10f3207d43e9831887e74ac424f86c707ce304c31a80e1284214d434b869109d255647fb83d31d82301c75284cf0af60bdc72943eda8620e245d142918d8e0f9c60980e104221abc34b853728622e8c1c49231028f49c440a883a81c31b1c0708b6b17d2127c10886af028e2f2c296814908ee134c2779225105e2e8c40b9231070626da0a3c6c717d203845b58149028e148cb3e40e18d8e2fa40e4849f07ce304c10886c901c2148c0a3922527162e8a0a3c6c717d2127c1f38c130a46072410886c90d2e134429c95cb1b5a2e8c28d8d7d1f31038636381c914c6127c1f38c1313ce278c32382110d5e2f2c93283531646042c370852d08ee1c0c2a684d3256648944108829216e436c40a88770f4220f498588672462038414881890a82051c1f683870ebe02a4406846283931b1c1f38c13093e08441f98b6b039240c45f451758dc25e8a818c14908ee148c27788350f4240c45918357030e029c847503188ee052429184ef10621c1442f85db0bc2185c978963b1745072624f86c707ce304c31a869120621d3c8ba8527039145d636383e71826127c34890310422170c59186350e9e0fcc5b5854d0d5e466c0e4c1c9179540c636383e70a6e304a27ac07527750fce36383e72722304a1f3c49f0d8e1abc108864713c6279c27a83f317d214bc2d98ba307ce40c45b545e388ce0fbc31b86150d321a5c9ba842502da0594b1084510a7612fc1d7936287e71b1c1f38b6b07e62f2c271c53317690fce363821107e62e8c1c486af0db214c4271872e87e71b1c1f3944116d50fae1c1937487cf1b1c1f58bcb0a621b6439783e70bc62fa445388170a2a127c23383f30c2a1abc855c425070648c22f1c6c707d62f2c29886d90e5e45d445243eb8d8e4ae453183eb17d214bc0a485e30e5e1a1c9f593168bc749b445243ebae0e0f9e3638ba30d8e08442a684f52572298c318860d21562fa435785e307ce0fac1c489e713c60aa42fd88a9114e22944268817201e364487281ef24622f2c80a81432e4a3242918c475246117ee29493248bc71534318860d0e025f2c2f188a9109643942cc93250bf614c4603933717954fbe23b838909214ae6ae185290d8e084427a8ba3093e279c4f186470d5e1a5434985b32eb62fa2918c4d3091516ce1f484770c1a0e24380854d2b8e40749128831105e21344038863102e439420684070c5a12440f783cb018204a42d94fcf8d2a1a4ca9744f5893e1b1c27a8a6304fe185c7e78be90ba6083410882350472067c049915922322e8a8acc38927de364227ac6c7041e2dacace81431f9e2fa423b85e10a5e13d441988ab26493f3e3638fcf16d61a6410692309f9f1b1c24f820d041e298c34a8617228d2f463d487d08a571a5c34895d30989127e24f852917a1127e5e882110d8e1abc95c852b2cd2127c5d183891f9e2f2cbcc84e389a611d4b67449f8d8e59a44f289e90a562f443948753257218a47e78bcb09be1b64bcc84d308ea22a4453885d216e566c271849f180e042c1cd8b231fa244fc1af8f7e9f9f2f4439486c70ea60844364960b22b214cc2e08fceacf3134c5e5566984224ae4302934d17a24ae4b23c6292c8d14ae5e892b90c52) (ReplayFast.packedGroup 6 0x507c1ab80e109b6084436486af0d2e10041c491f50b32167461397cf1761309ebf683f90a220ffc0af943708da1994337920327da115c74d8e9f184e3542a1bc3f90b1a113405a8d7d29723a6aa0fc523283d508ea119126a83f0a0407082110d921b1ca0f916706a6136c912943728ba14e4a20545da6622d0aa20d2fb06ae572aa1bd3311669508eae5875ca83f03848b380e109b60a0436394d32cfa050c0a492cf16850a460a48290a8331cfc701540d8d2a1a4cbad53cd8d2e5fb297dc75d231543a6140869721d14ad6139862b28094a062918f3a87db0fe41f64f0b867650da4a5ce930bc73afc39f8eba8afb18bc2be43f38c2e55a2140c3f31e161b1c9408bed0bc60a0407082110d5e1d4c26d91f5174e4a4c6ec8f71179e1b4436a8c0b164e0fcc36386c90d2e1a441f7863d076a4cdc87693510b2e252c03a846507c21144265920305ee38bc967814916dd4a0610886c70bc60fcc7858c1101c21abc94084db2e0e2f3c36997f327994a0610886c707e63c2c14080e10d5e4a022f1c28104224ad41f38211256a178c1f980e1015e2e6c763c6d11d8d4ad636383f301c21abc10882810bc64a065d391f5a1ca213444484db1ee21a148fa45e388ce4a242f14fcf8d1a122a2f1c3f30d8e178c5f68f0b8502038410886af1e15178e291828101c208443578f0b07e61b1c4f886151f9e17fc23392fb08ee0a0407082110d921abc26d96e709da4c2c2e8814916de088c10e82212b9650342f1526d86063fdeb26835e9e17136c305934d11362264426881710b656cc7b886fd033e1a1418597ad09190f9e7fb90e485030f9c10882810c1603842ce83f30d5e49b47858b9aa4db0f9c05782110502182c07086af1e170e249a68899102e216cb9a951e87cf16641f38f0b226d482694085449e171b1c3ab488f8c2a1a5434984672a5e4dd4113867487cf038410885a907e61674602863d0b324cdc5e4828107ce2f9c296888e89473c2c2af8eca87cf038410882810c161a5c26d934d113a1da4a0f854285031b1c3ab828085932dbc19b8b26850303841f986c709b608442d48c110b3a302c31985990d224cdc89b8bcf174e1b4c2939244815f0fcc07082110d8e1a449048963174e02bc140896307e602bc5be80e124122cdc19b8af304221b1c5d3860b274a16641a48dd9238a527a140cb37066e2bcc305834906be128ca4f40af87e6258c1f38b8901c2482459b833715e608443638ba70c1625dc4bc87570692527c44d8899109a216c93680af14665ccc84a40af8422182c07086af0d321a449d285990ac256cc0cf95b5015e593418582c92dfe1bf2057d3a50b763f441ea81d70c660444089807d2f3a0a04057821f04c949b610883f30d8e258c5d3860b01c2482459b8349293e226c42e833715e62e842d4941721da28ca1f3c96307e6482459b86c7174e0f9c10844a396fa11d436984d51136226442690b710b65ecc6ec95e31742166418586330b1e128c840433386920cca4b1c0e124da084430586910c765a64904869709b649d444c889d10b61da4a0c851d0a46149cbee854908b24ad44b18b7110ee2b9a95ac51d0a4e4ad42e1924307f22ca4513851102864252a0cd26d2817038426d82112717481493a52b5a56a0cdcbc38ae4a56b5e1c594526da41203843638697166a136c9988b8724da14dc92197ed07f2137c288815f1d6949b628e852724862dea904c6c701c248241f98ba7256a136c5c386af26e21d3428e926d2cf94dc61a995ed15e14ad61f986c724122e9c31d80e10d5e136c9b89083256a47dc5bd8af10a3a343c3fd888125e94dc6363920907e6376c5d35209ab3a48241f9937102860844b59852326154dc60a98b88a41348249b1c21126c603829b6c6970d2214e44915363a4ea22743b48f6ea4130384108920906a65a1457392b9a4ea4ab6bf08898a4130384108874d0a3a49d4904889ca503225493a526d82864b3a927cad524874cdca0c978f2f71466e1c486dd24724a0283ac59d28154196a35956ea06359447fbd18f0db9128e08184a287e714a41f94fe78c6e11327ccc85d26d9279e88b924e93c72c7c38c8b66936f130c182449f875e11321f9cff901c10fae3679781261e504a0c1c3490a25038607083eb04220fcc8db88931fbe060c36c85250e5d060e24f818301c208441f583f3236e224c7ef91170a5221244db89e71681127e0c180e104220fac1f991b71126445c30586af093e560c4f383f313c6127c357821101c2182c1f59583236e224c7ef914f0306144c752d0ed15bd279eb66821d2d524bb40a1930b160d278e1f58529136f038410883eb07e646dc44990351fbe07220c1c3f303051f4e29481c88307038410883eb236e224c7ef85fb0d8e060c3ab80e104220fac8db88931fbe445c24f91231ed2431c3e985330bb23f9c52347d38bf628f224fc52907d50fce1f9952901c20844305934d1126445c44d8807109a085c24f86170d2a1a4c31b952f20de1f4c1f2912517090fce36381830eae03841a483eb0422182c24f934d1136224c4268fdf2b6e17ec51043eb936e226c426849f03060384108860b0d8e1abc34a869307e654bc3ab84670c6e185c33890cd0b32089c1f5856087e7127c31b89b71132205c0c1861701c2084436486c70d5e2e941c49231179a1d5cb9083f317d6)))) (q (q (ReplayFast.packedGroup 6 0x223e323875a8e8b5574bd795630e251b1eae38db905663d8a2cfc4db09a62f32271c0af007600e416944a7815e01b401d803900d64f221c2c4a709bd0b1e4a385968503165c4a38590842311743049644828b1844a8540e18c3a596a057c2a90d5e084407082c7015e147c26a84750da6501c41e967d1fb6205c85b885b028a041c245848d26f61bd41c2838701f216742cf414782163f6a057c28121d2038416384d508ea084435784e3015e0e240a3848a892720f493840af81c20b1c26a86d304221abc057859d09261bd2271c60b2b021c42140c28109c618ec07082c70d22149c9208693907a495a271c0e1058e135410886c709c62f7c93a85272409138e16380e109aa1b4c108859d1ee2124e445852723fd02be36380af17310b1e070821109c64ae410880e109c649d444e876909b6124ca0382c689270a04349849304220384271869109b6223c363823f176a258a163c21101c2138c76382c7092608fc34987450501258e1ac874b111f14749c54745a6da2c0a271c4e306560b1c249823f0d262a14140456187de588a271c69309c61b1c14082c715c214e42b08bb51611158636382810d260b1c07084db09c61a44570853929a6124c11f82110d921abc291922528464dc2271c21101c2124c3a284e30ac120ae31a835928411d1636a859d20fe3f62271c0e109b60b1c249823f0d260a0410886c90d8e1a4429c936d2846138c5cc966b17bd15861638493047e1a4c14086c726da2d82163c2c70422290c16382110d26158493a889d0ed2038426d94072d0a2bd22b0c211058e038414086930926158493a8893206a226442d881725722b5410784db0c6a1abc1a4832f0d1a1a1c2458f7107060e242cc888f15ca0cdc59445618ac2084407082c7092618ac2d486af04e6430a2b0c2c70d26038410892b915f50b1e36385610eba1b1c070869312c62bfc26d84df06221d14acb82170c2e567411c82c702ba39ca3a2c6c70d262bfc07097dd111a1dac18896f68ac31b1c070869326ee2bfc24982110d5e0c442b08bc70e8a16642ce8bc30d220a04af2908b0c6a185c21b86708e8b1b1c070869315fe0c4424986af04224ddc2b08bc72ade2224446884d0ed643945bd970506220db22b0c6050b524ad2249c6930502038410886c70d22124c3a2856112e64ae450347458502124c34887452116147431a869301c2084467e882b2106136c50692b905021a44845851d19fa18d484180e109b6309c506c2110d8e4e2c584933115c120ae14084930d2233f43a2908b0a3a1a4c07086c70d5e25cc4158ad5122f136c1bb482b8d221b1c07082810d26124c4b992b904211d16249882b0d260a0407086910ac228ec57d8cfd066e2cfa2b0d18b0501124e1088a130c1620ac34980e10d5e136c93a889b1132227444f884d102e1da43b5856109261d145068337122e0d242a4836906d60c5418b8a2a941b1d141088a1301c249d444c885b09b61a4c14086af0d22283497a8af5140e2b5459e9308941b1d1426f82111426038493a889910b6136c349828101c21abc34c869125ea281c56a933b06aa4c2427d8f7a8e8b084450980e124ea226442d869305021b1c34887450a6a283432193090eba5f7414085350422038476386930d2e2bac927851295d70a0410880e124ea224c81a8899102e3b1c26d86af0d2a0d245b18aeb0712122c3468b81ae664852575c0af15d52d8ea368c9702865c22506c21101c23b1c5b1978714192d8e1088a43a57203823a2ca1310561a4c0708a430e8a4d8c5048b05866e28623a2c0e11fda0a0432186af01c2136c10892751132205c249860b113621342b0889f0ed622743b4885b100e3b1cbee8b0515ae246c5818377069214742a4836906d60c5418b826d01862d8c3a2916e94870a049c8821101c249d444e87691d8e136c2a1851d0d2e1a4429189231485284e34980e10d8e1abc5c08a13066e288c26d92f511161da46a89407149135466ed828097031a4c07086c70eba136c5c08963184e2b84998940d1611309e14080e109b6190c10886c70d5e1a5434886d5066e4bd444587692df61d3ca038549169e1164bc3858d0a26097490b8c971669258e4b18afe97034e44140482b90560384323869305021b1c348875d231625ce51f8aff19fa258e19b8b4290571b1c323875d01c2084414084db24ea068c44e851d23fd1e6e022919e8d270a043638691283e1a4c3cd882b12c60a0434886350e9e1474a05482ba83e1a4c3cd80e10502084436389731d8e20ac5c0497392e60a025c0c2810d225cec5d549738d8e1a444b1d73b17611e6ea6982808d270a041ab8353283e038426d82110d921b1c34b86910d2649d47638893113a1e6c3b485430a92147422c89630c82449ca1197ed07f216343ae8511014e480c613814302be0604a5c838902063a0c05784c926fd15861c385ab0ac1258e07084db042249d444e87690a86147410880e124ea226440b8ec70c16136c14086c90d8e1abc34894230a36258c2898a4317020d2410783891f9e5e924b1c0e109b60a0410886c912c60e241f38599266e579426f8d7d1f251a4e140941f0d8e1a44349918b2c5e2ec2349d41f05020d5c36486c70d2e1a5434986910e7a1cfc3ae8d5128462dec4b98975170e40541f683f91362185c9aa4d518d8e0a043ae873f0e7a) (q (ReplayFast.packedGroup 6 0x31b6ac8855718d9208e4d8882298eb155c6808c6d98ba16a42cd8c0898bb15542ab8f2f17f9303ea93835e981b08e40b38c5d18b20d8c62b4c0198de31b462b4bf58aaa2fe42ab8c050522167400587552b212f8e0758c748aff1b44359859d246a15fa5e2c63d076a556a5cec3df16c12b165678abd0b3a2b125b2c5ed0bea19ca59ec3dd22c12c762f2954c962f0f6ca7f4ac7aaea220233dc6cf0a421ad426d89e70cf52976b2a901e94871ac45ae49d587f23d124e9c64107de115a4e8d0db2242465c33f91ea930b18dc027804907de45224a7c63b0dc65a62272c06300ce139243cc6370bd610cc338471d87a6521a2a0c63707f21c2cbba867489b3136435886070c521b3c494937d1f3222a226cc6072e2a527a1d5c6d1242d0bce025804f099d031606282f30a520eaa234c69f2ba90eae0a9851d13be2784b0042f3818a14a45b441818dda0a8435640c58a82147443c8527167e13641d5847b202a19044c2851323161b94062844706b21b7c23481812e0e2cc4274807729ae0a443ae85c9242e478c5aa418188f6405480b84c9020603ac08a812f0a2a050c59884710b1a517c053825d0302451c3ce871d22420bca234d0150dca11ec03884e920950bce36e8b66818b13641d7847b202a19048c590170dca170c234858d2406031c0629541129e1454179446989b20eac80b9299202e40540b284d9075e11ec8c586e508d2035406b82f3129f52e426442f38e1603ac71e82f3129e1c6c14886ad09b631a24a7cb31129e25345b3860f0dba26c444d8233035a21340cf930716a913661fc8641202a136422684570b865d4a4c2d7852f720ed417b955a90f314742938153202a26144c396008a83150443c49738a7a3a3a2a0c51d29460fe434e854090f3534c3f2c527167d1d4e397901119211b1e07192d887eb013ca79432d822a5e52170c5230a522faa148c2e116ca0a445f1975f05c22d941488be313ae274c7ea8c0d0eba2c741708b65042e0a445f181532d5225ca170c2e1065a0a44ba08be285c330341fa88931fbe0b846078ec705c214a460743f593ae274c93a93210dba2fd41a59690865b0b84607870505222f8c5e286d90d8e137c269847507ea30343a986bb19ee1f947e288a7114a13ec43c91211c5e0cb499043f585222f8c28b8bc508ea0b8460786d90e0a0fd45fa854d0d7e2744563828d10f2229c3f249d185c22cf23f2c2e1181e2f142928ec68d8f0b846078bc50a4a137c269875b1f8d0b861488be30a6e0b8226cc6e508f65e0ca0742e185c20a445f184d90d8e405a286c47b2f0913661488be305c2136428697ed05221b1c5f1450d978a0a445f184ff09be134c2938fc089b30b841488be309b20fe428686c78a2e1d7226cc2910a6e2f8a170c29117c60b8452e85372bfa47e40a1829117c60b8452e864321062f14293887b163a042c0c2879d201e2c5c9a78c0d0a2e545a170d18b09b21f643e5829117c62f14b1786e70dc62c7460081bf05c113661488be309b258d458e44d985222f8c85281432bf90a4614884d9181e14843638519173a41fc80e46c789b20a442dbc75b2fd113661488e9f16ca136452e911d22fa1a642b8928489b30a4474f8b650a461c0c4eb823f08ee136428c8b9d07d24074418882f216e18849698217163a57ec2b892b317ea2f14a698a430b6e2b1c60086c3263913661488e9f16ca148c26c8b9d2556471c9699513163a1cfc82344d985223a7ca8a8bf50d7e148c38789d513a20fa480e860d2b8e0e249128831105e134c26c84dd109a201c40b8bc521ca101c9f7853903de117c07b8f630d8e1dc43f2834e9d3f148c74f8b9d203a20d43968f93163a0a4484985c314ba528456382970c42407441a872d29422b1c88b88390f4220bc40b883107d211dc0a49317030e15143408641014e1164b25845317ea17fcafd50938a722f1481cc4d326613a7e29182910a323a7c7b18539178a137c2698f5c9f27148c1488f930a324aac56386c3207214e4823cac705b20c841868f3aa07345d45e24f9388ee148c3818b9d203a20bc85b8f9325662f127c9cb9d051e0b6429c8f9317ea290c5638321061a0d1c7924f938d7e212c968903885230a44290851f181e4bec5e242919f262b1c606834d208e4c84449889f222e1dac148821724ee40ac58e429185222d92823cc0f146e3b1a7c9cf93028656740a48b649f2730344e989d7208e2d9414c8efb0296053c8648f9310823b1c607909309e220cc44e934ca1270f941f492911739411e7c98349208a594c823507f906622ac7634f9393ae274c305860f1f252bee3188afa9fb30c847964fcf8c42085c9ab872692e72b1c190834d12e53e4eb478bf4962f0d5c58e8355162e2d927a2c64108ad3b1e86388490e5e43c43188b1d0db2300452e90ed17893a7e1a48347181a4aac5634ddb8b6a5d326a8c3d1076d309e38596b10a210cce1078332976b0754aad440f81920a1a204c40f0ba210225b1d4a12ea23d125b0c5570aaa171a59ec0af22792c0e36e918f1b212bee8498afb0d024e4a57dd0b50cfa424a575c6070e25290e94a89052c32535c23e86e52f2236b2515c833115620d439681c8856f0a34993834b0d7a0ada192c2090649284e16781fb26dd283605782d505a208049534a07a22e3f7c8654973861a3c9a4b1c70b2cbd) (ReplayFast.packedGroup 6 0x4e2463141c1808a07ac3b741a1838208fc0d082d91956331c009801919460d620d0c1a10f46336c3798c3d19a906863e88c7b031e07a463a831917a206823e8c1c1047e07a402281ff04564edc60d82a906321f4466e802f01a60a1c335866f19a633ac060877499970f046688437087233640bf8c229987334c1de8cd099230ee464883c1197f3a7c6684c998d521a5416893b6990b036c8f74c7585524edc64c8c7a8f4715542ab947719b907060f48c8518f6063c3d18c630f5a31d40e08c41061a32ac07180eb18663144a4e878f0f524c02655c2d905b64a5c62047a38f46321463d930119330ab46574c85990a323464ac363195d321618586a90d2a4edc1688c63190704d41244c7583d20b6c0e04c5d8b3a166c1484b218092013413549498c9a4304575401b9642330c5908949003624e449d85e70d2a1c8463a8b269643320c4a4801b190a16644a485571636155458a86b92efe067c62e826d0cd62c8431390c2990725242ab801b1636155458a8c830b3a2c92641c9490036320c642c00b164d320e4a4801b127224ec65f8c758692328c5714c5d8bf2179c11a4c3f8aae156c0fc81dc987b04f41244c2b8b062b3a2e2c0390ab6156404380e50055157e0a485232491138e2ab855b03fa077200dc01b1956157c64a84e30b8a30ac8d88ca2985725242af8c2b192a138c4888ca298571aa464a85570d2a320a2e2c94906b9138e025804d1879006e2af855509c6171400c80630036244c0808c2a8b8b138c00585c513de2b441a38ca316dd17161a68cca89c725242ab86950abe1aa4167904d18ba17bc2fc855509c6019c02488e904ca002c13f85c513c21d5463a44e38abe1aa434a82d109c631742fc85e720960d0c61f870f06923cbc51283f304724f0c8e882550eb2333261fcc5d2096002c2af86a909c61a549e190c91292155c167904d05a231742fc85e714ce02748e8823904aa1b1c64c8c8505b630fa825c9490aae1a542af86a9059e413416884e30bde17e42f380e52192021c83f904b0656058c393835d04d6299a825c55f0d52138c34a82d101ca43244a48557059e4134825507f8abe1aa4271869505a2039486489490aae0b3c82683492097021c4a485ef0bf25494512835d04d5320e16782d1209a1b1c61e4c5d9292155c2ad823f03c231741ad8c85037e41fc65583490016302a62ec6a91df6155c2ad8949047e0784825823f1292155c62e81bf139a549261ecc3d05b6320a83fc513037e2892829d05318c9157e2af89491e6644e2829cc550af631ba680c401072d32266448d00a0970d846424f458c161ae4a86927499230f1c1e68cd498ff155c2ad94448abf157c64889490bde179c7a28c7f2095332e48883491995412e33995e9026e30da7a2c13f12923d12644cc890af6339a823c13f1e8b0c9c03d84e898ff002c3ab4c5d9276273c0df88e88abf002c648855f0eaa34022afc55f001600ec2ab8c5d0eb231fc66183491e8a166c4e78ca30a2531fe2aa855718d931762aa8557180a2fe42ce82908abf1d6c64885551a02337463f855f18ba2fe2648c557129208242aa935d0b8d30b61f0955900ee2d825fac6bf23e92e761048b9c9293002c4a44ac5862655aa4a4c757158a25246804ac5985a2b145fa85550aae514c648822b28ee1aa434a905318e132461048b9d0bde179c648501f868e2dba7c9c34d06922a32797c037013a03f48644ccb8bde17dc35485e7151a244ca934c918eae19da616cac50bf2179c2ab8c2d19220c6c7cc82c50472332c9c38f2e9997332c5628c2d1f32067c18589490aae32fc1a48f450a263e4c5b64f2f8aaa155c80f85c6999730b47cc8bf507e625242ab8ccb270e3cba665c35f19953cbe6168555158a32447cc8bf50bce17e411c831d13e23cbc1628557203f51dc1f08c369f3317e42f3823a986f511c61b4c91958a2fd434d85f90d52179c67282371922444c13f813106be0c227c9d3cb2b6530b66168ac5027617e42f38249047130b635485f906862b144a485e718de08ec2aa85570076549403394b2981f17e42f38236981b07f40ed4ac597ea155c2ad8ac5181a07e413f81da981b30b434d85ef0bee17e435485e7060230341af94712a4d30365fa827f158b179c56285f904692b165fa8c0d276e512c5624c0d807630b45fa869b0bde17dc35485e7181a07fc13f87a5181e0c02606c6a90d2a0b442fc85e718193cbe01d81ff22d93a7e2ab855909660eda651c5ef0bee1aa42f39526929325246518cf70eae3a7c0978c709d3f09246384ca397ea1664562c5e70bde328a4a4c5990bce2fd42f78ca31d3e1d5c7c985571e5e2fd42cc85e70bde19c406b82050bf21554661834d06923e6456282e913fa25242ce8b6ca0230f5c89c4f9997ea16642f385ef0ce21a6c35386a90aaa155c34a834d158a0c74ba1807d07ba0f4467c84cb0b3d3e4e5fa85990bce17bc3ab86710aaa155c5f98f9319ce15ec64482e719993e4e2aa89bb1372035c102869b0d521a842ab869507a2458c8a9945123ad3d162aa89bb137217bc2fb86a90bce0d24a938b5a9e5f273c2ce89ec9d8f46b48db4e9f8aaa155c5ff8c0b0b3a304a67bc69b0d52155c2ad830310e24e62648c5f90bce08dc13f82830f4931b6aef8bfe9047156c2ac882294b718ac3138a5a97eb2fd4636800b0ea9))) (q (ReplayFast.packedGroup 6 0x18442ba84550b32307c37b4c638d9e564a62cc0432415228e9a3829f21da075c37588a298af1a148994c558c2215da629c54d230d31463b691fa989b181c38b4c478c1e4862622c17d02f2374a621cd5902f634ea61fc5792b4d30e671c82b31cd530a660f8903061a24ca60fc311062623aa60dce1125c63722198c33109dd305e7218ebc980301ac01c803d00de36c4798848909d23ce25f1c6e5270513d627a806b00de13a40358069007200f40c58ca496bb25143d2895491431c3c3ae44f5914213d43ae49398d6641d2253c9eb1272129c19b829912b11eae26d8b5c8f4f1bb4057829712c51e9636294488af302bc14b974289eb084c31094708847013402586ab0d3a0c22135c04d009217fc2f9826a86cb0d948ca934e86eb0f3c1ba440f84a207e42074397a3b615e4a4e4319817a53d20e0c2a301e9032699b8512812f18349f84057826a062a02ac18f00ae01543d987ab106e0714a3e830f0b610216064831880bb08248a240098cde1d72002c00909ea0012004cbe3000a15542ac8c1f29c2404463781c118a607bc01985570ab6319c1e58c012af231a402e8c570f4a030c00487a72aa630e404281fb28e9021662a9301055233b2004c009189a1dfc63585550ab2519c1cb8c170802020404b405d98ce15542ac805d0182108c60b405d8382314c6518c55031e0324600957918d200246378c67079607bc0198049007a156c2ac805d182e021401580e31872049472382d905b6316409b95e880bb31540228c4d18de319c1e58c5303de00cc2aa8559010201743b7877d29da0e5a02ecc4d01023154abc8c69024a30e460d840119da0aa402e4c0198de319c1e58c291802305c0608c3f1886049c0948c59194e31a2621c1c118a6328c62a804518de07bc01985550ab21dbc3be8c43189a3404a6a4c4381920c6462f4c3f980207046074c018ab21554211c397084631aa3d2cc5918de1bcc3d241c198de070462c81f52022319c1e585550ab255e4634812b0de61e941158c17072e35f4060840118ca011c80347a58bde179c600867505210706637901118ce15542ac820119ca518c1548c292af231a40948c3f28ce00c41e585f90bce305c11c80c11d1607043d28c549883082483d4c3f8bee15542ac925f072d2f8e0029011000a029c2f785f717c61142619c3bf2a89308e23a849089eb13d489c4c1b8aaa15641cb4be38aaa35f23e8cc470fa2125c24c8c428fa3338424e8c448f4704bc92346a1970e052459a45c58d361a9c271c04b009e132a002c00519ad071e1ee907c8343038ca4b400980921712002c005186605a46314005800a071c64d80f703e207b46468c9918f5001663a8cd3038e326c09380051882036c3d180f90f1e00243d480c30fa232346438cf7187d002606d804319a6071c64d81270062155c2ac87890f1e1e4c3ba83b919d60ef466883b7092a043416c82db09c6321a002cc7519a6071c64d81270062324464a878f0342001461180410ede41440048c7b056251ea004cc7519a6068464881c7000a308c07b86a90d2a0b440e380f7193232340208c9b024e00c42aa90892896321c6c58cda800b32543c7804b038e326c093800518f600ec5f18c5101ba1a8407c4005992a1e3c63a8cd3034232440e38c9b024e00c415880f9000a00248b841a1838e326c09380b7018602f40608c8d1846306c63181a1010a321c12880b4992b31d466987a9192a030c05e87d1191a308c6438ca383f21e9612887a4992b31d46698c91038e326c09380310bde179c3ba8047008a01046688c871846325403d83d307aa1e9466a8cdb04a21bcc64686750c920a4264ac03118ea334c64881c71936049c3ba80411846011c6688e9f0892335429e8cd899230ee41e483bd197e335263acc63038e326c09380d518ea06846438c3f19ee31fe097818a98eb32340e38c9519351e8e0e38c9b0d430abc65741c798c631d40e3431984aa480a0e3c1c70efa31443508c1b0f160c64646478b817e5152350cc5118c61a8465780dd038e1e2c07c82a90566339463d46a182761a840688037038e4144094812119aa31041ee906922f6321c10087a28d43318c0e390510d42321c3e8877d18fe306c0b58cd698ff51546288c7582be335a61ec07f01292e7609895e88fa3334c06180c1191a306c11587a3995e51e463d41c7838e1a8663f82e7198d071e64386a1188204843d18031008a1f443b781c7173a306c05f8c8d2e36318a5cec037190e1a8462081210f4600c402287d10ede03dc35386a90632323405d8c6318460124042815d28dd1f4662083b90fa22e746658cda8fa315542ab8c3c8d431a843e88c8c8d4317bc2fc826d0d4209940588c630262062a350c6a1016e02fc05d8c1b26be308a350cc8703ce331c0e38c87008a00c42aa855718ea1dbc1dc86a098eb17e40948cd5291e0d64b548320987b52cc67547d1826257a40e3c7d1038d2f46060876e8fa30ba466347a383ce07ac64687a319b51a8664894b319b5071e16c8c87008a1ebc3ca80310d361aa435085570d2a310409080db021a125418c8c8d03ce30f43e88075016e2f448eb876f18463344120839d038d30f609080db021a125434d86a90d42155c34a8079027e475c66a939f19a12f4634d86a90d42155c34a8075016e032c8eb8cc30edd1f460c58c628633) (q (ReplayFast.packedGroup 6 0xee31082330472064c0db4039860621c4182402d8022012c8c640158d76481c2ca4011987e0042009c5ff0851004612280130022277c01689ef0c0e13d447380152752226c42e94172c8a166412289df005a13d4473827300d201b4143803b007a11743ac8977094623044dc401198d213d40088069016a004c0368287002a01ac01c803b0316365472e8d4920ae38dc0bf82b11b860b5c72c403785620dba00ac2451222190400a801109ea01a405a8013120222dc139806d050e01ac037818b1cd2415c39f85230a4e23e447b858d2e0e11c200ac4f5116e01a4009890104e601b4143806b03163972009c037120600dc016890b0d62253447783490e2a00b401b890b0d62004c44c885b09ea22dc4a688ef0692224c81a96370d0e3bf2009c037120600b401b890b0b32150447d860b048a244431a84f5116e01ac00a806d0b3a0ca447f86e32c7e57940ec839b094e46dc22a889911261bbc37990b7206a004c47790952c6e1a34a8d892a802701ac00987a4894f00dc016890b048a24441a492d311dd115601b854111f600b42bc890a806f00b412284f500d601a4036806f094e239c4f789eb06260d3422a85990a8200dc8b14455805a09144f7834d13d60c4c35e88bd1372115445748bd805a09144f7834d062613d44738037a36e224c30b90352942256401b826d1d8d22be122802d13d627bc4e686d10dee220c42ad1210e2900de01b803b23691e961a99435053e540c1814541807600f449044a7807600f43d2892100da01ac19484a70a821e9445789c3002a13d40ed88dd135e182c42a8933117a55fc4a848bd8dce0d4c8c948af89ea23741a68635002a01b42ab84550dc6438c2c789af03b246dc44990352942254430b906f088250d23d2c06d00d60ca425385410b3222bc3d289ae915f13d446e86bd002a00ec01e806d0c2211542bb81db13861a4434c8d7912660c041a9956512a11e9627a854111ba0d3430b91b7112640d4a5091a312a115061a683130a8215e68db95e7113d150601d803d0a822484189834d0af213d4466806b00d2004c00880b5031639b41b4873f0fd65814807811529420d4c4a24579a31601ac03784e7125a25f22a0c3130c8e13d40358069006e004401e80b5031639bc73d8d111a9619a44078e70894f00b44f2831309ea238c4a68955068e5a9a016c02d00da30fc03583290af200e401d91b3117a1502016c70709ea01a40369625050e184c253800b0c6a15e4045806b00de13a461f83290f4a00e401b802d007a23ec48188af09b630047cb8db71a5e360c18a8317070e02e4a344579894e13d40348037007601b43a882870465129e12284a709ea239c00d8069006e00ec03686212c4a58b413682870cb641bc61f895913d62b1448844a7848a01ac03689eb094e244419483130a823c9a253c2450af2129a339c6130c6a19ca122d625048a13d4034806d050d23160579028917b00e401d82ad055e36a22a0c03900763b3c1598db084b30a349ca4245917a18c412c88c90c2630fc2a0962528e209b4106821712a22d7447788c50d9e16642ce83132e2e144c45488a70f72216c12281b92c2a578c49f454184b222f4464861328e217d4b12826d006e00ecb16800b187e1e9431884f5007a233c47d89030d9e5c5c45488a70f7242dc9b080a711a619ac337842911e65f2c1f488f90a82114c1cd851d0a66136c84f88f691a7589413688bd0c6209644648c3f119e240c367971711521ee485781b90e3223ac03591130656184c39484f50e421a4434c9180919f09b445e8c3f0c620a34ab58347294230a418993950fb61b6436b87b91316270c85781b9178923264f296250c2e09b4a388c3f042e242c5628954918b22f412c895116ba23bc36786b306262b1c37b48bd987e096427a88e3116e231446b8613119213d4a388217068e22f2464c4f5116e01ac036806f11ba0ca4274831309b63c82462c4f500d201b432388c8918300ec01e966e84b3096446086bb0c52188c3038037007600f4119962d04da10a422c951d2f35230612c88c1114a448443048c184b2181c31484f52f3217ec46088c508ba1b7444d885d0c96166427a8529229e4cdc46948c9850e589245cc20f15f5115630888c884b3233c12c86bb09ea25ac45c89330d9e5c5c45388a510b6448493a845492d725ac27a896f11ba2544318820f069245924b7c57913e625bc1a6834911dd27ce27a88bd272e22da4b7c6cf146e5c5a4b5c579006e00f44b589f31136224c4268fdf2e2e43c436789c30db2262c9ba93372e5625bc2cc90e5135d27ce01b803b0dba4c841a688f3042e50f24b5c4f511ba22dc189834d0d9e1aec27a8037007a4dd4460860f0dba226442d86f72bc61664462933721ea234a4a6c6172345233e27a88d7119e224c7ef97170d9e0a42467c4f511ae18c4034806d05221b3c36e896b050e428c5af894c84b313d436d86bb04b2233c46e48c9807600f4963425984b2232487f88a522421b744f98c3f11e527ce01e95a8919343fc45291210dba1b6c01e88c92b5225ba464c8a710b61aec1878fee84b330fc27a89f3119223e4318834d04b231a6136962498a70a2c6294c67a2664244bcd47d3a06a3f7c3e94c6591522174be84c1f8c521932515c52114565eea495d33711ed2486308857488ab00ec01e89211256) (ReplayFast.packedGroup 6 0xfa42068801100e445c44d91eb0cfe1af4279968311f9336e4de860719b63374396889f0e2d336e303802f006a336c4b383e9081a3396403889b0db933769a488d1137a181c017803519ba259c670c3e90e2e43142064cdd806a00148358709105a272a66dc8b1006600d41a588fd190e3d144d44cd993325a140c14cd7869a0d2453e4cd5a8f20acc3d48b3d8f1e1cca008c0111679208e008882287eb00441fa4a5d80222972669c011251533460088f0a90ef004443b4ccd80223f52665c0112215331e008903699870044b004cbf80225952657c01125f132ae00896be994f0044b5e4ca580225782651c0112c61326e00895ae992b00448bd4c9180223f92646c0112a55321e008943e98f70044a984c75802244fa4d8c011136131be008903c98d300449e04c638022435a27bc01109ed30fe00892ea986700448054c2980224d92600c01123a52f8e00890d0976b00448ea4b5d8022433a57dc01122fd21be008886e95b700447ee4ac7802243e255fc01121a928de00890c89123004444849f3802241a24f7c01120b900ae008802a80fb004403e49eb8022185c9e049e58c6a5b124efc7092e8d1a9600886a5054e0a9410b910a93af1a9c34e86a30d2e5e2a4eac6430c76076a398c01107ba1cc24e6c07b083606c41cc43ed88f60fb24e1c60f15b5248635f8920915f04ec45749b9808e30ca234c6ab08d11e6e019879a935f1484bf548fb8daa5efa47cc5fd11f5055630288f8811b02340aa498f8e1a450218cc041063106062ad81808a1b14cc286498b8d7e4fba4bec60d22b1239e36288e692ef1834af846b38d66318a4b7c0af20a91cce090873292db0374a45496b8776538a4acc29900dd00f61fd803c91470d4445149558a6a2f8a339c7510ce5254e23e979692a314dc4ea42a385465b2a4a6c0af2de52516057929a928302bc937493f815e4f0a499c0af27c50b5605782d485a302bc16846cb815e1b2a496c0af1d1924ae30a9410924702bc9eb49218ea24ffa488c6bf27e5242e05795ee9207250c4a043a787820e9a480c6d1131d23fe30896b691f717b491b48f98c4e450a47bc6372a4523d624a93a691e71ba449148ef8d7a5592475c6112abd239eb97934491c71acc9e746c98d92585a46ec6b32b3122d6367937c91671accad84001824a0002047c5f7011d2216a3f800490d302bca0447678db61d9a429c01107c2081c8bf473381b603e2357c37929c11a16a488782873f02bca4c434585da214a108d121201e0a349dc85d3065d06ee184830101de56f2083c01102a650a41a2403f8092013c227851d11a6041c0dd853b07f21144aa586370c7a00fc46c89871ffa1ccc45388a5102e216c890821113ba54544eb976d1359084635d91eb215625b201fc04f0092113c0dd853b2512012402788d3020e113c0dd853b07f211442fa8625007e084428e914f114a448443088ab0ed21b5c2a7911512c225d4442842108ea24f491588f48423041c0dd804f0092113c29d83f908a218f44c19799114a4484108886113910846083804f0092113c0dd853b07f2114431e89832f3222a442e954b11aa234c00e8067042225a4212839f0d8a0e5201fc1070376013c024844f0a760fe4228863d11a61474357867d007e44cc452912110c21c9c4e4403f8cfa041c0dd804f0092113c28e913311561da401f8685222a2582342c67d009e0124227851d020e44cc45291210d5e06ec1cf8861132100fe0278049089e147408381bb0a760fe4aa586850cfa44cc452912110c21abc01f928511c900fe357928512ea22cc22e803e8d0b013c024844f03764a2429d439f809e012422781bb2b1214ea0ddc1070376405c024804f089e14747fc89a083772afc0838049009e113c28e839f03760fa40de925512a50e7e024804f11a60e7c46b90dc873f018c030818b073b1d5c75f42439c0e05e46c341bd82924cb488141bb927a0524b91932d25961a12084c6e92d31041e083897911ba17cc92f410791ba18f44e7863713c2191447488b508ba090c80b8993007f013c026803f0092012c6fd8ef51f3e35ec0838109037a06ec1ce839f015633ba121c8dd0c6e2784304845d0c7a273c32288e90c4a0124027804d134e1c0c1f48ef51f3e35ec2bd824310d2192a46ec049009e234c227851d08a20fbc1fc89790a76269c46e928f13e1237639388d780c6013c02580670d221a5cbca48d38bca17ac22848cf8d221a5c26548cd9a363aac2028e9c9193018c030818a918340749fa90e4917b2184848979882ab00441108154916f44dc866820708ce18dc1f7844d2de20f545b047718e1a0fbc23386150c6e155ca1983b5223e1dc4228418f831e0e5a225c44b088a1802169c0af05a522be9b4818a90e302bc67647a5818e413a260c13129221e4408a811b098241da3b8c44b2a411a16342868d265e1cba2bcc011299d15ae10086ad057e3a342b585cb296618cc5da4541805e03043b844f584020b14a178a38894f00bc05c8762894710c4a1c4455aee614ea1b7c04709ba134ca6842d785fe4c6418142cf8a524b747f1424587860f2c7c5421f8da6135ca0940b390b61f2c36a830f271a0b742cc961c812311748fd851f222e20e4be0406f815e0b3a036c0110d3e1aac1799797005501ae057829d05a901a626d84d3168100f610f80b30121)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ece29485270a462eca590c5ed0bca2c8216ec6db05b933be571828b151933ae12e84350c0133861f484f08cff174433f84ec99bb16cc41997ba99b71af41a591e699b31b3cbd04c238a523f8a5e2c47b13bd2c669da934e94770d4ca614a2b87a2475a507c15f1cd1272e1d88380938f4a7c29f49c192f211744f049bd861e1b5437c484f8c121174329480988ee0fa41c48d912b8e26f4427853d1012101a4dec38923e63642421cc5d10864efa4d4c079253926664698676931f182422e90d89303183c9f391fa84fb02c413e97b692fb14942908bb092cf16d481149358d7e1b0c55c49318c5a18a496f492b842a543a492c379072923f6109839291bf0814100823291b7184c31a87510ce12346312806f05360762458c0db291521fe05c9454903b3f84424472b8d9e148439548198686412435482a7199508461a582108fbb145c942450d88f6405429980110a1917562ec85d52eed1f1e29784ee8f8b16cc290923e8f8716cc290971e8ee314842d9872f218e20cc9664625852e01ba2eec165202d176e36d85b310661484380847709da17642ee872b2e9222922d9c52111564bdc7f182910b66148445592f7113a1f0a2d9c5b30a4222ac7f192f7229e1f744278729218e2124318913d015e176c3e28ac10f8e4d3a2edd0c70c62176c39786d90d9a19f442487071032237c312821d25da24c447e4625aa2a18c431285cd147a236c52888b10ee2119c1f7892a9033431c2ed872f0d0e21fa3e1c72f0db2453c39790c7109219f42e686310e2223422d9c52111564bdc8a7889d10321cbc86388490db218c4468847711561484397867d218e1764276882f102e59c431885db0db21b34424881d0f863f8c97b884f0f8e1464bc688b1124a2bbc49a85b2924b4e948768599177243945bc47c78a424bdc0a487c691a321dc603481d9156148497b8fe305212066b2085cd26991f0e3e1852111564bdc40e88189163176c31888d0903b1484503881308ee4bdc7f1872f218e212433e86cd0db217343189671103a22c446fca211d4a2d02458c6250c62176c290870d1162237c10e92ed088e23f63098afd126a41b4b958aef0b6716cc58848df8e1a5a6446f861f20da0a442338a11147a0a7c65587710e3619da46fc5570a42234451d8a0f0ae21622468d78d11be28bc2d98a50916318c443bcbcb14c643b459148198f86206240ec52122d1206629088ab264a1f1e290914f10921f162898a5925da2c623e1c52111561f7499585211156431a262c375049a3db4262477787d2509c8f546ef81ee0c2c16844f3869213ca2a5c4db0a9516ee0fb967e839f073c2dd97128d830dac8ca88748cab0f7c23845898dd618f4b4c8bc5076a4cdc0ea81fd00221a8c60083fb23ca115c1ef80cb0112022c32a861b29d5004699b8bc503fa07541da86eb0c7a5a6443b84c52f72044c0998ac70022115a2b3d59d042e0a64831861d036a584a2b2c589209913ce303871723e2227a248c7032e5110362e884ec88133434697849b1a590aee77d906f054e2b1a15ad7bd2a95060e15d89990306271c28b82b5274223f215ac2b5139622c415d89990306271c6668513272e270215ac40d11fa102415a440d8306271c15d974f13310ad60c189c70576266428b9515135222c46668513006600c41468347056a1f1442685670c0a5d644de44098626270215dc40911fa10344d486c10a9a1244289828d0e0600cc01a803108ee59c440c8813103a21343bb87c70aca0aec37789c0881b060c4e3840d184a259a206c40911fa00bc01a83e909e61034402881708ee1b0cb384567806600d4360856689e7102447e84910a26060c4e386090c1a26f44d4956d139611dc1a38a2a881312442898183138e22c40178035255613cc4b388d113521f0c204845d137a23fcab682971396270438c892491a3060c4e392ab12ce00bc019897c8923060c4e3862113024aac9d088d112ce124430689a89303060c4e38217005e00d401888fd1302259c0528519184a34246959495271d260623b86c32ce220743e38813222e085c01980312bf2050c1a1828913820c4c15d48d18306271c01780352556259c1f4840d0f87201440b82bd0d6a2702279c183138e4aac4b3802f006640fc4be89a889230a6497f42bd88ee59c20c1c02f006a060c46889670c1e0af46708998857b0fe446889670c1e060c27989bd0c6e00bc019803500621aec389889b1132213440388170f86159c2048491184626a422c868d13020af429988fd089a535c94a48d189e626f42338cdd03061aec23b9671102e5a320c1c4f3137a18dc01a800511a226644c7896721d6060a4c7c6bb08ee59c440c8807005e00d4307913a91a313cc4de8035000a44240c144f389e6259c36e889b100e13cc4b3802f006a117420444f38c8e13cc2898cdb11a20d2c66c88fc91a300d4002864709e6144c66d89990e16181c1f7906b11a2188c45888b91396190429b8601042a086444886bb02862bac44990352cc113ce01a80050e1a13cc83588d089e713cc45483ef006a001485e86410bf6272a279c6bb10ba21341f78607006a001401985671352186c4c788d10c564b0c303864f08b213cc66ed289133113ce23b9671247200d40198f45135213cc4b3864719b6144cbcd86bd254623f2279c64719b6144c303802f006a) (q (ReplayFast.packedGroup 6 0x3aea86bd0d71d25439e1af8e989777086c5dd4eb38eae3e2a755ceb31d7614f475550dd86be404286bc35f0426433a86ac2150055434673683631cb9433e385912e863f3ef418f50cb9766432a70cc53b1d8525f64be8bcf0a3e3862865c53b1f9937e632c8df8a193185c87d50c58bd617cc33b4fe996160cdc5a84a9395262e3a705c5211c15391e367828d2dd63fa2705c4771c8d36167028d851c6137e633286009bbb37e4705857b1bb93e7e6a48fef01d63e7a70bc5e31c2e05f46ab50c387c20f7433a4d938c6e115a122c2451b250b261648c12a18314bc40650bd8092013c22750af83aa00aa855c47721cd225e141828500f91c5e2948716901b225c40688a50bb21f5a38bc5430ed24d2a2afc5230abe1a041bb467f8e2e19fc38a50a5882619da84ac3af0ac12076186881c8857095c1af43f187e210aa849c51b1d7d41b622e86fa87e30fc4b274e298496095c3004c4d8c0e54746264d4f82fa353a6facd751bea05e4714437386e60eec1d2433182920cc2709c3ef2ff13836a39825f21dd373665f83029273383470986491b991a9635486a483771aac0dd48f38da224e2008c01111e52bb657690929f7307e47dc4f2f817e026a6a5c60b1e5d33be6a58cee8bbb177480a410d8242043272cc3f71cb1376e3098dda8ac318dc2b04e45825e09224eac1f713a9254e1fb895297c718ac964433986722f8a4cbc1b5132d329e0128ca692471b4449147ab8d6a1eaa1b2c34706c932462ff8c909c37489ca6b84ce9bcb17dc2f784529acf37946b3817f1e7538664be8bec9b13382471a81791b111bee37d906c831f386473b8da31c8a063c7294e139d8239943248eac9c1b383470d86491c25424e9ec81e1053601ba848c3fb2a0d066602794b10762066283fc0d5294941f670b8dd102f63aea83ace1d1bae05ec761506da9022e3a834c0cd1c553d0e1b18f42a0cf06b42bb50639bae3b0c0bf8d5c99d733ac045505d817e0304787433188ee0cc282bc2af1b0d415663d82d486eb0dd4a5b84508a07140cae44eedab42121238fc3790909109e213861f0e3e10ac1f883949c670fbcaa54e238c4608e247ec5e52f9908de47e93d9046d37b60f48eec9adf388c6b781791bd9090e1218e329e433c84734424784e6091a047c58d011e114a825c6470eb940f644b883aa06f0fe41f7851a802717b400942d389f6146a0eed04d03ba0b4a212c5e70bee109207ac6a90d4e03d2814c2151121409e63d82d09bab3754760817b1c350466071811895f31b4c36a86d115f1408e22e8a7c9ceb398c74283631ce93ee612782869b27364c7dc5011a8e6306a4eac19113a9402e1f7939aa00f07e40ee4ffda1120c12117c227045e18027fcc5e70bf208e25c5c5eb256d1bf62f297688df716a42d08b8a8cfb1bec33e86fc9f1352f4a5d81589c9f190c1324d99958e11426cbc45d1531281622e8a04956f08c4a744ab58c8e2adc2d48ab49b270f1c1e08f889873590c3274bf19872364c6cb82ad1b312cbe59795ff17e136767278d9c9a9300846a44d07806200d40178d069b8b37146c681231b2d33de12a952119ee0d627f7c02326093b5e19c86ac9b9b05ec6e6408782b2023c04384529d9b0fbc2284245877a09126a9cecd03da07d476b4d49804a056251bcd491aa503d607a8a369fcb170ca394fe1846208a40d38ac70c0134f60218d3c9c9f393c7388e13031e38fa0ccc19900553ba672f8ee91ce13f763208453089e0fdc1db42e385c60c827eac0a100f93e7ea9a802a9e7b053c01544a7894e1e140564d3d808a010469e4ecd9d9a07bc79e4e3b809a07e403e4c3998720abc1588e3a9cab031c63f4dc5824e04846e24e499c92395205bc0b71a0a012403e4f97a0ce54e41ac4d1783fe08141664d059a2e030405e8d049a2f345c05c8d529f1738746e1cd5d02f2375a6a4cdcd02fe3ab2329cd491b8605fc73246518ca6173432849498c0e1ac44a44f2fa36e1ae49b94f219d120d8c73d4f0b8b92253c03e4f01809a3c02086c0db02193c0663d802b03220b5277ac1290242373a774c3631d013b7612f93d89db303442384ecf8c2a5f6a763c49b1305138609e84e09d7b100428d4ea58786462274fc73f0ead10a62f385f708513a7617b81149d1b39dc73283631d0d3a2e05782c30d5915be2b783989a8f01140208d469cf339e474581f303ce3ba2745ce791db207ac7804e7983d207d40f88edc9c9307ac0fa8e489cab39540f48e789b7f0ba4bc449d78976275a655c29f195519ee23b867a8f8b11dc3e24d438dd2132a622c63d0e1a0cf461f869f2d31310e6a18c451885350e6a18dbf02fe3862698cfbb1a6210147cd4e6f9ac6387c0bc8de09a5f34bc2028f969cb3190429c849e9c8f175497241bd8a460fa40de4aa78c1221744038407154e192a721c0af0aae1bac9f04579827603542bc4e39842638de2aa861d0c0137ee31f92009b631d44be24da9869a4c826cac1290256365a6c5c01f0169361e018946884a70644129804d07b615b4bda8abf296d35ee83b942a9af3440c0a495f29ab3216cbd0454b8d6a152a360c3470d8107760cc81dc9a970a341478a7a9a770fbc31e84509a5b012c02682fe9a57148c0a493eb2621346e02681fd00f934467a9899d1eb534261ba97390731340635f90272bf12af635f86c31579) (ReplayFast.packedGroup 6 0x33da1b7c3bd06dd03d607a92e485e7510c62241ef80623a920ccc70d103103d62eb85d480371afc404400b8d3e0662002c00500ce018c27480f4800b03d40058823000a10a409e85ef0bce13a412490c2800b002c6168cff085200141c185f70bce006c0b3842d183a41fc179840519d1006e0058cff085204f400283830bde17dc2aa8c3529724b0427484df07ea0f7424a8ce3084a33a4179888508ba117c0f78bd30522049c33d871d0a72006a07ac42901ea059c641800b181e518c65043c7825e4f120f7c047000a002c67f83c7006a10144b58c1d0fee1d8c0f981ef191e08ac63e4429801631aa179c5570aaa1bec5c68c5d172903d6005800519e2122461a400b8016232407a400b801603d4031806709d203d4214891f05e510a607a85c516c2013c026804b0aae33e46248c891d8e339a179cb61009e0134025869b0d4e155c17984e50fa2414c4c140f5801610a40b48c99186e10a40b686a90d2a1a9c07a869b0852058c613855a885317e4214855918bd17e62fc85e7047215660b584298016326465c8c71001210a42ac4cb98d521a5435380f50d3605946138c99045617e400588650a3532662fc85e7047203d434d86a70bf21aa434a8165184e002c94e4c37801231c207acc3702d605a407a8c5fa71232647cc4c378016247c63840f581ea17e42f3816d0471247e74f8c5e81eb30dc7fc809d02ca247c07a4c37801630dc34d85f91d3e1d5c88c973b0a3530de0028383186d328665c8ca106c6323a2adc4290a3515662ad85590a3626c40b7529f897e046a94ed1190a350ad632282b4a537019c03084708f77184c3dd5299a102189417f86eb2e1d2d86033806516c14a469fe87bc8b0f5f5c2c394df22894a2e3739080a3074314beb512f888a18dc21e80990ced44b68c1912c9a77170489785cb13de0f7c69d50a58c2a429430045058e161412937d0010e7e4d6a92bc4490995495637e8233171642c40db512da25a14ea928c6370c0210cc33b524f886637e2924c021002e007c10c8cca8f7b19e43de8676a1d343a45d352418cee19e431985c68b0f45142c397d6a47f0edc47c52398aae1c2c1fc9340a46f1bb418252358882165a915c2332f3e08e2913c6fd1716114290cc3b51a85482e12e844aa3cf1b3c9fc86f8a35740fc01d51358daa44d26e6c6ed1b9946068c08d1ea35346a4784519d8bda467258ec637163a19da6f6c1f51bd9461e35584caa26b1b4458d4fb38dda0b5a7a8c3cd078a3d42743ce8324163a1a7c8d44b156d3e3e0158c01226930a6263804f18513bd63488697099112c625891aa9cc3479c5574d8d8a7a3982092cef5230e04946c64eff9dfe3e447d983c71f1d3e5606d8c589dff0f247ca426184ce3bfc1304d959b2a48626f2c44f1bca12ea90cce73024e367a7cac3c307963e527c8c3c5079a3e422c4c5570b11485e1c7842ea40f002c9035215842a3002526c5a10b522932905c53d1d01481e10b86210dfa2e2c300520594da0c4455151f9a8ae0a428fac30d06262bf28f9c06500c60ca46964c518a3e11746284c3988ba30e42a251f1861a589a8a5c9e7229547be289833714e5479e540833714dd26f635b89bc8c33186436294d70aed476e15588a69b2701240278d92a3ab0c24181945b13e52fe65d08d0117f1474ebd59443158d1f362d083112b9e1a043e64f198b323c628e8d1d114de0c4455751b18db246c2857c6b10d7a2a8a1d8c6eb2d5e52c41d890aea3a30c4c8e851b18db646c28e8caaf061a2c1a8dbd7512c893ee67dc82072c7d46167de8c6e97ef2cbc5fb457da30a15f2123c20f048d46d619b8ae49a1357ac68451078262441a8d8c6cf15f946b653c8719159937de0d694fc892f126424b8df6a1534dd4854856081670a2c05951a3861a55c25f1c63b17c5311e35e8c46a33f3d846f584991ed1464e23a9192a32b18cc37585b92a860f44a8251938d8655da8c7c63904fe5702253c041094d463643c97d6a283450470851899a5a37328c3cef51b3d460605c8d5ca2ff064c496517b815e4454bc54429800a0e0c214517589b659e28b8c9a92789140e0798502a2db3fe47458232a2cb134c26d8b78a2c7136c2698aa2a28725147f790269ae338946f781791ae1352e46f8233058a0ca267ad1431d7116fe71c821319e916ae2df85bd00f90e1e2d583871a9538d61eb92269b7b0f5c9264d3395722abc4608a968f171e2c71a4667886a199c32e80988f173c5c6998dbd1ed23d044b6933f0f1545864f994fa9c4f17ac2f986749be703548274d739ae6389c0bc8df2a2b3184c3925153852e0b427d1ce2906bd0eee1e383bb1f45452606b866d0ca945162f685f50ce9450e761853d1d6145060bd8dc897e308ac5f8513f89a62a92868d0d11cf940a638583f920524322833c61d20cd44ee1ef8ed8a27354549d0803a9f533f14703849b1f513ade235846d20f53a8e75b8ea29f973cec7e586f31f81442635d9108a267191471c4c6598ca3f8a897c0752d29445605793e09087189c4214d8184823602885c4db09a628f2498c931218d442636784db24a1440e1eb83d1070143fe0fd8392a1d32cd45d1871915e1435e2f682649aef4fa46bb8674873b435c34a85e70e4e0e7286bd0e919a6435a87dc4d32449435e1ce90d70b6d43e61b18e60a1af435c874c53b1766))) (q (ReplayFast.packedGroup 6 0x50c3e2450b8db61af41a685590e26173485a850b1159156644f850b8ed640aa138c11d01da4322070c52906961f4c1088893114a404a059c0b316fa14a45bc92f711561da48b28542816702cc59480e116f609c45828a2706ae46d45bc40e181662ca41c3870f01c2190c1a4870912c2084c5828ca306ae2dcc57286b92b5a1facb498b7881670e1c9c88a2704e202cc5bd86352d0a159cace861716e22dcc0a18c0f0a4649d41f292a8870f0e1c5bd850b16fa1564547834d25a62b942d6c30d06d21fac89093208ab32a3c5bd834d165208443f5836906262de2285ca8f070e2dec35e834d0a162ca414687450d9e2de2285ca8f070e2dec1a682170a522074572829f25da0d0cb888a2702862dc442085fa870f2a3c5bc838716fa09c4513850b16522c141ab91b48a170d54582438796f20c4c4b083871652333433d8b70870f2de48b2855885730f946a742b788ee14848a5427196f202cc3a8861304e22ca4b6d931f151d09c605982710c261d445bc86350e1208fc43e942d0bf20c8475293531ad2142c6f38b7102fe05e4b6a40b396ee09cc5bc82b9160a0d4c57283110f9a0adc1b68b75151e02cc3f642b996ee2de45948c5d2dde2a3c057823f01c209cc942836b0fd2145cb2e8b70856f0adc5948c5d27c90ade188827306da1fb442d88b30ace2dca138c75109be459475c40e19652289c5bd80e116e62de4305834912be2574a4f889b1132224c44e889f10ba216c81a87690ed656e4b1b868722ca3dc4bef838706d615242d6831704e245ba070cb7b1faa289c5948b79056e03845628a8e81c32de45948b7b069224142cc80e116ea16d45bb862b12910386482929507b6166414b8b7916f62ca41a489610c5e25245bb921301c20c7444b42b796f62ca47ea8b79144e09b41398b77056e16642da8b750da20ae418583132da22a3a15cc6b10692258437b8883201e0844b1b8a8f0512038215bc3490e0a2414547828d06265284abf82b70fb2173c0cf8fc92cea1a44a6b82b92a0a1b445ba4fd59652289c5728b790692083c8539035276531761a38fd5151d2c165828c5d16f23f549328b289fab0d245bd97c52e9e36c413d4c5d96f2137c26d8f48960b2de45478313160a39f4736834706424b4c5944b05951e2c141a6834716f62ca4a89815f20012c165bc8a8f062622bc78d4a5982e605c4a3986c7237d295e36c827894a30a6c58248d1a7b2234232dc65b0c01293e44b8617042e565c11c82031fa929365268c5d14ae16a452c4a4d94a22934527441984324352208c4190822180288fc6b128493eae35d8b331f562d0288ac63708a53fa67f49074a20f085c77d81652ecd43ae5848be9066e2d3a867c0af2b454326363941d05a1429630b8c0e893f2b1c24f802aa12f0d34548507f98d610d48475077885a5aea582c1ab00dd28265048b05148d41be1da91e50de2113c2f58071011541ae1a4834d150d295652a968a985300ac61480e3054500f604e803c802b052435d828d06961c4c00a88930bc2599a064c5990b42032282fcb5706222b62829c6c50dd623aa814d3df08153fe6524827317c93fa690190629fc32d6c19b8b149f73085c61b4505860a050468d4005800a14127d1c00524153e7e002912e9f3300149244f97800a493a76bc00521493b1e002912c9d4b0014b704e8b800a4942258c0050961391e00291069c5300148144e11800a5322707c0051f45199e00286669bf300147454dd5800a45ea6e6c0052f252eee0028bba845f00141174dbd800a37e26bdc005219d353e00290c89a5b001488a4cff800a3e7a67cc0051c5133de00294ca99d700146754ab7800a2ada679c0051fc11ec600287b093af00144eb4cf1800a3e5a674c0051af52f160028bc484a7001412942bb800a0aea342c0050d09130600284c089470014251444b800a112a673c0052f6915ae002856a8f2300143c849df800a277a3d3c0050f4d0266002809894bb001452e4963800a258a671c0051c1d1f0600287c0999700146794cc7800a332a65cc005198d329e00290ea9943001488f4c99800a329a64bc0052a69323e00296c099130014a904c83800a41aa63ec005228d31c60028c9698d70014ac24c5f800a54ba47bc00511ed2506002894081e300140784c49800a529a15fc005057d311600294c4858300141604c37800a50e225dc005097530d600290768f0700143c14c2d800a4d0a434c00510d124ce0028932984f00149ac4339800a0ce2045c0050115039e00280e68b0b00142c24c1d800a417a256c0050959303e002906e8c03001430046ad800a1ab25cac20f23f92e360898c28923f001431b85ed0bfe247a5b0c5ed0bea19c250ec0050e121ce476b496b9fd22faa49cc6392fc90ff6011802907fa224248fd12f08a1169e36883150b4e1bda442c617042e0662411d2f714c520667999220863f567418f4809ac0a356c37987d1ac1e3ad238ec31105211aa66ea8c4328ca24e4b0846a785ee5edc1af46a5a2823a5234dc6cf0ded1a5674a8d4f1c2119b616c83608bf347d490245f79a5a37322f7c0731f71179e1a391f08baf463422745d589b628722e2c5291d29157e1a4855e8ab719b48c24559868e391a2abc62b212d155629392be885b185c35241bb8d3a06ea1e2c6cf22690eee1e283ba885310446de4425a322) (q (ReplayFast.packedGroup 6 0xccc56787d326650cce2038a8906920ccc55781072e963242306c4071512041cb3092a513fe21ec53b4333880e2a241a4860d159e052419981070a5a462c551460d880e5c2c5444407820e101c4ff8765110e2b3a203c4070c1a2b34567823f0a5217ec7f9814302a64442306cf81159d101e0838157120e101c66691c7155e40fc3908a9715721a4430689210522148c2d2c62b04e630e2203cacd0b4a101c0838e990e8658bc29c8aaf243e2a8a2d2c23f020e169414882732762000a2d2c10710fa462c53b810715464abc26988f4880f041c51d81a314ee0a449fd8aa30a4e042c76193531c11041e48385a515120e3c54b8407020e2abc2978bb71a43483445244078b4a2a240838aaf120e2b3c69087510522148c1c78a972136407455c84071061348656685a51512241c690838f152d34860838aaf1a1f148c94745a58b4a2b340838aaf1a1e2a5c69082910ea21f0c5674d21820e2abc6878a9708ba348488b88391a47148c2a24d219a1e2a5c08392f3155d101e22e8609020e2abc1f48157100e2174b3b84072c8a024c1c189ff23c616644278d1b84da4c5262bc521106222a462b84ec9a1f16945668107155e148c0a48157014a146498591171072595c2a245a58692169262cc14310811696083915b155d0cce822904310661692083cc59020e14dc3ab410798b21d5c62c8107152e2b346578aa30dca1b74449903502ae241c3a590151972050c0a989ff06662a22657d5810db9041e62c8907020e32bc5444107a50e054c0838e9f2ac132be28a8c59159a1d5c1a4976319232a8c293926898b331643a88acf0a2e49fc62ed017154531663ad8c2b8a2e4f349424bb790924c948a78a7713fe228c56047bd818e034c236863700e601d43de83b513312df6293912896f72f9c9cb8b4a89c71bb42718a5c96f33a3c39f8eb096ef11741674b7582e205d45b9c0cd0315289e3838613198d12d651384b5213916268768588960b03ac94b44cd89761332572cd5d15ca35a4030904e95cb35740318d6d06c609240014a0f86c6000a458c06100ce11c401f487f850e000a3c9c1e905b631620eec2d122a61a7c468923b03b91e26438816e8007283c734800310fe39bc02bc0c700ad000e734887f141e39bc6f08e1f1e121e94781817b1e2e36ac5728d23089251cc7828f0d04be22c476f878905b61e4c00194cd1e252b966d58e6910fe283c7378de10f4a3c0c78288b10f121e3c3c98b051cd221fc6f08a0f1c3e05ec78b8e6f299a3c4c0018ae4960b39a443f8a0f1cde378470f8f090f4a3c0c0bd8f1705b20b6c76f825f087a4f64787905d1d962c141834a0f941e3c52594c139298e1b1c0718ced20c212a4696487f90fe387c0af8f1490ff395463f8d63019a348c594877f10fd2ca65b98dab1e1253e49b38f03024e1e345948f048b7f08cc37e8b8b0b7d2dce0b48f1496e32a742988ab296bf0f7c68d4b29ace625b41598f0328b23b2a582c3bd15cb112478649efa8e610d463549e58c2e3e624a4c20913dd19766908d611df2203c779442f9e6e0abc6da438f994e0e3c8519443042e21940d68029014a19742179551072920b612b8635050d19768518257042e21940ff80d70cba0a1a1c7c38f07270a9c0a58efa871f029410b938f192242c443290a303fe188c386839320023bec67c829f13ca0e3a1c9c0a5042e4e3c64890b110ca428c0ff86230e1a320c1c9481d985629ea1c9c14b029e0e3c015865d242d0e3e6488fbd050e040406980cf02de0e3c79e42b99a721eea108c63d21de18046ef8392830b173c2948ae5103a2294577900f030a1e9c54b94a1042228bcbab8ba2830b1bb42948ae5114a436c4b88b852e162e8c383882d068e2a5c696818508e611fc23e84ed08320ae2416cb850a522b94452900f1059207642488a512920b643948b05152e0d1c40e4b0586565d3c5d18757069247324a4c28f12922e12572d0c721e221243188b9715de43b45174185ad4a0a444b886e7030a2ccc1a98caf043e54420c2c291126606142e184a506ae534c10f91651ef506166d88291126611cc14b8a2f04e65d3c5c281490a464cc42778fff22ca20c441a87e90f721e841b68557030a0c2c0dc8103246d2b16293916a955746fc749833b1f112a3e4bc89a7118226ea32bc657045d155685b8554950713ec7c54a27986a4282468c1f911a11efe1e895e4890f2a0c540892114f90d9e29895e3261e4bda12cca270d9e2a3c189834704b20a3435b84870e8a1efc3f48a49234e0d9c31180a504265aaa547c6cf066e29bc55886b116be4de4318862d1ee227e4b4d8aaa944f187c28c9515014a4e5c5548a2728062ab2513d3bd217e11646fe457381ce28e42b949618c42085c057829913fa5674be293a1067206ac7e9495fab3e06449d68f00894b129426f495d86ae416a043c0f1010d25260a484770a5e4ca2206c53f107e20ec42e90db081a591210fc0b309a6087c28b8b850b9e2e9428f9331280e59f4599883d028642dc5db855515dd087e32385170b9e02cc10f851d0a3e2e24459c27b0345087e05984d30c8e145c2e787d9043e2e24573827b10f64c345148b2b2dde596210fc6d308ea4cc4a0396d5107a050c42d8cdf043e2ba45c98bb716591f66bee88810ff6343a3e6c75b207d0ec6b57804f0761173e93f80b28ab3) (ReplayFast.packedGroup 6 0x12c03288d702ae206c193913d0d920b440b4816318350b0e030804f0586206c19e921b11f1206e027804b0d3e461a161c53b0a2e4a0a07bd0bd08461d4428e8063009a012c03280f705860ca4364829f246e274a364c6c90d9e1cbc453885b11da5f7a364c58312750b0e309806300ca108414c851705860c9c168848d82c65672161c51d00c2013c1a888f92d52050c26d96d5134e1b3c13c40f7a17a108c3a886130e0e14740278019003a01244ff80af2556108428b82c3090a5f5c1f2848d06b6247c14b8c4505a203dcb0c806300c2019403384db0d6a42ac8b989650756266a246c04f009a012413f82b48587184c21092ab015e018c03384e90e0e147400e806514ae03dc0b682c30d9228e41858327188a247c23984db0d6a1234409881b1fbe222c97b8c3123d2273a51cc04f00964f4c8c3806e8587013400c804b14720b0c91b83f306b5295e30984210a2e0d7414b82d500c60184027804d00920194033818b06be3e2415a8a3b845605ba4ffc42300c6019c2748751009e0134025806506520d744ff92370dda461a4ffc4230ea242f44e9c03f1387145c29d44238eb6013c024895104f5055e00b801d0846138a084c10902ad26ce28b803e8e7718240278049100e217420597d3012609b49134157a17a1d6c02780490e7e1cec148815708ba3b344b8415780c601840c58e8e821327a485e851d009e01343a889ed0e02270c4e2891f0ef218cc2da8937021226cc36d8849131a229c40b920f08ea173c62992ab02ad270e3a889ed0c5a1b5c0278049130a5f5c4b883f921a62682476c313062223b24c3c4d3130d255e877853a923f013c02686332ab521fe024804b18363e2c74f8c428c37191c0308065047e09cc43f45eb87f214240af973686471bf45c5845284b7096cbdc81330645096e99b955908fe1a8c87786e90c7a5a642c48071027a096c226844f0bd62b1c0e9808a84b71a5c99b850d042250cc33486610e42424a108c6a30d2e4cdc877863d2c9226a41f7861b08ae180412d82108f7f0c4418681068cab11c432a87be921f58ac94a48b787de22da2f7c5ef050d24360578c7b0d592426052900a91e3012402790bd13a64a6a45bc6230c01218e31186010432485240fd57d103e05523b2c5992cd9180e28f902e8b4b182422e91b72941151e32580ab001e180c43185470eca1692431c537001e192c05586030eba068a422ceb522e23ec22e2c73f1f69003e32580ab068e243c0078d7b0a6e08543cf8c9b159a05340af85c509b6137c55285271d691e7e30b870b1f3238a22d2c64b01564a242d288450f3e180a422c3471b2d180e1a38ac88b4b02ac3cf864b0a8e02ac29483f90e161d647bc835d06be084c63e91330c060d1c2d28abb18ca166c2cc93a515851e7e1a3800e8ea714a497e454788062b42247cfeb2bee4b9a055c64b15161c2c0558b352b524a24a30970719060e0c22c8b671686288c361852708ea134c1398547107a211440b876b091e0abc1b640ab8c961d4c0558b6f0a6e1e7c80b90851686149c26985e3255e3f023cfc537029a057c3cf8b430a4e134c26f8eb48f3f255c8c5875d0b8b0fe43858d7b18d6171420c40ab8ea6192c1fc870b0e5249fc5bb8b4316ce405c63580aa8ea7192c545901516861d4c93f84028ea740545a183f912ae1c2c29b864107fa5cdc2419271083220f471b8817241e2d62325c64b1f260d241a68753001e29f42d292890ecb116416747538c963e4c1a4834d16ee003c543464b86920d34325876514fd192e1a687530b4a181c1a486bb0c820fe438597070a1a408c66b851310c2270c313889b13ea217471c864b0b3645da3b2c34d0ea616941a4864107f21c2c3b289f5190638e43cf4765869a1d4c2d286410a6e0fe43858765042a180471b86230f3f45dc66b9031020d1d961a4834d11e2326c28a85270666335a3a9c349069a14dc1fc88f10e16185c6bd8f9928c231ac10a8e2919ae2a244d892bd0b8a22747168a7e8b8b39641d7975312a1100e7c9901e852b3e4c56842938c2e09fcbdb81910469003ea30800f030f335c54c400f8e160fe46358295001e0a4c0c3834913e90a56487834911e10a4e007870b07f231ac30b8f99030e183c7c9934d0c6202ac4498e291fbe147486341878e160fe46358ad101564054552913f14ad02ae27d815f06be1712007cd7b042a083438583f918d618dc30b901708062a2c5008909121a243c5528adb1936050c4d8851d0a6e0d7c1b88ad10c621b648ae875311560a54149879f030e02a4055800f0efe0254749815d1a4d100e1fc86ff0692183c47889f515b6326c28e853706be3e4c2fd8cc91d2618c4454886302ba4bf42018d268c1b0e7c35645a5a0d62b22199c6090b49041e083840715120ccc56687651572055c567860d0a2e14645578a97029234048c591628c1b0ccc56681072fd1055e1998acd02ae14bc55785170c19055e1998acd020e055c4538817116e471c54b48b786662b343b28ab90f86483c55797411545055e1998acd020e055c3b28ab9229e308c56082910c6622dc54b972107121f0c55785171f3522de38385191d9e317c23388b71afa247a483c5291d851d961998acd020e40fa306c53118b90cce2038a8906920ccc0a18765159e18343e9c72d113e4c823b2c52920190cce2038a890692)))) (q (q (ReplayFast.packedGroup 6 0xfc000801d139e1d6c027804d0cd21de200ec01713da00fc0008063009a01243ab875b0cde1964334948309b65edc474862f003a26ec2ce857f1b023c4200ec01d00ce478c6128390802f03dc01f82b500c601840278019002e012402588f112a21cfc0ac818b18350ad6031806103161d440278019002e01244a8815910fd03de01f800100c601942eb80f7056a19bc1938945042e56740b09766856b03dc0278019003a012447889510e6e14e4242894081ef0ad400086690bae1c240318061042e3e5ca46818b01ed0ad6030800100ce11c4084c641194d03de0328063064e01240258809058500fe01f894f0002013c024918b12a20ad4233810909ca03dc4c1897f01660eac4c640f780ce253c03285c70a4e03dc4cd896921f626aa07bc04f009a03da084c001056a119c027804912a2042481f851a856b013c0248951231604244a7800100c60184032806708e2107c47884010a32105c28e84e51e160ad420483bb137d1026272800100c2019c2388401009e013415a8461145a0eee303804915ca013c026804b0776260c4bd8ddd02f245a21ddc04915ca000422c804f0096102401780b929ee1dfc1dd899b207a40921ddc04f009a012c7ce8ddd08c2139c1dd85a32aa50ad6272804f009a27244c880f789a6118201fc1090a3e15ec48980f713e200fc4d3800108b20184033847113c2105c303934d0d76226c15a885d25d2109c2cc90d9139d15ee01f89a701ee27c400084590d7a0ad421389cf0a3e2784303890113d9147e01f80f70002119c28d4427809e013421385b50ef1109e0008459009a2784877979b132622742cf851f23410ad601f80f713e2000422c8063009e013402480651376182c93a889b10ba3af44bc898513c226d44e7863d1a76164a135c1230f2503de01f89a700021164027804d003a019cbf4851912f24a6c1c883e90c264c7c81f89bb157a0e248f680971de63e344c9857b21de273a01fc00100c6006400e8067007e14cc07b846704d627c43098517263e0e4427281011b7509ae00080f708ce25e401f85331326147422c92670db904260008063278a3afa07bc03f0a660004030806708e214544c984d309ca3f1201fc3f9000201840338d9308e25c1c4c984e51589000613580f7000200fc30d810911d20124031804f009a38cc15a89c104923ac2084c04f0092109c71984270d9a03dc000826b007e1724084804f0092234c85e954b0a3a0f947f188a910ba169c304873a8b4f25d42d385ce8e7709b4314804f009a193c60f85992aae1cec22e89688e77147436b88ed207e41b2084c6cd04d61c3c08445c98b92109e36680f7000209ac01f86290c36018403282871196109c461845d07d21cec62b442780ce029485188bf2e16239428c84268d9b03dc000826b007e1b3430d804f00924a2446183f92a951b3607b800104d62ddc01f45c9809e013402482b4807f00fc4ee89e100c6013c00c801d0092019c46990bd13664c7c81f851d133e04044d683950b9213944c38dbb244a14642e745c98092013c469803f0b4e277201fc9e100c601840268049009642f428e803f21de14cc4df818b133e453c62c8f8a807f42f403180610092012c0c5803f150614ea2d3c8d70e4109ae00080f700c601840c5826b0032005c024804b217a14dc0ac8f8a89cf013c026804b1f5a118424d8ddc84d71724135881b0b4e206c273894f217a190429b853913361b344c1896901222712273c5c909ce0134778481b8b9209ac273894f009a26fc77888d88b93139c4a783550b9226fc46c81bf00c60184026818b1cad17261aa861b09ce175c4a788d500c6019403385c911c20c9c8ef44e78bae24bc27383550c3622ea273c5d7125e253c03280670b92139a2ebc6e706a6206a273c94f126e139c49345a7a17a190429b85390d9a232c46388c301222382135c26b1642323a273c5a11f0d00060008049009e14742274001911603dc031804f0092012c03385d7217a18dc4c297d70b3226641f283f9123e24ec4a785390492139c916806300ce139c0248ae5009e012c059898d12f6260c35889d11d723ac44418dd71d4e02f4ab785a7000124ee4c280630092012c4f68979134e1ac412491eb1126445c6e184f0923f012402797d707f218dc4cc85d7217a16644c2806500ce247c81f8a8f129e171a48fc063009e012c03389f10a720924273922d1321222e07b888a91db268c0318049009609246e1925c91172614024804f0bae1664beb83f91116496c4f489a1251e25c2445c049009e175c31b88d3009a0194033903f0b8e563c2cb4157a29e1cbc36c898281ef03dc38781570ead206e14f91c082af42f40ab806300c2062c024873f0096306c27d8e928d9b013c0248ecc82af03dc387875d217a1cfc28e8063009e01240338539130a5f5c27385ff02ae25ec211d28f0165055e03180610316006400b80490096306c0ac940113fa055c161c06500c60c9c024804b126e1efcb6941098a3600fa07bd0bd021203dc3ab806300c2019c39f818b0a72139c4c8815789ae3a4207bd0bd0846184c3a880f702ae0b0c8f989c308410b0e0ab875100c6019c27482c30c261474027804d0d924aac21085170c6e206c366859715f1206e40d833712b6250c925893c903724ec48e924b1229055e3a8806300ce13a4383851d0092) (q (ReplayFast.packedGroup 6 0x21c1c9886f033201940b2815d05264a141ce8fa3088614aa043c3f304fe18e490093a304261884383835d225641fc1339073209a064433a844518f248e445d8565010e4a1461a816b0d490d6e17087290ae22244170872906c2101c9d0835b064249fc79585f9202e47422efc1851665101e28b82e106b62824294863124fe406c5d78b4d160e23b43b3435b85c215c43e28149056e1f0a170c57105c25d642e7974f06ba0c84aee881d1cda3c6c95883471e52136c5b642e18ae20b843a892331b62559c15c83210a3a177c1ac926f06b6057c0b1840720b239ec1578e888bbf09fc1f983c582d63c821adc5710ea20ae4ab3926f02be462c26f868685c318cc61285df05c20f14473835a91ff05ac1f9435b92d611dc26d8cdf2dd10b863198c250bbe1b14310870705c22fac59284770c6e239c1ad8b6d103a217c106962891cf0e4c10b88e70d1f06b445d46338c661a3c1c788ff174a2ff4488889091ff18cc347838f122a2c2c58a88ff15e5245631985830d1f085c31089fd08420a641b0827f220d18ce4b585230c66136ca039331107a5f84571463388ee18845928bfd16da052442f930b041a1784107883114ca57ec9788ba48bbf1b1431989671bb65ad49ec920104fe10a4a49435b855233bc36184770e060d6c2c183c51636153c2ef435b85520c845928b6d18121b7cac583470a9e0d6cbf1868f04264eba489c31b035e1892486c1cf075a25343968793009611fc23e80a1083d23fe26d966a91e3188438384210e5a11fc4af82c291db06e40df90ef17b91f0e3e195d116650ade36784db056d1cb63768d2c8e3b136c3e184d3175d1a1e26d8eb88ae315c428c85b70ae2146414892730d2e4aac1c786870e0e5fb45568b4b2db6320c52245718ae230ac2b882910d0e2e0c13d97c5207e5f9c5e9831307122fd41d5859917b65794a6b8f31115e3a822b8c6870b6e145c5f385290eb65f9c2b88b7b05211a1e14884db0a461c74343872d24d6136c2758b310a4648945aa88e984f640fa396c2910d6a136c23b8519280e20f440b848b07062422343d70305221c7423b862111d21a1c5b486cf235d1a1e19b844709b611dc0de92f302922fe441788350d8a205c42d872d0a965b1c34386d117924c5c60290ed14c123a65d0972316611c7614884eb0e3a050cbf7935a8e3b23a438e935a91d313acbf7471d91d2136c31097c50e4a471c81f915102be2fe41a9844706421c7473d48e98e521d6c2ac935a8ae31884392935b0ae244323e6c6470f9923960658cea91c3084c6bd48d99bde506470048d787d2117455348d5ab3e0b0a469c2130a7d232e31a90a4919318e430b90a504fe498c03248c7a4ca3f6212dc3b504b517d62fa85ed0196022a398c1330e61230e64491c28003000448648638002218a3cfc0010f3d22fe0008960871f00041c748bb8002289a20cc001083122c60008c28893f000424f48978002293a448c00120ed2216000888487fb00041fe4579800215e2445c0011b3121fe0008f8e90df00048e9455b8002156a2d5c0010b55214e00091429037000475b439d80020e72404c00119fd1e4e00088968ef30004ae647598002409a3a9c00120a91cee0008cf2833300040cc42bb80020aea02ec00100b910b6000842c811b0004046473180021cc2391c00113d51b3600094a88d93000442946bd8002310230fc00114b9186e0008cd28baf000466845cf800233322e4c001198d169e0008cb88b470004661459d800232fa2bfc001195515ee00088fe8a7f0004651451f8002326a27bc0011919139e0008c8689cb000463d4461800231d221dc0011361109e0008c6e883f000463444098002318a1ddc00109ed0ce60008c3e859f000461942c38002300215ac0010671055e0008bb481ef00045ae407d80022bea033c00110dd01960008ac680c7000455f404f80022242026c00120f500ae000802a8097000403e40498c6a329a01fd1a509e20fa4059401d9cca363472f40198b32241452640178c6a1802000c0170002019400c85190a2e00fc00e8719030a1f0c4d0401d802e019400c85190a2e007449e87c31285007600e959d002e019400c851900c6019c27480010a2e00fc394804f00961efc02486c90cf6147429284c712f5012620385db134100fe48a87c31239000600e806300024f14024804b18860004026801708b2147496e914e8033019400e806300024f1400c803f056901360318001278a0134032801d01ee055c28b806300320ad6080817082af005c294800108b2266c93e85b281ef005c01f92ab0a2e25a43e1899a809b013c026863d2ab5019600e80170e52012402588c91d6500fe01f800080c319bc746403f8e464aac21086652535007603180610316007400b8729009e00fc27d81531d260d741af8fd10a3a005c00084590a8a20e42998fdf02ad00fe00e806300c201940338f89007e0194030804b00c601240338aab0e1a005c3948001087610cc75f86011b7a22c430f8758807f005c3948001009a255c28e8459059e1d4c2b8862d0a8a26144cd89af12d100760a1804900962324b03801d0096005c0008459009e03dc263803f0db214c496e872e81ef005c29484d1002e000422c853f10723f7c50392f7134100fe00b800108b225ec2978a0722a9007600085150a02364c94d4017802e) (ReplayFast.packedGroup 6 0x4b043a882d90c421c1c08f894d027e04e407980290042085415082a30bee0c1413f866f19c606441af8865216608ec7e99633015212acb0340a9892a09146a98da717e2374460b8d571b423e5405489fa81e704e409f92b12582137c3a886210e0e01ec04e82c301e64cdc087839305af0194852410f8dda043c267843318d60d7c7d9410f88620ebc635835f0bed03ce26f809d0dda4b0431087070cea09fc11780f306be3ecc2fb83b32a0903ce1c9806480f71bb4383817702de145c38d8c970f820b0c6134005810e15c43108707021e1d44334866b000a137c96092b12ab204cc09c86ed129a04fc151807b240e44e4079816e854708541509681046901ee04e80a509be1bb4a5c92c10e0e0b0c03d802705461a6416b94d7194a0deca278f9118a90b5e45d821311f10a8e31087070d5a0c14362892d09864fb49d1838080f70b0c37687070b3a187c2fb802b060a1b141c984c3289e3f441af40058ae2043c33580870c421c1c002894d24c601ec0c6872d0226074623e82c3013a1c8a0c6c297015e531c67b82f105a101ee335862108420a5c8839263129a5d3c95580af0ea21c1c01d807b05aa06341f9835f03a21f040af86ed04cf14ec5d98e9483a30fcc1af82970af6244c0b7904f0f4a01d42e3890d0a762ecc6b9418da20e02740b2816b156e43740c68c45058614ec5d98eb522ca1c742cf418da11e1114352407b82da352a01dd15302da0fcc1af9298800b15c4087866b0cd21d440438267000a01ec0c682d7007506362b88087021e1d44334866b04ce001403d8163031a03ca01dd515073a53e40ae803a81e719ac3a886210e0e145c38d81650f820fccbb382330dd60d7c101907905fd01ee18c807b03a253e407983f322725d9c01d835f0a3208548298c0d05fd03cea7c80a102ce05ac0c580f3250a01e4348869924da171a0e8c39d0a2e14ec1708e8680f70c6437682a300f616f41ea803b0996027435582c3060a0c0c0e8835e85470b5c28c83190c421c1c7cc82a30dda0fcc915835f12a64622151c2d702da0a8a16bc6ed250a545416b42a3813a028437680f307320a8c94282d78d3226dc46742a38dda05ac28289530b3903ce05095150b5605ac0a040058cd619a43a888af28b64da435e800501e605c40b785190e360b5c743831905c2131c15184c321de52ca170cbb305c23ad218cd2ed1fe50b868b1834700d10a8e15182e085af027435e853b05460b5c18c82130452186447c43198c421a3c11a42d78a760e64a59895312ae075401540f3915e516c9b486bd000a18840799767046a059494295151d560e7c4ab94b281e718843838c97115e516c9b486bd000a17fc10b82131fde05641af808b0b3a03cc16b86c50f82138c2c342d7841252cc01d86eb02ca0c241ce84c30995001631087dd0a2e1a4434b86c502e23aac1ce94b3029a001426583b30831099ea608571021e19ac3348751010e188413385cf0fba145c94486910d2e1a64362975727da0d7c180908909864e8c11a83810a1e085421d42678ae2043c33586690ea2099c72a812f031602845c584530a7612fcbeb42678e0e18840878ced031a20242b8866b0cd21d44043817102de146438d80a1013a099c74382d7044d0b8658b906718aa08a445d42d7a1f20d8c732853d1cbd099e29d8111097216ac27193ed12a5089e7398e710a7a39da0c6c5710cd61d44043870725da0a7c7f9838f2b2e481c883815d270a3a1473183631b5d043e04385710c421c3c38391592f8a4d148e3903f2e42145c34c83c5021e01e403d83b928b60f841ef85b907aa062c33b918f1cf63a24671818d10e23654113832b267a3f4c17b822b04ce1f841a782af1b49099e6838d051a8e1dcc0f4865c844f4d148ac88710e0e18848c7807b0cee338c1e2807903165f14a2d8517238e40fcb90880902de08ac8738e1d1b2a33d428e8e891cf648cc82c82f7055e25b4083878f062a35746ce83191d41063667a851d1d1239ec8c786990d2200e418282d7119e00940c682150b763b1c0808fd320b235241578e1d22c60e5c720410f878a456428b903f2f8a099c457922304121af4a59802d05c2555467a810f2ef24cf41738956821f5f1413388af244640fc10483c50d7a52cc01682e12aaa33d428e8e890e0e188413f830b268a1a5c34891590a2e471c2cc810f02de050c6a4892d0476486447c84550a760e6c82c8cf50a761474113835b068e041c5548bf52cb10d6e243806905663902113d30b105e42dc42d822711820d6c159834700d239021adc1072bc62a7a113c0b326f634cc1a38b32821f089c08742e1a68a1a5c31091c7207e5c84be291590e0e46ac0b281c105c24e8c11a89cb08310b868bf835b156d099e1e282e104cd0f16be28073050a02848d542e1a68a1a6434891590a2e40fcbe286212ef24bb47e98ff3220e225c844820302be555418285c70266255c67a42678c421c1c1338601268a1a5c8ac8517207e5f141ad879305c205b4087c165021d0d6eae0823508624224101955b0b8d043e14187930456171ca5a8339021e0702170c6990d2208ec1708ffc84cf4d1434c869122b2145c310903f0e0e17fc10b821304ce555432b879305c20c1426188f885c304bc404878884cf4d148bf9159078a08ca043c2e10e5215c4310870706b618e4109920107e6))) (q (ReplayFast.packedGroup 6 0x83c083828d068e34aa07cc0050c8e5fa4942951504f61a445c78107145e1814a508b6304e6083c3ed8be30df503ce3108519014a30949ce890908ca0e547f7817302ea04d49e240a98042021c04a84eb000a191c3108477015214740798519014a309429c939d09be01a422c843708ca10347d2953b149a3f0a079c4eb0c8e2ccc13d872501df462c10f40a9800a191c0d180a904f62cca054c6210e0e14640528c2524e61a44320939d1212528c45b8d7d11ca54fa04ac0050c8e16dc28c8b36810f00840028087012a02a45124095800a021c2758647012a09ec51080a98a460cca04ad03f0346147422e901d2136445c8ee8b56810f5bd4b32810680c3217440386090816193c0498d1a804300840438061169a00143948647012a5c0c59940958a4218a41f4909b18ae235c5ab40878042041c03080050c52188414680870a4202541f4860908ba315c403885d11ae102cbe98935012609b411c820d09221a2434180f4812b001439486470b6e14640c24087800a1ca43238347007216dc3ad8bd50a32177c22e83891a2101ee19091d11e39008601080618a2e0014394803b8c8e16da010c0050e52188401c803b0042001201dc6b50d9e18a401d86052b7616a40308a8114320c4c10988e327aa5012030d39723720964548403b968e4e5c55440398f9a0012010c6cf0c521ca4323875b09b619ec8698521238e40fc1f58a928017093c11a40058ae218dc04385710c42001400580210226044401c83c7007645649d095150cde33b403d80a5014202749f68061042a08d40d3807f88d6012a030c953005500ee2b88087000a002c010803902261884383803b00c2498c0e8872c80c35e9c38d81110ce60f1c08986ed0c421c1c676807b013a27bc0b283190d4e01fc16187910f0622ec114820b00c101fe10a82a11bee08d4844873b06520c0203dc6212ece085403d4061846608d49d180a1013a085420c804b0586440a01dc00b0ae2021c00280210072044423587928073044408986210e0e19d4338827f0506338c12487930072525c25f84b907c61cb4676803b0e360604445403b8e0e54540bb80a52bd608ba01cc7070c42338caa740218016001404385710c42008433a86711c8a236ca6384df073a00ec28b871b1d0e2ecc6d18039129a04c411382af22c63ad201cd4c711b600ec1ce851717661c1c13f8283031a491c08b832902de03bc9ed822b031d008600594c7000a15c4310870708d600e40108433214a00ecbac8673101208bc0b7403b8a76145c1ce4021801615c4235803908da021c38382b9073a0084016813105e2357c38d8cf6804315c415c800b00720e7428b8bb3298e0014043915300c2008201cd4f91929008615c94c709be4564bd3851705065ae45d98c9521e6041c01089070b3d00862178f5e8017001404385710c421c1c00591592f8a4d1433897a70a2e1a4434c8667004221441819223028200e422a906280733bd421b88ce80434d1434c86970d220f1431091c7207e5c84be2870700420ae496997a7050609b4338918b08d621e421b804b0c02339cb578381042a41e420c803901f60704185904f0286137c01d8d9f1ca2373c7418cd51c8100ee8b1836500d10086bd387070c4219c433391591a820d7c7f990a502be21e4831400b800a021c2b886210e0e1d44005828327020084472807f06be00ec903407f83965eda01dc28307261cecacb40218ea20a0c9c0891300ee01cc383907f0042025446f823303ee0bfa010c6910d324752005c571010e001401087510e0e002c03f928502ca0c6401d809504fe41fc9c04095a50a05940b5901080ff1d443488699015e1b1438d807f00760c24181958702824b5c1ce8171202e3524bbd407f8e361d449768ff3214a05741ce8ef50882233a01dc7510c421c1c1af8213240209fc11a938113de10a414997b723c631e40db82e700764a12005c571010e00143a883f30152145c005814100fe1bb4175826680ff15c40028751010e002c0a0830b07e602a438d851701e6008416c86210e0e07540b7814301e21f0499e90a5240e30b417395d904da19bc671847311ce1254af5807f0a3a025474d8d551a32203c754409586da1fac3f490db1fbe13bc26d8a47264a2faa03fc07f0fa214f451b407f9dfe341c68281251b463b047298dd303d63e52003c34f0fc21f8c3c68781012a001c03f80f91a6d07562b9813709ea352c07382c10f2608ec337824d08320df41f14141a71237cc9c0400b8ea20fcc054871b01e61884383814106be0bfc12286eb20a654140ea83030b0a00ec3108245211208ec10c800a848b41e42dd823a82831d441f980a90e36145c01086210e0e4cf414f8ff3214a481c7e9815f02c60a143378ce30282012c1dc810f0dda0be429d8bb31d0e089c69e8d05024a347472490571b45043e14f8c2d060a064407b40a98c424e8494295150d221a640548303060a0d7c8449198815322bc05440f38ea24aac28c80a524e64bc41c786910d320d7c18188af11be02a696b817680431c1c310802109d2430c13f92c119c6137ca5c83f5290602a491180af052e12b422740a98e0e188401084e9218609fc9608ce307b2478c26f83ad29720fd4a4186ed25621d4416c8fb306be0e4c10b829f060a00e40c8862504763f4c0808dc50151008626f86ed2562) (q (ReplayFast.packedGroup 6 0x4a54ac694e72db101ce01d807300de0b3446886ab02da45b2039d54921fe08d201dc2e70c49006e3108007263e02bc00286470842513431d86e32e9e22fc38381b5132e34b43e0801b05ee0b9c8a98169004210946214021800e24fc310842102d205b431d86e325560014323841f08fa0df410f8fa50b1e11741ef8ee8803718ecb1f89472ab5001e002864700360e3c01080070dc618ec03997e92a2a544c1aa944d0076312c84482c72c7d01ce310801b0042001c9698217072601cc937816504760bcc31d8c0f0dc60d549ec923480e7188400d8021000e18ec37192d30b9e00143238707223a47dc3a7871b00e6481c0b29049057501ce10b83930bde3ef405080d3020208ec0b793d9143a43bc776400780360084969821707260014323862100e6001caca823b02d6059493783411f7a51cc08a8c4280e7008400d92d3071e001432386210e0e5fa4a8a95131f9e1cfc1aa803b240e4724a3980732082523c03dc9a91d5501ce32385c10ca600dc6ad403ba7563ef420a824909d23aaa003c01b00424b4c190838f042e0e4c2e7832b000a191c3878707007645f493d834302be05940b19207010a07fc9d58fbd082a44c408a84e9016e04940398e87044e47442918d1d1a6a0abc00340738c8e1474a26903f20b239ec74482af00723b1201dc01b00420e4c31086990d3e1aac1528721007601cc50e886f00361c1c0b2920702be18843908021143a0014323838f2bb64b4c1c993ab1f7a1054196821f08ba3a3a039c6210042006c39090010e7a0aea01dc02100364b4c1c9870720e201cc03b81ff29f20454903809d02ca49bc1a080b5188500e655a81068043008401d8004806f191c1398a4c8043006c01b802102ca3fca010c01b0726001432380370e0e481c7de81012756085c310823b03fe012c069816f01ae09b40108629071e00e43ad91132972422467a8e7b00f6147449888a910ba5f4c37d8a930c0a307a043c6532c0a0d8c6e34037800a191c3ad80050c8e16dc00d80210c520e3c2e786210e0e4d6c8a8814302ca481c1368cf907ca14a461188a9114a217486d97d309e23fec5c240218036001432380210b6e00dc9ad95dd0642057c73d4037911e0012010c0050036021c18c814325da00e41c785cf0c8e1c1c2db8165240e09b401b847700422faa043c0870036085c1c986210e0e52d419c408780360c640a78039042e0e4c00286470c421c1c19c9351128e0ec203dc01b071e173c00286470eb616dc4ab800302be4eac7de841509d233d201bca5b006e148c277883110ba5f4c5c98b9b02aa28ca01bcb8917b2437c2cd8be08043146428b8bd90fde2e2200dc0050c8e006c01080870a32145c03d903f04f6041c5c28b4d08ba16941a38a470c86480401b8e811e8e22bc1ab91d11e3d01ee00d80870a2e146401080050c8e02540838b85169a2f5449a860908ba16941a38389148e210c3218bdd24020f94af580972d3601ea04ac5170a32191c13d8095168e2dfc55485a5066e290443d8b00812b146428b864704f61fbc07740878042006c00297e9250a545434b8087012a5fb4323827b170a2d345ea845d068e0e247ac899d1e9d02569428697012a0082043c08700410256bf680f2810f041c94286972fd2001432397ed04f5008600d8021000a191c2db8517010e00e45ec4087800a191c2db85170a322e243f78bea806f001432386210852478c8a4913b2629006e002801b006e13ac01c864711d100de00d8021006e136c04393310129021e01b808701f603e43838c830c8648041f28d79165903ee043864324020f9400d84db08ee13ac00286470b5203e4189867d1106436c276851d116503e604386432402006c26d803707de4cc453e40378036021c0108005006e024422e860912021fbc5f98bbd21da3f8201bc005003613ac32395f5006d02a622e85230a8a160497940378036001404887ef09b64cc459d401b810e0084083801b006e2d5c07c8bfc806f00dc2cc8107010e00143238c25207e00e48f1864329ae48041f2924d085201d403c945b01f611740c580a91dd103ee6bc8b32806f006c0838087006e03ec612803901f22cca07dc70719062e3a01bc00508ba00dc43987691a45039e07380f102dd02a6747944d04aa113a01bc021010e041c0028609015211741f484010036084c3238621109e263c1369315012602842058801222e47ec01b9515007205ac07d96650a2503ee4ae865506423ba201bd08917de43bc5dc401b820e021c01080050c421c1c30280370152067c00d80050c0a1c1c3108021010e00dc35f81070152067c2b1884b10da211c81a91170aba03ec7ab8b33068e410a07dc00521121c1c136864d0bb2189c4338c83172e43bc1c340a9842600143108865047608d4049826d01522ccc5d280f98c8648041f28d7881530fa422e9029109d00de3028107042616642cd80f9033e08ec11a80a9012609b41f4845d0816201440588170ed6262c159803681f3166c2cc86050aba191c00d80a9211203e464186fa81f318fc9d292d52c7e0c84aee84df0b3e1d6c79c40a9820e084c432823516662e945cb86430dc64e942c8832115de074c843958a810f021c01080050c8e02a407c85b70a322a6c519828d068e083c69540f989d6001432380f301f2087c07d95f5145d03ee27586472bea) (ReplayFast.packedGroup 6 0x2d02079d18b10f62b54077d2ad2579039eb7391fa80e74af444e87690023135c2938542801f003c50b8a210da60044512852500e627d492c8fea80e700445128073001e285c51080b72e7e288a05bc4d70e2d0046039800f142e149c0028a23002202ac9344011800a288c05b8a1f0c6a28843588073015e039c2408483083200446388a1481cf003c50b85271442135c36980f312661be4501888102161f243fd82df0d1a128205bc00f012a285a039c00f142e288426b8a1900e627d404bd2931fd501ce0078a17143201cc057800f142e28849558a150122287c3dd82b714490046510800f142e135436e919b1132051450d400f801e0014511400f892a28840078a1f0c0e4d343d5889910b6004451286cf0eca3dc2008ca21001e287c3d585130c761c243748539076a096c2c480110de20844837400f801e286405b80e724e9003e04b8a250e1e003c07740f394420c4c18889f51266280a077ca21257a5a2450a400f88f61c245108899113e216c3b597dd14061cb44fa800f201102de50d80b701cf22743b48f6f144102de51092bd142a139c6d489f4812f288436780972dfa286204bca210d9e025c45388a510b64484510870f24ea3dc49908a1b0b32241400740978a1a43c42894095ab022182039d21f1445018603b80790b96164a01ec51d0b122eca01bcc1b0d2a52443c840218c8a09f200dc2151b95001e011801f013a107a002c0070c420014323801b0eb64c7a00dc621000e1084010869f003606bc9e982d502da237a00dc0070c42006c01086e7007a567c210800525561b9410f845d263e1cd439c869f2e9e191c867819f036a00dc109920104c60f94115807305a203cc0a1827b012e57e44bb883117de189c030407381fa019201bc00700421b9c34f862108421b9498f87370e7200dc168816302d2046435240378c42001c98f842100421b9c002864725561a7c86781b500361704372821f08ba1ce4b018f33050e11c47bb80371e0d008600d80070c421084010803d052e244c039864313aa09140b682d480e7006c38380070c42008401e891320f234b4ba7860106fe01cc47895d9004a24fc43481db016e0b9c11597c30896170a01ecaed209a084c11a9073200e433a010c0072b3e00f4010801b015e5d3c45f8621263e4aac00286470e0e19040398095016e5eac07380f90e9e1ec413880ef087a45c460d40f98e0e18840028647000e4c7c00d864100e64aacacf8095004202dcbd580e7117e0d62073c6410c0202bc14b8d2d01ce06ec472944d145654fa05bc0af171602dc03240ef9ade19047528e8e81cf190405782971a5a06eca2697f908a6575c8eb40958c8214e416180011cb20fdc4a983af23c101ce10c8072807b1884003842125560014383845d043e00f410c864100e70fec300403d88b200f2010c0072b3e188421092ab000a1c1c04e802108b2117410f803d858639640004021803600143238007004206d42e08229015e08ac0d7819f0c4210840b2816b0126567cba7931f25561c1c01e80730c8648047278263289a23940328c350d5101ce00d80050c8e170400386210e0e00dc75780730c821802039c0af0e0e31240328433186a356a01ec6470b8200f4733864700321bec315827b0c125f4c436886b1096200c6c8967717a900f63218e4f04c6239472f40218c42001c210816d2b3e0014323870710d2008468b90ad0c86019490040218c42001c98f842102da0b5414b80af059a411c0028647003620649558f331db224141cc8eff0d5602743a9870710d2567c1549537046a4e8c109838100421d3c24f816d02d6087c6df845d024a01cc01e8ec9006e3b4a039cef7006e3b6a01ec79b04ee397a010c16502d61c1c39f94730042391c60d4021897e306a00dc621000e108495580050c8e1b8c31d801b2c7e165ca6b83d5252a5634a7389472db1006e00d874d0c761b8c003974f0c42108495580050c8e1c1c01e807324c600844cb81d9046607ecb6b4021800e188438380050c8e4aacba7801b0e9a00f40399263037214743718421117e34b49898473004205ac11c82330432067c161821f08ba151441f883b109a1ee486d91971b222d1c2ab8a408043001400d874d000e1c1c3718d2d25564c4c31086472e9e02bc01e8073117e025411980e702de0b1401040e78c761b8c3e04097975e47b45ea4095800e188400d803d084205940b6947322a60bb460d40738dc602bc9d58fbd03f2012c85680d301ce01cc69693131f4a12dc9304073abd2234201ec01b0c761b8c31080070842001432387070426234c6fd81d703a601cc04a823b012e03bc64b803c81e70b14799806702dd03be057802b016f24fc9c480e6812f191c955826d039a1d3428e86e3015e1c1c013837f06f637e415f81dd1f4a16641f09649012e1a142654097843e1174427927d10e5025604e816d04561d4c166837b1e663e92039cdfb0426006c3a68621046a1114130401b8c761b8c3108007084202bcba788bf263e4aac00286470e0e513400d821311a637ec1ab87c100e6074c127825f262a028404e816b0caa0254af2837b09ca00044eb8c42812b4aac323858b19f60f84b248f330de2087c22e8ee880e718ec371963f0b2e0f544a394e70469006e31d86e30c42001c21092ab000a191c383801b00e658fc2cb83d529ae))))) (q (q (q (ReplayFast.packedGroup 6 0x11602c80bd00b2316c0228cad0a9e4d4c24a80510ff20dcc65884b3091232d2028c05918b62c1462780dd008a32b401a85530aa2122465a84b31962011c0d3404598b6014462780590d8e30bc02a8c8b182a04bc9a99297004e009400f8045197a016c02f8c930eb21ea4aa3878f00b9011602c9353092a04bc3638c2f0062015464580451966030c2a8854f0a9a07cc1e5864902e216bc65a88570a7a1fdc65d83a5253e32c202fc01f004a009c6178c1500b6324c3ac81f1034a551c63b405da93a31da02dc47f064a01ac15f86e9270d014602c8b0518b5011602c8045196a316c58283d721421b1c01394ef0722105c0ba404598b60f5c02a8c8b00b201442a98551025e325458280d503c6313c9a992970d8e125400f80d901da30bc018805b192601744f98cbd19020f34022805f184202ec04190ba80bf154c21c83a71961016e617801f03c6153c2a6805b197a080c5af8c7719020ac413a823f048202d4610405b985e007c24a83d7182a15442a783cd0246215c42c87f720a20e940d28cb1196e31dc64c84170add015602c805b07ae017c6498c5b025e325421381e303fe32f463b8055196a048c42c9051034a02f63638c2e80ab52fc06b81330e62109c71d81e303fe32f4640805518ed017e102818e80b7316c0dc8c9300b2017c65a83d90d9201f40c68cbd1bda07fc6408c77213a0156019854f0a9a016c0b880550ff9017e069812f0372324c65980510aa6153c1e481c11c76012c64081e3040e07fc0228cbd18ee048c01988570fce20dc02f87ad0a8202f40e18c19184208fc9af41c1879204bc02c85510a9e0f6c1e78cbd1962048ca6c885683732e7402cc05905d232a20c7c3d701ae00b202cc059196a06dc617818f091232b20c7cc93031e32040f482d90aa6153c0e287af20a206dc61781a518ee454c02c8cb50f6a1f9c0918cbd07b615b4aa38029072906962a9854d056206920dbccb7036b05a462d41238a9e153437981f5079a16c202cc13300b206d464082ed1926048c0fa84a929b632f20dac059182a07a40f281eb036a324c63b8cbd0dda12a425982e507c215aa0dac1e903d6324ca6e8cbc80b3316c16c85530a9e063c64081c50f6a1ffc2a88059092a12cc1d48cb080b30b642a9854f031e32040e287af008a016461780310aa21e8c62780dd034f1d840408c1902d632da0c7c2f7195106360fc807c82e312cc658804700a2016c1e094f0824730540f481f503da320465e8c7705ea0bf4306405b8aa2153c24a84b319620f041d24059982a2ca2028cc5b00a201646498127024630bc3638c3a80b3014c6178121187604a465a8051182a016405784b480b30c84028c051196a04a4617805382d232da028c2d900a6014402c85530aa2153c02d8c3b024230bc0c68c81038a1ebc0ad8170831b016c61d812319260b9c6544171989e037c3b08081023f059c60c411382b6313a02dc2d900a6014402c85530aa2153c0898c2100b6036407580e3189e30bc04181270ec2324c3d782ed038a320202dc2d900b6016408f8c150aa615442a7942b1c7a418424a84a9196234b41d287fd0f6607140c6411380b6016408f8c150aa2153c0638113285638f48308495095232c469683a50ffa1ecc0b8818d99020bb46498ced024e30ba089c05b00b2047c2a985510a9e009c0898d8b01c608fc617812719260bb41788c8103861ed43ff83a319620f4c4a4916082e3154c2a781c3038a08fc16c80b5003e42820b6ce1106b105564a08d2d06b9051694688668233100c14a40fd800a2e9a073c52f16e102c68ff85b280e703f407385c301622b840398b430dc204640a34073816201cc82580b101fa039c08c85c315c201cc200814516ce0c440aa851b1e765f6475d41198162039c07e85271686148c5a7811902aa031208cc0b1209601ca058c0730ea204640b687e508ba02c42938b4081630464039875102da137c07385c30802136c0b885271352046c8b88ad506221f4473980b11e6611c20b8c11909be01ccb8e84db0a2e3eba0b6c11900e61d4407385c301fa05b40a28add0fb22cfa0b6c40101ce01cc3a8811908ba137c0b684db108905b65a084d310890466039875101fa5d0408c827b028904660399741023205b422e8545241a20ea0b6c52302331d4413d8b4c81cf14e403980fd0232051428e853702da2d0c5a784d701cd05b63a88b3f1696135c908414585221d445b541198a6e04645a6853918a22d0208cc5370c8e09ec03940fd828a4af444e87690232170c07e8ff5257a226442d85232fba2b5a0aac0730e1210042ee86e50e96169cbb586110cca0fb426280f3015639fa0a2c0fd1a1e2d3208cc539023203f607e870907f231aa08cc119195e2d0495e889910b6170cbee8ad4823332bc59c851d251d045e22e854513a220ea07ec70f0eba01ca079c47b07fe0002039c0fd00e603cc43d8005022e2b84188849529f24abc26b92a71e71045e570810b0203125426b8eb9213a375a07ec07301f700145b5407380e603cc38780fb10f62b7c24a85372bfa1edc5be407380e603ca07dc0fb169a03cc5b5852d092a10047d540fb81e621ec07d80fd2f622b8207ec0fb0c0603ca07dc0f310f62b5c52a8b4e81e7462c0798b43168240fc59d87ef167e45643dd85170d22248459c40f9800a2d0a079c0f32316) (q (ReplayFast.packedGroup 6 0x5ac0ba81831e7e57148e8852322ce04ba0c1c171042e00e4118800503321d720bac13b1fad05c60ae8038826f04dc01c412f9ec604bc083413782ba400202bc02700ae000a097cdb9055e3cea05cc163073900e609782172ece02e401c869f068604dc3aa8003004e0d8c790805b82be3cfa02bc3631e8100e609b812f0466085cbb380b90dfa50540ba803900b6422414085c10eaa05c402b405b928208cc0d5959d02ea04bc0c64039842e5d9c37e941504661c342cc80390502163c8448191015e56744a080f106fa016a01cc175025e085cbb394150466060c01c959d035625040c6c16302b6053c161839c830704bc05c82172ece505409c8bf682eb085cbb3941504661bf409b894521120a042e0812f017205d43aa8171004d05d611994150dfa085cbb38137128a4224140812f01722fdc01c8139869a1d540134137825e085cbb380b90eaa5054119819506860cf446f8e2317161bf4386813702724a9c09d92ed065250ec05781ab057e03c40a7802b06fa115a09cd415042e388c1198195068602e403681530a3605da09bc2eb29ca4a9c19389a919e904be10b976701721bf4a0a92d3025e04dc34f86e50e721b8c1a187b7027205d446f92a682eb4474a1d815b128a17040ba8bf7004e0d3401cc03923f105d60b88f671ad605fc6f441719e86000a09cc217026e1bf409792d30d3e0d0c37287b70e72447409c96031fd104e609b86fd025e1ce479041378dfa085cbb380b90eba1d1a097d73124f504ae16682d5052e539200bc709002d049e74889731d29048e97b8b32823f31141b041138c2e08ea086c01f004a1bb45c6409789ae025a079c3292226080411a40ed88ce2672073c0af188a454a071c6370115037e38580f281bb1ca407340db8c720a4a06cc34903910306387864a817b1a8c43140b98e1a481a05ac5fd0be9020699b90ef03fa0ed412d84c705ee18f422b825f03b21ba43788071291101b609b8d4a80bf1c0c705405d80ca01b202dc14f005501667968f7f0de63e1a02ac115023611fc07689de808f10fc47240279d12009c0238deb00aa35b405c8179016a349202ac0bd008e37ac710817b1ed201740138d250182036a013c0271ada011c6f58e8902f202f4710402780aa3d8402d8f690a7a3d6c01383bf00b1009e02a8f6100b63da429e8f5b01963d947448047233e37ac02b8db3024200c40219701082e066c01394d706e21d8c1d08f54804f0f5c013405b80aa3d8406c84491eaa10f47ad8e891eca057c0638e2102d6349402f805b00aa3d8402b8db3008e37ac0138031010203741b8836e804f078c013813b0095037601895532955017e06393ba80b7015402b970080ab3a247b2813d01ba3d6c0238deb00ae36cc09080310086057c0b58e211a4a05ec0bc80c11ed235b47a691bd04921e947aa80031e4e0ef40f880550eea017c7688797092a016c08640dda78e3a2202bce8902b638840238deb02f235b402b8e8881b30f2406d40b582ba3882023c0471d11013612084a6808f01347b083c71eb6011c29e8f6880b310e47aa404d817a38840238f6902fa53346b640479d1202d479380d91c42016425781a1292e36cc09391bd1eaa011ca578f5b009a017c8348d24809b3c9c0f481f103ea07b40138eef1e0a3dac768804d1ea5017e0f784e11ea50166744805900be349406083c71eb5036e21e8f5a80b30164692805f9d1201760b58f6480b302d47b0805f1eaa12fc02e94c7005e3c9c7b0812b2e020164224802729ae35b43b784012a79017e06c8e21005e02d47938f6100be26e4b4f406ba98e01ac363405f816a3c9c02f80272e01036674480bd82be3d9205ace891e9a53e49b34083898202bc34882ed03f60d1494f8325004a3b52013cf2703da009c768406b8e5a33b202fc12d01c633140f481f503da3bbc7b58ed1073e1a1202ec3c9086e3d6a02dc2d905b63b7477740279e4e33140f481f103ea3bbc78280271ed5016602382cb08923d5202acdb3033e3c9c8d983071679014e2ad8c8322910136026839f03fe331407180e501d24f6c128824f1be9013636483832e010116094803107922f4201ac647135100ce65b8c5b006a32d402c8045187606dc61780db0066010c2a985510a9e05ac60c804d19620ea43fc87610102057c627404d80a610dc65d80451876014c21c817f184100d601a8cad00a60f5c02a40278f0e009c1294033806a32b40298031185e00cc63b802f1832016c65a80d10836153c0c183d7008a30eca9989cd1c6a4e14658804d1a8632f424d8c930de6262202dc0d107ae04e44e6804a80a7316c01a8cad00a632d409e96f880a7011461d8c5b00a6036c06f8113185d014e6598c5b00b2016c0298c2f00ba011461d817b02f232a465d8c21196e0f2466087a51926011461d80430aa6154439f816b18320304040826b0ec232043ca825f0cda043202ec031005e047c617405998b6011461d8059184205e402dcc4f02be32da02cc0451876126465d80451876126c2248cb0806b00d465a8cb7091206d46174035806a32cc1ee8055847a316a01ac5510a9a00d41e1838b080a306465b816b18b5014609c9558806b316c3f9803500aa32d42448051185d01563f8877f278e32cc71580c7019a3084a568c1880a3011461d80430aa615440b3815b1832313c04080df0ebd) (ReplayFast.packedGroup 6 0x29b453c84d50d6a149c1bb40cb94d202ac53f810b020e1b542938fda8157001408386b509b6032c5458a69039a148c73080ab25ea471499041cd8196041c35a84db14d24a8497a40cb800a041c26d833714f2074c73080cb14ea290c28691ee8197041c0e881cd03a6032c73041d3800a041c19b8a7909b6157a0e8c005020e07444d28a8a83a3001408386cf0d6a1c648d696fd1cc214a497791090c1e11649448a6a839b2a3419b8a7a839702bc06f83af19950726002904a838f151444a86dc838b00142948527179d070e0a78efa83831b44bef415788ee055a0ddc4d725ea209c95d41b98cb608e20dac5270a462eba094c1291d2106165998185174906ce7db873f1ee906a61db953e834f007c20c41218a6a04820d2c61b2e22054c27c8408834302bc93282b52b39067626d8c9e82af148c3b6919681e30d1c0a48b18809f0a5c7218fd103ae13340dd401f804a007c078804e82970a3c23c852d02924ca43ce901882830f7c06a804a826f16642d4890500a104b6792873f1e350496039800e82431b94ad580de80df0a6cacf81ab00de07ec867410f86262ac207ac15b01d103b60bd817d1a7d03a614c8a0c81cb51ccaa0803881a30f24aa94009800a002204ac4a90e59023632393aa80bf1ad4367852100be11dc33d828913ce0c2c16888132cc501fe35b86cf0e02148423b872b23b61a2434580f480ef16346a8895080a301dc068805100fe2c3c04a8af7011a2c04065c8e1105501460288b01011b148c8b38b1080a3023404a8af708f6014458a86e51282032a046c70f012a2bdc03f8b0f2642224c7ef80e5011a2c52072c47b0c6a1b9429a942121061b2c4b18a1d0811023604a8af70a52453c04640d180a22c52065c34d14e1025629380951626134c90e926916020d241a68ad92d0a29c204acb1100fe2c3c0658b150ea2135c3098495263e137c04a40cb9622135c3698278812b2c449178a7080ff01fc57b8005012901fe065807f0a722c5204ac0951625032e03b807f162a068c32388a080ff001403f40b98eb6009a046c50d161901fe0288b1280ef0014589405180a22b6403b8b0102a6405457b88bd2eba2c3a03bc52100ee42e457440778a42014456c87290ee221040a19303071d014603b8ae90d76014203bd70b16021454b838af71e6a22f42234051a3d6224c7ef85292e1617ec7f18b0114162384587404980a20a640218049233a0d0c8ce942d0e1a3afc67a813705a500c6090803080a3012414c80430cf24314057870d00a20b44a6e84ad09623f9a024cebf091a0a6416a8a3b24ca50b4386833b00923afc62f82d280930a64168960d010a418a021c2990e1a01dc024807f285a032c02182171f720d0c1ce85010826146a021c0cb00fe012403b81a7053202345b289fd068602e4790936b055204941ce800302ca3b1475c8da51bae347c0f983cd008602fc6c3408d80fe032c790804900ee0f7c330808d01ca0b14790829905520e740018da51aba3a649b58dd70e661e3c3c080bb1a3e03440b281a1067d02ee05d8c3c81cb01fc0658f2104120a6440d82d4819703549e2904f03690236386843501963284071407f809201fc03b839d0cde0a64883407f8cca19a432c8049053202bc3ab872702d205041684049ad0a0a648be959d2ea601dc03f86e704e2023402480af0f7649943a1851b2c0d023603f86e7053228340ad959c80ff1c3405782990d5a01fc1dd84812116168c04686650a0e005a03fc61700ee02bc386807f01ca04c467b40e580fe02bc3dd80490a361c3431a8df301ca1d2c472960681cb18d421990a480ff1c3405782990d5a01dc4a280e92bb2085c00b4077853202bc03b863513be1b940ab82cf24ee0a6405790a501ee06ac509959e80ef01dc236807e80ef03b44fe870d00ee31ac1b04077821e0a64076834313fa01dc2f9812d128a03944648360825b357c193410f8c2e0a64076834300ee1c343378dbd2b2e498cbb381af01ee03440b0804b0e5a3ccc168407f853203b41a180770e1a1cb401d807f0352043a01dc70d0e5a0a641a189fd00760674087c14f058503b6057857f043a0d841118221259e052c0158077015e15fc8208299058617fc2f681a70e1a440c057812d183a0e04236804b021e03b43fa806e825b0ebc263410f809606cc076895280ef085c0388079053202bc38689fd068601dc09681a506c20684376803b128a043c0b08c372ecd069614c807900e204b40d2807706c227f2096c299068627f4b06812d128901de14c8077034e1c3497690cf037203fc31c82d1026207041328c37094610cc26341c1887a10e426341b9a5da0a641a180af0e1a413437480f1119106de38685c9044600aa0dac0ff1289069e14c81c7290a0b420d2d23703430c6c18e804a8337166445a4031808600c464240838262020a0cac34d004d06461908f3e831f4644a3282550c2e338a0c6cd4502fe37020c1c62307e105c62f290d6826f18dc76b412fa886495206ec213047217a42df4057842e05c41a1959d026e0b8c09795950c3a54dc9d1959702e2412410b8343054e00e404e802b2146001414f92972b3a1a7c35585a303061d1c02b91050d9a3efc7b6895280af1aac34f84c900ae25f409c80dd1039060e097959702eb00143ae412f807205c4ace82170686168c14f8167000a))) (q (ReplayFast.packedGroup 6 0x33f40838175069a317c14080b30fd6311c8158143268e2bf217cc2f9060314dc17fc1530b450be60a982d7979a14a47f9822f845e229489082d68027029488c8f4b0026067c1c18f4485af09949768afd05ae159c93a8bb885af2f34132850b020d0a06890932104c908be5e6914f2af64c945e08afd114628f20efd0db224219fa01fc1752619006601f81df09a600620efc0190a4e077c7e387431efd077e39b87391ef900fe37284de80331b9c37186e500321b9c19086e5007e0a0413283110dc608bc34f82ff29f245f413a81df24f606fc39c8eea807f0be4372869d05ae0e3c01f80b285ff39ec39c8e6c85af1a7c16b927a85f31b9c37186e500310b5e39c802680330a6400c82812b3a159cb8882d70286014457a80b30a46569200cd39115da0064132822f04ea0c440df82ff29f24abc95382c71dc5006600c80b305af49943a08ca681d32f0451e82910ace207c5dc4019a7222bb417c86b1257a0c4444c889f10b61dacab7836d0b3209b400c830105fe03a4a7c8169254e3b9200cd39100320e4c037864105ad0c0691481bf177e18d485280431c4d0bfe17f8e4c85f30a648be8aed05f22bf45e08a3d2b3a49940df80f505ff1ce472b42f984e2149c14c82f92b3a159cb88814300a2569458342f982160be43a187391c110be696780f51b910bce01f893306920bcc5a08adf028f149c370814685e70d24092803f126601cc95e889d0ed20bcc49983591fea1474293874d16722b542898aed0bd64082179d2bd113e1dac44e87691132216c3588349024a148c817854506662cfc56a84590c6a0c44ab78f1906d900fe1a68349020e4af4449889d222e1da401f80c10c0629fa01fc10708021e6417984d7153a148c01f8545028611744428aa085e7150ca038527153903060608a8083cb2ccc0f282f3166e0c0417c8ad302461e9c0599123114e14c414b82ff16620c0c59689232efa144a181c2f3166e0c0417c8ad302461e9c059853105fe2cc4181890482470bcc59b85290246079466b830510aa2292182c6bb03c90c0e2cc85b50a260bcc59b914f114e216c6ec43019656079417990c1166d0bfe0f286bb05e62cdcbcd88931fbe308a17ccb3305f22cb495c81e485f30be459942fd8a42319a17cc2f903ca1ac41798b37120a166426c9065166216d428942f994fa0c3c1798b3703ca1ac436d93792fbd0bce0f28b330d620bcc059852705f21b9c569810b2d8622043fd92da85f3079417980b316661ac426b81451656149cb17853702ea137c7e08eb502be1e7a0a2d4071076436c890814485e72ccc1798b2b0a46459c0f242f58c8e0ac2179c1e508f614d41798b3116661eac921851285e71b94599847b0e1207941798ad31a5a29f4171831306d21fac8908da885e718d4a108b3305b220ac0f292b9165a18442d342ed89b626f2172c29b040a060c5a882698692009a0c1c2ed15660bcc9768a4b04d22f9c139856712261d6c172800327560a1c85680d703062e241cc8d3084d30bb45598299040a010c2b3959d0726185c5ec829b04d20b944b7815d033e06ac3bc8b0317110bce1768ab32d460bcc31c82f5194e2e2217ac2ed15660bcc021820527a224e45ec859907cd0bce1768ab3266a08145f3856717b2095c5c4903117d5095e653825721450bb6102834d027d0bae5d98e1885d30ba46ff84971c090ba61748fc1093a3e82174c4971f4d0b9601382e9040a0b941a4834d02c62d4455988c50ace09a40cf8bd917ce5dfc2d48bea85d308140af802705cb0d241a68b512b3a2aca134c02700920d245a8413f8536009a064cb4504461ac4bcd889910b6226c42e8a430a26181c06483b50dea1b5409f82692a3104fe31586270a260ed4a8c410f87c204fc0254005800a043a0c3c005030d04e600281388233001408c42e3800a151a170c005206d0b6e00290ea85a700147fc42d1800a278a166c00510450b2600290e8858f00148ba42c5800a31b215fc00505910ae60028b2e856f001474f42b5800a21da159c0050d410ac600292fa85570014be342a7800a5712151c00523b10a860029608853700143ab4295800a2762149c00517fd0a260028ae0850700145844281800a2bfa13ec005149109ee0028a0084eb001451f426b800a2fea133c005174509960028bca84c700145454261800a2fa212cc005169d09560028bb084a700145ef4251800a2b22127c005164d09360028c06848b0014591423d800a298a11dc005182508e60028a66845f00145e14229800a2f3a111c00516dd08860028c0a843f00145e34219800a2c7a108c00514bd082e0028c10840f00145b34205800a2fb2101c00517c907fe0028c0283fb00144ed41fb800a2b420fcc005156107de002851a83eb00145cf41ef800a28c20f6c005170d07ae0028af083d3001454c41e5800a2cd20f1c005173107760028bd683b7001452941d9800a2e420eac00516b1074e00286ca83a33a1427d8e86839b11ac88a4167826a059c124976681971bac14b9153298e3fdc8404033815611d436180332076125406591b1164a1c241a593211132205c36192310706224c81a911709a60a3419788750bc228444338b072b522bbc8cd805107f244ca065c34b051a11d43618ee0806702ac1a59321113211d437f84d30da600cc15540ab800a032c0558107066e) (q (ReplayFast.packedGroup 6 0xa6c38682992b3a49942b381c301ee07dc865814500de3ccc015839912a5035e0098073019e026414d80d72b3a03dc14c81c324ca1c340fb90cb028a03d475f4145815e311417388d481ef25140fb815b1d7d035e04c829b069a041c35891eb11263f7c039801301ae060c367971713f24bb4abd8a6e81af0d3408386b123d6224c88b801301ee4bb406b8ff281ef0c841a681070d6247ac4498fdf00261dc4aee80a5118e3cfc73d8acb11fe0d82077c4d70289035e0a195f88133026406b834d04d1035e009834d0132041c96980cf00e6425c0778a6e8133004c96983930032033c039829912825674932806f03860b0c0a1890b01ee07dc4658098819f004c0a38299042e49943118393194e21940e191190be606bc0d5802b01ae0064416894106f2033a06bc21710ca06bc65385f32232499412b86230ace5674386829b02422534124804927560a1c06b80cf24be24940b180e6828f0e3c00941218532499412b96ba822f11acaa740e5850a45e2064d11d2c0e039483e40c1a762015a05bc1b31f75029629181168133004c9328567003225042399391007e01cc38f92611dda029404c805109be1ae405b8fa90e7e0ba205bcaf50eee02ca04cc073028e02644ca80b2814b329c05288fc81332eac5d68a35103e2ea2039c01302a63bec14f809900e60d3440e830100250266b42801280e7004c0a9959d0e52004c30d81530b4613e428e84610e1a0d3477d8ff3053e31ac0398849114a448436e8861152901ceace8063110a29d2031d64710c1004e031801300e6026429182e4813314a4039c099101a01ca04cc3490026018c172916716d901ce1a4806324a62d32031c013069201cc5b686bb00e6018c1a4946103ca183c36e889321ee3f7c289850d22460362039c01300e6018c060834901322d6c93a8899102e216c95c8ae3052e1e9c11a8b448133241427385990b6a0794289860f0da2136c88f40738d62018c060834900e6241427385b503ca2094289407380c601cc36786b101820d2405b937916765f7c3d3905e80e71b3c35880c10692182c9a6937911325f7cb9a946103c9018e00980c10692018c0398b69018a4bdc45291210dba0794273927516a901ce30380630d620d2400980c10e222264449881710b63f7c49484db2fba03240908ae280c70d2400980c116da0a4435d88bd21fa0a043d38ade8027018c00980c101320d240f2860f00e6071c6728172838f1e9c41541738dca185c31a8709015e1f040fb8a851a5a2534489847f08fa2dd420c8167002e05cc1f2809328e60284205804b0a721164aa740638182004c04c834900e6185c31a80a50036018c4998a8480e74bc403981e4813303041a4809903ca071c14082f300d2243c8cd8b56838f0d2404c81e5257a22743b48899102e1ac4060806905e6150c239890f0a4e122c1c48b3a82430a5c11a409986921aec04c80691fda0514140409986920d3404c89031672560493a40998692004c97880c10c2e029400d84e7251256a428a845908de249428f89330a3a0d6413892091be22cec0858ad880270264060834900261f9409081c703ca139c9048b5482432cfc22c8121195e0792090cb3f2512487c5a5401381320d24060812108b20a745a582a309ce2d5400986230e121904641853911850a8e291928f03c90a7637280af0f4e2f1429a829d08d20ebc06f412185462d2c09080c50a2a071c0f242a38a4640f42a2406388fe018c05e409986920be40f280a50c46030427386bb0546116438488611132205c32083ef26720e0c6be92311c26114429c809900262cea17cc45d05470d2415181e50c0e0bac007964510d644849a642eb8e12320a16bcc83001d0a8e3038349024a591443591210db903061a4834d018209a62919167020d06360a981f681db3614076818c8047008c8e741a78c2e1c240d3801684cb14e4a69870900e607942338c5f04ba470a11ad63d0dde578a117cd8f02d2381a10ec53921c106d623b852310bd067e00c819582ea58ba01cc039020e191c0ba8195054503a6a0a908880735674136864702ea03a428e803900ae059475f40e98c8e0a8cace81432d0a03a4bb0886081d309cc52340d981d22d04132819f020e06d4148950911263f7c81a821d179a03a45a082650a5203620dac0e9168208745e68265020e336c57e90af0502185c0da8bb90c1622e451e82130c7209fc87a8bc1039e3f448a6919508720a6c92041b581d22d0410e8bcd04ca336c57e828d05021d1436b8bc12d9206d20cfc21d179a0a040748b4104ca009c0ba819f147a22e4305860f04d1067e30b826504264f4413f92f1177208d4059819f1605087614082650fa608740ba82d715fa08bc0a18709050203a45a082eb2cc2041c51e89332b7e03dc63542eb845e050c074934f16810b5e1178143050203a45a082650fa64a92140c0e916820d2413242699772139c059422f81d22d041328349045e456c5d7422f843a05d429b879e843b03a45a0826904c906d64778a3c81d3099417c81b5045e4b4c074959d020e0c842fc834d025a009a074c26505f22ebc11781b501d205d431a8ca7084503a6132821d05f208bc9698afd00320e4c013834d020e250407a80491dda03a2117c2f9036a14ec14d82d705d6057c7e6421d843a0be45d782650e1a06d411780192722) (ReplayFast.packedGroup 6 0x1734316871314e6224c2868fdf224617e2193c7bf054e004c35d923d0c1e0e3c53540e1864a1efc15381072bba03840628adf2e8a0362192d1d12bba4304153403f8c8e00fa091c647276101ee323807a813b048c04e402d8c8e00b206ac0d50139071e0e3809c822f045c04e421d843a027207bc0f70139069e0d3809c8093012404e40e581ca0272039c073013907360e6809c82cf059c04e4323927202720dcc1b901390c7e323840e8087010c04e41b7836e027200bc017013902e632380b88227044c04e41398c8e04e2071c0e301390c765b0809c80c3191c030431b8f7a0272187d0a50139036e06d809c861327bc04e4307aefa0272182d18301390c0e883809c8603445404e42fd9122027217cd07f01390b4e32382d285e7221404e42f19f3e0272174c9e501390b86948809c85bf3a2c04e42dda1520272168d50501390b2e3239170857b451404e42bb97760272158cd4f01390ab66bb809c854b425404e42a3a1860272150c64729490a763239464852b3b3c04e419983320272148c5610139073e0e7809c850f10b404e4285ae260272140c879013909fe1f9809c84f744dc04e426f90560272134d493013909962e4809c84b7572c04e425799420272128c8eb013908de2bd809c845f5b2404e422da6ea027210fd4030139086e978809c84333cd404e42118c8e4012105c64705410826635809c840f5d7404e4203ab2e02720ffcc5f013907f647b809c83eb21f404e41f3a7fa02720f8d11b013907868dd809c83bf438c04e41cba1c202720e1d0cd013906fe846809c8367422c04e41ad8b6a02720cfc5bd01390676335809c832b19a404e41898cca02720c3c6630139060e32f809c82ef18e404e41758c6e02720b9c635013905be30b809c828f185404e41458c220272098c647050d04be13f809c822b19bc04e410b88da0272064c46b01390306233809c816f191c2e040a58cea0272041c671013901fe26d807e807f19040988353007e05147de8393022a04249d58415276204bc0cf809d01065504052808100261cfc6e340a584fa07bc291845d16f23ab2041d3ab082a0274ace831f2092029415d822d0106281422e809903dd00fe1808145021207dc098803f016e147406080c914b2583473a40b782620e4c097803f021202742f1805722e24a5c39f80b71c0e28140858539010209d2098c0190c8204c2052c27b13f202944fb414582ea221a098c1750e9104be0ba809d047e0064b178641194e09cc0018fbd049204860fb8ebe821f004c1a7410582420e3a02fc4db00bd040635a819c81ef455c132404f815e013a00fc70b003d036e10d80da81a3082408740c38dda22c205fc013027d027604e8013017d010635d80130e2a22743b4854309ba151444f876b06d60da40f880c30081031629380f6817f05d40134015829200541a5828d0ba6174419a87df0b2902760628203013a081c0a480d12616445c41c8f6f0521027604e8143018a080c05f87c5041502fe04e814301a20314101803f04324c2c417885b2fba0a4204ec0bf020a1b9404e8251015e0a64167409da00204141aa8211007e086406880bf061a040439f83931df64124234972d075e07fc0f0802b037e3b9c04e8e530f4a4242080c101020b400406880c504060a540fe820b0b660c643b4821906c24c0cabd86db047e094445388ad05160c343e5876b05ba0b7c1b681e7020a095c0fa94070a8a0f2422f841c8203462c05f40d1818a148c10140c581a2031428e80bf08f60404105812f0dca111c80a81430bce072c128412f825e040629480d1817e14cc068820b017e11ec80a9243028607fc0808207229e229480781310f4e4d3c128413181a2082c08082d105210406ba280be81a30ac405fc101040602fc10c80d1025f082c3738194820302fc10c80d10416087c01f9039040d034693f821e817f0b6410f84d30522111c085817502024abc47a40778c8201da05dd31b044102b60fb839c810739c471f82ad1d01011674c815f1f0500be00181311a5204bc74c92b11efe333c8278df3018e3de46ba80bb0efe1dec3be8785028a0b2c00180bf005e02b413791a9008a0344041822e828b0c8c098c12f1d3204ec5b9412f941e3cb2094c0132589048e124867881ab03540a2402d82ea000a00dc187068e048a006ce7d21a2006c19082d926d2516c0a38d9b1cba3a640ba8d15017e00bc006801311be0fcc0979099005a3a440948dc902620d1c13d826f006104c600780fb04de13547ca401b815e0aa40a38d9b1cba3a640ba8d15017e003463090d102de05dc30b88df07e6006c37e926502620c9c0c180311b921e441788172830702bc63081f303ce3a5c7268c0d05de390c0b9c4ff0f8104c61548e5d1a2a02fc006831d026208dc6e48e4d03ce00c20a3c06d21a1051606980c7163903de00992688103004c013407ba4860ed4877825b010211fc2638e9d05c20fbc94b807a81af1b4c7f591931105010629181df107615141e480cf0f421aec990928f1132118c40b8811057a1dccaa980410311033e41a889f0cfd026600985ac80e7012407a93028017187410b82a5288606b4495800b2d7500ee10b870d0e5a00ec0d582c280270d340098073019e026406b80f7020e2a4454d86b10d9e148480182fd0286221454a40f7802601cc06780990726)))) (q (q (ReplayFast.packedGroup 6 0x5cc3849083284211ec4aa8dad01d601acb06801d00e2410401d8e9d0b8650d470882e303a650c40a294d7202e14040af8165002e36540e88009032a02d472d8e791d06392c6a68d131ea2013200ec173284200944aa847b1b5a1c2463f801d0066054c13781c702da0b8c08881d303a250c40a283d129ae012c0d8857480670fe43848208803b05cca10802512aa58348418c7f033a065400e822706c60742012c04309be52e401280d12ab204cc09e847b22be06740c1853502e650841fc8017010e0974901402587f200940b78016804b4ac42f6817309be14d42ff94210bae4b04a5c80250546029402581330a6a05cca108709008e07343d38032804b137c29a847b0bfe1444284816302e650842eb92c1297208940428215025642641718e6b0876005488280250399010e0b9908309bd00f637381b2807702bc49980548073072483a403184e608e2012c1110095006649581d28017002cace8217003200fc93b816f01ea01bc0d080488033002cace8025003205940ae81c91d7d006610b800b13fa0e4c01c950105520cac01281c9004e043c3f187810fc21e3400c959d11be00ec042803101ea034c9768130807701b40018f2f1a161ccc686403980160aa419580250392009c08787e30f020064ace814f2d0a085c4fe885312b2056c0b081af00620a747904031a302026c68f40258016085c1c9870d02de00945288264804b002c10b959d029e5a144fe80af07261c340128361023e00ecaec82b0804b002c1c9870d25da0824037806480331004005959d2d0a085c4fe801906c203d4012827f03920482012c00b2b3a0e4c00c806f042e10042b3870d02ca05844a288c504023ccca728231073209940e48dba8033002cace814f2d0a085c4fe82a907261c3401d8913129a491c0128019014205840ae804b128a23141dc822b05ce08c401c81c91b4a395c00181e704ee00c46eb40398e1a099200cc00b2d0a56740a7803b003210040564019801656740a7803b08025a1410b89fd07261c340af815b01ce1c7caec801903920b2c6984019842e1c340b78043037234c2005c217007203940b7800b00321c34071844b2239006601e80190016085c93b8321002a0e4c03f403d8102006610b803902de002c00b81a5007a49dc190801504c2006479f8e7b02be066201ec00b042e49dc1908015007200f400c82f300b639ea00cc0190a721c3410b803901ca05bc88e80e324ee0c8400a82f3050e015cb02948f044e0024181928080af1c3410b803901ca05bc88e80e305e649dc190801507264a5c0af8d668033085c93b8321002a00e40b7801901ca0e4c386811d0122447407196050316015c03c8115033a0bcc7ee815d03be4f6408940918e1a0adca21826480ff004c0968d6502fe39ac94b8de2807b002c10b92770642005401c816f002e06941c781f71e46136c0098217007205bc0058017034a07e493b8283091e095414586b7002a039438692f5110222343e4876b11f60db4081826d22ae0bcc29c80e32392581a005c03d007206ac00580bf020e098423b807f0bb6091203fc29f1df6050c29787c7205a0b32005c039035600f41c7807f001607a40f683130cf5002e03f803d0d9e02448d7803925da0c8400a827f025e080c386820902ee06ac10b816f071e0e4c1b3825505e609941fb873b02c20594a21800b01b60ab46d783091c1a513c191409180720bf403f803d0d9e00e40d5829f1df6050c04883e90a5e4972048c6b5000a09f431884db23cd01fe01e86cf007201fc36e88931fbe024417e85290599024635a86dd1132216c44d88070c1e1c34104827f25da0f9404980150dee16641918459081501fe01e86cf007206ac1c7807f25da5bf4548850b15cd01fe1c7803d0d9e5bf45149717114a4484094403d817e08ec0fd838f06260a6c01e8583049e0a7c77d818d1d7d00f601c816f042e00f479f813b01e500f60af816b1df6400413f8ff0807300fc177813905de00fc1c782ed007201fc10280fd07d20244304845d045203740b88221007a093c9c68889100e2174205884f012609b411980e921dd00f601f92ed007a0ccc11c4171931e1b446ac886c81bb00fc07e8205012208a42cc85a1266e088203fc38f05de0bb401c862916ee01fc0f64039807e08ec13082670c520fa4304845d0faa315c06c880710ba59dc9ee97d3012616641368039282a1bf40b880dd0572097c96a42ed807e5c440a985a3053e1474176823b04ce18a422e92fc85db0bb407e824f08ba136c4e389bc85db24a4453885b0baa0bb40f542ef807e0e3c083832503d207ec17781530b4614742ea42ef864a041c1c782ef03d10c960e4808085df00fc0fd86cf0c52434c0fc42cd853e4bb4b8892f7059a43049928a46859b4c9416641cd85c6371a04ac0af012a12d20d4c5ff039a06a216aceb502f6373a03bd5ab00ed0b060fb907c82e34c54119976f02e10a9e291820484af5d5422b41ab82a605bc7f981a504ad00a6256853a804b0a5c014802514a206acacf82d505de12141604207842e15641a14151a02a14cc0a8887e81c307ac18681e8806705cc3848209061e09ba00ac7bf01c20a9c35d820701560c4c56f8033051a00542fc8b8123a1081e153803f040e4744020c5230081038615386bb2bba0c9407086cf00261efc18980ab064e) (q (ReplayFast.packedGroup 6 0x46444787a7297207dc1508fba800f00e401182f5000e0a0c12a82ab003600d408d84d304aa149c26f88d880370954293800108ba137c00d8fb10b8a3dca00dc4d304a9001e17a800701f202a40004007800a0004003814b0249001e000860908ba44048fd40018082000402680fd00ae0bd40594001800e07940008041009a03f4002800903da0acc29193eb2549001e020804d01fa001416c800701c20004b6f8266800f013402080fd007e000400282d900ae02cc37280af05320b3c07a803a8003012c020804d01fa001416c805701661b94384832b051e006c02d81ef0c86234c0ec80010d7e14e4a69807b1a12078c4a986df01be07b4159852308ee58e49854001809a010407e805701661b94384816f025e0824931800705860fdc000405b8656010402680fd000a0b6402b80b3047e2a1202bc04d008203f402b803f03ca00140a5802303d9015e020804d01fa00240f6800504ce4aec0dd831110521a043e792e0808302fc35d83250012004c38a889910b60044bee8041170901360268729017d01360268729059201340f580571092147429082ff03d9015e02681eb114e216cbee826680ab223c11f827306c2000c0918e98809b013414f971100ad013602a805b03de09cc02681e90d82079202dc72900aa223c02d81e506320d44022405b8e5201340f4832b272e061202ac72900b601540c2405b853e1ca40d58057840e07b202ac04d03d24e5c0f2404d809a07b402f8266809b099c36787a70166135c13c404b80160792023c8af1e81010e0ea86b3044500f614d808280730b64008402d8a520a9a00bc599120a0ae2008c0050022005c00586e70032528c28e84df005a01a40098f48805b1aec062891701b1005e00280110dce005c00c835706a600e4009803d2642031444e80d9167228d43b48ff509e61474016403d80265a8429180cf001e1dacb4b8040807307dc26f8013018a036426d8f5c805b030438481fd0396096c7f2826905b90066016918b0392534c1a983570a721b9c00b86410e1205bc17481f70072045c01e92b1021a4fdc0ac895301da167406182f70032010a01ec7091c2e2024b034039808e3a9404594b91d5500b629c94d3231607241ab86410e120fbc10e80c103fe0a940fe8fe501120af412d822d0b3a15a405e89de80231c2401681c90022534c29c8039007a042401240398022534c01681c9000a5a8401c403d805a0074573800b005a0074583801129a600140098129113e1dac1b48315062e0dac44e87691232246c0e48359047e136c2a4845f08b61072008c02d003a0014009803d009604a444e87691fda004457a404b960e03644c08aee807b00b400e8005021200f43588b072d422b7a01ec03d15aa2b7c0778ad6807b5a840628af4807303dc0058358805b0204002402587de072c0a38cf0800b00f40028025007e07248c5887b09be0b1c75c8123005a09cc998800e804b00e4025918b0dce0b1c26f81f5224e00140a4804d004a24ca026c1490a4601341a380268097001429180390292012c0268347051a0cc2026d6d5020d012e002803902920cac29186e70046190438480af1266012c16394d30a7211fc23e8357009a07dc4a58e312876023c0c487c0809b1c2420c81fe809724cc23981490a46472ca034039800a148c0258933052e11cc01c835329a60b1ca038b49107500e6239852300461c2407d96d509b6501c0a1883d107600e440b885b21b60404b6e838303ca08b414a816b046a3ad429c80f88097002c07d826309b6501c1898097107a03e442d85390b120704289403d8046091414185232daa052400582888047002429b801d034500163738017000a00360058258800b1b9c00b826109b60cac00680051266008c8c5912709be00962818e2e80471b9c00b8261001a001449980af0656136c3208709039205bc4a687c10072389470a83570e7e3a949e2824916e62e2c180400583f200140124017803a58ba006c261001a07e4b6d80d704fa5bb412a400d84c2136c0a186e70e1202bc4998039001a0d5ca698e9119d200f4945400d8e12050c4998039015e098426d86e7001a14e401180171d721cfc748401782861c246748b531ae21cfc6c181791c0500363848143126600e414b80af04c2136c3738641224e0724006804b04aa33a42938e01002e3a943d28147030607dc7e5404b8dce449c13e8297015e136c384858904a618bc02184c7073623cc11b81dc80870f1c72a8de4801b1b9c89394a302861c2416a8eb5001a0bdc2938fe504aa162425d825305223a8c0f681f7032a586c466403989be12949588095070a0b0401c8290807b1e946b8403b801207dc742403385a609f436081f8804b0d1c58c401d85360724004c537001100366aa8e1502fa3ad2004c009001a587a00bc17902f635fa006c00d0d3a00241fe84fd0d2e069a006d15f001300248428009037e057c0128165001a04540934009802e057c0128009002e054c27f870902c600742e180e7039a0b8cba981d0803b14041048358802f053400e81730e1205bc00b401dab56106200bc3f90c01002600b80250f46491c3db80710b8600f417b920300123aac0ca963f00ed002600b924700e21edc2e1920305ee00f40b9943505f600943d1870909fe375417181d10012396c7418e4b1a9a09048854017804a) (ReplayFast.packedGroup 6 0x7c34b80af0056001400c86d1001e01841c8801b09be014c1db80250042054c02e402580060fe40ba870b2e6e06a4226825704ba0be200dc0030e1605d41fc81450c025d142999015007a006c0a18dcd0326009412b8575172a0e6c2cc857c800b000c026803f002200ac00f869100c205140ba803929ae01642b485331c360014a0d8111290500e6008801f015e003c34b8031003a006436884db07f2254c1c0802100a60e6c84f87fb11023faa00fc011003e120402d401f80060044015804d007e007c030870b02ea0fe40a28601072215dc02f8193090606dc01c4061800605140ba80c9033e001202fc00300b60044015804d007e007c029802109be1c2c0ba83f9028a1804018801d00321b442bb81930876144402ec0030062136c0048e2f05e2360c0bc8fda80b7000c008802b009a00fc00f8053004211d40a28031003a006436884db07f201641c0839b213e20843fd88151102152a02cc053004200c435a83832462205c349401f80060fe40ba870b0dda11ec299901512c6060400f83ff087601740a8849f071a0444a4193f6809b007400c803100560eac000401d8006004401884db005605d400086eb0a1a0084369801d007e014c922401d80061bac0e783f902ea1c2c0a2801d04a208bc0d686010d2e0a141688197086e526c21d973680570044015927900061454b83821f02ba0132015c003002214540a3870b0906120423d81750182087c0ff8295000a027c05183db0d5e00ac00e82bb247d004601884db0022002c998801a807b10ec80a4005800a00f201cc0050071008e0028022805b00140164029800a00a202bc005027d0156002807280a700140e24051800a0552027c00521cd0136002839c809700147074043800a0afa020c0050b0500fe0028292807700141ae4037800a0d7a01ac0050a7500ce002824e8063001411d4025800a08e2010c0050451006e0028222803300141104011800a0812007c00503f5002614d80058032000c004800b02de00440b98709000a0b6416d80fb0a46052414781b526160cc410685e1041e20c4007853f047a2134403821b04d644940004019801600440018009000a5b8c16c82da8023006ca6985390016000c00487090026004400c8099004a0d6405581f70412084c74284f702ce283200dc01b018a036200dc01300225f8464e40078bd217c40414003800e14a400380630042006c0058259000e000c0fc939704c10086003800b00061ca417180b88037001c31487d711561da40058f6f0f8a052407d401781f63364131400f820e0d1c07d4003801e006c01089130006001c39481c90016093400b803106be43c468189051152320c135884d21ca0002010c94d000e1ca4005835f274a43b47e881d7019600844a4401b801e006c0e48913004e00bc667804f0262034c74c401b801e244c00d803184224a5405b401b8392005c7c3400f801e005c003872900160d740078599120a18f499b8271111e02e4294802f1f0a01146fa8e99063e11240308248801f001c61188a910ba000c00d826d04e6003c018967b047900c60ed8f5727ba0002007c007184622a4426885d003600c4139826d114a403c39486052fa2116401980012512041488c8f57041a003c13e81492f5100ce0038c2311522134872403184da082c7ab967b00024394028401b800e18a43948c1f0ca2174c304860508b200042739289020a075402881dd029240ca001c00712520724454802710ba237400d803106c6000c09b8051183e139c30480008007001c0e4802700620c2c1b180031252229c42d800b0e52244c0198599002e4e941af90e7011a01f402c40338d6a1b3c77e4031800e24a4453885b00621ad434d4031800e006c0e4802711ba24a445487b9001602bc3948599026e005c482894d274a010c1af81db048e00bc7968045199e029c0468067006d006e00587290e320c4402186b503362412003c01b039200fc38480270102001c64181c90036004416c803f06b23a64091802e80370c9400d803308ba000401880350082041415f4031911e000c7ab8030806b223c639801b08ba00040058c8321cd006e019888f003600d4005803b1eae01047588e9918e6014c125842b1d8a4e9420892e9058901064a682488077223c005823921ce09cc0918002803700cc01d800100365c640ab82e4807700cc01d846126060b9415381432646151201dc0550472223c1ae8ccf190500d6005801a806700d4008800b0066443c00882d9015500ce01a801100760b64005801b01560044186834705d60da407880330fda1454bb187cb061a55cc9738274807700d4005803b003600ec1318011061a1c24641801105b2003c1ac922929a61fb42aa80f880771c24009803b00021aec575889f0ed65a5c16b403b8026004420081250c5609cc8d19023189900d600580348073006c0ba822900020714011c23b0da6135c11182bf00460a4c1d582210dd64912011c23b0d6a11d4382802303f60a34938883d060e02ea011c145015e542c249401d803a07ca00dc0070036008c000845d0072223c7da82cb1d7100e626982288047000422e8007111e00e4385847b00460b2c80a90171d32058c1ae80e70069008e7bc835d0f4e008a01cc0070002088c0548204806b223c011c119004d006e00382bf000e137c05c800108ba))) (q (q (ReplayFast.packedGroup 4 0xc0ba80750216034c06380cd1f6a0b840e183751a5e000200ed04f03163ce409a8db7055e009a00dc01b1c560074005800318e6013c0b7821305bd0076001800b025e013a00dc00303e100660018fc71d86035471540078006001c0248019003600040a381c307de31cc0258e988033000c0088019000e0124057826105b60a5c63980290d0d006e008802d1a42003a00cc007120e0012003c0030022001400c802d04f6000400d80ff027604f44a2800721e609840de80fa800f0044016800f11561da400384590a89001e001801905020c7400382b08037000c9e2809c80330044016801900363e1401a8003003a391425f8e55060900760018ccf008a37d41788187005e015a00dc01b0006062c12480d5018e078418280350bd212f425b8050803703fc09d894500350066a7c8011005a05042bc83c701fe251400c801b929a00ea00cc0451f0a10f46fa401180060fe40ba830f07f20044bb592af00320b1c7bf401980061c2c1048036802300142948ec30a66137c1638eb8801f00144248005229e1cbc99292f7049a1b6415a4005800a010c0188033001201040018054800b000c008817500560004018801d00321b44026803f00c2007c057800f000a0e4400d802100a6008c001801100620074385817507f2013401f81450c02) (ReplayFast.packedGroup 2 0x337467080151d7e11cc0a186ed063631fc92b8242803b000c10c4015802a064200dc00700220014016801d0036000c4838f8501aa53e4457815f02d205ac63f8d89031e1e2a00ec011005a001c00281f904c2241c1898046803714847e64019802200b400380050032006c75c94f9003e007405881f8803f)) (q (ReplayFast.packedGroup 1 0x4e5c00640018006006c28e8007000a003c453885b2e4e000413d85990016005a000c01b000a0044003801909a200d40fb80030b6620cc28e801d0002) (ReplayFast.packedGroup 0 0x480010026015a000c0070022001400081f904c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40888 : (runProg 6 (evenMask 217) (s40888,get4 s40888 0) p40888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h46 h48 h64 h78 h86 h94 h96 h103 h106 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u16 := (R u48 (R u32 (R u15 Z768 15) 32) 48)
  have u22 := (R u86 Z1076 86)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40888 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1010 68),Z5206,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1924,(R Z5863 u124 124),Z1924,Z1924⟩,⟨(R u117 Z2752 117),Z7284,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3858,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1218,Z5332,Z1218,Z1218⟩,⟨(R u121 Z2126 121),(R Z6409 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2918 57),(R (R Z7447 u16 16) u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4298,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1389,Z5482,Z1389,Z1389⟩,⟨Z2330,(R Z6710 u64 64),Z2330,Z2330⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7641,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R (R u15 Z726 15) u16 16) u31 31),Z4601,(R (R (R u15 Z726 15) u16 16) u31 31),(R (R (R u15 Z726 15) u16 16) u31 31)⟩,⟨Z1706,Z5682,Z1706,Z1706⟩,⟨Z2639,Z7029,Z2639,Z2639⟩,⟨Z3376,(R (R Z7791 u31 31) u46 46),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R Z5232 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,(R Z6061 u94 94),Z1966,Z1966⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7361 u64 64) u94 94),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3880,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u121 Z1276 121),Z5386,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,(R Z6518 u46 46),Z2212,Z2212⟩,⟨(R u121 Z2939 121),(R (R Z7467 u16 16) u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4346,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5505,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u48 Z2404 48),(R Z6817 u64 64),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R Z3206 u94 94),(R Z7692 u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z885 u22 22),(R Z4640 u124 124),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1787 u39 39),Z5704,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2671,(R (R Z7078 u16 16) u46 46),Z2671,Z2671⟩,⟨Z3467,(R Z7823 u46 46),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3762,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1135,Z5286,Z1135,Z1135⟩,⟨(R u103 Z2014 103),Z6202,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7406 u16 16),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4206,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1317,(R Z5409 u124 124),Z1317,Z1317⟩,⟨Z2234,(R (R Z6565 u64 64) u94 94),Z2234,Z2234⟩,⟨(R u57 Z2955 57),(R Z7486 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z595,Z4390,Z595,Z595⟩,⟨(R Z1497 u94 94),(R Z5556 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u48 (R (R Z2476 u16 16) u46 46) 48),(R Z6916 u64 64),(R u48 (R (R Z2476 u16 16) u46 46) 48),(R u48 (R (R Z2476 u16 16) u46 46) 48)⟩,⟨Z3255,(R Z7731 u64 64),Z3255,Z3255⟩⟩,⟨⟨Z938,(R Z4697 u124 124),Z938,Z938⟩,⟨(R u4 Z1828 4),(R Z5808 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2713 u124 124),(R Z7184 u46 46),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3564,(R Z7843 u46 46),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3803,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1176,Z5309,Z1176,Z1176⟩,⟨(R u48 Z2050 48),(R (R Z6316 u16 16) u31 31),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2897,(R Z7429 u16 16),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z404 1),(R Z4244 u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1367 u31 31),Z5429,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6634,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u57 Z3015 57),Z7580,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4480,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5579,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2581,(R Z6970 u64 64),Z2581,Z2581⟩,⟨Z3319,(R (R Z7762 u64 64) u94 94),Z3319,Z3319⟩⟩,⟨⟨Z969,Z4720,Z969,Z969⟩,⟨(R u68 Z1864 68),Z5831,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2735 53),(R Z7237 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),Z5214,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1946 u46 46),(R Z5867 u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2756 53),(R Z7291 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3862,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1235,(R Z5337 u124 124),Z1235,Z1235⟩,⟨(R u42 Z2151 42),(R Z6446 u64 64),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2926 57),(R (R (R Z7452 u16 16) u64 64) u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z506 15),Z4305,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1393,Z5486,Z1393,Z1393⟩,⟨Z2342,(R Z6744 u46 46),Z2342,Z2342⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7659 u31 31) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R (R u15 Z730 15) u16 16) u31 31),(R Z4609 u124 124),(R (R (R u15 Z730 15) u16 16) u31 31),(R (R (R u15 Z730 15) u16 16) u31 31)⟩,⟨(R u42 Z1729 42),Z5686,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2648,(R Z7035 u64 64),Z2648,Z2648⟩,⟨Z3412,Z7797,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3724,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1108 86),Z5250,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1973,(R Z6110 u16 16),Z1973,Z1973⟩,⟨(R u53 Z2808 53),(R (R Z7369 u31 31) u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z289 15),Z3884,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1288,Z5391,Z1288,Z1288⟩,⟨Z2219,(R (R Z6533 u31 31) u94 94),Z2219,Z2219⟩,⟨(R u121 Z2943 121),(R Z7474 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4353,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5523,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u48 (R u15 Z2411 15) 48),(R (R Z6855 u31 31) u64 64),(R u48 (R u15 Z2411 15) 48),(R u48 (R u15 Z2411 15) 48)⟩,⟨Z3211,(R Z7700 u31 31),Z3211,Z3211⟩⟩,⟨⟨Z892,Z4673,Z892,Z892⟩,⟨(R Z1791 u39 39),Z5790,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2677,(R Z7094 u64 64),Z2677,Z2677⟩,⟨Z3493,(R (R Z7829 u46 46) u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3776,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1154 u31 31),Z5290,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u103 Z2021 103),(R Z6230 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2878,(R Z7412 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z366 68),Z4222,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1330,Z5413,Z1330,Z1330⟩,⟨Z2238,(R (R Z6585 u31 31) u46 46),Z2238,Z2238⟩,⟨(R u121 Z2981 121),Z7506,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4402,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 Z1504 32),Z5561,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),(R Z6934 u16 16),(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64)⟩,⟨Z3259,(R (R Z7736 u31 31) u94 94),Z3259,Z3259⟩⟩,⟨⟨Z944,Z4704,Z944,Z944⟩,⟨(R u4 Z1836 4),Z5813,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2717 u124 124),(R (R Z7193 u16 16) u31 31),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3572,(R Z7848 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3826,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1180,Z5313,Z1180,Z1180⟩,⟨(R u103 Z2060 103),(R Z6330 u16 16),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2902,(R (R Z7433 u16 16) u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z422 65),Z4252,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,Z5448,Z1373,Z1373⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z6658 u46 46),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R u121 Z3039 121),Z7586,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4496,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z5583,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64)⟩,⟨Z2600,(R Z6991 u64 64),Z2600,Z2600⟩,⟨Z3337,(R (R Z7767 u64 64) u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z978 4),(R Z4724 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),(R Z5835 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2739 117),(R Z7255 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1043 53),(R Z5219 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1951,Z5871,Z1951,Z1951⟩,⟨(R u117 Z2780 117),(R (R Z7298 u16 16) u31 31),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z225,Z3868,Z225,Z225⟩,⟨(R u57 Z1250 57),Z5355,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R u42 Z2161 42) u46 46),(R Z6492 u64 64),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u121 Z2930 121),(R (R Z7456 u16 16) u31 31),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z529,Z4310,Z529,Z529⟩,⟨(R u32 Z1401 32),(R Z5496 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2347,(R Z6782 u16 16),Z2347,Z2347⟩,⟨(R (R Z3179 u46 46) u64 64),Z7680,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4616,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u106 106),Z5696,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2661,(R Z7059 u31 31),Z2661,Z2661⟩,⟨Z3418,Z7806,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3738,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1121 86),Z5256,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u103 Z2004 103),(R Z6130 u94 94),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2821 53),(R Z7392 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u103 Z317 103),Z3954,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1302,Z5395,Z1302,Z1302⟩,⟨Z2223,(R Z6541 u94 94),Z2223,Z2223⟩,⟨(R u57 Z2947 57),(R (R Z7478 u16 16) u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4357 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1470 u31 31),Z5528,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u15 Z2420 15),(R (R Z6880 u46 46) u64 64),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7711 u64 64),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u86 Z903 86),(R Z4683 u124 124),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u103 Z1803 103),Z5794,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2690,(R Z7127 u64 64),Z2690,Z2690⟩,⟨Z3501,Z7834,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3784,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1161,(R Z5300 u124 124),Z1161,Z1161⟩,⟨(R u103 Z2026 103),Z6262,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2884 u64 64),(R Z7418 u16 16),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4233,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1337 u94 94),Z5417,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2242,Z6602,Z2242,Z2242⟩,⟨(R u57 Z3001 57),(R (R Z7530 u64 64) u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4410 u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1590,Z5565,Z1590,Z1590⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6938 u16 16),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3292,(R Z7746 u94 94),Z3292,Z3292⟩⟩,⟨⟨Z954,(R Z4709 u124 124),Z954,Z954⟩,⟨(R u68 Z1851 68),Z5823,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2724 53),(R (R Z7198 u16 16) u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3830,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1190 32),Z5321,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2082 u112 112),(R (R Z6346 u16 16) u64 64),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2906,(R Z7438 u16 16),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z430 65),Z4260,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1377,Z5452,Z1377,Z1377⟩,⟨(R Z2319 u46 46),(R Z6674 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3068,(R (R Z7604 u31 31) u64 64),Z3068,Z3068⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4504 u124 124),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1659,Z5672,Z1659,Z1659⟩,⟨Z2607,(R Z7004 u31 31),Z2607,Z2607⟩,⟨Z3352,(R (R Z7781 u31 31) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z987 4),Z4732,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1903 117),Z5855,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2743 117),(R (R Z7261 u31 31) u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5227,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1962,(R Z5989 u94 94),Z1962,Z1962⟩,⟨(R u117 Z2784 117),(R Z7304 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3876,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u121 Z1268 121),Z5361,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,(R Z6498 u31 31),Z2196,Z2196⟩,⟨(R u121 Z2934 121),(R (R (R Z7460 u16 16) u31 31) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z543,Z4337,Z543,Z543⟩,⟨Z1418,(R Z5500 u124 124),Z1418,Z1418⟩,⟨(R u78 Z2394 78),(R Z6788 u16 16),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R Z3183 u46 46),(R Z7687 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u65 Z851 65),Z4629,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1764 u106 106),Z5700,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2666,(R (R Z7072 u16 16) u94 94),Z2666,Z2666⟩,⟨Z3428,(R Z7812 u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3758,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R u86 Z1126 86) u94 94),Z5280,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u103 Z2010 103),(R Z6174 u16 16),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2836 117),(R Z7400 u16 16),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4194,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1311,(R Z5405 u124 124),Z1311,Z1311⟩,⟨Z2228,(R (R Z6554 u46 46) u94 94),Z2228,Z2228⟩,⟨(R u57 Z2951 57),(R (R Z7482 u16 16) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4366,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1485,Z5551,Z1485,Z1485⟩,⟨(R u103 Z2444 103),(R Z6900 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3244,(R Z7726 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z917,Z4690,Z917,Z917⟩,⟨Z1818,(R Z5804 u124 124),Z1818,Z1818⟩,⟨Z2698,(R Z7167 u46 46),Z2698,Z2698⟩,⟨Z3540,(R Z7838 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3794,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1165,(R Z5304 u124 124),Z1165,Z1165⟩,⟨Z2030,(R Z6306 u16 16),Z2030,Z2030⟩,⟨Z2893,(R Z7423 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z387,Z4240,Z387,Z387⟩,⟨Z1341,Z5425,Z1341,Z1341⟩,⟨(R u48 (R u42 Z2253 42) 48),Z6618,(R u48 (R u42 Z2253 42) 48),(R u48 (R u42 Z2253 42) 48)⟩,⟨(R u57 Z3011 57),Z7567,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4418,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5575,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6943 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R (R Z3314 u96 96) u112 112),(R (R Z7755 u46 46) u94 94),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z964,Z4713,Z964,Z964⟩,⟨(R u68 Z1859 68),Z5827,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2728 53),Z7215,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3837,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1205 u22 22),Z5325,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u57 Z2095 57),(R Z6362 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2910,(R Z7442 u16 16),Z2910,Z2910⟩⟩,⟨⟨(R Z461 u14 14),Z4282,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1385,Z5476,Z1385,Z1385⟩,⟨Z2323,(R Z6686 u64 64),Z2323,Z2323⟩,⟨(R Z3075 u64 64),(R Z7622 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4512,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1694 65),(R Z5677 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z7021 u64 64),Z2613,Z2613⟩,⟨Z3359,(R (R Z7786 u31 31) u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z1002 68),Z5200,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5859,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2748 117),(R Z7277 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3672,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1012 68),Z5208,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1928,Z5864,Z1928,Z1928⟩,⟨Z2753,(R Z7286 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z186 1),Z3859,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1221 86),Z5334,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u121 Z2128 121),(R Z6410 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2920 57),(R (R Z7448 u16 16) u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z493,(R Z4302 u124 124),Z493,Z493⟩,⟨Z1390,Z5483,Z1390,Z1390⟩,⟨Z2334,(R Z6712 u64 64),Z2334,Z2334⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7642 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u15 Z727 15) u16 16),Z4604,(R (R u15 Z727 15) u16 16),(R (R u15 Z727 15) u16 16)⟩,⟨Z1712,Z5683,Z1712,Z1712⟩,⟨Z2645,(R Z7030 u64 64),Z2645,Z2645⟩,⟨Z3378,(R (R (R Z7793 u31 31) u46 46) u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),Z5233,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,Z6070,Z1968,Z1968⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7364 u31 31),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3881,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1277 121),(R Z5387 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2213,(R Z6529 u64 64),Z2213,Z2213⟩,⟨(R u121 Z2940 121),(R Z7469 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4347,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5506 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u48 (R u15 Z2405 15) 48),(R Z6828 u64 64),(R u48 (R u15 Z2405 15) 48),(R u48 (R u15 Z2405 15) 48)⟩,⟨(R Z3207 u94 94),(R (R Z7693 u46 46) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R Z887 u22 22),Z4644,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1788 u39 39),(R Z5705 u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2673,(R Z7079 u16 16),Z2673,Z2673⟩,⟨Z3488,Z7825,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3763,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1141,Z5287,Z1141,Z1141⟩,⟨(R u103 Z2016 103),Z6206,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2847 117),(R (R Z7407 u16 16) u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4208,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1322,Z5410,Z1322,Z1322⟩,⟨Z2235,(R (R Z6566 u64 64) u94 94),Z2235,Z2235⟩,⟨(R u57 (R u42 Z2956 42) 57),(R (R Z7487 u16 16) u64 64),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨Z599,Z4392,Z599,Z599⟩,⟨(R Z1498 u94 94),Z5557,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R Z6917 u16 16),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64)⟩,⟨Z3256,(R Z7732 u64 64),Z3256,Z3256⟩⟩,⟨⟨Z940,(R Z4698 u124 124),Z940,Z940⟩,⟨(R u4 Z1831 4),Z5809,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2714 u124 124),(R Z7190 u16 16),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3566,(R Z7844 u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3805,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1177,(R Z5310 u124 124),Z1177,Z1177⟩,⟨(R Z2053 u39 39),(R Z6318 u16 16),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2898,(R (R Z7430 u16 16) u46 46),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z415 65),Z4246,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1368,Z5430,Z1368,Z1368⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z6638 u46 46),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨(R u121 Z3036 121),Z7583,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4482,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1617 32),Z5580,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2582,(R Z6981 u64 64),Z2582,Z2582⟩,⟨Z3321,(R (R Z7763 u46 46) u94 94),Z3321,Z3321⟩⟩,⟨⟨Z970,(R Z4721 u124 124),Z970,Z970⟩,⟨Z1865,(R Z5832 u124 124),Z1865,Z1865⟩,⟨(R u53 Z2736 53),(R Z7238 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3679,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1018,Z5216,Z1018,Z1018⟩,⟨(R Z1948 u46 46),Z5868,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2758 53),(R Z7292 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3863,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1239 57),Z5338,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u42 Z2157 42) u46 46),(R Z6453 u94 94),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u57 Z2927 57),(R (R Z7453 u16 16) u31 31),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4306,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1394,Z5487,Z1394,Z1394⟩,⟨Z2344,(R Z6747 u64 64),Z2344,Z2344⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7666 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4610 u124 124),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1735,Z5693,Z1735,Z1735⟩,⟨Z2649,(R Z7036 u64 64),Z2649,Z2649⟩,⟨Z3413,Z7801,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1114 86),Z5252,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1974,Z6114,Z1974,Z1974⟩,⟨(R u53 Z2810 53),(R Z7387 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z295 15),Z3885,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1291,Z5392,Z1291,Z1291⟩,⟨Z2220,(R (R Z6534 u31 31) u94 94),Z2220,Z2220⟩,⟨(R u121 Z2944 121),(R (R Z7475 u16 16) u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4354,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1447,Z5524,Z1447,Z1447⟩,⟨Z2413,(R Z6859 u46 46),Z2413,Z2413⟩,⟨(R Z3232 u64 64),(R (R Z7701 u31 31) u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u86 Z895 86),Z4676,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u103 Z1796 103),Z5791,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2680,(R Z7117 u64 64),Z2680,Z2680⟩,⟨Z3495,(R Z7831 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3778,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1157,Z5291,Z1157,Z1157⟩,⟨(R u103 Z2023 103),(R Z6232 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2880 u64 64),(R (R Z7413 u16 16) u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4224,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1334,Z5414,Z1334,Z1334⟩,⟨Z2239,(R Z6594 u31 31),Z2239,Z2239⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7511 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u78 Z631 78),Z4404,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1507,Z5562,Z1507,Z1507⟩,⟨Z2507,(R Z6935 u16 16),Z2507,Z2507⟩,⟨Z3260,(R (R Z7739 u31 31) u94 94),Z3260,Z3260⟩⟩,⟨⟨Z948,Z4705,Z948,Z948⟩,⟨(R u4 Z1837 4),(R Z5814 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2718 u124 124),(R Z7194 u16 16),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3575,(R Z7849 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3827,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1181,Z5315,Z1181,Z1181⟩,⟨(R u103 Z2062 103),(R (R Z6334 u16 16) u46 46),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2903,(R (R Z7434 u16 16) u94 94),Z2903,Z2903⟩⟩,⟨⟨(R u65 Z424 65),Z4254,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1374,Z5449,Z1374,Z1374⟩,⟨Z2295,Z6666,Z2295,Z2295⟩,⟨(R u121 Z3040 121),(R Z7587 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4498,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R Z5584 u124 124),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64)⟩,⟨Z2601,(R Z6999 u94 94),Z2601,Z2601⟩,⟨Z3339,(R (R Z7768 u64 64) u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z980 4),(R Z4726 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1881 53),(R Z5836 u124 124),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2740 117),(R (R Z7256 u64 64) u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5220,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1952,(R Z5872 u124 124),Z1952,Z1952⟩,⟨(R u117 Z2781 117),(R Z7301 u16 16),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z228,Z3873,Z228,Z228⟩,⟨(R u57 Z1253 57),Z5357,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u42 Z2162 42) u46 46),(R Z6493 u94 94),(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u121 Z2931 121),(R (R (R Z7457 u16 16) u31 31) u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z535,Z4312,Z535,Z535⟩,⟨(R u32 Z1407 32),Z5497,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2382,(R (R Z6783 u16 16) u94 94),Z2382,Z2382⟩,⟨(R Z3180 u64 64),(R Z7681 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4620,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,Z5697,Z1761,Z1761⟩,⟨Z2662,(R Z7068 u16 16),Z2662,Z2662⟩,⟨Z3422,(R Z7808 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3739,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R u86 Z1123 86) u94 94),Z5257,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u103 Z2005 103),Z6138,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2833 117),(R (R Z7394 u46 46) u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u103 Z323 103),Z3966,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1305,Z5396,Z1305,Z1305⟩,⟨Z2224,(R Z6545 u94 94),Z2224,Z2224⟩,⟨(R u57 Z2948 57),(R (R Z7479 u16 16) u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4358 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1471 u31 31),(R Z5529 u124 124),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u103 Z2438 103),(R Z6882 u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R Z3237 u31 31),(R Z7722 u64 64),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z905,(R Z4684 u124 124),Z905,Z905⟩,⟨Z1805,Z5795,Z1805,Z1805⟩,⟨Z2691,(R (R Z7136 u64 64) u94 94),Z2691,Z2691⟩,⟨Z3505,Z7835,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3789,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1162,Z5301,Z1162,Z1162⟩,⟨(R u103 Z2027 103),(R Z6294 u16 16),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2885 u64 64),(R Z7420 u16 16),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),Z4234,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1338,Z5419,Z1338,Z1338⟩,⟨(R u48 (R u42 Z2243 42) 48),Z6606,(R u48 (R u42 Z2243 42) 48),(R u48 (R u42 Z2243 42) 48)⟩,⟨(R u57 Z3002 57),Z7555,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4412 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1592,Z5572,Z1592,Z1592⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6940 u16 16),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R (R Z3311 u112 112) u124 124),(R (R Z7747 u64 64) u94 94),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨Z956,(R Z4710 u124 124),Z956,Z956⟩,⟨(R u68 Z1853 68),Z5824,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),(R Z7199 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3831,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1191 32),Z5322,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2083,(R (R Z6348 u16 16) u64 64),Z2083,Z2083⟩,⟨Z2907,(R Z7439 u16 16),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z431 65),Z4266,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,Z5453,Z1379,Z1379⟩,⟨(R Z2320 u46 46),Z6677,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3072,(R Z7611 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4506,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u1 Z1663 1),Z5674,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,(R Z7006 u31 31),Z2608,Z2608⟩,⟨Z3353,(R Z7782 u31 31),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z989 4),Z5193,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1905 117),Z5856,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2744 117),(R Z7262 u31 31),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1062 117),Z5229,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,Z5998,Z1963,Z1963⟩,⟨(R u117 Z2785 117),(R Z7305 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3877,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u121 Z1270 121),Z5362,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z6502,Z2198,Z2198⟩,⟨(R u121 Z2936 121),(R Z7463 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4339,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1422,Z5502,Z1422,Z1422⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z6789 u16 16) u46 46),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3196,(R (R Z7688 u31 31) u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z854 65),Z4632,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z5701,Z1765,Z1765⟩,⟨Z2667,(R (R Z7073 u16 16) u31 31),Z2667,Z2667⟩,⟨Z3460,(R (R Z7814 u46 46) u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3759,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R u86 Z1127 86) u94 94),Z5281,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u103 Z2011 103),(R Z6193 u94 94),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2843 117),(R (R Z7401 u16 16) u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4196,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1312,Z5406,Z1312,Z1312⟩,⟨Z2230,(R Z6557 u94 94),Z2230,Z2230⟩,⟨(R u57 (R u42 Z2952 42) 57),(R (R Z7483 u16 16) u46 46),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4368,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1487,Z5553,Z1487,Z1487⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6902 u16 16),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3245,(R Z7727 u46 46),Z3245,Z3245⟩⟩,⟨⟨Z924,Z4692,Z924,Z924⟩,⟨(R u4 Z1822 4),Z5805,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2699,(R (R Z7169 u46 46) u64 64),Z2699,Z2699⟩,⟨Z3546,(R (R Z7839 u46 46) u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3799,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1167,Z5306,Z1167,Z1167⟩,⟨(R u48 Z2041 48),(R (R Z6309 u16 16) u94 94),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2894,(R (R Z7424 u16 16) u94 94),Z2894,Z2894⟩⟩,⟨⟨(R u1 Z389 1),(R Z4241 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1349,Z5426,Z1349,Z1349⟩,⟨(R u48 (R u42 Z2254 42) 48),Z6622,(R u48 (R u42 Z2254 42) 48),(R u48 (R u42 Z2254 42) 48)⟩,⟨(R u57 Z3012 57),Z7572,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4420,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1601 u96 96),Z5576,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6944 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R Z7758 u64 64) u94 94),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z966,Z4715,Z966,Z966⟩,⟨(R u68 Z1860 68),Z5828,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2729 53),Z7225,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3840,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1209 86),Z5326,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u121 Z2121 121),Z6370,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2911,(R (R Z7443 u16 16) u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z467 78),Z4290,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1386,Z5477,Z1386,Z1386⟩,⟨Z2325,(R Z6688 u64 64),Z2325,Z2325⟩,⟨(R Z3077 u64 64),(R Z7626 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u15 Z718 15),Z4592,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u65 Z1698 65),Z5678,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z7023 u46 46),Z2623,Z2623⟩,⟨Z3372,(R (R Z7787 u31 31) u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z1004 68),Z5202,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5860 u124 124),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2749 117),(R Z7279 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3674,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1013 68),Z5210,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,Z5865,Z1937,Z1937⟩,⟨(R u53 Z2754 53),(R Z7287 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3860,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1224 86),Z5335,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2131 u106 106),(R Z6414 u31 31),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2921 57),(R (R (R Z7449 u16 16) u46 46) u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4303 u124 124),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1391,Z5484,Z1391,Z1391⟩,⟨Z2336,(R Z6716 u16 16),Z2336,Z2336⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7651 u64 64) u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R (R u15 Z728 15) u16 16) u31 31),Z4606,(R (R (R u15 Z728 15) u16 16) u31 31),(R (R (R u15 Z728 15) u16 16) u31 31)⟩,⟨(R u42 Z1720 42),(R Z5684 u124 124),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2646,(R Z7031 u46 46),Z2646,Z2646⟩,⟨Z3382,(R (R Z7795 u31 31) u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1103 86),Z5234,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1971,(R Z6098 u64 64),Z1971,Z1971⟩,⟨Z2806,(R Z7365 u31 31),Z2806,Z2806⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3882,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u121 Z1279 121),Z5388,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2216,(R Z6530 u64 64),Z2216,Z2216⟩,⟨(R u121 Z2941 121),(R Z7471 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4349,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1444 u124 124),(R Z5507 u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u48 Z2407 48),(R (R Z6847 u64 64) u94 94),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R Z3208 u94 94),(R Z7694 u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z888,Z4646,Z888,Z888⟩,⟨Z1789,(R Z5706 u124 124),Z1789,Z1789⟩,⟨Z2674,(R (R Z7081 u16 16) u64 64),Z2674,Z2674⟩,⟨Z3489,(R Z7826 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3764,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1151 u31 31),Z5288,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u103 Z2018 103),Z6214,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7408 u16 16),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4218,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1328,Z5411,Z1328,Z1328⟩,⟨Z2236,(R (R Z6568 u64 64) u94 94),Z2236,Z2236⟩,⟨(R u121 Z2977 121),(R (R Z7488 u16 16) u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z612 15),Z4398,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1499,Z5558,Z1499,Z1499⟩,⟨(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),(R Z6928 u46 46),(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64)⟩,⟨Z3257,(R (R Z7733 u31 31) u94 94),Z3257,Z3257⟩⟩,⟨⟨Z941,(R Z4700 u124 124),Z941,Z941⟩,⟨(R u4 Z1833 4),(R Z5811 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2715,(R Z7191 u16 16),Z2715,Z2715⟩,⟨Z3568,(R (R Z7845 u46 46) u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3806,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1178,(R Z5311 u124 124),Z1178,Z1178⟩,⟨(R u103 Z2057 103),(R Z6322 u16 16),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2899,(R Z7431 u16 16),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z418 65),Z4248,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1370,Z5445,Z1370,Z1370⟩,⟨(R (R Z2292 u106 106) u124 124),Z6642,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 Z3037 121),(R Z7584 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4484,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 (R (R Z1627 u16 16) u31 31) 32),(R Z5581 u124 124),(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u32 (R (R Z1627 u16 16) u31 31) 32)⟩,⟨Z2584,(R Z6982 u94 94),Z2584,Z2584⟩,⟨Z3331,(R (R (R Z7765 u46 46) u64 64) u94 94),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z973 4),(R Z4722 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,Z5833,Z1871,Z1871⟩,⟨(R u117 Z2737 117),(R Z7244 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,Z5217,Z1023,Z1023⟩,⟨(R Z1949 u46 46),(R Z5869 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2759 53),(R Z7295 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3864,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1242 57),Z5339,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u42 Z2159 42) u46 46),Z6462,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u57 Z2928 57),(R (R Z7454 u16 16) u31 31),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z517,Z4307,Z517,Z517⟩,⟨(R u32 Z1395 32),Z5494,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2345,(R Z6763 u64 64),Z2345,Z2345⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7672 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z811,(R Z4612 u124 124),Z811,Z811⟩,⟨Z1741,Z5694,Z1741,Z1741⟩,⟨Z2659,(R Z7038 u16 16),Z2659,Z2659⟩,⟨Z3415,(R Z7802 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R u86 Z1115 86),Z5254,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1975,Z6126,Z1975,Z1975⟩,⟨(R u53 Z2817 53),Z7389,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z304 u39 39),Z3886,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1299,Z5393,Z1299,Z1299⟩,⟨Z2221,(R Z6537 u94 94),Z2221,Z2221⟩,⟨(R u121 Z2945 121),(R Z7476 u16 16),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4355,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1453,Z5526,Z1453,Z1453⟩,⟨(R u15 Z2414 15),(R Z6868 u64 64),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7704 u31 31) u64 64),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u86 Z897 86),Z4680,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1799,Z5792,Z1799,Z1799⟩,⟨Z2681,(R Z7118 u94 94),Z2681,Z2681⟩,⟨Z3498,(R Z7832 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3780,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1158,Z5298,Z1158,Z1158⟩,⟨(R u103 Z2024 103),(R Z6234 u16 16),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2881 u64 64),(R (R Z7414 u16 16) u31 31),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z4230,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1335 u94 94),(R Z5415 u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2240,(R (R Z6598 u31 31) u64 64),Z2240,Z2240⟩,⟨Z2999,(R Z7518 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z632 78),Z4406,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1513 32),(R Z5563 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6936 u16 16) u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3261,(R (R (R Z7740 u31 31) u64 64) u94 94),Z3261,Z3261⟩⟩,⟨⟨Z950,Z4706,Z950,Z950⟩,⟨(R u4 Z1838 4),(R Z5815 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2721 53),(R Z7196 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3577,(R (R Z7850 u46 46) u64 64),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3828,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1182,Z5318,Z1182,Z1182⟩,⟨(R u103 Z2066 103),(R Z6338 u16 16),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2904,(R (R Z7435 u16 16) u31 31),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z427 65),Z4256,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,Z5450,Z1375,Z1375⟩,⟨(R Z2316 u46 46),(R Z6670 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 Z3041 121),(R Z7595 u94 94),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4500,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R Z5585 u124 124),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64)⟩,⟨Z2602,(R (R Z7000 u64 64) u94 94),Z2602,Z2602⟩,⟨Z3341,(R Z7771 u31 31),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z984 4),(R Z4728 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1888 53),Z5837,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2741 117),(R Z7259 u31 31),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5223,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1954,(R Z5914 u94 94),Z1954,Z1954⟩,⟨(R u117 Z2782 117),(R Z7302 u16 16),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3874,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u57 Z1254 57),Z5359,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2189,(R Z6494 u94 94),Z2189,Z2189⟩,⟨(R u121 Z2932 121),(R (R Z7458 u16 16) u31 31),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4324,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1412 32),Z5498,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u78 Z2383 78),(R (R Z6784 u16 16) u31 31),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7684 u46 46) u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4626,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u106 106),Z5698,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2663,(R Z7070 u16 16),Z2663,Z2663⟩,⟨Z3424,Z7810,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3741,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R u86 Z1124 86) u94 94),Z5277,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u103 Z2007 103),(R Z6154 u46 46),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2834 117),(R Z7396 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3970,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1309,Z5403,Z1309,Z1309⟩,⟨Z2225,(R Z6549 u94 94),Z2225,Z2225⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z7480 u16 16),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4359 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1472,Z5530,Z1472,Z1472⟩,⟨Z2439,(R Z6886 u16 16),Z2439,Z2439⟩,⟨Z3242,(R Z7723 u46 46),Z3242,Z3242⟩⟩,⟨⟨(R u86 Z908 86),Z4686,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u103 Z1808 103),Z5802,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2693,Z7164,Z2693,Z2693⟩,⟨Z3506,(R Z7836 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3792,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1163,Z5302,Z1163,Z1163⟩,⟨(R u103 Z2028 103),(R Z6298 u16 16),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2891,(R Z7421 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z378 68),Z4236,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1339 u94 94),Z5422,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u42 Z2245 42),Z6610,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z3003 57),(R Z7560 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z644,Z4414,Z644,Z644⟩,⟨Z1594,Z5573,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6941 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R Z3312 u96 96) u124 124),(R (R Z7753 u64 64) u94 94),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z958,(R Z4711 u124 124),Z958,Z958⟩,⟨(R u68 Z1854 68),(R Z5825 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2726 53),(R Z7200 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3833,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1200 32),Z5323,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6358,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2908,(R (R Z7440 u16 16) u46 46),Z2908,Z2908⟩⟩,⟨⟨Z436,Z4268,Z436,Z436⟩,⟨Z1381,Z5473,Z1381,Z1381⟩,⟨Z2321,Z6678,Z2321,Z2321⟩,⟨(R Z3073 u64 64),(R Z7619 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4508,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u65 Z1689 65),Z5675,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,(R (R Z7008 u31 31) u64 64),Z2609,Z2609⟩,⟨Z3355,(R (R Z7783 u31 31) u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z990 4),Z5194,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),(R Z5857 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2745 117),(R (R Z7264 u31 31) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3715,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1064 117),Z5230,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1964,(R Z6014 u46 46),Z1964,Z1964⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7306 u16 16) u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3878,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u121 Z1271 121),Z5382,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,Z6513,Z2207,Z2207⟩,⟨(R u121 Z2937 121),(R (R Z7464 u16 16) u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4340,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1423,(R Z5503 u124 124),Z1423,Z1423⟩,⟨Z2401,(R Z6790 u16 16),Z2401,Z2401⟩,⟨Z3198,(R Z7689 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z859,Z4634,Z859,Z859⟩,⟨Z1773,(R Z5702 u124 124),Z1773,Z1773⟩,⟨Z2668,(R Z7076 u16 16),Z2668,Z2668⟩,⟨Z3462,(R Z7817 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3760,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z5282 u124 124),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u103 Z2012 103),(R Z6194 u94 94),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7402 u16 16) u31 31),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4198,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1313,Z5407,Z1313,Z1313⟩,⟨Z2232,(R Z6561 u94 94),Z2232,Z2232⟩,⟨(R u57 Z2953 57),(R (R Z7484 u16 16) u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4376,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1495 u94 94),Z5554,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u48 Z2459 48),Z6904,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3246,(R Z7728 u46 46),Z3246,Z3246⟩⟩,⟨⟨Z930,Z4693,Z930,Z930⟩,⟨(R u4 Z1825 4),Z5806,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2704,(R Z7171 u64 64),Z2704,Z2704⟩,⟨Z3550,(R Z7841 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3800,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1169,(R Z5307 u124 124),Z1169,Z1169⟩,⟨(R u48 Z2044 48),(R (R Z6310 u16 16) u94 94),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2895,(R (R Z7425 u16 16) u31 31),Z2895,Z2895⟩⟩,⟨⟨(R u1 Z392 1),(R Z4242 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u31 31),Z5427,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u48 (R u42 Z2255 42) 48),(R Z6626 u64 64),(R u48 (R u42 Z2255 42) 48),(R u48 (R u42 Z2255 42) 48)⟩,⟨(R u57 Z3013 57),Z7576,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4477,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5577,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2560,(R (R Z6945 u16 16) u64 64),Z2560,Z2560⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R Z7759 u46 46) u94 94),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z967,Z4716,Z967,Z967⟩,⟨(R u68 Z1862 68),(R Z5829 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2731 53),(R Z7226 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3841,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1211 86),Z5328,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u121 Z2123 121),(R Z6386 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),(R (R (R Z7444 u16 16) u31 31) u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4293,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1387,(R Z5478 u124 124),Z1387,Z1387⟩,⟨Z2326,(R Z6690 u46 46),Z2326,Z2326⟩,⟨(R Z3078 u64 64),(R Z7631 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z720 15),Z4598,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u65 Z1700 65),Z5679,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,(R Z7026 u64 64),Z2634,Z2634⟩,⟨Z3373,(R Z7788 u31 31),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z1006 68),Z5204,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1914 117),(R Z5861 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2750 117),(R Z7282 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),Z5213,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1945 u46 46),(R Z5866 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2755 53),(R (R Z7289 u46 46) u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3861,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1233 u96 96),Z5336,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u42 Z2140 42),Z6418,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z2922 57),(R (R Z7450 u16 16) u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4304 u124 124),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1392,(R Z5485 u124 124),Z1392,Z1392⟩,⟨Z2339,Z6740,Z2339,Z2339⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7654 u31 31),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R (R u15 Z729 15) u16 16) u31 31),Z4608,(R (R (R u15 Z729 15) u16 16) u31 31),(R (R (R u15 Z729 15) u16 16) u31 31)⟩,⟨(R u42 Z1726 42),Z5685,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2647,(R (R Z7033 u46 46) u64 64),Z2647,Z2647⟩,⟨Z3384,(R (R Z7796 u31 31) u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1105 86),Z5249,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1972,(R Z6100 u64 64),Z1972,Z1972⟩,⟨(R u53 Z2807 53),(R Z7367 u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z281,Z3883,Z281,Z281⟩,⟨(R u121 Z1280 121),Z5389,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,(R Z6531 u64 64),Z2217,Z2217⟩,⟨(R u121 Z2942 121),(R (R Z7473 u16 16) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4352,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5508,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u48 (R u15 Z2408 15) 48),(R (R Z6852 u31 31) u46 46),(R u48 (R u15 Z2408 15) 48),(R u48 (R u15 Z2408 15) 48)⟩,⟨(R Z3209 u94 94),(R (R Z7696 u64 64) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u86 Z891 86),Z4648,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R Z1790 u39 39),Z5707,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2675,Z7087,Z2675,Z2675⟩,⟨Z3491,(R Z7827 u46 46),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3775,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1153 u31 31),(R Z5289 u124 124),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u103 Z2020 103),Z6222,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2859,(R (R Z7410 u16 16) u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z365 68),Z4220,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1329,(R Z5412 u124 124),Z1329,Z1329⟩,⟨Z2237,(R Z6570 u31 31),Z2237,Z2237⟩,⟨(R u121 Z2979 121),Z7490,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z614 15),Z4400,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u32 Z1501 32),Z5560,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R u48 (R Z2479 u16 16) 48) u64 64),(R Z6933 u16 16),(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64)⟩,⟨Z3258,(R (R Z7735 u31 31) u94 94),Z3258,Z3258⟩⟩,⟨⟨Z942,Z4701,Z942,Z942⟩,⟨(R u4 Z1834 4),Z5812,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2716 u124 124),(R (R Z7192 u16 16) u94 94),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3570,(R Z7847 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3823,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1179,Z5312,Z1179,Z1179⟩,⟨(R u103 Z2059 103),(R Z6326 u16 16),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2901,(R Z7432 u16 16),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z421 65),Z4250,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,Z5446,Z1372,Z1372⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6650 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R u121 Z3038 121),Z7585,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4493,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5582,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2585,(R Z6988 u46 46),Z2585,Z2585⟩,⟨Z3333,(R Z7766 u94 94),Z3333,Z3333⟩⟩,⟨⟨(R u4 Z976 4),(R Z4723 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1877 53),Z5834,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2738 117),(R Z7247 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1038 53),Z5218,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1950 u46 46),(R Z5870 u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2761 53),(R Z7296 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3866,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1248 57),Z5354,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u42 Z2160 42),(R Z6478 u46 46),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 Z2929 57),(R (R Z7455 u16 16) u31 31),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z522,Z4308,Z522,Z522⟩,⟨Z1398,Z5495,Z1398,Z1398⟩,⟨Z2346,(R Z6770 u31 31),Z2346,Z2346⟩,⟨Z3158,(R Z7677 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u1 Z814 1),Z4614,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,(R Z5695 u124 124),Z1744,Z1744⟩,⟨Z2660,(R Z7052 u64 64),Z2660,Z2660⟩,⟨Z3417,Z7803,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3737,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1118 86),(R Z5255 u124 124),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1976,(R Z6129 u94 94),Z1976,Z1976⟩,⟨(R u53 Z2819 53),(R Z7391 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z310,Z3911,Z310,Z310⟩,⟨Z1300,(R Z5394 u124 124),Z1300,Z1300⟩,⟨Z2222,(R Z6538 u94 94),Z2222,Z2222⟩,⟨Z2946,(R Z7477 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z577 68),Z4356,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1469 u31 31),Z5527,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u15 Z2417 15),(R Z6877 u64 64),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7708 u46 46),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u86 Z901 86),(R Z4682 u124 124),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u103 Z1802 103),(R Z5793 u124 124),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2689,(R Z7124 u46 46),Z2689,Z2689⟩,⟨Z3500,(R Z7833 u46 46),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3782,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1160,Z5299,Z1160,Z1160⟩,⟨(R u103 Z2025 103),(R Z6253 u94 94),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2883 u64 64),(R Z7417 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4232,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1336 u94 94),(R Z5416 u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2241,(R (R Z6600 u31 31) u64 64),Z2241,Z2241⟩,⟨(R u57 Z3000 57),(R Z7521 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4408,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1525 u14 14) u22 22),Z5564,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6937 u16 16) u31 31),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3263,(R (R Z7744 u46 46) u94 94),Z3263,Z3263⟩⟩,⟨⟨Z952,Z4708,Z952,Z952⟩,⟨(R u68 Z1848 68),Z5816,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2722 53),(R Z7197 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3579,(R Z7852 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3829,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 Z1187 32),Z5319,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2068,(R Z6342 u16 16),Z2068,Z2068⟩,⟨Z2905,(R Z7436 u16 16),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z428 65),Z4258,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1376,(R Z5451 u124 124),Z1376,Z1376⟩,⟨(R Z2318 u46 46),(R Z6672 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3061,(R (R Z7596 u64 64) u94 94),Z3061,Z3061⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4502 u124 124),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z5586,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2606,(R Z7003 u31 31),Z2606,Z2606⟩,⟨Z3351,(R (R Z7772 u31 31) u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z986 4),Z4730,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5854 u124 124),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2742 117),(R Z7260 u31 31),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5226,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1961,(R Z5970 u16 16),Z1961,Z1961⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7303 u16 16) u46 46),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3875,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1265 121),(R Z5360 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2194,(R Z6497 u31 31),Z2194,Z2194⟩,⟨(R u121 Z2933 121),(R (R Z7459 u16 16) u31 31),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4335,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1413 32),Z5499,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u78 Z2384 78),(R Z6787 u16 16),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7686 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4628,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1763 u106 106),(R Z5699 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2665,(R Z7071 u16 16),Z2665,Z2665⟩,⟨Z3427,(R Z7811 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3756,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1125 86),Z5279,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u103 Z2008 103),(R Z6166 u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7399 u16 16),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z334,Z4190,Z334,Z334⟩,⟨Z1310,Z5404,Z1310,Z1310⟩,⟨Z2226,(R (R Z6553 u46 46) u94 94),Z2226,Z2226⟩,⟨(R u57 Z2950 57),(R Z7481 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4360 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1473 u31 31),Z5531,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u103 Z2441 103),Z6898,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3243,Z7724,Z3243,Z3243⟩⟩,⟨⟨Z914,Z4688,Z914,Z914⟩,⟨Z1815,Z5803,Z1815,Z1815⟩,⟨Z2695,(R Z7166 u64 64),Z2695,Z2695⟩,⟨Z3536,(R Z7837 u46 46),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3793,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1164,Z5303,Z1164,Z1164⟩,⟨(R u103 Z2029 103),(R Z6302 u16 16),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2892,(R (R Z7422 u16 16) u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z379 68),Z4238,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1340 u94 94),Z5423,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u48 Z2248 48),(R Z6614 u46 46),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u57 Z3010 57),(R Z7562 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z645,Z4416,Z645,Z645⟩,⟨Z1597,(R Z5574 u124 124),Z1597,Z1597⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6942 u16 16) u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7754 u94 94),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z961,(R Z4712 u124 124),Z961,Z961⟩,⟨(R u68 Z1857 68),Z5826,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2727 53),(R (R Z7201 u16 16) u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3835,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1202 32),(R Z5324 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6361 u94 94),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2909,(R Z7441 u16 16),Z2909,Z2909⟩⟩,⟨⟨Z440,Z4278,Z440,Z440⟩,⟨Z1384,Z5475,Z1384,Z1384⟩,⟨Z2322,(R Z6685 u64 64),Z2322,Z2322⟩,⟨(R Z3074 u64 64),Z7621,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4510,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u65 Z1692 65),Z5676,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R Z7015 u64 64),Z2611,Z2611⟩,⟨Z3357,(R Z7785 u31 31),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z999 68),Z5196,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5858,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2747 117),(R Z7274 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),Z5231,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1965,(R Z6042 u16 16),Z1965,Z1965⟩,⟨(R u117 Z2787 117),(R Z7342 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3879,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1274 121),Z5384,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2210,(R Z6517 u46 46),Z2210,Z2210⟩,⟨(R u121 Z2938 121),(R Z7465 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z546,Z4345,Z546,Z546⟩,⟨(R Z1441 u96 96),Z5504,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u48 Z2402 48),(R (R Z6792 u16 16) u64 64),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3205,(R Z7691 u94 94),Z3205,Z3205⟩⟩,⟨⟨Z864,Z4636,Z864,Z864⟩,⟨Z1779,Z5703,Z1779,Z1779⟩,⟨Z2670,(R Z7077 u16 16),Z2670,Z2670⟩,⟨Z3465,(R Z7819 u46 46),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3761,Z88,Z88⟩,⟨Z1129,Z5283,Z1129,Z1129⟩,⟨(R u103 Z2013 103),(R Z6198 u31 31),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2845 117),(R Z7405 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4200,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1316,Z5408,Z1316,Z1316⟩,⟨Z2233,(R Z6562 u94 94),Z2233,Z2233⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R (R Z7485 u16 16) u46 46) u64 64),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4386,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1496 u94 94),Z5555,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R Z6913 u46 46),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3247,(R (R Z7729 u46 46) u64 64),Z3247,Z3247⟩⟩,⟨⟨Z935,Z4696,Z935,Z935⟩,⟨(R u4 Z1827 4),Z5807,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2705,(R Z7173 u16 16),Z2705,Z2705⟩,⟨Z3563,(R Z7842 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3801,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1172,Z5308,Z1172,Z1172⟩,⟨(R u48 Z2045 48),(R (R Z6314 u16 16) u31 31),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2896,(R Z7428 u16 16),Z2896,Z2896⟩⟩,⟨⟨(R u1 Z398 1),(R Z4243 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u31 31),(R Z5428 u124 124),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z6633,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨(R u57 Z3014 57),(R Z7577 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4479,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5578 u124 124),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2576,(R Z6958 u64 64),Z2576,Z2576⟩,⟨Z3317,(R Z7760 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z968,Z4718,Z968,Z968⟩,⟨(R u68 Z1863 68),Z5830,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2732 53),Z7236,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3854,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1212 86),Z5331,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u121 Z2125 121),(R Z6398 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2917 57),(R (R Z7445 u16 16) u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4294,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1388,Z5479,Z1388,Z1388⟩,⟨Z2328,(R Z6694 u46 46),Z2328,Z2328⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7632 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4600,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u65 Z1703 65),Z5681,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,Z7028,Z2635,Z2635⟩,⟨Z3375,(R (R Z7790 u31 31) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5205 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1917 117),Z5862,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2751 117),(R Z7283 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40888 ok40888)
