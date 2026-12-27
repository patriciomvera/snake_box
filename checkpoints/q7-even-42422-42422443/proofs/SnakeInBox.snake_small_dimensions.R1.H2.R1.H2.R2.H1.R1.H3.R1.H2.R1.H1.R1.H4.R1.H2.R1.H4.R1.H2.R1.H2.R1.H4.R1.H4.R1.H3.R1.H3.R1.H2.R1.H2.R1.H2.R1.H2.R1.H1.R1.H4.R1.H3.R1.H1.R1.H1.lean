import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s30760 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 2751782949) (lf 8412553067204515938358) (lf 2751782949) (lf 2751782949)) (node (lf 14698504331) (lf 1130506872374657072) (lf 14698504331) (lf 14698504331)) (node (lf 958547) (lf 7674728324857902694426) (lf 958547) (lf 958547))) (node (node (lf 7379454317793767374980) (lf 1135009369000722437) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7583703057) (lf 8486529196882861523002) (lf 7583703057) (lf 7583703057)) (node (lf 51133264076869) (lf 17180680286) (lf 51133264076869) (lf 51133264076869)) (node (lf 14020088513050675347548) (lf 1044936279760633894) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 46732801122323) (lf 1035953267547095140) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968320663) (lf 1026938370301657174) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523604055) (lf 792711606051405838) (lf 8523604055) (lf 8523604055)) (node (lf 3309861) (lf 140751448506448) (lf 3309861) (lf 3309861))) (node (node (lf 103364831690900) (lf 8412697177994545545262) (lf 103364831690900) (lf 103364831690900)) (node (lf 14161600707) (lf 140754333843470) (lf 14161600707) (lf 14161600707)) (node (lf 128108407095464) (lf 7674566193072293806102) (lf 128108407095464) (lf 128108407095464)) (lf 3178841))) (node (node (node (lf 1335435) (lf 1144009971790233646) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1135007169977679926) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697860) (lf 17181376611) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1859795) (lf 792721501521838112) (lf 1859795) (lf 1859795))) (node (node (lf 9887797105876965343236) (lf 1035940073407561804) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550840499) (lf 1144026463994544204) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038389123694614) (lf 1153011673955860492) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1720444884832141422) (lf 7231970450385677025328) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 819738705199775878) (lf 138547391594608) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11585104750433446281258) (lf 1135026961187209306) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1892579) (lf 140747018584078) (lf 1892579) (lf 1892579)) (node (lf 3391797) (lf 1153040264479834172) (lf 3391797) (lf 3391797))) (node (node (lf 1288081172219478030) (lf 8043600170231632674868) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 1630279) (lf 1022407285433204758) (lf 1630279) (lf 1630279)) (node (lf 1941707) (lf 104465953898518) (lf 1941707) (lf 1941707)) (lf 3375461))) (node (node (node (lf 188423) (lf 1144013269854748677) (lf 188423) (lf 188423)) (node (lf 4093943821) (lf 1035927977370370102) (lf 4093943821) (lf 4093943821)) (node (lf 130855441318030) (lf 124807724646468) (lf 130855441318030) (lf 130855441318030)) (node (lf 16980549813) (lf 8560172043696106668064) (lf 16980549813) (lf 16980549813))) (node (node (lf 5435957261) (lf 126452763508820) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740181) (lf 1035940071998275660) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401673) (lf 140750240186380) (lf 5973401673) (lf 5973401673)) (node (lf 3227907) (lf 1153029268558086192) (lf 3227907) (lf 3227907))) (node (node (lf 10805780629) (lf 9371756733043346669614) (lf 10805780629) (lf 10805780629)) (node (lf 499771) (lf 1022399588180606988) (lf 499771) (lf 499771)) (node (lf 1892455) (lf 7231916391796985692180) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 972885277960503364) (lf 3408193) (lf 3408193))) (node (node (lf 6778331173) (lf 8412634130898297126964) (lf 6778331173) (lf 6778331173)) (node (lf 4899528773) (lf 124807321698330) (lf 4899528773) (lf 4899528773)) (node (lf 925805) (lf 1153035863883120662) (lf 925805) (lf 925805)) (lf 3285391))) (node (node (node (lf 598057) (lf 1144014369836744758) (lf 598057) (lf 598057)) (node (lf 105015105904783) (lf 1026922976333430842) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107603027) (lf 1044959921408114758) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 1153018272636338212) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 1135024762768031830) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 1144034160575987796) (lf 1499191) (lf 1499191)) (node (lf 137453652033738) (lf 1153003977508569102) (lf 137453652033738) (lf 137453652033738)) (node (lf 3260685) (lf 972880885953790012) (lf 3260685) (lf 3260685))) (node (node (lf 14698111115) (lf 8412634127599762243630) (lf 14698111115) (lf 14698111115)) (node (lf 140200551866543) (lf 1022398488803180558) (lf 140200551866543) (lf 140200551866543)) (node (lf 7047274597) (lf 81370169442324) (lf 7047274597) (lf 7047274597)) (node (lf 3375437) (lf 118753564786776) (lf 3375437) (lf 3375437))) (node (node (lf 56628540203047) (lf 981883682330198068) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012101) (lf 124805307940896) (lf 15638012101) (lf 15638012101)) (node (lf 7449927727) (lf 7674638252865355120666) (lf 7449927727) (lf 7449927727)) (lf 3449251)))) (node (node (node (node (lf 548875) (lf 837765197128482862) (lf 548875) (lf 548875)) (node (lf 7046766629) (lf 9371783759039157452854) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140421) (lf 1022435874480783408) (lf 51132727140421) (lf 51132727140421)) (node (lf 974899) (lf 1153035864151556122) (lf 974899) (lf 974899))) (node (node (lf 1812062219) (lf 1144016568389681157) (lf 1812062219) (lf 1812062219)) (node (lf 11879694480) (lf 1035930176393625658) (lf 11879694480) (lf 11879694480)) (node (lf 51132995510293) (lf 1152999579327774732) (lf 51132995510293) (lf 51132995510293)) (node (lf 114852565098911132447113276) (lf 104464745480230) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 83418980840614172431630340) (lf 125353386180708) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076626847213796245654) (lf 9298194958719975735382) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17248690337) (lf 101164599967758) (lf 17248690337) (lf 17248690337)) (node (lf 3309863) (lf 127555697705052) (lf 3309863) (lf 3309863))) (node (node (lf 2214813719) (lf 9371927869829187059758) (lf 2214813719) (lf 2214813719)) (node (lf 55531042086981) (lf 1022408384810631188) (lf 55531042086981) (lf 55531042086981)) (node (lf 893003) (lf 1153009475603660822) (lf 893003) (lf 893003)) (lf 3359067))) (node (node (node (lf 1597603) (lf 837768495663366196) (lf 1597603) (lf 1597603)) (node (lf 3959808043) (lf 963870383332311094) (lf 3959808043) (lf 3959808043)) (node (lf 1062962225558880396) (lf 1022424880169648188) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007157) (lf 104465953980448) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 1135019264605519879) (lf 1171471) (lf 1171471)) (node (lf 12282388643) (lf 963882477960216652) (lf 12282388643) (lf 12282388643)) (node (lf 119311441649815) (lf 7674638245168773726220) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358953199) (lf 846773493143404592) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 963870385950048390) (lf 139646903238768) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11585104749883086422042) (lf 9298194966416557129828) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 57731139018789) (lf 1153003977911222292) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359031) (lf 140750105591868) (lf 3359031) (lf 3359031))) (node (node (lf 1319065) (lf 9371765743541136310324) (lf 1319065) (lf 1319065)) (node (lf 12027736542807803314182) (lf 1022424877619511318) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1958091) (lf 101165136838678) (lf 1958091) (lf 1958091)) (lf 3506533))) (node (node (node (lf 1237127) (lf 837769595174993974) (lf 1237127) (lf 1237127)) (node (lf 11068532865973654683660) (lf 1144014369366868022) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 1513254010118275088) (lf 1022425980218163268) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 974935) (lf 8560226086891635212320) (lf 974935) (lf 974935))) (node (node (lf 9731956877) (lf 9060614228) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 1144026463994773580) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691760790363645214744) (lf 1153035863212032012) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3514795) (lf 1153035865627951152) (lf 3514795) (lf 3514795))) (node (node (lf 14563942553) (lf 819750797209681966) (lf 14563942553) (lf 14563942553)) (node (lf 8389107771) (lf 1022408384273760268) (lf 8389107771) (lf 8389107771)) (node (lf 108203214782563847118798886) (lf 104465953882132) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 140750642446404) (lf 3547567) (lf 3547567))) (node (node (lf 99517145063587) (lf 9371864822732938641460) (lf 99517145063587) (lf 99517145063587)) (node (lf 5436416069) (lf 1044959918455324698) (lf 5436416069) (lf 5436416069)) (node (lf 8389501005) (lf 140747555438614) (lf 8389501005) (lf 8389501005)) (lf 3457393))) (node (node (node (lf 1384583) (lf 918836587625283642) (lf 1384583) (lf 1384583)) (node (lf 8781442908838841073806) (lf 1144016568389894202) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698602707) (lf 1044959922079203408) (lf 14698602707) (lf 14698602707)) (node (lf 206716105818216) (lf 140749837729828) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 3422773267) (lf 1144031962157006934) (lf 3422773267) (lf 3422773267)) (node (lf 1396180759362191382) (lf 1144039658134208596) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1126020317460381850) (lf 1153006176531857422) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195157) (lf 118760007991384) (lf 3195157) (lf 3195157))) (node (node (lf 10805797013) (lf 963865983540953134) (lf 10805797013) (lf 10805797013)) (node (lf 139650796044462) (lf 1022407284896333838) (lf 139650796044462) (lf 139650796044462)) (node (lf 7584161893) (lf 5903651740395191353366) (lf 7584161893) (lf 7584161893)) (node (lf 3178833) (lf 17180639324) (lf 3178833) (lf 3178833))) (node (node (lf 88859811120685952419553286) (lf 1026919678603984948) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 1022424878559035428) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 8560081968405024210970) (lf 16040911023) (lf 16040911023)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 1026916381478387758) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 8412634131997808754742) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114947140) (lf 124806381682736) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023669) (lf 1153049058291286042) (lf 2023669) (lf 2023669))) (node (node (lf 13624254603) (lf 112155823800327) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 1144016568390123578) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 7231790286609372577804) (lf 1761367) (lf 1761367)) (node (lf 139104664527037) (lf 104465954111536) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 810731505810817156) (lf 1144039658604183652) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107974297) (lf 9372081014206750490710) (lf 101717107974297) (lf 101717107974297)) (node (lf 17181573280) (lf 1153024868229808142) (lf 17181573280) (lf 17181573280)) (node (lf 3440941) (lf 104466221875260) (lf 3440941) (lf 3440941))) (node (node (lf 6375612439) (lf 9371972905825460846638) (lf 6375612439) (lf 6375612439)) (node (lf 97926681115943860034904068) (lf 1022425976996937748) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 909355) (lf 6936768487716607623190) (lf 909355) (lf 909355)) (lf 3490139))) (node (node (node (lf 172037) (lf 981883683739484212) (lf 172037) (lf 172037)) (node (lf 12550758563) (lf 8486484158687564480566) (lf 12550758563) (lf 12550758563)) (node (lf 16040730823) (lf 972880880249536572) (lf 16040730823) (lf 16040730823)) (node (lf 958517) (lf 140749837697056) (lf 958517) (lf 958517))) (node (node (lf 783705509597364358) (lf 1144026463994478599) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1482805) (lf 8486484170782192386124) (lf 1482805) (lf 1482805)) (node (lf 1108004270019068102) (lf 8560081960708442816524) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445881521099734106302) (lf 972881984928546864) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 5972893719) (lf 1144052852743716988) (lf 5972893719) (lf 5972893719)) (node (lf 105015911211163) (lf 9372081021903331885156) (lf 105015911211163) (lf 105015911211163)) (node (lf 130307766132933) (lf 6493974571253223391252) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359035) (lf 140751985426520) (lf 3359035) (lf 3359035))) (node (node (lf 3422871587) (lf 8043618184630142189620) (lf 3422871587) (lf 3422871587)) (node (lf 15503794375) (lf 124804636835862) (lf 15503794375) (lf 15503794375)) (node (lf 2056395) (lf 1153024868766679062) (lf 2056395) (lf 2056395)) (lf 3424615))) (node (node (node (lf 335879) (lf 100064484294710) (lf 335879) (lf 335879)) (node (lf 11142328842871013457934) (lf 8043699252721969889338) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12396716465226405969936) (lf 124807723860036) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523800631) (lf 140748226527264) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715085) (lf 139647037456468) (lf 10805715085) (lf 10805715085)) (node (lf 134702859460773) (lf 1035945568885194836) (lf 134702859460773) (lf 134702859460773)) (node (lf 1794139) (lf 1153002877996924942) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 96763332231216) (lf 3211529) (lf 3211529))) (node (node (lf 3959644171) (lf 8043618181331607306286) (lf 3959644171) (lf 3959644171)) (node (lf 8389107765) (lf 1022424876948422668) (lf 8389107765) (lf 8389107765)) (node (lf 128108608413863) (lf 101165002637332) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260741) (lf 108857960136774) (lf 3260741) (lf 3260741))) (node (node (lf 1026913085091496068) (lf 98963563380788) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047094345) (lf 846764697520144416) (lf 7047094345) (lf 7047094345)) (node (lf 15906676941) (lf 6493974574551758274586) (lf 15906676941) (lf 15906676941)) (lf 3391859))) (node (node (node (lf 1384581) (lf 963872583899070522) (lf 1384581) (lf 1384581)) (node (lf 401455) (lf 963872582355566650) (lf 401455) (lf 401455)) (node (lf 14698569875) (lf 1044959922616074328) (lf 14698569875) (lf 14698569875)) (node (lf 1040507) (lf 882795693226885156) (lf 1040507) (lf 1040507))) (node (node (lf 14161191059) (lf 1035947767908483079) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 138546787516500) (lf 105015777091735) (lf 105015777091735)) (node (lf 68725718556749) (lf 720654011879129102) (lf 68725718556749) (lf 68725718556749)) (node (lf 3162391) (lf 17181425848) (lf 3162391) (lf 3162391))) (node (node (lf 12684845205) (lf 95665028497454) (lf 12684845205) (lf 12684845205)) (node (lf 21475328032) (lf 1022424877082640398) (lf 21475328032) (lf 21475328032)) (node (lf 7584161865) (lf 7674539171474529533974) (lf 7584161865) (lf 7584161865)) (lf 3342673)) (node (node (lf 127005338427555) (lf 9371981916323250487348) (lf 127005338427555) (lf 127005338427555)) (node (lf 1679563) (lf 1022413883576811558) (lf 1679563) (lf 1679563)) (node (lf 62129856913489) (lf 101165405290522) (lf 62129856913489) (lf 62129856913489)) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 95666572230702) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 981884780365381686) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323589) (lf 103366441852988) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007219) (lf 855780696961450016) (lf 2007219) (lf 2007219))) (node (node (lf 11476885643) (lf 981896878013235276) (lf 11476885643) (lf 11476885643)) (node (lf 3959873587) (lf 1026932871938080844) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 1153009474932572172) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153060609606910140) (lf 101166881685552) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5838921751) (lf 1144040757645852677) (lf 5838921751) (lf 5838921751)) (node (lf 833265998702641304) (lf 9371972930014716657754) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 843875) (lf 1153035863346249742) (lf 843875) (lf 843875)) (node (lf 3408175) (lf 1153030368875036732) (lf 3408175) (lf 3408175))) (node (node (lf 6375563279) (lf 1135002771931398190) (lf 6375563279) (lf 6375563279)) (node (lf 8412634141899923931268) (lf 124804502634516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288176133264657432618) (lf 792716003963699222) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3293533))) (node (node (node (lf 1220741) (lf 98964972896308) (lf 1220741) (lf 1220741)) (node (lf 2885984269) (lf 8486529194683838267446) (lf 2885984269) (lf 2885984269)) (node (lf 114362766901390) (lf 124807186989116) (lf 114362766901390) (lf 114362766901390)) (node (lf 7852564565) (lf 104464342827040) (lf 7852564565) (lf 7852564565))) (node (node (lf 3288473615) (lf 119855693643860) (lf 3288473615) (lf 3288473615)) (node (lf 11363716799950764785684) (lf 8486529206778466173004) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1108004270018969750) (lf 140749837533196) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17249067261) (lf 7674728336952530599984) (lf 17249067261) (lf 17249067261))) (node (node (lf 10268893333) (lf 810743596075876398) (lf 10268893333) (lf 10268893333)) (node (lf 9224218816401005428890) (lf 1144052852273938544) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003074085041039229124) (lf 828752501322055700) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3506491) (lf 8560181070686570725444) (lf 3506491) (lf 3506491))) (node (node (lf 12013838499) (lf 9297996781644673400884) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 792718203456716826) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941613) (lf 8560172038198548529174) (lf 1941613) (lf 1941613)) (lf 3359083))) (node (node (node (lf 335889) (lf 100064484524086) (lf 335889) (lf 335889)) (node (lf 97318524477583) (lf 9298077849736501100602) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432137) (lf 1022431477910601798) (lf 14027432137) (lf 14027432137)) (node (lf 17114783975) (lf 6936768495413189017636) (lf 17114783975) (lf 17114783975))) (node (node (lf 14027071633) (lf 1026938371710943318) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759956) (lf 1026940568519524436) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 104576584825608357357961290) (lf 828744804337893390) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326217) (lf 140749300285488) (lf 3326217) (lf 3326217))) (node (node (lf 50031738707979) (lf 9297996778346138517550) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091061) (lf 124803965747212) (lf 16980091061) (lf 16980091061)) (node (lf 9076843046387410583718) (lf 882786897133862932) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227975) (lf 114355518275664) (lf 3227975) (lf 3227975))) (node (node (lf 1368103) (lf 963869283820683316) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 1022425977802244128) (lf 14564270279) (lf 14564270279)) (node (lf 7584211047) (lf 1153009475872096282) (lf 7584211047) (lf 7584211047)) (lf 3252619))) (node (node (node (lf 1646737) (lf 1026922978682372154) (lf 1646737) (lf 1646737)) (node (lf 401449) (lf 8486484160886587736122) (lf 401449) (lf 401449)) (node (lf 48933972369429) (lf 17180680284) (lf 48933972369429) (lf 48933972369429)) (node (lf 2089211) (lf 6936768496512700645414) (lf 2089211) (lf 2089211))) (node (node (lf 12013756563) (lf 1135026961791287386) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 981902374027870294) (lf 135802102669463) (lf 135802102669463)) (node (lf 1567320846287667276) (lf 1153012773601722382) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 3522847) (lf 972886383511928902) (lf 3522847) (lf 3522847))) (node (node (lf 12684894349) (lf 8412679163596036030510) (lf 12684894349) (lf 12684894349)) (node (lf 4765294659) (lf 124804099964942) (lf 4765294659) (lf 4765294659)) (node (lf 128108541542568) (lf 6493974572352735019030) (lf 128108541542568) (lf 128108541542568)) (lf 3490133)) (node (node (lf 8486285992611741450374) (lf 7527109351664846848054) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663171) (lf 124805710577702) (lf 1663171) (lf 1663171)) (node (lf 13577312605488510795824) (lf 882809990904578074) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3359103))))) (node (node (node (node (node (lf 155655) (lf 3506559) (lf 155655) (lf 155655)) (node (lf 3288670247) (lf 8486340043499488362550) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 1022424879364341808) (lf 1679437) (lf 1679437)) (node (lf 958515) (lf 1153029267081691162) (lf 958515) (lf 958515))) (node (node (lf 1006739467) (lf 1135009369605242938) (lf 1006739467) (lf 1006739467)) (node (lf 7583703057) (lf 1026922977138868282) (lf 7583703057) (lf 7583703057)) (node (lf 64327672078421) (lf 17181728862) (lf 64327672078421) (lf 64327672078421)) (node (lf 14020088513050675347516) (lf 140749837746214) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 46732801155093) (lf 1035953267681312868) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 9298185951520720978006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248755921) (lf 1153018271159943182) (lf 17248755921) (lf 17248755921)) (node (lf 3162407) (lf 118759604584536) (lf 3162407) (lf 3162407))) (node (node (lf 103364831690892) (lf 8486484154289517969454) (lf 103364831690892) (lf 103364831690892)) (node (lf 1613893) (lf 1022399588717477908) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 720658409925640214) (lf 909421) (lf 909421)) (lf 3211609))) (node (node (node (lf 1597579) (lf 1144009971319816199) (lf 1597579) (lf 1597579)) (node (lf 385067) (lf 1144014369366638646) (lf 385067) (lf 385067)) (node (lf 936861435992506508) (lf 17181376635) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859763) (lf 792721501656055840) (lf 1859763) (lf 1859763))) (node (node (lf 13758472331) (lf 112159246647372) (lf 13758472331) (lf 13758472331)) (node (lf 12148170915) (lf 8043744298613848326220) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 828759097855049740) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720444884832141406) (lf 7305757426680649449520) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 963853893275631750) (lf 138546787516423) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11585104750433446281242) (lf 1144034160576168026) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1859779) (lf 1153049057485979662) (lf 1859779) (lf 1859779)) (node (lf 3424565) (lf 103360401997884) (lf 3424565) (lf 3424565))) (node (node (lf 1318945) (lf 8412535051706494795828) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 1022413882503069718) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941675) (lf 882806692101259286) (lf 1941675) (lf 1941675)) (lf 3391845))) (node (node (node (lf 319495) (lf 1144013270325116980) (lf 319495) (lf 319495)) (node (lf 11068532865974057386020) (lf 9298194941127789690934) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 1712209) (lf 124808529952848) (lf 1712209) (lf 1712209)) (node (lf 16443547829) (lf 8560181050895361425440) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288604689) (lf 126452897726548) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447589) (lf 9298194953222417596492) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401625) (lf 882782499087351820) (lf 5973401625) (lf 5973401625)) (node (lf 3326211) (lf 7969885249331675054128) (lf 3326211) (lf 3326211))) (node (node (lf 12416393365) (lf 6863008546213539004462) (lf 12416393365) (lf 12416393365)) (node (lf 8389107771) (lf 1022401787203895308) (lf 8389107771) (lf 8389107771)) (node (lf 65427989127207) (lf 792714904452071444) (lf 65427989127207) (lf 65427989127207)) (node (lf 3440961) (lf 8560262135479863541828) (lf 3440961) (lf 3440961))) (node (node (lf 55528894308389) (lf 8486421107193269551156) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416071) (lf 1022424877887946778) (lf 5436416071) (lf 5436416071)) (node (lf 8389501029) (lf 972859989058846742) (lf 8389501029) (lf 8389501029)) (lf 3375473))) (node (node (node (lf 79791760605869320014184452) (lf 918836583665713157) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015105872015) (lf 1035930175722389562) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107619411) (lf 1022435876628267088) (lf 6107619411) (lf 6107619411)) (node (lf 16577650871) (lf 846777896021753892) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422724115) (lf 1135024762902249558) (lf 3422724115) (lf 3422724115)) (node (lf 30239992635415) (lf 1035953265466703956) (lf 30239992635415) (lf 30239992635415)) (node (lf 137453652033690) (lf 5903651735997144842254) (lf 137453652033690) (lf 137453652033690)) (node (lf 3326221) (lf 103366441795644) (lf 3326221) (lf 3326221))) (node (node (lf 14698373275) (lf 918829989012013102) (lf 14698373275) (lf 14698373275)) (node (lf 140200551833775) (lf 1022399588314824718) (lf 140200551833775) (lf 140200551833775)) (node (lf 7584161895) (lf 140747421220884) (lf 7584161895) (lf 7584161895)) (node (lf 3440973) (lf 140751984623704) (lf 3440973) (lf 3440973))) (node (node (lf 88858040197222780681601030) (lf 9298140896832749518900) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564335817) (lf 1044959918857977888) (lf 14564335817) (lf 14564335817)) (node (lf 8523735087) (lf 7969786158045244817434) (lf 8523735087) (lf 8523735087)) (lf 3473785)))) (node (node (node (node (lf 548899) (lf 837765197262700590) (lf 548899) (lf 548899)) (node (lf 7046832169) (lf 918834385179476022) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 96763667775536) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 140747823874074) (lf 811059) (lf 811059))) (node (node (lf 9597722763) (lf 1144016568860000314) (lf 9597722763) (lf 9597722763)) (node (lf 97318457376912) (lf 9298194943326812946490) (lf 97318457376912) (lf 97318457376912)) (node (lf 102762974726248130400632900) (lf 6051198665889813790732) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141304224719085) (lf 140748629196838) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10182981059645284720644) (lf 1135032458745249797) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9076653869361651826838) (lf 9371981935014948159574) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17181638864) (lf 101164599984142) (lf 17181638864) (lf 17181638864)) (node (lf 3326247) (lf 17181376604) (lf 3326247) (lf 3326247))) (node (node (lf 2214813711) (lf 8486529190285791756334) (lf 2214813711) (lf 2214813711)) (node (lf 97926090784102505085681668) (lf 1022413882368851988) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 892971) (lf 7305658333195195957270) (lf 892971) (lf 892971)) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 918833288956182580) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 9298122883533751631926) (lf 11745452195) (lf 11745452195)) (node (lf 1062963875027648652) (lf 891816086956720188) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1024117) (lf 882806692772347936) (lf 1024117) (lf 1024117))) (node (node (lf 3154255887) (lf 1135019265344110668) (lf 3154255887) (lf 3154255887)) (node (lf 12282388627) (lf 9298122895628379537484) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 7969786150348663422988) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358953151) (lf 846773493277622320) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1253401) (lf 139646433361927) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 9371981942711529554020) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598678076773038304280644) (lf 6493947549655459119124) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408183) (lf 1153049060572987452) (lf 3408183) (lf 3408183))) (node (node (lf 1319057) (lf 7527109350565335220276) (lf 1319057) (lf 1319057)) (node (lf 98531217821732469624815622) (lf 1022425977131155478) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958059) (lf 101165136855062) (lf 1958059) (lf 1958059)) (lf 3539301))) (node (node (node (lf 1368199) (lf 837769595309211702) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 9372080996614564446262) (lf 1433647) (lf 1433647)) (node (lf 12396716465226405969936) (lf 1022431477776384068) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974903) (lf 1153035864554209312) (lf 974903) (lf 974903))) (node (node (lf 10805715087) (lf 138547391594580) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025317) (lf 9372081008709192351820) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384969) (lf 76972122931212) (lf 14564384969) (lf 14564384969)) (node (lf 3547567) (lf 972874282710007856) (lf 3547567) (lf 3547567))) (node (node (lf 14564139161) (lf 7527109347266800336942) (lf 14564139161) (lf 14564139161)) (node (lf 499765) (lf 1022413881831981068) (lf 499765) (lf 499765)) (node (lf 108203214782563297027211302) (lf 882806691967041556) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178821) (lf 140750642462788) (lf 3178821) (lf 3178821))) (node (node (lf 125906229436579) (lf 963869282075836468) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286981) (lf 1022407286104293408) (lf 5973286981) (lf 5973286981)) (node (lf 1024109) (lf 1044917583902130198) (lf 1024109) (lf 1024109)) (lf 3482023))) (node (node (node (lf 1646727) (lf 102263507550266) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715651726) (lf 8043744288718243676218) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134467) (lf 140752723771472) (lf 14430134467) (lf 14430134467)) (node (lf 206716105818200) (lf 846766896207855652) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 10134659219) (lf 1026940570734198874) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 126451354222676) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51133398294605) (lf 6493974567954688507918) (lf 51133398294605) (lf 51133398294605)) (node (lf 3227925) (lf 12752191580) (lf 3227925) (lf 3227925))) (node (node (lf 10805797005) (lf 981880382318870574) (lf 10805797005) (lf 10805797005)) (node (lf 139650796011694) (lf 1022413881966198798) (lf 139650796011694) (lf 139650796011694)) (node (lf 62129454227497) (lf 6493947550754970746902) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211601) (lf 140753058463836) (lf 3211601) (lf 3211601))) (node (node (lf 127005338443943) (lf 9371972909123995729972) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107537483) (lf 1022425978070679588) (lf 6107537483) (lf 6107537483)) (node (lf 2089199) (lf 1153018271965249562) (lf 2089199) (lf 2089199)) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 95665028186117) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 918834387058524214) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939107644646129676) (lf 1044959919931719728) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056437) (lf 7231862355198526914592) (lf 2056437) (lf 2056437))) (node (node (lf 10403045515) (lf 112159246417996) (lf 10403045515) (lf 10403045515)) (node (lf 3959857203) (lf 9372080998813587701818) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587159) (lf 666609716973174796) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153060609606975724) (lf 882806693846089776) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1237015) (lf 1144039658738401380) (lf 1237015) (lf 1237015)) (node (lf 833265998702641304) (lf 8486529214475047567450) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 140751985574048) (lf 140750240202766) (lf 140751985574048) (lf 140751985574048)) (node (lf 3457325) (lf 140750240579644) (lf 3457325) (lf 3457325))) (node (node (lf 6375612431) (lf 1035923579323858990) (lf 6375612431) (lf 6375612431)) (node (lf 125907840311491) (lf 1022431474555158548) (lf 125907840311491) (lf 125907840311491)) (node (lf 811083) (lf 855780696290361366) (lf 811083) (lf 811083)) (lf 3539291))) (node (node (node (lf 303109) (lf 1026919677798285317) (lf 303109) (lf 303109)) (node (lf 12550758539) (lf 981884781841825846) (lf 12550758539) (lf 12550758539)) (node (lf 14027382927) (lf 1022435875286089788) (lf 14027382927) (lf 14027382927)) (node (lf 8389566565) (lf 846764697184600096) (lf 8389566565) (lf 8389566565))) (node (node (lf 1187857) (lf 1144026464598868044) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 981896876469731404) (lf 29140480991253) (lf 29140480991253)) (node (lf 972895731106496662) (lf 1153018271025725452) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1153061709118619838) (lf 104465416552496) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 2214797333) (lf 1144052852273938439) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029098) (lf 1135033558256975974) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 134705812644037) (lf 7674566191972782178324) (lf 134705812644037) (lf 134705812644037)) (node (lf 3391803) (lf 17181425756) (lf 3391803) (lf 3391803))) (node (node (lf 87650737709102135901454371) (lf 8412553066105004310580) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 127008023060679) (lf 124804636852246) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056363) (lf 104463671738390) (lf 2056363) (lf 2056363)) (lf 3457383))) (node (node (node (lf 598023) (lf 100064618512438) (lf 598023) (lf 598023)) (node (lf 105015240155307) (lf 8412634134196832010298) (lf 105015240155307) (lf 105015240155307)) (node (lf 1712333) (lf 1044959921273897028) (lf 1712333) (lf 1712333)) (node (lf 7986798679) (lf 1044923081460269088) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 981902375437156438) (lf 11879456909) (lf 11879456909)) (node (lf 134702322458773) (lf 117655261069396) (lf 134702322458773) (lf 134702322458773)) (node (lf 52233044189259) (lf 5682272792713718054926) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227913) (lf 1044931877553274928) (lf 3227913) (lf 3227913))) (node (node (lf 6107127819) (lf 8412553062806469427246) (lf 6107127819) (lf 6107127819)) (node (lf 12685107381) (lf 1022425976460066828) (lf 12685107381) (lf 12685107381)) (node (lf 135805189808295) (lf 140749837598740) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342661) (lf 140750776664134) (lf 3342661) (lf 3342661))) (node (node (lf 8412526037914533249156) (lf 1135006070466052148) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047159881) (lf 1022420480244023328) (lf 7047159881) (lf 7047159881)) (node (lf 16980484301) (lf 828750302701420570) (lf 16980484301) (lf 16980484301)) (lf 3424627))) (node (node (node (lf 1646725) (lf 981886982274367546) (lf 1646725) (lf 1646725)) (node (lf 7583703087) (lf 9298122885732774887482) (lf 7583703087) (lf 7583703087)) (node (lf 981902380672499858) (lf 140752723837016) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1007707) (lf 8560172045895129923620) (lf 1007707) (lf 1007707))) (node (node (lf 10403111059) (lf 119854284357637) (lf 10403111059) (lf 10403111059)) (node (lf 135802505339063) (lf 139646433362004) (lf 135802505339063) (lf 135802505339063)) (node (lf 1567303803656110156) (lf 720654012013346830) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3211543) (lf 972885284000301124) (lf 3211543) (lf 3211543))) (node (node (lf 12684845197) (lf 1135002771931168814) (lf 12684845197) (lf 12684845197)) (node (lf 175925887369248) (lf 1022425976594284558) (lf 175925887369248) (lf 175925887369248)) (node (lf 7584161833) (lf 693636812295585814) (lf 7584161833) (lf 7584161833)) (lf 3391829)) (node (node (lf 127005875298467) (lf 1135006070466281524) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980291) (lf 846767996055027750) (lf 13758980291) (lf 13758980291)) (node (lf 62129454063665) (lf 140749837647898) (lf 62129454063665) (lf 62129454063665)) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 1135002772535476270) (lf 1335431) (lf 1335431)) (node (lf 12416589993) (lf 1026920777310175286) (lf 12416589993) (lf 12416589993)) (node (lf 114912724033677) (lf 124807724597316) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 7231916398394055458848) (lf 2023651) (lf 2023651))) (node (node (lf 13624369291) (lf 1026932871938015237) (lf 13624369291) (lf 13624369291)) (node (lf 3691405347) (lf 1035940071327039564) (lf 3691405347) (lf 3691405347)) (node (lf 52232641372183) (lf 828752500785184780) (lf 52232641372183) (lf 52232641372183)) (node (lf 1139548161054703804) (lf 1044936280431722544) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 84023517546404981246148614) (lf 1144040758115811430) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717040758936) (lf 1035947768579670106) (lf 101717040758936) (lf 101717040758936)) (node (lf 811075) (lf 1153040261392826382) (lf 811075) (lf 811075)) (node (lf 3457327) (lf 936852082760745020) (lf 3457327) (lf 3457327))) (node (node (lf 6375530511) (lf 1144009971320356910) (lf 6375530511) (lf 6375530511)) (node (lf 1026930679425286276) (lf 1044959918052671508) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958125) (lf 792716004097916950) (lf 1958125) (lf 1958125)) (lf 3342685))) (node (node (node (lf 1351813) (lf 98965107114036) (lf 1351813) (lf 1351813)) (node (lf 4094042149) (lf 1026920778115612726) (lf 4094042149) (lf 4094042149)) (node (lf 1071971074081079438) (lf 1044938474623098940) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7852564533) (lf 1044939577892864032) (lf 7852564533) (lf 7852564533))) (node (node (lf 5435957263) (lf 119855827861588) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025196665124454420) (lf 1026932872743518284) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108003719927611542) (lf 846753702068322316) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249059068) (lf 7969876242132420296752) (lf 17249059068) (lf 17249059068))) (node (node (lf 10805780631) (lf 8412526041208705155118) (lf 10805780631) (lf 10805780631)) (node (lf 9224227823600260169882) (lf 138001326563388) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074085041039229092) (lf 828759098391920660) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522875) (lf 1153030369411907652) (lf 3522875) (lf 3522875))) (node (node (lf 8338730055520019054755) (lf 9371783757939645825076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503909063) (lf 1022413882771505178) (lf 15503909063) (lf 15503909063)) (node (lf 7584194661) (lf 1153029266813255702) (lf 7584194661) (lf 7584194661)) (lf 3391851))) (node (node (node (lf 598033) (lf 100064618741814) (lf 598033) (lf 598033)) (node (lf 105015240155279) (lf 9371864826031473524794) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432081) (lf 1022435875957178438) (lf 14027432081) (lf 14027432081)) (node (lf 17114783959) (lf 7231916400593078714404) (lf 17114783959) (lf 17114783959))) (node (node (lf 14027202705) (lf 1026938369496236039) (lf 14027202705) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 1035947767908483156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825608357357961242) (lf 6936651389728249266190) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178765) (lf 1153049059767681072) (lf 3178765) (lf 3178765))) (node (node (lf 12550627475) (lf 9371783754641110941742) (lf 12550627475) (lf 12550627475)) (node (lf 138551150198964) (lf 124803965763596) (lf 138551150198964) (lf 138551150198964)) (node (lf 9076870067985174806694) (lf 1153029266679037972) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260743) (lf 140751447752784) (lf 3260743) (lf 3260743))) (node (node (lf 25841275035683) (lf 9298122882434240004148) (lf 25841275035683) (lf 25841275035683)) (node (lf 15638012103) (lf 1022431475360464928) (lf 15638012103) (lf 15638012103)) (node (lf 8523751535) (lf 828759098794573850) (lf 8523751535) (lf 8523751535)) (lf 3375481))) (node (node (node (lf 1384601) (lf 102262098051077) (lf 1384601) (lf 1384601)) (node (lf 7583703081) (lf 981886980865081402) (lf 7583703081) (lf 7583703081)) (node (lf 51132995625029) (lf 17181728860) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056411) (lf 1153018272770555942) (lf 2056411) (lf 2056411))) (node (node (lf 14161240211) (lf 1135026961925505114) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 9298140915524447191126) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451415) (lf 828759097989267470) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359011) (lf 108863999950918) (lf 3359011) (lf 3359011))) (node (node (lf 12684796045) (lf 963865985285799982) (lf 12684796045) (lf 12684796045)) (node (lf 13356277955) (lf 124804099981326) (lf 13356277955) (lf 13356277955)) (node (lf 1049465172316979368) (lf 828750302432985110) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359063)) (node (node (lf 8486322021408760414342) (lf 837769591886659638) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1794251) (lf 1044959919260631078) (lf 1794251) (lf 1794251)) (node (lf 13577312604388730732592) (lf 104463940157466) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3383707))))) (node (node (node (node (node (lf 548871) (lf 3539327) (lf 548871) (lf 548871)) (node (lf 7046766631) (lf 837769593765707830) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140427) (lf 1022425978875985968) (lf 51132727140427) (lf 51132727140427)) (node (lf 974947) (lf 7674737332057157451802) (lf 974947) (lf 974947))) (node (node (lf 1812045835) (lf 1135009369000722439) (lf 1812045835) (lf 1812045835)) (node (lf 97318457376912) (lf 9298185936127558189114) (lf 97318457376912) (lf 97318457376912)) (node (lf 51133264076821) (lf 17181925470) (lf 51133264076821) (lf 51133264076821)) (node (lf 14020088513050675216444) (lf 1153024869840420902) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10182836929063844724740) (lf 125351842578437) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653869361651925158) (lf 9371972927815693402198) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564335777) (lf 104465953832974) (lf 14564335777) (lf 14564335777)) (node (lf 3211559) (lf 118759604600920) (lf 3211559) (lf 3211559))) (node (node (lf 103364428988556) (lf 981880383795314734) (lf 103364428988556) (lf 103364428988556)) (node (lf 55531042021443) (lf 1022405086275698708) (lf 55531042021443) (lf 55531042021443)) (node (lf 893027) (lf 720658410059857942) (lf 893027) (lf 893027)) (lf 3277145))) (node (node (node (lf 1335443) (lf 1144009971924451374) (lf 1335443) (lf 1335443)) (node (lf 352291) (lf 8043744286519220420662) (lf 352291) (lf 352291)) (node (lf 8707800064226900869260) (lf 104466221916220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1728691) (lf 8560081971703559094304) (lf 1728691) (lf 1728691))) (node (node (lf 13758505101) (lf 1135019264605519877) (lf 13758505101) (lf 13758505101)) (node (lf 12148170899) (lf 8412679180088710447180) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 6936768482219049484300) (lf 119311441748119) (lf 119311441748119)) (node (lf 1720444884832075870) (lf 7674692308155511570480) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 7896026202252887867526) (lf 138547525812336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11585104750433446215706) (lf 9372081016405773746266) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1859747) (lf 6493929535256949604372) (lf 1859747) (lf 1859747)) (node (lf 3473717) (lf 1044938474623041596) (lf 3473717) (lf 3473717))) (node (node (lf 270361) (lf 819754095744565300) (lf 270361) (lf 270361)) (node (lf 56630687883331) (lf 846759199962005526) (lf 56630687883331) (lf 56630687883331)) (node (lf 1958115) (lf 891813891356016662) (lf 1958115) (lf 1958115)) (lf 3424613))) (node (node (node (lf 581639) (lf 1144013269854748679) (lf 581639) (lf 581639)) (node (lf 11068532859376584917004) (lf 9371981917422762115126) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 62127843418129) (lf 12751495260) (lf 62127843418129) (lf 62127843418129)) (node (lf 1040503) (lf 936836689597956128) (lf 1040503) (lf 1040503))) (node (node (lf 5436088337) (lf 7516880901) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447573) (lf 9371981929517390020684) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973385289) (lf 1153029266142167052) (lf 5973385289) (lf 5973385289)) (node (lf 3416479) (lf 1153030368069730352) (lf 3416479) (lf 3416479))) (node (node (lf 14563877013) (lf 819750795330633774) (lf 14563877013) (lf 14563877013)) (node (lf 4094124085) (lf 1022405085738827788) (lf 4094124085) (lf 4094124085)) (node (lf 57731273252903) (lf 1153018271562596372) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473729) (lf 1153040265016705092) (lf 3473729) (lf 3473729))) (node (node (lf 6778429477) (lf 918833287546896436) (lf 6778429477) (lf 6778429477)) (node (lf 5973286983) (lf 1022431474957811738) (lf 5973286983) (lf 5973286983)) (node (lf 7315693645) (lf 1153040261929697302) (lf 7315693645) (lf 7315693645)) (lf 3408241))) (node (node (node (lf 1187975) (lf 918836587491065914) (lf 1187975) (lf 1187975)) (node (lf 131404458745999) (lf 102262098264122) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839151123) (lf 124808529150032) (lf 5839151123) (lf 5839151123)) (node (lf 7986815065) (lf 882806693040783396) (lf 7986815065) (lf 7986815065))) (node (node (lf 5570207763) (lf 1144031962022789206) (lf 5570207763) (lf 5570207763)) (node (lf 1396180759362289702) (lf 125351842578516) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 137453651968154) (lf 828747003361181710) (lf 137453651968154) (lf 137453651968154)) (node (lf 3244303) (lf 1044938479991849020) (lf 3244303) (lf 3244303))) (node (node (lf 120409073868947) (lf 9298077843139431333934) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015844192430) (lf 1022401787338113038) (lf 105015844192430) (lf 105015844192430)) (node (lf 7047274569) (lf 140747421237268) (lf 7047274569) (lf 7047274569)) (node (lf 3457357) (lf 140751984640088) (lf 3457357) (lf 3457357))) (node (node (lf 88859811084653856798556166) (lf 9371927873127721943092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638077641) (lf 1022408385884373028) (lf 15638077641) (lf 15638077641)) (node (lf 17114718439) (lf 792718202986954778) (lf 17114718439) (lf 17114718439)) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95666437783598) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 7896125297933001785398) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140365) (lf 124806381666352) (lf 51132727140365) (lf 51132727140365)) (node (lf 679987) (lf 1044919782925385754) (lf 679987) (lf 679987))) (node (node (lf 10403029131) (lf 1144016568389681159) (lf 10403029131) (lf 10403029131)) (node (lf 11879645328) (lf 9371981919621785370682) (lf 11879645328) (lf 11879645328)) (node (lf 102762974708232082422267924) (lf 6493920523659648335884) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141304224719037) (lf 1153049059096592422) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12147925139) (lf 1135032459349426276) (lf 12147925139) (lf 12147925139)) (node (lf 9076653868811560468630) (lf 1135024762163953750) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14497218720) (lf 140749837549582) (lf 14497218720) (lf 14497218720)) (node (lf 3375405) (lf 17181376606) (lf 3375405) (lf 3375405))) (node (node (lf 6375612443) (lf 1026916380069101614) (lf 6375612443) (lf 6375612443)) (node (lf 97926681079912863791333380) (lf 846758100450377748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909411) (lf 747680007689912342) (lf 909411) (lf 909411)) (lf 3440987))) (node (node (node (lf 1089541) (lf 98964972666932) (lf 1089541) (lf 1089541)) (node (lf 12550791339) (lf 9371909859828724056118) (lf 12550791339) (lf 12550791339)) (node (lf 14027415751) (lf 1022425979681292348) (lf 14027415751) (lf 14027415751)) (node (lf 958565) (lf 101165807943712) (lf 958565) (lf 958565))) (node (node (lf 9961448974183116652550) (lf 1144026463994478597) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550824099) (lf 9371909871923351961676) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 792710506405560332) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358887615) (lf 8560136023695180660784) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1677910037) (lf 139647037456496) (lf 1677910037) (lf 1677910037)) (node (lf 103916399583387) (lf 1135032458745348196) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598678076773038304280612) (lf 855768601528057876) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424567) (lf 140750643249220) (lf 3424567) (lf 3424567))) (node (node (lf 2617548835) (lf 837768492375031860) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504451858438) (lf 1022431474689376278) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1859787) (lf 140749837615126) (lf 1859787) (lf 1859787)) (lf 3359079))) (node (node (node (lf 1630343) (lf 918834388467810358) (lf 1630343) (lf 1630343)) (node (lf 26941189316623) (lf 918836584202731578) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513271052884082704) (lf 1022435875822960708) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 8523800679) (lf 87967239208992) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456911) (lf 138547525812308) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025301) (lf 981902372551442516) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384921) (lf 140746884349964) (lf 14564384921) (lf 14564384921)) (node (lf 3383707) (lf 972874282844225584) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 837765193840148526) (lf 1269787) (lf 1269787)) (node (lf 8389107765) (lf 101164465807372) (lf 8389107765) (lf 8389107765)) (node (lf 135805324288199) (lf 972878684514615316) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195205) (lf 1153049061109858372) (lf 3195205) (lf 3195205))) (node (node (lf 125906229469349) (lf 981883680853753908) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028805) (lf 1022408385615937568) (lf 7047028805) (lf 7047028805)) (node (lf 893005) (lf 140747555454998) (lf 893005) (lf 893005)) (lf 3539313))) (node (node (node (lf 1187973) (lf 102263641767994) (lf 1187973) (lf 1187973)) (node (lf 8781505959233624260750) (lf 8412679170193105797178) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 124809066020952) (lf 14430134419) (lf 14430134419)) (node (lf 206715971502168) (lf 1153024869706203172) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 10403094675) (lf 1026940570868416602) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091763) (lf 1135033558256894036) (lf 105015777091763) (lf 105015777091763)) (node (lf 68725718605909) (lf 828750301896114190) (lf 68725718605909) (lf 68725718605909)) (node (lf 3277077) (lf 12752191582) (lf 3277077) (lf 3277077))) (node (node (lf 12684894363) (lf 1026916379263664174) (lf 12684894363) (lf 12684894363)) (node (lf 4094042145) (lf 846754801915494414) (lf 4094042145) (lf 4094042145)) (node (lf 7047258185) (lf 828747003898052630) (lf 7047258185) (lf 7047258185)) (node (lf 3244369) (lf 140753058463838) (lf 3244369) (lf 3244369))) (node (node (lf 127005875314855) (lf 1035926877858742324) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107521091) (lf 1022435873675477028) (lf 6107521091) (lf 6107521091)) (node (lf 17114718383) (lf 104465953931290) (lf 17114718383) (lf 17114718383)) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 95666438012974) (lf 1597573) (lf 1597573)) (node (lf 11879653541) (lf 9298077847537477845046) (lf 11879653541) (lf 11879653541)) (node (lf 114912724082829) (lf 140752723509296) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007267) (lf 828759099197227040) (lf 2007267) (lf 2007267))) (node (node (lf 11476787339) (lf 963882479369502796) (lf 11476787339) (lf 11476787339)) (node (lf 3557187619) (lf 963882476215369804) (lf 3557187619) (lf 3557187619)) (node (lf 52232775721031) (lf 1153003977374351372) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445872513900345131196) (lf 972878686393663536) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5838675991) (lf 126452897808486) (lf 5838675991) (lf 5838675991)) (node (lf 101717040857256) (lf 1026940569324912730) (lf 101717040857256) (lf 101717040857256)) (node (lf 140751985574048) (lf 1153029266276384782) (lf 140751985574048) (lf 140751985574048)) (node (lf 3522861) (lf 882808887232200764) (lf 3522861) (lf 3522861))) (node (node (lf 1812127759) (lf 9298194936729743179822) (lf 1812127759) (lf 1812127759)) (node (lf 125907840344261) (lf 1022435872601735188) (lf 125907840344261) (lf 125907840344261)) (node (lf 811051) (lf 7231916392896497319958) (lf 811051) (lf 811051)) (lf 3195229))) (node (node (node (lf 565253) (lf 1026919680013271092) (lf 565253) (lf 565253)) (node (lf 3288686629) (lf 9298140897932261146678) (lf 3288686629) (lf 3288686629)) (node (lf 13624729743) (lf 103360737542204) (lf 13624729743) (lf 13624729743)) (node (lf 8389566549) (lf 1153024869437767712) (lf 8389566549) (lf 8389566549))) (node (node (lf 1140973581) (lf 117656670355540) (lf 1140973581) (lf 1140973581)) (node (lf 33538661720085) (lf 9298140910026889052236) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108004270019068054) (lf 882806691430170636) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153061709118554302) (lf 104465416568880) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 5972893717) (lf 6862999539014284247086) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150620029082) (lf 1144040757645934694) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134705812644005) (lf 8560009907512451268628) (lf 134705812644005) (lf 134705812644005)) (node (lf 3440955) (lf 17181425758) (lf 3440955) (lf 3440955))) (node (node (lf 11208532131) (lf 8486340042399976734772) (lf 11208532131) (lf 11208532131)) (node (lf 14430036163) (lf 1044959918186889238) (lf 14430036163) (lf 14430036163)) (node (lf 1663147) (lf 140750240268310) (lf 1663147) (lf 1663147)) (lf 3260777))) (node (node (node (lf 204805) (lf 963870384741597238) (lf 204805) (lf 204805)) (node (lf 97318524510351) (lf 8486421110491804434490) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712329) (lf 140752723673156) (lf 1712329) (lf 1712329)) (node (lf 7986798647) (lf 140748226543648) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940557) (lf 981902372551442439) (lf 14026940557) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 1135024762163740756) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52233044189211) (lf 5903633721598635327502) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260681) (lf 140749300269104) (lf 3260681) (lf 3260681))) (node (node (lf 6107389979) (lf 8486340039101441851438) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021045) (lf 1022431474018287628) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076870068535266394310) (lf 1153024868632461332) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162439) (lf 140750776680518) (lf 3162439) (lf 3162439))) (node (node (lf 1026919682161262724) (lf 1144013269855010868) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490512069) (lf 124807321747488) (lf 13490512069) (lf 13490512069)) (node (lf 138554371768524) (lf 855771900465643546) (lf 138554371768524) (lf 138554371768524)) (lf 3473779))) (node (node (node (lf 1253521) (lf 981886982408585274) (lf 1253521) (lf 1253521)) (node (lf 62125695688745) (lf 9371909862027747311674) (lf 62125695688745) (lf 62125695688745)) (node (lf 51133264076883) (lf 15234482268) (lf 51133264076883) (lf 51133264076883)) (node (lf 1007675) (lf 90166262464548) (lf 1007675) (lf 1007675))) (node (node (lf 12013723795) (lf 119855693824090) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 1144052852273938516) (lf 101717107859607) (lf 101717107859607)) (node (lf 1567320846287716436) (lf 1153009475066789902) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3277079) (lf 107764488306756) (lf 3277079) (lf 3277079))) (node (node (lf 10805747853) (lf 1144009971320127534) (lf 10805747853) (lf 10805747853)) (node (lf 21475229728) (lf 1022431474152505358) (lf 21475229728) (lf 21475229728)) (node (lf 108807456308923179341512744) (lf 8559982887014198624278) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424597)) (node (node (lf 127005875364007) (lf 1144013269855240244) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698520779) (lf 1022424878693253158) (lf 14698520779) (lf 14698520779)) (node (lf 13577312605488510992464) (lf 855787293628661786) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3506557)))) (node (node (node (node (lf 1597575) (lf 1135002772669693998) (lf 1597575) (lf 1597575)) (node (lf 15637815465) (lf 1035927976699134006) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323533) (lf 12348842076) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023635) (lf 7674638256163890004000) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 1026932874152804428) (lf 1155085) (lf 1155085)) (node (lf 3691405331) (lf 112157702914124) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038939215151174) (lf 7231862344203410636812) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089087) (lf 140749837828144) (lf 2089087) (lf 2089087))) (node (node (lf 118209782161559) (lf 1144040757645852679) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716906541208) (lf 9298194960918998990938) (lf 101716906541208) (lf 101716906541208)) (node (lf 811043) (lf 78071634558990) (lf 811043) (lf 811043)) (node (lf 3522863) (lf 8560226102284798001212) (lf 3522863) (lf 3522863))) (node (node (lf 1288081172622163990) (lf 9372080992216517935150) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 1026932878448541828) (lf 140754333892628) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941731) (lf 8560081966206000955414) (lf 1941731) (lf 1941731)) (lf 3318163))) (node (node (node (lf 1613957) (lf 1135006071070359604) (lf 1613957) (lf 1613957)) (node (lf 3288637453) (lf 9298185933928534933558) (lf 3288637453) (lf 3288637453)) (node (lf 130855844003982) (lf 140750105632828) (lf 130855844003982) (lf 130855844003982)) (node (lf 7852433461) (lf 140750240350240) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214731789) (lf 125353251864660) (lf 2214731789) (lf 2214731789)) (node (lf 11363716799950764670996) (lf 9298185946023162839116) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1777753) (lf 8560136003903971360780) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 882802290162434096) (lf 3162371) (lf 3162371))) (node (node (lf 12416393367) (lf 810743597954924590) (lf 12416393367) (lf 12416393367)) (node (lf 1548349) (lf 1022395190134030348) (lf 1548349) (lf 1548349)) (node (lf 9003056068993060733092) (lf 6936768486617095995412) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3350935) (lf 936856480941473860) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 918833285667848244) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 846761398985261082) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389533805) (lf 1153030366324899862) (lf 8389533805) (lf 8389533805)) (lf 3457387))) (node (node (node (lf 335897) (lf 1135007170581987382) (lf 335897) (lf 335897)) (node (lf 131404458762415) (lf 963872580610719802) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 124807858061382) (lf 1728595) (lf 1728595)) (node (lf 17114783927) (lf 792723700545093668) (lf 17114783927) (lf 17114783927))) (node (node (lf 1204243) (lf 1035945571099918422) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 119854284357716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 104576584816600607743361050) (lf 675618015605342222) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195149) (lf 104466222612540) (lf 3195149) (lf 3195149))) (node (node (lf 14698111123) (lf 918829987132964910) (lf 14698111123) (lf 14698111123)) (node (lf 105015911309487) (lf 1044959917515800588) (lf 105015911309487) (lf 105015911309487)) (node (lf 1908841) (lf 1153035863748902932) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 140751447769168) (lf 3293511) (lf 3293511))) (node (node (lf 56628003282983) (lf 9371909858729212428340) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027399365) (lf 1022435873407041568) (lf 14027399365) (lf 14027399365)) (node (lf 7584210991) (lf 6936768489915630878746) (lf 7584210991) (lf 7584210991)) (lf 3408249))) (node (node (node (lf 1646745) (lf 102263507779642) (lf 1646745) (lf 1646745)) (node (lf 401425) (lf 9298140900131284402234) (lf 401425) (lf 401425)) (node (lf 51132995624981) (lf 17181925468) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056379) (lf 104465954029606) (lf 2056379) (lf 2056379))) (node (node (lf 7748434236364146507923) (lf 1144034161046044762) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 9371927891819419615318) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376087639) (lf 6936768483318561112078) (lf 6376087639) (lf 6376087639)) (node (lf 3178789) (lf 140750777417798) (lf 3178789) (lf 3178789))) (node (node (lf 846764701211852940) (lf 9298122879135705120814) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 13624713411) (lf 1044959917650018318) (lf 13624713411) (lf 13624713411)) (node (lf 1049465172316979368) (lf 6936696430122569564182) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408215)) (node (node (lf 8486322024707362447494) (lf 7896044233139708969014) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1663115) (lf 846773493613166640) (lf 1663115) (lf 1663115)) (node (lf 974965) (lf 104463940173850) (lf 974965) (lf 974965)) (lf 3408255))))) (node (node (node (node (node (lf 155659) (lf 810743599364210734) (lf 155659) (lf 155659)) (node (lf 3288670245) (lf 9297996782744185028662) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921869) (lf 1022431476434206768) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 936833391197290522) (lf 974931) (lf 974931))) (node (node (lf 5033271307) (lf 1135009369739460666) (lf 5033271307) (lf 5033271307)) (node (lf 11879694504) (lf 9371972912422530613306) (lf 11879694504) (lf 11879694504)) (node (lf 48933972254741) (lf 140753059471464) (lf 48933972254741) (lf 48933972254741)) (node (lf 14020088513050138345532) (lf 104464745463846) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10182981044251920580612) (lf 125351842578439) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651925142) (lf 1035945569556414550) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17248755873) (lf 882806691564388366) (lf 17248755873) (lf 17248755873)) (node (lf 3227943) (lf 12348801116) (lf 3227943) (lf 3227943))) (node (node (lf 103364831641740) (lf 9298140893534214635566) (lf 103364831641740) (lf 103364831641740)) (node (lf 55531042054213) (lf 1022407285298987028) (lf 55531042054213) (lf 55531042054213)) (node (lf 1007725) (lf 8560009908611962896406) (lf 1007725) (lf 1007725)) (lf 3342681))) (node (node (node (lf 1597587) (lf 819754097153851444) (lf 1597587) (lf 1597587)) (node (lf 483371) (lf 8412679167994082541622) (lf 483371) (lf 483371)) (node (lf 1062963875027697804) (lf 882808887701962812) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9224480056518695862450) (lf 1153018272367902752) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 918813498284261508) (lf 1135019265209892940) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550856883) (lf 8486466156383682871372) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415303) (lf 7231916387398939181068) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544902529118) (lf 7969840213335401267248) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 963870386017198214) (lf 139646433361925) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 94905178115550791936065562) (lf 1035953266137808996) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1876069) (lf 7969669061156398088212) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 140750105575484) (lf 3522869) (lf 3522869))) (node (node (lf 270353) (lf 9297978767246163886132) (lf 270353) (lf 270353)) (node (lf 12027664485213765386246) (lf 1022420479572934678) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 2056431) (lf 972878684648833046) (lf 2056431) (lf 2056431)) (lf 3457381))) (node (node (node (lf 1171591) (lf 1144013270459334708) (lf 1171591) (lf 1171591)) (node (lf 11068532865974057385996) (lf 1135007169977909302) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 1513271052884082760) (lf 15235268702) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 974951) (lf 936836689732173856) (lf 974951) (lf 974951))) (node (node (lf 5436219409) (lf 8926396500) (lf 5436219409) (lf 5436219409)) (node (lf 134702859493557) (lf 1135019264605814860) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973385241) (lf 936825694615896076) (lf 5973385241) (lf 5973385241)) (node (lf 3482023) (lf 936845485690978352) (lf 3482023) (lf 3482023))) (node (node (lf 12416458905) (lf 8043600166933097791534) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860085) (lf 1022407284762116108) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214782563847118798918) (lf 846777894948012052) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522881) (lf 107758448508996) (lf 3522881) (lf 3522881))) (node (node (lf 88255274414891845003001860) (lf 9298077846437966217268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028807) (lf 1022435873004388378) (lf 7047028807) (lf 7047028807)) (node (lf 893029) (lf 82469681070102) (lf 893029) (lf 893029)) (lf 3441009))) (node (node (node (lf 1253511) (lf 918836583665713159) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715651750) (lf 1135009369000935482) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586627) (lf 124808529166416) (lf 6107586627) (lf 6107586627)) (node (lf 1693418338862825560) (lf 101166076362788) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1812127763) (lf 1144031961552699399) (lf 1812127763) (lf 1812127763)) (node (lf 1396180759362289686) (lf 1135032458745249876) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1126020317460381850) (lf 693632414249074702) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178773) (lf 140750106329148) (lf 3178773) (lf 3178773))) (node (node (lf 981886983751221386) (lf 9371864819434403758126) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139650796044470) (lf 1022405085873045518) (lf 139650796044470) (lf 139650796044470)) (node (lf 7047274537) (lf 1153049057888632852) (lf 7047274537) (lf 7047274537)) (node (lf 3490125) (lf 127550328914012) (lf 3490125) (lf 3490125))) (node (node (lf 88859811120682653817520134) (lf 8486529193584326639668) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143177) (lf 846766896543399972) (lf 15638143177) (lf 15638143177)) (node (lf 1958119) (lf 792718203121172506) (lf 1958119) (lf 1958119)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 95666572001326) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 8043699250522946633782) (lf 11879653543) (lf 11879653543)) (node (lf 51132458639373) (lf 96763667791920) (lf 51132458639373) (lf 51132458639373)) (node (lf 111830139851395718072385586) (lf 140747823890458) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476770955) (lf 1144016568994218042) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 1135009369001164858) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 828743704692031500) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141304224653501) (lf 846777896827060272) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12147957909) (lf 1135032459483644004) (lf 12147957909) (lf 12147957909)) (node (lf 101717107974313) (lf 1144031961552912470) (lf 101717107974313) (lf 101717107974313)) (node (lf 17181638816) (lf 846754801579950094) (lf 17181638816) (lf 17181638816)) (node (lf 3391789) (lf 140753059119208) (lf 3391789) (lf 3391789))) (node (node (lf 2214780943) (lf 9298185929530488422446) (lf 2214780943) (lf 2214780943)) (node (lf 97926681115941660810297348) (lf 1022424877485293588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909387) (lf 828759098526138390) (lf 909387) (lf 909387)) (lf 3473755))) (node (node (node (lf 106501) (lf 963869285229969460) (lf 106501) (lf 106501)) (node (lf 11745452171) (lf 8412697182392592056374) (lf 11745452171) (lf 11745452171)) (node (lf 14027415695) (lf 936852083230507068) (lf 14027415695) (lf 14027415695)) (node (lf 958549) (lf 1044936279357980704) (lf 958549) (lf 958549))) (node (node (lf 11745239183) (lf 1144026464464650316) (lf 11745239183) (lf 11745239183)) (node (lf 12550824083) (lf 8412697194487219961932) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 792710506539778060) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061709118619886) (lf 1153024870511509552) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 2214797335) (lf 1144052852273938437) (lf 2214797335) (lf 2214797335)) (node (lf 105015911276699) (lf 1144039658134306916) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076771388835266596) (lf 1153006176934510612) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473719) (lf 140751448555600) (lf 3473719) (lf 3473719))) (node (node (lf 3422855203) (lf 7896044232040197341236) (lf 3422855203) (lf 3422855203)) (node (lf 14430052551) (lf 1022435872735952918) (lf 14430052551) (lf 14430052551)) (node (lf 1859755) (lf 846759199626461206) (lf 1859755) (lf 1859755)) (lf 3408231))) (node (node (node (lf 204807) (lf 918834388602028086) (lf 204807) (lf 204807)) (node (lf 11142328842871013457958) (lf 7896125300132025040954) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1513271052884049936) (lf 124807723843652) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 8523800663) (lf 1044923081460252704) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940559) (lf 139646903238740) (lf 14026940559) (lf 14026940559)) (node (lf 103915996881045) (lf 1026938369496236116) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311374549144) (lf 1153049057351761932) (lf 119311374549144) (lf 119311374549144)) (node (lf 3178761) (lf 1153040263674527792) (lf 3178761) (lf 3178761))) (node (node (lf 6107127827) (lf 7896044228741662457902) (lf 6107127827) (lf 6107127827)) (node (lf 1024061) (lf 846753702403866636) (lf 1024061) (lf 1024061)) (node (lf 135805324288167) (lf 101165002620948) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227973) (lf 1153035867104346182) (lf 3227973) (lf 3227973))) (node (node (lf 810740302977712260) (lf 1026919677798547508) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5973352521) (lf 1022413883174158368) (lf 5973352521) (lf 5973352521)) (node (lf 16980484325) (lf 1153049058022850582) (lf 16980484325) (lf 16980484325)) (lf 3359091))) (node (node (node (lf 1253509) (lf 963872583764852794) (lf 1253509) (lf 1253509)) (node (lf 1450033) (lf 8486466146488078221370) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 124809066037336) (lf 14698569923) (lf 14698569923)) (node (lf 1024123) (lf 140750240383012) (lf 1024123) (lf 1024123))) (node (node (lf 12013707411) (lf 1035947769988956250) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 1144040757645852756) (lf 105015777091751) (lf 105015777091751)) (node (lf 68725718605901) (lf 6936696425724523053070) (lf 68725718605901) (lf 68725718605901)) (node (lf 3326229) (lf 127556101013608) (lf 3326229) (lf 3326229))) (node (node (lf 10403094669) (lf 1035923578652622894) (lf 10403094669) (lf 10403094669)) (node (lf 21475328048) (lf 1022420479036063758) (lf 21475328048) (lf 21475328048)) (node (lf 7047258153) (lf 855768601662275606) (lf 7047258153) (lf 7047258153)) (lf 3260753)) (node (node (lf 100617059360931) (lf 9298194940028278063156) (lf 100617059360931) (lf 100617059360931)) (node (lf 6107521035) (lf 1044959919126413348) (lf 6107521035) (lf 6107521035)) (node (lf 1958063) (lf 101165405274138) (lf 1958063) (lf 1958063)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 95665028186119) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 9371864823832450269238) (lf 12416524453) (lf 12416524453)) (node (lf 112713566560397) (lf 140754334122032) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 6936768493214165762080) (lf 2007251) (lf 2007251))) (node (node (lf 13624270987) (lf 963882479503720524) (lf 13624270987) (lf 13624270987)) (node (lf 3557187603) (lf 981896874993287244) (lf 3557187603) (lf 3557187603)) (node (lf 52232775720983) (lf 8560009903114404757516) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153060609606975676) (lf 101166881669168) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 5838659603) (lf 1135033558995271782) (lf 5838659603) (lf 5838659603)) (node (lf 101717040857240) (lf 9298185953719744233562) (lf 101717040857240) (lf 101717040857240)) (node (lf 827491) (lf 1153030365788028942) (lf 827491) (lf 827491)) (node (lf 3359023) (lf 1153029269363392572) (lf 3359023) (lf 3359023))) (node (node (lf 6375563287) (lf 9371981913024715604014) (lf 6375563287) (lf 6375563287)) (node (lf 918844288368394372) (lf 124804502618132) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 614443) (lf 7969786155846221561878) (lf 614443) (lf 614443)) (lf 3277149))) (node (node (node (lf 1155205) (lf 1035926879268028468) (lf 1155205) (lf 1155205)) (node (lf 4093992997) (lf 9371927874227233570870) (lf 4093992997) (lf 4093992997)) (node (lf 130855844004038) (lf 103360737558588) (lf 130855844004038) (lf 130855844004038)) (node (lf 8389566517) (lf 936853186835775520) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214731791) (lf 117656804573268) (lf 2214731791) (lf 2214731791)) (node (lf 11363716799950764785700) (lf 9371927886321861476428) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 9076770979996205891734) (lf 101164465750028) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1148555360443678910) (lf 140750240481328) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 5972959257) (lf 7527082325669036064814) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150619963546) (lf 9372081023002843512934) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 128108474179749) (lf 6493992585651732906004) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473723) (lf 140753059168360) (lf 3473723) (lf 3473723))) (node (node (lf 11476967587) (lf 837768494254080052) (lf 11476967587) (lf 11476967587)) (node (lf 15503777987) (lf 1022405086678351898) (lf 15503777987) (lf 15503777987)) (node (lf 9224444023323630321834) (lf 7969876227838769135638) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3342697))) (node (node (node (lf 204817) (lf 1026920779524898870) (lf 204817) (lf 204817)) (node (lf 105015240155303) (lf 918836586081779770) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712273) (lf 140754334285892) (lf 1712273) (lf 1712273)) (node (lf 7986667575) (lf 828759099465662500) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879587985) (lf 981902375571374166) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 1144031961552699476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51133398212635) (lf 6493929531958414721038) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293449) (lf 1044931877553291312) (lf 3293449) (lf 3293449))) (node (node (lf 50031738707987) (lf 837765195719196718) (lf 50031738707987) (lf 50031738707987)) (node (lf 16980091067) (lf 1022435872064864268) (lf 16980091067) (lf 16980091067)) (node (lf 9076870068535266394278) (lf 140750240251924) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211591) (lf 1153049061244076102) (lf 3211591) (lf 3211591))) (node (node (lf 1026919682362613892) (lf 8412679166894570913844) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14027399367) (lf 1022424878290599968) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 720660609083113498) (lf 1957999) (lf 1957999)) (lf 3539315))) (node (node (node (lf 1384593) (lf 1026922978548154426) (lf 1384593) (lf 1384593)) (node (lf 7583703087) (lf 8412697184591615311930) (lf 7583703087) (lf 7583703087)) (node (lf 48933972369477) (lf 127558583386204) (lf 48933972369477) (lf 48933972369477)) (node (lf 2072827) (lf 828759099599880230) (lf 2072827) (lf 2072827))) (node (node (lf 14161207443) (lf 119855828041818) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 8412697199984778100822) (lf 135802102669479) (lf 135802102669479)) (node (lf 1567320846287716428) (lf 1153011674090078222) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3490079) (lf 140750643200068) (lf 3490079) (lf 3490079))) (node (node (lf 12684894357) (lf 8043744282121173909550) (lf 12684894357) (lf 12684894357)) (node (lf 1597507) (lf 1022435872199081998) (lf 1597507) (lf 1597507)) (node (lf 128108541542600) (lf 1153006177068728342) (lf 128108541542600) (lf 128108541542600)) (lf 3473749)) (node (node (lf 6715398561535624495238) (lf 9372080995515052818484) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13758980235) (lf 1022435873809694758) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510992432) (lf 1153024869035114522) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3539325)))) (node (node (node (node (lf 1204363) (lf 1144009971319816197) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 100063075008566) (lf 15637881001) (lf 15637881001)) (node (lf 130305886822541) (lf 12349038684) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 7969786161343779700768) (lf 2023603) (lf 2023603))) (node (node (lf 5167521805) (lf 1026932871938015239) (lf 5167521805) (lf 5167521805)) (node (lf 12282405043) (lf 1135019264605585484) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 738667310877016076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902529118) (lf 855787295105056816) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 118209782145171) (lf 138546787516421) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 9371981937213971415130) (lf 1531963) (lf 1531963)) (node (lf 1876195) (lf 140747018567694) (lf 1876195) (lf 1876195)) (node (lf 3375413) (lf 1153035866433257532) (lf 3375413) (lf 3375413))) (node (node (lf 1288081172622163982) (lf 7527091336166825705524) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 1026932878649892996) (lf 1022405086409916438) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2056429) (lf 1153018271696814102) (lf 2056429) (lf 2056429)) (lf 3514795))) (node (node (node (lf 122887) (lf 1135006071204577332) (lf 122887) (lf 122887)) (node (lf 4094042125) (lf 9371972910223507357750) (lf 4094042125) (lf 4094042125)) (node (lf 130855843971214) (lf 140754334220348) (lf 130855843971214) (lf 130855843971214)) (node (lf 16980549861) (lf 7674728328156437577760) (lf 16980549861) (lf 16980549861))) (node (node (lf 3288473613) (lf 125351037140999) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740197) (lf 9371972922318135263308) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973401685) (lf 1153024868095590412) (lf 5973401685) (lf 5973401685)) (node (lf 3195139) (lf 882802290296651824) (lf 3195139) (lf 3195139))) (node (node (lf 14563877015) (lf 9297969756748374245422) (lf 14563877015) (lf 14563877015)) (node (lf 4094124085) (lf 1022398488668962828) (lf 4094124085) (lf 4094124085)) (node (lf 9003074083391570215076) (lf 855780696156143636) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375425) (lf 1153035866970128452) (lf 3375425) (lf 3375425))) (node (node (lf 3557105701) (lf 7896125296833490157620) (lf 3557105701) (lf 3557105701)) (node (lf 1646665) (lf 1022420479841370138) (lf 1646665) (lf 1646665)) (node (lf 7584194637) (lf 936831192174034966) (lf 7584194637) (lf 7584194637)) (lf 3539307))) (node (node (node (lf 598041) (lf 1135007170716205110) (lf 598041) (lf 598041)) (node (lf 131403519221903) (lf 981886979388637242) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 124807858077766) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 8560081973902582349860) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 117656804786262) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 1135026961187029076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 104576584825607806998102042) (lf 675618015739559950) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244301) (lf 882808893406216252) (lf 3244301) (lf 3244301))) (node (node (lf 12550627467) (lf 7896125293534955274286) (lf 12550627467) (lf 12550627467)) (node (lf 140200551866551) (lf 140752723214348) (lf 140200551866551) (lf 140200551866551)) (node (lf 62129454243941) (lf 1153040261795479572) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342663) (lf 1153049061915164752) (lf 3342663) (lf 3342663))) (node (node (lf 56628003266595) (lf 8412697181293080428596) (lf 56628003266595) (lf 56628003266595)) (node (lf 14564270277) (lf 124805307924512) (lf 14564270277) (lf 14564270277)) (node (lf 8523735143) (lf 855780696558796826) (lf 8523735143) (lf 8523735143)) (lf 3424633))) (node (node (node (lf 1646761) (lf 102263641997370) (lf 1646761) (lf 1646761)) (node (lf 925745) (lf 9371927876426256826426) (lf 925745) (lf 925745)) (node (lf 46734814781461) (lf 127558583386206) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072701) (lf 101166210580518) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 1144034161180262490) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 8486529212276024311894) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523604059) (lf 792711605917188110) (lf 8523604059) (lf 8523604059)) (node (lf 3260709) (lf 114361558073424) (lf 3260709) (lf 3260709))) (node (node (lf 87971266199692) (lf 9371909855430677545006) (lf 87971266199692) (lf 87971266199692)) (node (lf 14161584323) (lf 140752723230734) (lf 14161584323) (lf 14161584323)) (node (lf 128108541313192) (lf 855771900197208086) (lf 128108541313192) (lf 128108541313192)) (lf 3424599)) (node (node (lf 1384489) (lf 8043618185729653817398) (lf 1384489) (lf 1384489)) (node (lf 14698504387) (lf 1022420481317765168) (lf 14698504387) (lf 14698504387)) (node (lf 958563) (lf 140750240301082) (lf 958563) (lf 958563)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p30760 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a127c9c2291f253fde23184fb09b51fe63418ff70ff1433627d869ea1971fdc3a3836ea07719bc81d86828947128c31350c3838a430a864c293056d431e4029036a18b0a841a982dca187171c28b863b06960a4429690c1856e1e9e3d387cb0e4942fe1138341200540161389004a17b0a4417250bb9fea1cda85cc7fb0e2d42de1008bfaa16b01b40388284a1673ec439f50b18f961e9a857c5df0a8d1b4e3ec86d300c542b6227909da13a018a855c7a50fc21fc2378c7e70de1428e0a390a28fa31fbc3e8860e8dab1b5403146e98fd21ba2854c3bd0881429e17387ff0e5b1f8439647d38fc21f4c30747218fde1c8236ec7e90db942960a490a381ae0202850c0d90101427e47688eb01011b5636a81070f821bb27f6c0631fda1e1284ec6d30fb21db284dc0cf010142667be836ea12f052c0405095844e0d2419250939f0618d42c48680a1230c9484584dea11f0c3418280f3027a048a846c67b0bd60fec35b861d09c141f633d84e509c616a483e50338cf217b4819508b8e761d243c950898cea3dda843c34f1e4d416e82d86b08eff1f843bf508589fe1a92841c7490e751ece3e587b2a10309c412847f98ff21cc4350c6710d421824190507f9f621faa83ec61d0d6d400e33a90029f7f19d40aa8f810646165c7df507b80fe0a3283cc2871d6d41de32685df0d3d41d62d6862109cd41ce1fd85b6a0e317bc2db506f86ae19f40b18f74a0db15e4835c21b063941a63fd873ea0cf0fc4210506587c20202816c67d1ee60ce47ba82ad055e40b27d6c67d0d2e1a6430c8faca0c73fb40314f738cfa16d411882331ee54186231849ea0bf19f41b086b4a0bb15442be46cd8d9a1c3282dc61f066541662ed869e8f7b1ef42cc50578d2e185c27047ed82c61fb282ac1191b99414e32d86aea05719bc32786a289d319f431282ad055e40ac27450518cfa058c27284e30b6a189419d47ed8cfa0fec27246c58d8a1fb2808c67307d61724808504f845a16da826c3f30b6d412e33e822d06c217b435b861f0675412633e822d06c217b4199861f0d6d1e263fd8788a08f0eec7b84fa98cfa3ea2822c66f0b960d3c138868720870dcc81ec7ed0fde1d02144c0f302510a1e1448077050d12e62e4903c896712e430e84b2a08319c432886a0a07f0ff41fc802aa07b19c4340903b8e3a40da81cc3bb0cbe156c220843704c6033c05850378ce219342ef86a08a9714642a550358a42179c1dd865f0ab540ce1b086b0a0630d8c35847b98a4214940fc47918d9a1ee42cc46c98d921e42817c7ef0f1540b6200902a82cb026c0b2902b87fe00aa1f9c3f707e600aa7d7cfaf0f1540a62e087f90d9a1f0c813c27f0bed40962af8548a0471ec43ff50218a46149401546a58ce21a923b2c7cb0ec9407e2e986988ec31d84209501d888610f280dc5f720331fb43f787c4a02b09dc80a50179ef61f0a80ac5c11ff617dc38b87fb0f85404e23084eb09b140463fe86c50f161fe436687eb09de1a0430084d8a01f176c806c6710d41402e13f85f8a013147c31f85cf0a751c767fb87f88d971b2c38e46c78ce21b1a3d8c7e10f613fee1118ffaa00f1ffc34f4317862e1662802c223049d1b1e11186c68d4f1a9c7f9824e8e3716643c787cb0f791b1e35388010d8e1c6c138824ea0070a64190500184520a641944fff827e04827fec23b0bed1a7e338869e8ec31e243fd87609ff709dc1274ff98f123fde3fd87ea9feb1f2c38d4ff38e361f2c4004ff183ee17a40fd4fef81d604427f6c7c10da93fae155862701ee0c1a16fc2f106250b5616a861905bd3fa6179831a9fcf03c407786269fcb0a841994fe38242198c0914f718cc23dc2717ce15041638ba7f0c039028602027efc55107b63f3a7eec64305b13f6e0da81d08e670d243994fd99fb239041e48e489fb30f441e68e3e9faf179c7eac3f10b6d0006004800109120e2a7e7c04b1f9d3f4e025821101013f461b285ed06cd3f3e0fd802907793f3602683db01013f2e29086790cb2189a7e4c16902da0b727e3c17502f20b727e2c3e50afd3f0e106804b036a07ea3aac7e70ea93f0622c80809f7f183426e4fbd8cee173c31f86949f7719c432886a69f730f940404fb78b0a1a247dac7eb0d9a1cc43e783210b2a183a2c2c5850b16183c19087d30fc21cd27cdc67b1f353ece2f784409f631fec3984faf8d8a1ff27c8c5170c76171c7c84fad8b460cca7d5c2a105b914e628f85389f530cd419b86190b461a6a7d3c67b07ea139a7d2c34f1e511d1e36587469f4705541944fa1823206727cfc39300553e7633d84691f370fec2704f898cf63e227cac6370b960d4434147338ce23e5436687eb1f1e1ccc36287fd0d461a942fe85830d053e3e19186031f1d3e663fe8f978fde1cca7cac6710e621fe419186090d453e4e14983209f2307142974f8f864a162c3414f8d87c215fa7c5c6710f121e2c36686c50fd61ff434085830d3d3e261fd846909d11eee33885e304461a842cc87fd062f1fbc3dd4315862e01ec18a4f878c5617243414f858c6219aa7c1c67308c213b426c4f818ce605541924f7f84e2178c1b786a11efb1cfc7bdc7fb0ff13de62e5834f0d0d3dde32886a29eeb139c31283389ee7139c237847100553dc629085e903ea156a7b7c65d0d6d15e603a807b051915de2bb807f0af1) (ReplayFast.packedGroup 6 0x194c1df91031426111c1ca876d1e961d3c1c68391074a0fb489b5057948243dc52490572209452681784d8a20f13f427f9106a28f12fc24e51238f3e1f6a887c79d0aba199a884c5cf2245440604980b08a27144c88691090a25437e36287dc8a27290488791050a2643dc5249057a0ee448482b8a468a2728a48808147027a052c72a8dcd1eca144c0c784991a4210cc7aa5057a1be1ff4362902f20ad45160799143827a04828a0c62d0ac219a289fc21f0afd44f61a98338a277086c18951398da21c240f1513788c612fc7c1849d0efe1e3289ac22d0665443e8878f0ca2670fec898d05b225f1874270512d8ac242562e29094a25740bc3da51299ff21a222c3d02f0d8a161a893c35706c9449608d86f10d85448e31f8538a24318fc2e78692a23f174c349511d8b421a4a88dc45307e210da88cc5ed20a5445e2f686b4a22b14ac889c48b0ef21ea2888c5c90d01443e884910d9492442e28084ff21be28a2884d05b21ee187451484fd1f3628ca883ca4921ee28a2882ca41147615dc2b08f6ca20718ac87f51019452287c26784bf1ec943fe2e484ef21f643f67fc8680a1f7118c27790f987d6136287bc65b20b543d610a81d6a1df11a42738627097603e47ff50df9f3a28ca857c0f3024142a625984b108da0482851c46909c142561c4852aa12708a41945091842a073a847c21d0afd416e2f586aea0af287c2768586887316a421c503986f60ef2818c3571409404e08a81171ff71af43614ff7897e199a3dac3eb0f693ede2f390389f4719d484846a78ce21a9a7c9c21706313e3e3378fb69eff011c8774f79802e42a27bbd0c7211d161e33790928b0b161c2c24f758cde3e3a3fdc6711efd1fbe33d90568fd319e482d46c78bc61b1a3f3c67d1ee91f8633a8fa28fbf146486f47d98cf240c23ebc6751f251f5628c90ae8f9f086c85147cb8ce23fda3e4c67521291f063378f7885bf04f416f47bf8bba3fea3dec6711eed1ed633990128f5b034c14643258cea0c92295c5170a55041601881048a8f14642a341c78066071a1c6c03507190e2e01a838a871f00d41c740a1805e028208dc041023504260188108815b00fc05641e5808607920f3c04303cd078e02181e2821700c40854391806a0e420f4c04303d1041e0188106875301141d443ab808a0eaa1d3c045074d0eb602283ac8d4719c435145498a321522387c7ef0e1d1dce3f787728f471fbc3d146d78ff61b5a0d9c7fb03651e7e3fd87ac8ef71fec3bd47298ff61ca23a8c7c10ea11bfe3e086fe8dc31f04370476f8f821ed23adc7c10edd1d663e0875a8d831f64360474f8fb21d3a383c7d90e0d1bae3ec86ea8e931f643ac47278e921c9a38ac7490e291be63a486f88ef31e7c3bc47678f3e1d9a37bc79f0ded1ede3e587bc8f4b1f2c3e4479d8fc21f7a391c7e10e451dd63f087748f371f843d2473d8e7a1e6a3a9c73d0ea51e5639e87b68f0f1cf43c347718e7a1dc23afc73d0ebd1c263ce87088e031e7438046bf8fd21afa3a6c7e90f291c0e3f4874c8d7b1f9c35e46fb8fce1c0a307c7d70c1d1b663ea860e8daf1f3c30745998f7e16620d9c6fb0365018e36c80628da31b5c03146cf8da2018a361c6cf00c50036361800c8d831b0400646bf8d7e0032879c8050d3d40962ec85192049183627f81550646183433883250b2e18242c8869f0f171ff43f7878b09bd0c8633a8320865319d419443238cea0c8a193c675064d1a0633786808d1319bc34446878cde1a1a7c3c66f1f0d137e33984de89b319cc26c44db8ce6136a26ec67309b914b628b852c8a5f145c2974fff80923ffa82fc5ed20bd414e33c90529fc701247f14ff180963fc27f7c0391fdd0a260248288a03f19dc80f4fe58cfa3f927edc20d1fb53f7e1098fde9f8b087c7e241f7809607da0fcc04b03f107ee02581fa877b01341de46b38cf21aca358c6790d611ad633c86b48d5f19e435746b78cf21ada7b7c6791edd07f602581fc83a300ec0e844e58cf61392271c67b09c50cee33e833a89c319ec27044e78cf6139a34bc6770d2d06ee29281ba8ab714842ad41238092048a092c049024904a60248128824f012409340b1808e02c2053c037014d044601c811082430124090453b8a3e14ea29ec51f0a79156629085588aaf14842ab45558a4215520e7c03b039d075e01d81d683a700ec0e941d5807607521ccc03d07310e5e01e8396873b00f41ce439b807a0e6a1cfc03d073d0cce33e8332866b19f419a43378cfa0cda19cc67d06713e563378f948a7f147c29f469b8cee1a6a34cc6770d311a5633b86948d2719dc34950db8cde436a86bc66f21ad41d633d90748f73012c3dc4ca1847e08ec65046bd8d7a0032878c2711d3943be0588095012e16da876c063020a1ba43684e8d83c2158c74650eb8ac63c3a874c27f04e22662873c3bd0a460e0431350e58b5e08cc118862721c711ac236802aa1c3061c0c0808d014d437e2ef8548a1bb011c0258268a1b719cc33a8a7ca1b3171c0e28242a1af19cc3388b24a1ab01342594f679ece39d42948f46a153008c1fe90a8a1a70fc421e50c78092012c186473b8e761d2486347f99ef61e82398c66f0ff11b363668730a1a318cc2e186838cde1a0a867c7250e271f2c38950698e5a1fc238bd0690e2d3df67be83709cfb078473e46858cde)) (q (ReplayFast.packedGroup 6 0x419601e9064a47f0f3c06290aca47b0d3c33e867724770d2c1a089b8a473022c053523788d212d291ac79d0cd148ce2398626a463118c22f8adea45f160c806522d8c96192451552038dae1f6a7c7c2991f1d1136901836e888f111c02d844ca457050c16e4bf798b62fdc2a28c70a4531214083522785e2049a912c07700ea0c72911c2f1244304f418d521f8b9618d4341521d8c5e18c44ea521ba1c612d2811c64d206e408c3ea52198452094290bc08b0161485603e831aa0730f5481c52139fea0942908c64d206e4504907c79d0ffd483612d80cd050947d615391f4a41704ec09352098bce07cc2ad52078bce16da902c5a30671480e3878740a4030a9c18351ff845a46e28d2c45f234947f62e291bca3f71b8437651f985260cfc19151f780ea0a2a8fac35d23e708b419d51f187d6104a8f7c6450d4547b608c865723c1144e1b08512a3d7193c35151e983ea0c328f3c5c90d0d47962c78f82a3c703cc09151e185220b9a8efc8030fea1a9435185830bfa1a028eec65d06be1ac28edc5ab06753dd61a18f74a3b308a47c046a78bc61a9a8ebc5e70cbe0eec2aa51d587ce16028e9c1c50c7614b28e8c2910fa5473e2cb8328a39b0d1c3eb51cb8bc61a928e4c6350d091a5632086948fb319742f687d8a38f08a43f046898b161a228e2c6430c4d470e0e282b6a383118426d51bf8bda0d8435b51bd871214ba8ddc353054245bc8cc51b986a63f928ccc353233146de1a68370a36b1b2c2cc51b38d0246c638e86a2a1cb439419c51af88a646b61f891678bce459a8d5c6430a71466e31b85cb233546a6045802aa34f178c4c951a58232468e25f849ea31f0a648c751a1897e122a8cfc5c92251467609c8120a3370d44344519985420cd28cbc55d0aad463e14889b6a2a70464830510d88c61184569506f8232195c830503185320c8a6a8c13f024d28a60cf86f90f251fa6393860e8f83157429d45138bda08b43f443b187621f0428986b92219144e3e083b10d72292432286a30ffa3e5c2898a331452354434d86170c82138c18a816306ce3bb26a8c7c107621ae41ab835906ce0c547764a298b42168c272906f029a454a289c3b10f821ae452486450d461ff47cb902f0ffe1e7450f862f08c21ed450985d30a2640c434d86110c2e186432083151dda19ac1b58367097a12fc242822d1452354419c84b501da04e40885031867a40c2289d18f09b6190428951958b2e137a8c9c27106dd46460a3831aa31f0c54783514785420b62877ca290cb61ada3e0d0ef0c2e3e6c3e050ef943e291c3e091471492463c28090eea31f451c524918f09e2284c1fa84e5029a058c3998a04a31f451c5248f9d145218d41a786850e3a40aa8a3d14709e2284c1fa84e5029a058c502918da2fe462e3f58fb10f91451e1a786350d0a1fc43f5879d1f62451c51491898c92461625f866aa2a745ec50251478cf611a47c4865b09c205342d485ad0d6e189c147832f22a543f609d81209483117c8a347c1943e291c1d88a330d7613b4230863521fa13f451485eb0cb61adc3e08a1307d6172434087eb0f1213740c68155140a0d848c247c18bd6196c35b87c107e2114c3f987eb087a10dc7fa8fb10f1202a41dd8a41069e3efc5028361129209c411185e104a143f627686352312284c2e490fd0f69462627685870e3211843e087eb0f12136c26c814d02aa165c1f4858f140a17ac229904b087a25240549080876b10dc2118427076a0ebc2e8839aa30f16243405185a08a25228c1c3550d3546060b1902ca2ff18d48af517d82c63e9a8bdc34122f3089c19251778f3a1cd28bac45f091545ce1958366a2e30a84313516f867208b41b5509d8f3a19aa225d09d089540c630690309f1719143158f8aa2d71b14340510b8b8618cc34045138ba6055450283570d350ec628991631492442c1d850ef9f3a28a21d8c3b10c2e45ac519916d142645bc523863f143e28ec270838907fe43ba8b7ca1f0c2e45b450984f11ed145ae2899163149245bc5238a1f22e2284c8b9901e8763144c8b18a4922d645d451983b1148e447c50986930b42173c2708a3b143e11bc1c490ef873a3d2a1d8ca1f22ea28cc2898c850bce0fec8778a29097e3d947b484f11426114c8b4843703520ec426751758a26458c524916f148e447c5099171143d45ce1ab83671e6945c6322915d0f6945be28991631492191450f915788c2455a8b6c3f509c145ae27f8501146628a433d90eea2d3114c2885167877610da877c65f07f6148423483bb21de12c28b2c37f072d458e32c85e50d5d45863fe86c522bf172c1a786829f173e2c26c85890b1e1a0438e869ea2bb1b2440186a2a2b718f43e951578c6a13b42c38f8b09b21ff48ab51598e921db28abc58f0d3d4556858852aa2a70c8c50251518aba0e842aa514f8aba453625e8666a2971c7434151378bd21552898c7790fe9443e1498347220f1a0c83f8322a20b18ac3249137097e3e0c1d0878d221e1552745c5e50cb20f641f385548ca7084c0fb45138a26194c1fd8e8b220a28a428091311491441603e84691f120ebc26584b10966415e0798fe29d17194c50f83fb0a26115403f8a4120ae28a425f8f6507b20f9c7aa84371eda17bc2a281fd1d15194e51991070a2611545198a411eba415c51491050ca6448452346538a4e) (ReplayFast.packedGroup 6 0x4d8621c83f1086e49e49afc5ef242d4d7619f87d6a6b718ac34146a1844e1a829acc6512132403212fc37f0739095612a825f0b6d4d5e070848924ed4d5624386e7020d495e1f092568da3010c1e385450da21c240f353538052074a9a8c0e1026a121482ed05d020d4d3e0798ffea69b087c10b853a9f73036c7dc534b806a0f2c831534989322ed29a3c09320414d1605b8b74a6872e1409a8bdca683158c571533f87c610da999c5210ad21584560838915d54cc607e9020a16f4cc462983c918d12fbe99990b717dd4cf609b813317294cee17a81faa673032490b5337818e02e45ba5335856a273a915c31524560c6a999c209040a2f92998c3d1079a312a997d20f206d304e05e80c516a92fee2d285ad086d2fc65f88c1304062fea5f8c20b040a2fc2996cb9109322e0a995c07d00fe0c72994c51f0a422bfc2b48b06a54316ec95053278a121a4a992ca9b0ac22a62947c9e90ac227b2929cfb10e3d44562948bd69fdb147c2908ad10ac22b3a7f5c61b0c4212d27efc489139d3f3e1f3857c9a3717141c4911498df2f5c2438bdc98bf147c291839a917f00e445f4bb38df61b0a5c0cc5f18de12645d948bf81da023481043b38c7e1a6a17fc16102ba00aa17ec5db0c8a4032084c3db1fbd000e020800319c1014e7f684c88007010c67c82ff05fa011468b83b3000634545bf86431f9d000e7f58cd1008a345c45f84a91a36010c67c8b81090e1244001804f00a60ac4084905d8dde1e1c2644feb85fa3fbc1668d0c9fbf084c82e4b7f86f60e6a1d9c0451a2e22fc2548d1b0922010c67c83b307b60f547e18d231a2a33dc2948b7f0902347a5bfc005009e014c264838f0f0b1d443c248bf917e01f403f831b1a1922fe5bf8d1b008a345c0218cf91fbe348c09482fd004e03ac6688fcf0c860e6c68a8487117e14a468682cb19ed3f3e0218cf917034a3c6864b7f808a345c09f84ac85fb011468b82fd11b704fc257c4a9095b0f6426743818aa607ea180c3fb08790bf60218cf9008a345c5c08b7f05fa0e0418084ad05ff0bfc68944ad808a345c5bf82fd1702010c67c8553253604a41c0c4ad095e189a17ec04319f20e0417e92211a190e061088d0c8603346c0218cf9008a345c5c08b7f207234541808fc31fbe33dc29e8d230a5222fc25f88da86030e0417f830105ea3fac091438180fa01ec1de8fcf07020c049295323842207ea7f7c1391fdd4c860da81cea63f0ab41188332a63b156c3298554a63714fc10c8538a55b17441c9853e9cd718b49564cbb997639ac11e8eaaa633032c880531787ea1392274c62509d14c5623184dea13b1ef484e87fea6270d7c7b752d187124b42988c21f028e0c72987c21703ad1a561aa8694a61b1f6c335519fa1f613bc8cf530ba2961a7a984c1c525ad4c1e09d8122a60b3fe426e5303a2be4c0680c9026a5ff437c33352fd8776475c97984bb0ab63ffc109802503ed4bee1d08443086d4be609e8126a5ef1fcc3d285f489d3139c20084e8a5eb11a425852f38776197c25850cd8c9e4332978c5690ccd3f5e2908fd6a5df05546bb52af8b8e071495752ed8abe176481352eba556199a974c6672246151a973d00d0b220c82972c7230f3a1f4c15c84790cd54b8e33492e18f3a1f1a96fc27f04854b7632f8554a5b70a9c19950278b82409a36cc7b70db14b66907900ca5af490414887e8a5ab45941cb837b09614b4e858878ea5a314ac20892cf8ece1ea2966c21903ad4b2e1f0839ea5930a4436b52c78bb64922962c15523f14b0e85f92c1a1660dba95fc6790cba4af614f8626a57709fc1b752b9844e0c8295bc1b503ed4ad610f831aa543176c322856925424032833c45320cd4a9695288008f471e8c3e252b3a46a1ffa958c569255f14b49558668a55b15a429552ab8f461f728aad1550fc54aa638a87cca54f0a9408682d8a54b1e942fb52a38c6e0d1c34152a1a02e17d217dc2fb1ffd4a7e2298396a53b3f5c1de529b81ee03d431352998176028436f8749074d4a2694486c2a4ab04fc92a5297890e037c084442b885616842115295855a08c419c527787820de4083927707154a4e06292918eda1122947c13d04220bd418c528d8a8a07941d6875f0e154a2e1cd83970ba23f52944c6fb03c6092c0584531805e030436144198a6210641cc454d8a9a129c1de52878b4616d4213528585920442941c5d124c94a06321853e887f121c1bc838a887310e421f525f8bca1ada37ed25f0df9485603f9214a3ef01ec8fb527fa4ee041a93ec65d20b549ee2f590d2a4f3166c2d48426a4ef1d4c37752759f6249ce39f8370a4e317cc7b6501b8b7a406a937c3c70da549b603f828aa4d716f431b834d0d0549a6170811924163712933c6610bd207d42ab441d8f4a1d1220ac6410d350c2e20a841d0b6d0c0e185861f0605499610f91d48e0304d406f8499023501660d680590e121c040f38561038d498e1f88426a4c30aac1528318a4bf1bec0f25239819248e292ec0f90c4d496e06f810685a708640128fe705a6496629a81d2a4af14dc2c052558952048a929c2fd0c4d47ee8fd8106a4a314dc1cd524f81c2041a926c1e70df61bf2925c53307351a867bd8fb10d41492633a86050f6e1cdc40086a08c0b18143059247a01a49167cc8320a037406c3405243842e0742920c291056d))) (q (q (ReplayFast.packedGroup 6 0x51c7474009994a074c06e8d3d0212018401386d5077e0024201929107964e72948cd3d194a074c00484030212037403086d5077e009c753939d077e009c5ff8c0107820f247518ea50a9a0e0494d8e17059b4a5c6c840098212037403086d5077e041c37686e1003200440138bff1802028400480850106377467e80f301f603e46c88627059a3a9c2a68ea307863a940679378859b0374030810726da0b3475284331d45074e69e81d31d4e49862428ea89fe31b4c9484109808204246c841d39a7a009c1f38ea909123a84925912518022ffc1f3801f0032004401284cf21c6074c31392611d1d074e0e9861f0cc60b747f88e8ea4b34a6c17bc4ab099d0aae1f382aa859b0f149be41d39a7a074c01392510a9e3a820e9cd3d03a6364492c81092772385c09d82cd00c2037400c801105ee1b5475080b301023f341f28ea31d4a49dc9dec4091d5149665ff8c01026a3a9c74792590aa312ac9d44109804a009c022804302123a8c73c811f07b615441de53bb808a1b529dcc1d31b2203cc0d18180821301140218ea3021239e29dbc18d1d550b360e98d91077e0bdc75083cb07923a9c752813f08ae4dda0e9c2cd1d460f6c17b8ea103a60f2c1e48ea71fbb3a9475583810322385a1c0c14901b24dda0e9c2cd1d460f6c69e812d0062009401381d30a9a4edc03a8381039e07441528fdc8703007c00c8011004a2ffc600838127520b8487182bf06314ede0088fcd276305249d7ce17252f064475541d3804a3a9c0e981ce8a6b01d49b380d9194a102c75241d383a614d42938d3d059a3a8c17b8ea1090e04b4020803100c2007c00882b1054a4a5c16c86ed0ea2418c1c880b308063f340538147194a02f470b41d3859a3a8c17b8ea11a7a04b4020803100c200940e982b1252e1bb48318e8f002202cc7e681470aa7385c06280b71d4a10cc67e42cd9a7a009c2a982cd1d4e4ec49d753b581823a929d8c499025a00941bc848726fa4a5c15881d30a4e0e3c910874aa6fb126437392218eaa0e9a166c55324420b329bcd12501014886170912506363a3a892c14b1d1d154e1e082f71d410b3669e812d05ee3a84166849b1d55153e2448ea8859b0de406e82cc87030f9c020806101ba052c9bb93a90166124489242f7804e4942166c11b0dea1d641d3406180c23a3a155c14926cd03c629b857c80c30aac9108d9103fe009c0308ea30aa60ac4152838101e234f417b82dd24a20b3217bc0f11a7a0e042a982b100c23a8c15592211b2207fc013864305ee0b36750937d27563a9a078c3810aa60a9415581ff004a2ffc60080f1059a4de43138e790a9e07ea9bec49900ba4a5c373875526f90e0601282ab00c20e040ff8ead040a39e40fd86590aa60a94910861d0412396416480fd02b60d9c74f47858f0a13227f8c14b0631154e1558314870307fc75682051cf207ec7f88554821315440fd4061855648846c881ff004a2ffc60093b11d4e04241c08d3d23220c5470b82b1054a0b740308ead040a39e40fd85530c4e03ec0c48ddc80c348846c8806100ba009c9288ea1090e4a5c3778787099248849d9d3a71b210e0615581ff004a2ffc60081431fce0c649bc83811cf1042615583150c2e18445ff8c01057e190c72c8201041239e40848eaca7630aac0ff93ab82960c6a9bec06106f20e9a155c2ab1cb208049d542f787c20e6a155c2e12442364402e80dd004e0aac33082f70cc639e41028ead27523a9c9d68ea30932046c37986e90e064df415882c91a7a4a5c9d7d2511d414df603081ff004a074c29385371d420de41c784871a7a050c9be53ad87b60ef2155c2ab1d5a08149d5ce7905a70bbc74f42ab85a60aaa9d4c14b27550b4e5ff8c0105a634f4170802705620afc188846d24a23a849d48ea727570f9c26753a9a442364402e80dd252e1b9c378811b274f125c75542ab97fe300415592211b2207fc01281d30a6a189c07d8ddd274e051c0c48e16a74f07fc18e522183fe2ffc60092211d1e0bd417c8e79040a080475692591cb148860ff8e8f027a48829d2c01900220f7485052218632488475693a503fe2ffc60093a705ea198473c9259040239629d3c13d03fe0c6a910c1ff040a39e474782f524414e960ff8025274a3ab41028e7926763a3a9d2cbff18024e9494d86430aed4e9607580f503fe184416c813d05f20c6a92cc0f7004a4a6c15f9258a74707ec73c53a199fa063c0c58d9101e637729cfc487273b0e5c75051c5853e47129cdc37b07aa0e5a9ccc16b1bb94e5e060840b0141001e26487830dba1ba49cb8d3d26a2041c6ee800702d63294060840d01414e5e0ba8169194a3774060840d272b02140505393818202829bdc65b26c51d263b6876b0e921b749bd939187860e9a9c7c21f01014e360cd8cfca7174a6c091538989360e9a9c3c0eb02454e1617982ed0c4d4e0e10c8fcca70317ac35a537f8a0e3aba9bec21f06394dee00480a0a6f3080474782c91cb149be022926ea6ef004400c80808597003c00b8080857f0b2c15f8626a6eb0f0c2245373881e02829b8c21f0af90b0608882c1059a189a9b7d039249f179c2ab40918266493a047c08f012216da928c3e124a14c8610693208dab00c436a536d806204d41e786d4a6d70de42a283a8a6d304fc8f15367806e034404053658dc202829b1c5eb0d6d) (ReplayFast.packedGroup 6 0xb840f68107049639e437386fb03d10e9e2198cfd000e364475580f303323772005c00b1d4e001c6c8810901d634f40798ddd26a23aa217bc529159d002e00582f71d4504260038d9101ea03dc002807f004e042475283a71d5a0f3494f8ea0874f14c400242f7800e236c6c8400b800e3644002807b00fe009c5ff8c0100160f141e083c71d4e3a84756924b24b1002e002800b055739e41088e8e80173a3c0058cfd003e001403b80b10496018410b821f1cb23ab40d6928c8017001c6c88045095e03ac69e803100c20374155800b074e1d5c3aa86e90d8602dc05d8e171d4a041c93085051d4d0aae00282f705560eb2371c41b014d0bde0038d9101e637740448045095e03ac69e8031000a01fc03080dd004e1d5c3aa86bf0d860de405d80b51d423a9417b8ca4895f001c6c880eb1a7a03cc6ee800500f601dc03f8061003e017c09a8ea71d1e08442578217043e39e47518e591d5a06b426784911d56154c0cc8cfc8aa702c4125928c8aa3133c753454fa49e0ef22a6c0fb24b903e6206808301f1001e00392971c2e142475740f9816a0282003d2971c2e3a94003813126fe3a9a004c5d10a75001e00380091a79001e0188041000a018407c800720c60f447568531843e3a3a003d2971c2e03046528007273103e6002807700fe037400f802717fe300437680f9017633f405885ef020e3aa42448ea11d3e098494540f9800e377407d80f901fe00c4020811300c2009c07e81090da61db494b8e17089205ac652840d1d510aae7478545043e3ab20e9c3d9010104261df83d107863ab47518bff18020f241e78ea11d4e492c2a68626800b00140758d91001303b46ee8007832e3aaa002c06101ba00640088d3d00123ab408481d31d4e0f4c15580070a6204ec0028ea501b24e940408ea107ae121c9dd8ea2800b0aac298813b03a63a9c69e8005090e3a842a78045007e3a8c67e83d501964dda2a7cd3d01ba0aac0e98ea70212002475683d300c2001c01890630dda04141588e8f05be3a7a002c2ab0a6204ec00380091d5a074c75383d3021234f403080dd0032004436a8107008a00fc00286ed1d4633f43a880cb01020f5475093bd071514c61558e1701e610fe9db8ddc859b028437187710891001e0e98ea71a7a498405982ab0032004421f82cd1d4600240e98ea70212153c29880068a9f0b3475180091d5a074c75383d3021234f406e83dd1d420de49aa8755074e074c75382cd0a673a8c298c4951d55001e7568ea707a63a940628e17000e3aa2166c1d31d4e34f493081091a7a037408380b30556006400882cd1d420f5421fc081027a3a3a166c2ab01e6377416693b71c2d0b3637687510eb60aac05980091d5a074c75383d302764ddc1eb8ea5277a0e442b484468557002475681d31d4e042469e80dd1b220aac7508487274e041c377878707a61322155cd9103a63a9c9d393af00320b3475183d505563294948936685570b3475183d51b2201040048ead03a63a9c1e981091a7a00c403080dd004e3a3c0a393770166032c36786d519fa1b7415542cd9b22074c75381091a7a037416687010de61ba4930810687031d7c031431387ba0bde20d8396859b00940048ead05c20b340e98ea707a6042469e80dd1d1e4a4418982b1020a1b9c3aa83ac859b15042a293a285574e7c04184030141074e0e98e17059a074c079818083a73aac1558ea303a6364402080091d5a0bdc75283d102920424030849b07020f7c7508379074e1d542988ca5032e4e621c0c01900220204065938c8557074c6c88149003200441ec8081019633f40cd8eaa83a7052400c801103a63a8c1ec81ab0101074e0798ddd00123ab417b8ea50292042469e803100c20064008802703a63a841ef936701023294059808524de1b7c0508403072d074e0798ddd277a4d5c75441099a7a04ac02f8133025a04d470b8d911d4e3a3c0798ddd0212329404282ab1d4212bc751837903a63a9417bc3e307010aae0138bff18020f7c17b929b0736133c321811f0631074e20593970dbe1d3c0e941099a7a04b46c88e8f026a3a9c0998e1700be04ac0048ead003200949b383d907be0f8c7518ea11d4a0de49de81090eae1c0c0e9c54f071504261bc936b075239e42a0933a801334f400c8009021204cc09a8e1705563a9a084c009003200440848ea707ce0aac70b9125010203249d041098012042469e806101ba004493081070dda1d4429985510806074c75083cb269610fc7518fcd2522154a2a8c0091a7a042493085330a6b007c053453380c2037405980d526da3a920e9c0dd24c2041c37787870212018400c841b1d4a4db41e780b3018a13248328e1702764eca004cd3d021232940e980090a6a3a9c09a8fdd01ba041c37680610aa214cc9bb80bd2522385a7eec06101ba0efc1f293b50da9154606e8135020e1bb40848061016614ce9a58ea10a66160229ac10900c2037400c8011004e0f9c9258ea10a6a364409693b1010202cc36a83c91fb914d61f3810900c2037400c8011027e020405985350daa0f0446d8ea28a6b03cc6ee808500220f9c00c813f0102017c0998e171d1e0e0429a80cb27523a9467e849109523a8c1bc9298801334f45ff8c01001204b409a8d911d4e3a3c2a8929a8013329400c8011001202cc05e80c11c2e3a941f280812523)) (q (ReplayFast.packedGroup 6 0x9fc28b8569205a27943399433054e1d2419c89410442168c2da85dd204e4fc43e383eb0f362724735845307061082a19c3152863376c74b84d51d313ea62408e949b230d5c94a81d51b2227d459781c51cb2398c8f48749062936467d4827f1bba3aa472c8d911086211c81689e509aa3aaaa17c3e10b01364613f8ddd038a3a3c1b7831505da0bc43a28749067236447fa899104420654751542d854219045ffcbff067150ae2ee85f6a827504c1d986baa82f118427583eb1816505a7cfc5d10a723e7c29d471b89d60fac3da8c0b0e3534f62428d3c8e930d743a45429833216643658250a36b062c0c68251181e46d28b7c6731772505a759d16f06693ac670c81691a7f3acc69f8e19090a141c75854279d6634fc2428eb0a84b17dc12194238aba06f429d54218e421d02a0fc36b050e47a4748541d828a0442a0dc56928210ee602683b90055307e60f87daa83301fc26754178e361372a0ac79d27a9504e1ab86ba8f3f1e7c3e153cd8bde099a781c5791e06133a8f4c27f04e2266a782c66123d13be69e684e0983f307c60e86d69b4f3c146d3849b1df150462b18b2aa0f717a40f881bb259a155a781c07920f5353e7818d4f090e3bd2a07c46109b9503606d828ca8170e5c98dd31b0afe14e2a04d2db0b563dba2a4c6470bb2158c2a491230cd1501e2e08246a80b10341555403a04e4b849c654018ce611843e853ff8bb228ac31785630b8212fc9fec5f727f74b8433353f986360b6a9fbc0cd051913a67b984e906753e7e0e58f9ea7eb14fc98d81cea057140481553f389fe1a8a8a4d0cd08c613ec8a487fca7e3409c3c887c2a7df15a42dd90b10e261e947358247081617ea9f6c5e90cbe155c2ad93eb843e0f6c2c0472f85ca093c7fa872ea7d339bc1208cc09ffb42c43d28ffd0a594f9e09e8122a7cb499c2ae8668a7c715742fb53e1845a3f929efc27725494f7631993db25c24f529edc5691d494f6611581ef03754f5e2e186330a594f562b4938c9d4b1774752440188de0bfc27184e508e2100401553d383e606ea237c46f07fe13829e8c03b00e200e4037831b05a94f3e91582d6a79b18842db4fc18cd60dc425e81a30a19116e22d8fc0a79716ec2b490b10f4a39ac20485f4a79319149e3c569278b4acc17e53c3843e1602952c5db0b760bf42b492a4a7830cfc0e292b924a643229ddc33f0b764eec9dfc6cd25714ef62ed834b04fe4d629cbc34b04e2088c86c51dda3ba16ac9cb53bb838a089c96f53b986861a0c3f58fb10ca2400c2c8914aa76f13fc0aa86a50d4616442c786071f454ed61dd8fb7241240fa9d9c6830e3a1ef29d8c46922d91fbe34c85a10fdd4b8e97185f6a75f171c31d8569271a4aac8e953a7a41e0bf29d2c351044609cc7ca90d90e2a1fda8a5d14b20194a8e27f8adca39b4a8c83f91cca5730a4c1a292b8a68315a49a0538d8c9619a2809c0412025439633e90e49f6f14847db409b8b62026a957c5bd27191e161e5878485570304155400787aa001a368c2050da10b060a182c0a13b191484e523f8c764aba892c137247d439e02690e69fbb18d48924fa18b7a3f72752c5bd1d491a861a086a08a67191429946058a023e822c6c58d0c09469632b91a4a02b177480a53a38bb6410294bc3dd252d428602490a0a6d70f349b551c58a3e47129d0c133020d161e2768586a283191c8a041b38a3a06ca9cfc3df099d4dd60699374a6ab04fc9aa40f1843203c220cc3e5083110561ac841498030d54600538782724e1a92bc21924ad4d7e32d91be9cd716ec735528582864a1217dc0f505f548263309208a56f08540e85227827a489a3efc64d0fbd1f5632687d4a00319d480040c981924d7a106c20d256d000e01f800296ff0f545bf525f8cb2497a7edc03b1fb5026e2a6809b02cd4dfe19f827726fd4e760c781911a154e66865926aa72f0d7c96d528d854a4a329c6d14b20814e2639c86c909b9432631890c8a0bb04d482e537fa5824d722c1c5830b16491a9bec6610ab5425e10d9096a6f30e6401180a6a6eb0854146536d843a16029aac4ab02494d2e3e8872b05c900261cb800907354cee1f184cea617174c34d526f867e49ba078c3e101e146ae0e791ab03a148a6070813524514b0e0669100a53f16ac2da8440a53309842db5297807a035420d8081003a0e62371c0d50dc53ee610e8fb8a523026c04cc0990b6d4a36151802aa4df0a4c9ae9253057149862e483eb09de1042850c13b21411e163c2838aa2e319f48b8525d869a434486f9140a4b70d04961525985460a9481f524b82be056c810517583e6155a892c4f122e93f7613f915f203217e2752c2770bed1e1e3c383969d4717741284cfd9412256c7b88a8c994b3ea419b822d13390ece2e783b298033f943208bff8b461a6a3c3d2872515154628085508847108c21385d116fd1d2615391348aa31ef47d086f7100514ce315930a8a630f24257c37927110e9e096925a85571d249ba4109827a0bc40904061887240e49cd83f10bce10f2005c39727360df421b400786f64a2a002c00500fe01ec00584910aa2001c6c880eb1a7a0424930800b0a660e9c00284af000e36440758d3d00c2037436a804305550e9e002807f004e002c24883bd0a8212bc0038d9101d634f403d807700c2037400f83a71d4a02ec67e81270162) (ReplayFast.packedGroup 6 0x3c0c6c983650d561ab4a1b91c50a3e190c2e880fb013602640b34d939d22364c75854378d5a4e7622983f1086e504c5bf9101014a10aa8e8c34114f93c0e35c902d21d205342758f031de6147c321874123a23a441ba8d939d6a06446c980f3027a3f8c9b151d18cf20d9435583750a9a059c0499435276a0bc40c98cfaa05b0d0452c4f0386822a143b08a8e9de740bc7cb8fb71dd745ec52c47a387121e8a683c4eb1a0d38ce32591d09ba3034c0534d7d9c4637440cb8d789a7f086c14242e39a7e0b8a677ccef1afa066c7194e4d86da336a6d7c0f30211360e6a7848509123bca687cd05031e3682678ccf11b06066c7264cdb9a1e36bc0c98cda9a1f06440c78d0e9af733646bd4d4d9a9612046a64d7b9c5a35ec0cd8cec99b34e746d5819319b13ba66e98e2d032e35ea69fc6b91a7e43a41b085ed1ede0d8411691b90bda0c5482590490d6e3bb40b6865b1c520a240c88da09a9306246d04d3f9a7e40b4a1b815b06c208b48dc8579022241b42f68d490d6e196c7758f03090a3ba2a1bc361045a46e42f68f6f24370c54748502d9a7e057c0ad867d205a0cac197835f0662486a75fced11d9a120475f541f824201d4880521b8d721aac3568287283e0c5408493d125624404a1a8ceb0a0e14240b5919100d2084410b90211f9206ec321802b243650dc030c061085550de2ea83f90b6d33ae7118d79033633aaa1ad3b50322335e0c98cd6a83f3a64a0f8d8f1c2e066c70a931919f5507e9a7812102723a52816cd3f205a4b4e32e9362a05b0a1c7588eb526f60a240c88d929a7f412c35c8d3f06be507c969902ca56301dc03a831aa05b1ae469f835f283e19f481682a10672168c2d785b50d7240b43568287256250d4a1b850903563dfc21e543783023744711810d032e04246bc543583460604086810f02120c6c03b8f7f276a06340c88d6aa563376c74c92b10332385467d943383563dfa816c287062a40b49588ff50e8a0dd2a16c5630bed507e1438353062a376c74c941f1f12138c23881292843065c6c7541f867a0dbc3a28ff5062a40b61438e991bb63a5c0cc84d5164240b44c34d3f850e377c8cc8eb5032e06346c98fef1a7d504e229843ca76b3a646808109031e366a70bce990322363a69ecea91c2e141c0b48d3d1d4d0cde1168336a5a7138c27286250b6a0ce2958cddb031a3a6290ec34b1d1d47ce5968561166543d630e84e6882f105c20f85b6a0d73ad426a8ddea05b088c7514fe986c247ca683c6390712341c7dbc4611f6d3f562dd92b09f6f0fac26e4e959d2e3a542428d3a9c571ca43ed47a38b7615a43d18e6a8ec313ac3b047a38f4617da6d1c6d70f410b8e17186ba9a0f4b4c2974ca58212048408782d88e2f1c5c1b949898b3616a42104473a48250841b7437d86fa0e72171d41308e615e41ab82870e92396465282e3165e26241508c010c82096c985869b159216741c48fe905b2341c0b480ed1c5604840c78da29cb3086c18d4989965e15e44fa906b0696071487a8e6285c711cc1378357050e1d241718c010c82097412b930b0d3616742d08fe902c605340ad815f1cb23f5431c85c1131215a4230902d0ec2285c7db93d4a05b18e49878f150712285a7eacb19157e28fc317846107d6192c26e878d0f3a4e34335855d283612fc2ab865f160939662e0904d13124ed431c8989261e13ac50b42e3850e08b433e816305c6174c98586150c3244d412e8fd485c70a1c3a4857920d648740ad81211cb23b8c6d48eeb0696095c4f589e5135239fc230864b27aa0b8c60f4e59a09a26242b484eb142e430c4e44ca5a82611cc1ab8287045a092c2bc8ca50672097412d861905420abc34d81110b420604284843c9b23174c83347618c7216ec2b4846107120fac816852a88e736440a6835702c6056c0af8e5918021904985869b0b3616742d085b91fd211cc5978b23159211841c484eb07d63c5475e84dd047e1d827f4c2a1073a097c1cf802922e201f403f81d11fd20b5a239d42d0c72507c13f8569131211849da8ed30aee4b2c75e8389115e22cc7db93d508e526262b48639156e0e24735879b21621f1c3f1902727aa177451b874913114ed62b4863908c213ac7db93d5276a2b1432392ed0cce1f1c240879b1cd53ede45987e30fba1e947fe902f25da163c26f8ac509fa3edc556542d84fe2c6455f904d0ce611841f584dd0f1a1e4c3ce8747285a1d244c885dd0446505aa16c62f147e0dac325938d0cd63a5c1ba941b097e04245828d9927da063c1318cfea83f09fc754904d0c7209fc2b48ead0aee4c3c9da8ab7146e0e243308ea104be45c29dac4eb115e22cc239ca170e9219844b39171202a07649be93b5076e11ca987d3d506de1d1c3f2504d963213ac55f4e59a43a41344fa8b2f16460d2c0e285170ce6118472c91e90e92292432592d69cb33a3c9878e58a09b09fca16834b13d6210c42389e50ad24084a1985d32616184430c904d0e9225042ee90270f8e419c3cd83831cd5413633e8315283e3a6c116857720f617a4826543393d627241c484eb1d7a4b2c769542d84fe19f47548e9f066250b42b4827f1d5a4b342bb8e59038a279427589c90ba63f5aa16c27f0cfa2c642758e8f157e4cac2e993c31d5a3f5ca0d502da5a613726c8c357285a0d5c6c8834b13ea27ac42188470b82)))) (q (q (q (ReplayFast.packedGroup 6 0x114c1f8843707760ebc545913f0ac637a23ccc6b9151e09fc52c879709d6147c321879909af1ae426b8679132a1ada521ca431b3606247114a43832e06346bc49959da226540cb929b1b312656a188ed10212065c6cc479994b213ac13f8de482a3002417181508f2f2a3c5038a59010e2a12387c14d0c5e48b48bd87370e6a1c4c3ce870f0e2f4614586470f844e0d0491685c104fe496c42f885d27fe090c17f8a43037a13de11581f10375054627b8151029a18bc387834122f61cd47d8879d0e7e114c02c83b10c963f02387c4f702a205342f68341044e45ec13f86e18e6e1c4ca03809d08a60fc421b86cb88560f5421144f782a21ae427b805908de05342f6862f0b32249449083b105fe0d048bd82990c9608ac39a8fb10e5a1e7439f82e505ce3f040ec811904d22c3421790a28b3305341a0917b04fe4b0227bc6b902a2152413f84f68a932b1c1178b2089ef05440a686b900b209148e88eea848b496c50a822f8682089c60741518bda1ae433c8883110e2a3c13f8151045e05740b0840127620fd402c9021045629cc1448a070b6e12fc08c85d11b2e363c54292830ad23672117c6b9151e09fc2f6867914fa01645038245150a147c32185d1045e135e32d86ab14e613f475a422f813615342db822f02cd091635c8a8f0ad2118413f85c10c5e05349ea930f0fc61f743d28ffd205e4bb42fd858f09be2a2c22184fd07e2459c53941518d7218bc5478887110629640a8816108020164237928d0456281c0438a85039606ec0ec81f10a922a2a0a8c6b914fa054402c8a0682a3053435c8a5909d63edc3c6879d151e18bc325938d0cd615742b184bf1516475c53940878c5e0e249ea92ab1cd501662f683631edd0026171800900b21ae48748a8f133208a41a0871b164205546078ddf158e1ab4a1f8de708a60fc41b984370346064428688db1ad5016635c90e90562091433a84d7262e01644c381550b82089c5dc917b1bca1cdc6f384fd09a625f43db845307e217648b3899480b3177411484030cea1ae4874834124b617042cc805902a21c5c6058ed104a213dc38c86cb0f2e1c3c3e686e1280e4e4c2fc40598b820d042ee82290cea2ee48bd8de50e6e13dc3898ff50f4a1edc3cc8797280e090c3df9027010e01649b2459984521ae4874815523b250fc39b83731fea16646f34cff884632be05280a30161135e12286b909ae25941a08227181e1c6c4c34c0f88c2055427583eb27123e0226bc24509ae1c6e1fd84e489af177411486750d7243a426b8ab523a216fc38d8717181e302c680825124721c643658caf062e1f342034c0b8e2e3ad43568c0f0152062c1b98e230e8a1424487c43d07d21eda38bc199031a1c5c128443f887e3aac1b9819924261d1238dc5bf0bba08a433a8bb9064a1cdc38987a50f6e501c203c4070bf1135e2ee86b902aa379c2e084d68b33064c75144d782aa2ee411486751bca505c269902d1b261662122c71b262e1c6c35c89590bba170411190e921b629f4487851f0c86174460584d701520914128833d0e321b2c38787cd2849091628f89590bba170411186790152094438c86cb0e1e1f34813855d0ac614ec54581bd0bca09147bf809d0356060a26bc4d71da2066467f44d789aa135c83591b50d5a388c28490d2981719e46ef86ad08a60fc42139413014a3dfa487d0db12b217742e0822321d22a14a1c85170ad21f0c9f890b907d23a8c2f5943c8e371ae44ac85dd0b82088c443888321d250ec321871b08de139420085a103964a048ba853a8e371ae452c895921b629f423084eb07d645bc1f584eb0e36302ca14400985c6002204cc37f22e900260a686b90c5e02640ae816108de43a400493b122da185c6a0899912b2207440d897d24b645ec32484bf0e6a1e74333855d1f3e243a6a0d16d0c2e4ec40b0815d0c5e05346a08a8f124a2484586917b0c9212fc39a879d0cce4e742ae8f9e9a8345b430b93b102c205740a685dd200235028d1c6492345400611490e906824b041924d41a1d218bc441888714e6170432484bf1a823e7c2ae93fc9a832a14a1c856927f5002635c90e901320534004900112b100260a686b91a820024547900186824b048bd4ebb8e7e0dba004c64308de05342ee8ebb04520d0419287371f621c4c3d2873f06e6068c2e08243037a002275dc5dd0c8611bc0b08883110e296417f928d0b9a088c0e58fc900121f0c85c8ea30f7e02a40ec81bb0b4616ac2da844127364a02004d0270bf21574221853d00120f7c2864d4188de1ae41ce9001151e2cb4563838906823af4750817102e635046538485081a3aec2818eb8a00318bc2ee9001287750ec52c53b588b20e6a8bac3e1072d40069da822904ee05748ba9000a76b16fc2dd8abca2eb09dc39b8fb11fea1cfc75183750152064c9da8eb4a00308a42ee814d0652400430492e3121f15742b48563121e243451e8b2905fe19742f29174a8771e8c54240998d720264a1d90e9029a50fc1b75443a80e0274a20c45324c54e762f5939ca87f1d047cb87451fea43a48bd8a8f12b2088c75185eb07e250f60549412a8732a14547943912b150ee35c90e9029a3baaa1cc5dd286f15a48134eeb86de3bac3a08a7d1e073e5c8bd4eeb86de1d047cb8ef309d63baa758c02702cd364e84191d881331ae48e890e90cf2) (ReplayFast.packedGroup 6 0x4cac912906d269a3f846a1831d027a052c76584bf090e29d475e86632736459425b41b7800a0b8c31787bf1376072419e8473150e1aec347868d04fe223c44580870cee236c0db848d0af2302c10a93752122116c1468021004a109c0d5811107ea059c0bf4c0b8c5e11cc54385c10a76302c10e80a50519303629f853926ea3ee4215448d8c5e26ec19e8473150e17042468c0b037a4c8460692571d36158c546866124ce155c4ad85d724f2088c2218243255217e2606c42b1d26140c7d44c0b8a7614fc1f08c0a891b05cc98b943114fd06de043800505c609fc0e487bf137618bc19e8473150e236c28f86bb0d1e1a342e0888f0cee4cac912906d269a3f8418e81a9027a052c606809d02fe302c0e78029004200940db81672762123453a929d090a3b0c6cb849b1d99302e28f862f255a14ec29f855d18161f1c391879d0cda19a42428609057130366068cab090a3232606c173181a12146988d25031234aa606cd971c3e06246f148db85c6001435d868f0d1a19dc52d84eb14fe303460782870af232ec9908215039e0a340148025055201e4a058111072e19847b883b511b60c2265dc53b0a7e08749cd8f711f19303e607817702e23fbc70a8ddb0312363a607cd3b1d2a1224749846f0b31303652d888f26564894836934d1fc20c740d4813d029630340e7802900420e5c0538c0f081e3afc70d81911b29303e65384811955303628f853f22ca4e14a134c0b8bf617dc5dcc4430bae1e1a504c07d00f616024dcc5c10a5a1eac3cd87150f8e090c4d4c5910bed1efe00286bb06b207223b9c5690cce1f8c85887a51cd617ec1c184430841072600282e30d7618bc0e489bb06961efc239c5c1038a15a47ea852d0c1243020e4c00505c609fc04386bb0c824c2c52d81c90c5e0ecc543838908e639ac53f87a91f363e743bc845d234229d20e4c6412616296c14f888f11160b8427583b30d3629fc54385a30f4617642ee8a8d19fa256c200926707b64f4c0e48580891b18bc9d88a7508be192425f866b0fba1dcc246838320cd11ce2dd84610c5e0fac1c487611cd605343d487670ef2104c247809d01fe0612043c00505c6021c504827f08e626a44d3c34125824ae2239c6bb06b209fc1a0847326160ecc3208a3f062a26a40e285691dca4b347314473844e285c2e083b3147e15a41c48e6b0f561e6c38a87c7280e17ec2068f2525963c52043c0050d76269c043833d0d1a1a3c3cc862f000a0b8c4dd827f08e51e5e91c817e88e711cc0de8796810f269c00286bb05c6021c31f879913764ebc54349a7800a1aec171864106b2021a49fc5930fa51e5e987836f150e1d0c29d879d0f2d22162bc8e58810f1e649858a5b010e1efe1d98a868f2f15749c644d78bba3fd43d287bf09ae409a2a4c5d90ac6500a127cff50f4a093c2fb84d783b2465a21fc8db087109162f286590aad00262f58150800b0b8c00486b906b6135c002867505260cfc95c86b90e6a3ec439f836f21d2016418a8c190dc2192c13f8a46800b135c35c835b06960014122814d0d722a3c13f828712b21774111843e800b135c1a58005048b1ae4547827f06b60dbc3a1879d00b20c5450385491d1d001635c8a8f04fe0d6c1438ddd1d3e3a3c12280051a7a489417891012869135e35c835b13e626e413f925b134e1e5c0a6815509ad1e5e35c89f304fe089c2e0834122f61cdc7d887131fea1cfc123824306e602740de81a30f2e0d8c6fa8e9f030e15e4440c0ed02211e5e4f98287127e3a8c0c98cba8e2f19d43c687930fa6420c387c59506511b8631792e48b330f7c1cb44d78e36278a151cf070332342212ac4eb1f6d09161b2921a80130b8c004828700b209bc35c8245151e496c1d84245850e17b413786b904aa091492d82a3146a4c5c9d8916d08de189438742a3844e0d043708f80848b09bc92d8a150682089c1228c0f029a1c5a122c26f050e496c42e885f048a135c51a84010b320a8c11581cb20fa095c0dd44d78f32285451e8341044e45ec9f7873684ab15e472c828704de220c4438a0709ae147c32185490fba1f943a3836f06ea0cf49538121110229f43cb85d10bda19e41f8825502a11e5e8178a590f6a06343cb488188023364151822b039609640dd479789d63bca2a4c62f0bda4e342ae8563151619642ab82570d6d135e503864b0b822214440862f0f2e2a14201856927aa3f543f187e5038242c43d287471cd617ec1ba8387034a069c3699292876b360c6a68d4e82a30fc4a09400982a2002417184d700b217b435c8549262e2ee45238a350682089c13f81551f021cdc3898de7280e13f404e8a2b08a60fc41da4bb9a62e18bc33a82990c961e645908341217e11840aa87350e723ec439687d30d921cfc173859309be290e0c88370932b0fc494c94128a93152450a8341044e303c38bc71b14691526317864b0f32152485f87351f121e7438b479984fe496a26bc5ed00b21ae4547827f0f324c5c26b8a7c8f331ae4547827f140e221c44187970f32190c53e8f8909ca138c2008a730b4211c40e584bf023214ec0948d972752363a26bc6b9140e26543178a8f2862290c6068ed109ae06343218375150a50543a14a4389aa41ac5dc86430ba24d348c8922314852ee65478a850ad23b5c93293c307c23afa4cac6b9151e376c6f384fd14e6)) (q (ReplayFast.packedGroup 6 0x307c3b6896308a2114c78d4c8d8c96323265dd31321dd323614886e084a306340c584d90b2e094260fc255031a1ed226bc5e509ad30761a991809773196c97a4bb397720012174c2e705d20a6c0218bb303c92ee631a85fb8bf6457a4dcc1631f1120960708104904700c401a848e8f4f1fdc3a387f31fea1e9a40fc5630c8e19a23f4c94f23ae25523d3c375032609423d1c35f26c51e1e153835f23b64c4a390c35f25a51a363a3818d06e519b61af94088bf71fdc3a3834f257514ee6078a6d0aba158c8eb8a808a5f114c29743b7829a1c6a172c2a927b10b8e0aa8255211647e20dbc3890c72145c1f584eb0b7e42c43b287b7212a17c4208408787ea1a32002c1b705ca174c1718005010e2a4420a89f5134e174c8f4853b0aba18bc1db8a4925721cd43ce8c0f0cd22c3c3239047166914ee19f93c125722cbc39a863f0e461fa429d45cd84520c92297c5c721621c4c297824707060274215452f8b8e14aa1dbd0bf22ee4e321cac18905cd097e96781be836f0b8c0028087152206dc172825f134e27d212fc341044e496c524829f159217343208929125a19dc317835907661a6c597859d0712097c143866d0bf614ac27587ab16461c5412181bd27b2100212fcb2f1d42097c96586271d5a19841ca41b785c600140438a91036e27d417287a3159224a4496867723d214bc597863f0b9e0edc65b8b22876f2b242978b2f0c5e134423084eb0f4e15743908647076e2cd2390c33f052619a44dc87dd26561c843c387e9837a43223d3c33f052619d4933853b166a06f428c86470fd24322297c5cd067e18bc0e2838921921e9c29747a3867e0a4c33a8a49062a192c3d18735217d1e8e31787230f3a1b8415c866b090a30720dbc2e3000a021c548862f036e0a7c17286770c820d6456491e907661a6c1a085cd165e16741c485fb09d62c8c336852b21621f8c0e48b0f0cc61dce23486268cdb15742b09267166917ee5978f1527364b2c7b88f25072b158459a42e5800a1aea169c7891f623efa0dfc4eb23e106de1718005010e2a4433a862f036e06fc1ac8a490766192c14c8341217e2cbc39a90830a2e1cb43ce860f05ca303c335914108ea07645878b3527da3b8a0dfc2e3000a021c548862f1596292c3258299037e0b4c59290bf0e6a3ec4396879d0e7e0b9c607866b06e2044c58884bd034611a4259850d085a1382169c2990c96118427583eb217e1cd439c8fb10e5a1b2439f82e709ba06241b841bf85c600140438341152106de00291e8810f0b4c0db8087000a09fc3d189a70d7606fc2e98c1f0682089c1ca85c10e261e9412385fb013a110c93143958e6e1f8c0e489dd27623e044f241c98c5e07220dfc6bb0ba60b8433b862f050e1dcc149833f26fe209440f88230b82089c23989910a3e18fc4a081bd0a7e14ec95683950aba2ee433681bf1d2d2ee62e087110f8e091c81385fb013a2ee24a0c227067e090c86790c88ee7174c31789410bba170464689e507ea4ec44ee8649097e1dcc4f5863f19764fec8134cbb8aba158c29d853913e24c84330936f0ab132361a085dd191a409c3e28f9723b132362ae85690ac627ac4f8863f0cc214ec990924e8f4709fc0db89a7191a09fc16981b7010e00144e485bf183e211c42186750d7619dc1a082270f4632dc4f283eb197627ac31f83b713e214642ec93f0876f147c3308f7127360eec1db93f5004a0aa49194cbb82aa1d8265bc5ef07f610041158ef88f4727242df8c1f0d1e173c4f587a30712302c2ec87ab0f3627c438a87c724ce091c2fd92cb081a3c52646c27f05a606dc04380050d76269c4a089c90bba1e8c4f583b3067a173c31f89c90b7e17741148c8d0bee1f143e187cd1f2e42e43a3917b1d4632ae0c58372991b15742b1853b0a7227c4990939b0cc2156260fc55d0ac6499c4f84c0f8c5e4622336c62f0e461e7415c84850cd930362f7907298170e2473549b9983e19a23c3c53b0a7e1e1c89f4889867e4322169c0050d761bd416947bf83ea0c12169c005010e06dc13f86bb06b20b4a3c3d39b1ee1101633081f506110b4e14f864107660b4c16b81bd080a1e1c44487bf06820854792828d00f21602444c69b0b7216841d9862f0682089c4dc8243209a1c347d88325029a1392202c69b0b720ecc33a862f050e1efc1a0822717fa090c38687150f9a22244c88abf0bba17e42028790911315a44dc42d38766190418782d30f0e236c2bb888906823c92444c57706823ab414680db01a63c7465e840d157e222456248dba4ce4fac7b84889a5da4b848a042d38d36166c1d982870f7e0d041698ead2596499475084811d4d0b4e2ae941b0cc20b4c2ab47bf86823aa23c3c55d24ce506a37ac5d308291a36229848d8bde10da0e4c6491fed06de04382e1000a1aec33b862f05c62234444888b111e09fc0e4833d0d1a1a3c3df89bb08e62a1c0db848d037e3a5c1438579181a1bd492b8f0924ce158c54646f59116223c13f8e970af230341ca8393050e147c29d8fb9043a423c83285e9014a1e1a0dfd32b244a41b49a68fe11a860c740818101035204f40a58e211b323b2c25f84c5090e046c75e86f511b6418c2b981bf1da614dc72e48db818a02f4763841b1959123652d848d1d2e0a1c65d821526ea42441468cb7005201e406d83971dfe102c77a448d911e) (ReplayFast.packedGroup 6 0x4b2631685c50a594b063068f99276d4abe2808afaa55b420c40287390d92118c27d869f2553163c26f46fd835a1bf40e34d638c5e3a8423a847925520b146b152ab877612ea954c62f1d424a7623a8f0aa23b138c27286172239160e14c8582a5274a0c0a5850ea523197c2f48556a507143c99d851087ef03b4a0e43f381460fdc21343938ba20fcc0158393084110b6317842ca257454c27e912b0ef940562b181e1202949d62f492dca4a7494c34951538c9612fc27e9152a0fb18bc83e52578032495a87ac3fb21ea416a936c0f5025146963178389245d46868d285010efe4682932c5db255d498e39182b6a4af019c08851f1a3e20bf2929c61709c1469628091a48d133e5c36286890641491e77c930ca2d745ac3ee4fc3829a3e9a133cfc304cd48ce26a8328a45f15a49758e6a8d2b0d547f285a30d2944b6317912ca45b158c2a352238c8a41623e5c7cb1f5f3ebc8664ed78c5e117c76b521b8a4215dc643442d88be10b2909c293044e071419392530575401e2f18229248d1b662b486450c5e4aca269c6710db21f4c2699006a4073ec43d0471782aa19d48e38717127f1cd449f84dea3e31ff47cb92b8a3170d248c591c8a3cb18bc263866aa3b748bc34051d99ef63ec497347df860a07642b087dea29f475c8a792f2a3a3177c2a55187a05e1b148c38d4ea2a3192425f845f0efe1e7424e9151039146f61a4921ea36b06040c3808d02cd468e2789110a3431ffc3de5197819e4402386c6a10e191fee32287faa3270f7421b51898b6a139a8c2c645211545d62f19044a2df00ec01c82dca27b190495e503d8b964ee26efd03d1bbd436e86d93f2a26b0cec30f86b6a1df1fd488850db8ffa40bc27f87b4a1a70bf43fc8c0a9b4717146d191bca1934cac1cf50b984364642848cd631ec6121c7a4458d8ce216322c1c58327713ff622f8ffc9a4b0d0c6924f8d8c5e3e32805c5c120153ff67fe8f8f8cea3e5c7c7508f89f6455a845c5e3201941f62b48e6b0902199a3fdc34b0ff511361a5939704e21132839c27f254941ae0aa917aa0a3191433890508c1f1cd4835458d8b1a183c3e9908320d71ffc9734f039e061ff2828c293067e4144370858d8b2a1632828c33f0e6a1d0c3ff91f906e206348f7504f86a61d22826cd11032638d2822c5cb20630d3c8a5502d8c8a406e27f9156a00319e42f6904e9ffb1f746074ff78ac609dc80d4fe180f249b27eac2871da93f061b08ef09f7f1b843f84fb78ba63ed61ab86989ee7058c7b94fa9897e3cc27cfcf291a22066c6d84f8f9b1e1f427c6c46109da11427b7c2a106a63c22792c3dd073d15362a6929102cd3c5678a8ea09e3b0d5c3a44f1b84fe269a78acef90fb53c261b091349df3192c9644ef38cea0a6432592031d413bae14f810f06220b6276bc64924060722769c27728553b461ef839e9d9b0cfc93a935c9d973e5c85f47cd8f8a1f0c3e68f97217232ae3a38caa9d8718fc2e7853e9d7f055412a4eb584e217742fc4ead807a00ec29f4473869611ca754c3611db93a9e2ae91d69d43192c3354cbb99761c6a692cbb91a4a1a1274fc45f23453a5e0a6918c9d2b457c711ce150fe1387e0b1822d176538563ce8c0e9beb3ec495c4de98cce1204295442d897e0724216848a9bcb158456246658eea18d43378517212a0e243e98665091511461a184509bc71fc48af425184e24114128818d23c91bae375876c9bbf0d3c8c94ddd9ff2442a6cec4f109da2ada6ccd07f2571365e21393b5085136561a1866f0532195c2c28fb50d05364e229850c9a570d0c6954d8f8b2a182c19042cd87a20b326c1c4ed2381353e276940e859b03041664bb3854244f23d3c22325bd10b62ae83830a710016002867f0d7600142168bb30f4d350e83f915e8f4f18d46a08d4300b21e9c4c2915f0fd63ec46a6c3b722f51e9e6a08d4300b20d0c8bf87eb0fee3ec43a385cd029a1c6c1a187a69a870d0c31a8d430d0a34941d84d4387622ee61a18d431772162c9ad4d43868618d4325829920062ee439a935b0f3a161423a866a9a830d0c69ec63509da34ae34284db0fd534961a18bb889b73ec43c4834309b533f6025804d0ab533663ce881e995709dc2ee85cd1956486265ec5d9285932ee0a687c8988b0b4c3f54bb98fee1d1c3f58fb10fe21cb4325829920620e561ca837089b713b47df44518c963e3a216cbb3000a11442168a050c6a457c3fb8747069e01648c98956885b18d48af87f70e8e0d3c3f8879d181e29c4325866b097a136c53d8bb9214610b47e044db8c6a457c3fb87470fd61e243f8879d069e0dc460f8a5708a63f02228cbb3000a11448288451069e136c8bf87f10f3a19bc65e935f19b213b49af879d181e27642f68c45191a32ea66ccc0f15f132f68bf87f70e8e1fc43ce8c0f06de09c49bd897a8f4f13141b744dba2fe1fac3c487f10f3a0a848dc919906a644d411085ab029a32f4276846109ba136c2c786b70cb6303c4bd82710f4d32f614384c51d3d11463f6835f0762192c1b086350cde11448bf87f10fd61fdc39687890e8e0d3c1b78371098a13b42308813052238cc173859303121372409c27112791316138898488a30d7c1d8864b06c218d41a9917f0fe21fac3fb879d0f121d1c9c6866b098a131c1a7836f06e2082c138827d130a204c40b86d309da))) (q (q (ReplayFast.packedGroup 6 0x320c58b8a6f190b13fc79a4c838c2e3e6a545c341258126d640087ff21621e744da4a8994a611445084a818c8a4acc9114a79947e11445434a6f9406190435d4a6395ca15845754a5595e215a45734a038c224d8a4aac9711ede29923bec46302aa137a36cc69d000908e611c8412885b10b44aa8a8d1512176c3be8a630d4a20043ff90b10f3a1b6454089b58c8a41f236cc955151a2a242ed877d0d4a20143a3812915160ecc19e92ba885b04a45458a8912aa2a343be8a630c8a488c3ff879d085a29546078a6f0db24e72216c955151a1df454492230ffe1e743ba8801216219140948a8b14c626d453c8c0b1502173c31f842d1f3a29ba4dac955151a2a242ed877d14c61ed43648803210925560948a8b14c61ae46ad8d25136a2a0431e847315111df60948a8b0efa2554973477d8efa2a344aac50109fe29bc7ce8a788efb2c249e98a7888e317ac21b412992aa29bc09492e70a02193c53184710d3e1ff4362917e88e3176c544412994c64ff452a895514de04a454685010c9e455c53c931722d205b47d2412992aa29bc9fe8a55025213f453c916d0c3a416a094c95514de4ff452a877d14f245b4238927d02524154501477d94c6255453785870efa298c93e91531405255673593b727fa29549d88a7909fe298c2c387fd2396255473593b9210a3cd42eb8c8519062652735d3fd14aa4ec453c8a6325ce13fc73553fd94c6468c3f5878927fa29e43da84ff09fa2a34537800521ed4ffe1ec83bca7fb298c8d187eb1ef60fec5318f9d09c229bc30e902b151a4fee002905a9efb3df48f753ed81ae0a329ecc09302cd4e3e1f2938ea7a713f487b8a6ea78734840c78dcca77317445448a810bb618cc8b09084a75f18c43344f8b89363d4a216c4bf25c210b45404e6b88c24ebc7c5470f8d4a161c3fe46d9a7721b6423088010ffe42c438784bd1cd6436c52a4e6b8ba6419ca208d93070639ac540817907651b662758a550dea2a244da862f27721ffc36c87230f3a2a043358669076612142ae833d057a06f480453b98bb64212387c62f0eea1e7424592e10cce0e0c3878a80a76f43dc54653af89e213b452a939da76229e2973c00514c545ae31785bd09da45ac0e4529d9d9e35142438ec0a2ab45042b09154908f18c4391879d2482508c97347e5832e36a2337d231108e19bc3f283571375430e84a838904bd3236002911e8fcb19bc42382e1062a48c4646855d05220cf4317864b06ae430c920871f0e4e1f9475080051846308494e86d6a18706f40e29009150d3236918835721862a1c00291208cdf0014423833d0c5e0b8418a9231273a19bc61093af276e26ec53a8c8d0fe23e1c3428a5b09da4ec453f53b7984219bc19e862f276e32346f153b793ba26e44f293b589da3c2a9d7c62f1d294e76002884705c20c549188a9313ee4e74148833d0c5e308c6108ef91e2a1c7c15c84851e154e76230845f164a26e45884847800a0b8418a8ee70696211c4fb82e1062a00141a78ee6908f0b8418a9231273a4ebc4dd8843108e3dcc4f284eb000a3c2a9d7c2e1062a00141a58ee6a73b18bc918864b275e00149ce8fbd14b622bc4598abf2302145c55b867308c24c261a59308a75f27249cec005203d3dce7b987e6a727498c3f850ff89fa43fa838c22d20e143be36490eea7134f5c855910aa6eb06f49b7c55d20114d9606f86d4a0070d0c801534d8c56350e6a190bea5eb0fac3db52f18c563a843ee90039f2e1b14801858b0d054bae25e8ea08dfb080437e521b8a3e486a89ec6772279303633d8c0ca3fb18e48fe51d18c9a47428d1c6352345425631c9094a5570aa49e951d38b8e474a584c6b9225d1f9e1ab81630672186458487e6a513010c94452538c5a4aca2a9c2050aa543062e391d3038a4302919c1330da948c62288ecb0f322bca897d12f0d26494c30885a90d5d44be2cd85a1225e1aba884c4ed09e22aca2cac78d0f261f4c8418595064d3ff632d8ef29f1f086416a4f8d8886109a779c6af1fa21aca6b1c5630ac227a26adc35925e9349635c91209903173c7564bb98902356a584c5a10d352c162de91068e1f1574884468984520c82228cb050d120fec76580050c5e0a642288f9d0e3613840a6845d0c3a416c5888c0f097e1f747798f970e1d1a265848b050c5e349476580050c5e2c9487b916315f62c7491884bf0a323bca228c62f05320b841a18bb908a21a247858f270fba358c18a4b099f1a3b2c0028b050c5e192c14c8f8f21ee458c58487dd1f2e50042ca8c7924663202584c62f181e4e34586856316113e3e7c68ecb160a1e6459c4b058c5e3b2c3258299000a4aac1fd8f9b0fde428c890925308ba187419e859b1f1e1abc7fe87dd160a4f545874ffd8c5e3ff2955d2eb1d96001417092ab22420d643cc8b1525e22782975c4611d960014317864b05320b84955833d1f1e1d043ee83711d42068c97552ab8d2e190418a83411dcd422632f92aa9d973b2c844864b053242fc1a087351f621cb439f8a4305cd4c3e85586809d973b2c3fe530d867e0ada1ccc37b0731473e7cb902f239d476e3ee87db0d8a3dec8ed42eb8086010417551cfa39e137a97ac6410d2d4bc63168299038a4ae41a292630e694bae25e850ea5cf18c49c652e58cea089c2e087b6a5c318b497852dd8f3a183a967c4eb1199) (ReplayFast.packedGroup 6 0x302c0e48965276225f2225ce6b010e1f7c09486411e223f0c73581290fbe3c44320891f1246021c5478ea70c8a1a7431484eb158e0d4c3a489990bc6472c2e3822310021ffc35d90e9050e42c47fa879d210247946f480ab08a615b42b7844b1d913e9632293f29d4f1f7c73580870c82185c7d284eb1d4e3e6c53e4ea78fbe3e942758e6b0fbe04a43208617058e28d43de91a110022bec858912d212a3a9c58e4fc3951e24844928c1d16413e9609487df1e2239ac32286430c8218a41d88ac70f7a468440087ff161a42c43ce85c71bd246bc8f94f75829a46ea788c9b52445199e83b8ff70ffd18368b086a2858f058c8c48bb2810f191409483411eea0c7c34e8641010e0d9c35d8f34810f19147d2869d063e0b1c1b4808724ce15743ce86290cd1021e34e831f058e0da478887df0c2e19041a08fa50f3a18a432281290ac2199c25e87b10bbe151c1d081c90f3644b435187fd1f2e184404384b10c1a2bea043c3a10c823f0c0438aaa9f87185c30884b09e23190430b83410c8a1a8c3fe8f970c1a3f0a163c3411e220b1c7764ff78f3a45040944fc39f362c727d2c7ff23dd1f7e73587de9eeb46c486847df8fbe190453386410c2e0d049608e9f9f362b7a741c5db20511f7e3208e6b23de20043ff87b30f3a3a0c510864102521f7c4b993df15e11f7e09486410c3218443a4861306ba0b1c3ef8aec9d071904094862927aa2bc2735d1ef0ffa1b142c14e1f8686434211cc5970471377e84483bb22ce482408f903e9bbb13b47c186c923bd32ee32786a6891f11841c484eb091d097e1c4825f23f92cc62bb8f6c965707649274b178fd63dec35248db91b61012581c4ff1ed92b8e327908e83db411c2f386430c2e184497983bb099648240f64a8984e63a8a4bcc4fd21f51efe2768ddc8b0718a48af44d38d3a4fea168c6510b0504a632181290c52134c168896d0da3377c8af43db8686173483f935a85a304a432182d107b62ba41b18a0287b70b4432184d3025218a41ed8a610686172c9ad903b0fd62b8c7bd8f7120560eec56743db8c8a0b4432184d3025218a430986d115c50b46321812914360f6c56c82d115d23b2c70f8a6085a304a432182d114350f6e321812909a618a41ed8ae909fe45843de43db8c8604a4168c4d30c523dbc6a18a6082531efc3f58f7b0fe21e741ed82d10c8a134c09486432116155481589788aab18a430b914e83db156c2aa931d03da16023dfc62922be134a1edc4d30c520f6c8af461386ba1d2416387be87b70b4432281290c521fc43ce93e50c86134c09482d107b61fc43ce902d0bd218443098a891c3e2bda309c6290c2e3e7497992eb145d0f6e09482d109a6190c31483db22be499c2ae86450c2e1fc43ce81c92036411c7cd8af687b7134c16881290c860f6c3098b030ffe40aa581c6110bd22a26280915087b70b4432284d30252190c3148617235e4bcc8eb8a89097a157497f91a285a304a4168800522c508661ed82190b0129e63148611220a45442c487f10d01184e5368451144d12e62f392fc85a3190c1688a7909a6190c25c8b1909da00141a990868973244c4888c1c85a3190c25c800509a60b441b4834f0c25263e12a86fd9ff2468a309c353122624448c08b1909da3c9a168c643025212e4002854109a6092c0fa835d150e0d0c16882b10c2e18543098611058e0afc73686fd1d090b461588ee71d060b4437e8e688f7f186430887be8973190c269800509722a1c1a9834f1e2512e600284d306863c4c1638ef08253134c25c8645025218a48ba44b9931e190c26984b902520014125861716060da47994b0389da3e6c58c44b9931e190c489891109a612e42768b028973263c32181291656134c31484b9165d2c0e60e8b18957b011402191d094df114453b49918b561ada4c7c69d1215260630c861706a6058c8c4833892c3437c8d144b98bc23fda094c643025212e44c8890b800a1ac6308905a897304a435884b9000a1f6225cc1290972134c2e5864323fe242c54346b1897204a432186b123fe29e2358c1290c2217b400286b0897304a426986430c52184425c896127f629e24b0c4d30c860d8c54385cb1217134c1a186430c521a0c3f58fb109b632ec58c44b986c22cac1168e1f17662c640a684ed230e1f7440f8b2e8253134c32186290c8a12e40948e1f2036191458986d18bbe4112094c64509a6190c30b8129206e1ff436291a30da2294c80d916d14ed1b4636291bd09a504a630b812906864b0458986d10ffa3e5c36291a31eea3f0c55c46d18c2e40dc7cd8b128973190c30b84d313161b4425c84ff130112e632184d30c2e45b44b084f10c5212e2368c64522ae41dc4c087fd0d8a468c8b6896089a7190c3208ae70c22134c9fd8b3089a7190c3208c83162e29bc34e8ae70c5239ac1b5898f05c2178c32293f30ffe1dfc4008ff521b62af427f84d30446420405481951f4a3a7c58144d389fe191436393f30ffa40bc3ff879d0efe20047fa90db157a118448591c109be47942cb85890b1e164c2699081036202a40558fa5160612fc24e86d103913e9622991af08722ca459683a10ac6408a735c6410c8629bc6418b170c8a4fcc3fe8f9720d62a141ae86410c8619145738c83162e436c55e93f30ffe1e7434e8629147a3a8425e84530d76142a537c6430c82)) (q (ReplayFast.packedGroup 6 0x1e949ed82810c2e0b1c7cd896a858f021c09481bf0b8602941a1935b0fe21e7431493d50502185c02c8f9b14310a0614080a5837e029431485fb14c90a060aa8129037e09461a487c920fe43420f6d163166106fe32081bf12e6029453381290c862bc452a85bb1da60d043e641bf8c82021c0528a6700b228843cc8af0814b021c09486291ede06fc0f6825106be02948af42519406021a0f6c087063e25540df86290da106fe094864115e216ec3218a55010e3dbc4b986290c223b4c3e3879d27aa1e8c51040a58ad21fcc3f887a50f3a3a949ea8944810f021c0528af3010e19040528af50c5217ea074c5e10a8d029632081bf010e029425f8b11097a04a459c80e90c2e184497984b1166e0e8432385d90a8e1ecc3f19140814b021c0df864102522ce431480a50c9611448d2922f15262b2c1c1845320ce10ac2d18bb302d606be0028510814b021c0df864119062c9423090d702522ce42dd892f01d2145c3148a4b03da2c4432484fd03923b5c8d2922f0fc61f6c5658383070e42c43d987a50ef60fc422990670a5a127c520842b0b3606bc08a83a1014602940e0843b195e3dc459b85d9204a17dc140928883db190404381bf167204a431481ed166e191c2ec8fc3234a48bc1d08acb07060fc422990670b3610da0dfc58301d21fc43ce81c904a2199432582c70cca192c3038251037e03a43f8879d03921fac3c488d51046185c8b685dd0b1e1dd426e86130b1e13740a685dd010e05548d78a45132e47d45464613810e2c2c516897f02aa184c53a4775810e1dd457e48d581d24c02411c0870c2e13b43ba8f9b15f91dd604393b1163e07b451b466581d218a491a87f0858f021c5878b3503da2922128c1290fe21e748a041bf825203a43f8879d037e021c1289141158906fe74f909481d304a446a8629010e0b1c47881bf04a20ac4074855d23ae43fc56b40e989de15bc2b6855d08c2468c78887f10eea208c07491d711cd06fe2b785610ada0ac4562891d12322bbc074c38908c213ac2e191a3131e1fcc3f890b10eca1dd43329261037e123c24580e9018204d487648f18252158404388f119062c7a478c8f11906235412882c70aba021c09491d71e222bf2478c0870c2e3e6c57048d5825215a40438561166a179c2ae91d7161e2bcc16388d5164613b427e8a7891ab0b1c0948569010e185c579917d1f4e3a5c54847bf9526114452542c78c8204a404385691671094604381290c8209441638aa11596235452d85c306861efc9ad48d58252021c32082c71596170c1288a5b06864d6c3f987a51542114450b8ac90ad23a9482389668f7f388c55642c7858e199e043890a858f09445268129058e170c314925f153a15a41a1935b0fe61fc43d2879d1d4a4f544ae8363141515560a683da858f021c3208611058d094604386410c22094456582c7a7f62a7a128c0870c2e184412882c714064fec1af8f6f0252257450593dd15390b1e55082c71b39094604386290aaa2a843338981156e11848af87f30fd63fd43c491bb11aa184c12889668ccf15540438667029a15540438aa102521efc46ac0871542185c3088d8309fa2ab472381ed0971199e0b18ab68aab15542f280870c22001435745558c52497c1b086d112b9021e6418086898f19147ea44138cce40da043c08709fe104c04386450252190431486170c22131c2808afb03da3a9c58e44c7a046178c04385010c5204a49e484130aaa131c8238af88aab408c2ef862902524f2458d44c783da25da209c8d50c8a104c263908b0ffe1e7409493df010e140427f855515f1235620984c7010e13fc4b281290c5226d47354413810e140427f81290c8218a42098a3515f6391c6f48b1c898f021c28084ff025218a430b8611128e25dc25c8de91305104e04384ff0a02259431486451ff241142ef85db0b1e04a42e18fdd0712468c27887f323b642c43b291fd212a104c20880330ada15bc06088f11c8e23542638a2491e323c451884c7a15a131c7504ff99ff2408e322862920893fe6043850109fe177c2ed83f108a62c6c8b38af89fbb2a8c7238ab09e2312fc7ee4de98ac23c424dac5c30c8a422c40087ff0ffa42c43ce86c5221626d46f48561163539ae04386450252190431486170c222c74280908b0ac239ac57d4ff78686452a7eec389234644c47ee4fd5a74e4b827e1c56125d13c46997938c9d3f42ac8d14e6b9d3e408a4b2c965069e320c735812912ca170c04386450c5243443f887eb0f3a3dec845896b09f625a42aa903b12dd39ae64180870c8a04a431486170c222a047238e6b1d4f158481190371d3f0e843ff84b10f3a4532735c4ff15b5391e2f786430c2e184497983bb23ae132c2ad82130b012a0627f85011599259604386410c2e13fc74f4243849202fc12147f98ff2140c2828e548ff33d742838e468fbf291c7658a8e8ccf1fe4896444ba7964522043ce6b010e04a43208629150247bc3ef8667089639ac32087fd205e47040a6869d0d760d4c8dd874921d23f52333ce6b010e1f7c09486410c521844540866723de1ffc4b2879d0c2617a48a88fc31d4e4f5451a4ea7900242c460587ff0f3a4f5451593b114292a0654785691501199e73581290c82199c8398b3292cb190409487df1cd6259404393df1f8525963ff879d100242c44cc89870ad2) (q (ReplayFast.packedGroup 6 0x44547ee8ba918a213541a18a5097532ad40aa8a5896a3186c3108049009a12da497c04723511ee6023909a8ee71484291892e8de7149429180370ee50efe10782590f71046e08d8c1a85bf096c143411b98aa1bcc601811b17ae030c09983bf05be00c42908fc50a06314c6268c4f0416421c242936500a61b545d4849101ba04f4898812482371bcc08d4b3184b64402379c2df043650321dfc043229642045fa42df85be300c3798bd706da0efc6148b510b5a1674210817324722f0c0c58b708de70b7c08dcc0302361ba41df8b5102d62f0c627922922590efe28f8525047a490c5f442df85be2d441df8bd71bd21bcc5f443bf96622dc4620914d03162ea46d78bc285bf2cc45b882df02e62f0c0bc818b17ad0b7e292851f256e2fa4598821b077e046c37480ff0b4a16bc311861518520b7415a8c4b011a2f0c0708105026604b45eb8ba915f60b7c1364c4b8b5a16742108dd0989303848824b31843648346204afd827a3962379cff916a2046c37986dd02da2f0c6278fdd27291bce62580bb01822dc48858b508237046c1dfd08105de310208dcbf50de62ea40968c490062010c1df86cf02362bf45a880bf017a300c85c8bd695fb00dc5fa86f3175204b4624803100860efc36780ff0c42188c620914d1806030c05c8bd716e2011c045816b26610efe5d483bf16622bf48a48c529663147c29091528de71bcc8a78c028de7046c09e85af0b4a09bc8ad8269024e45b45fa8203008600c428f852116622f5c09986f2966304f408d85af0b4a09bc8ad8269024e45b45fa8203008600c430d8b31189a42a409a84330d9e0f3c6254b318b4a16b42828b30a2db186c06380c318962f5c21985052151456e8ad80b3017e02e45a8921716e1456e5fa82031882046c5fa80430062147c290915b0de71b3c1df86f2a2b716bc09a8c4d269e0d945d98314a2a74dc485b514f827a396408dc11b22630bc46204c49840a360c62946f3a2624dc4629411b85c21bcc5d4812d01be046c62884910a42148c24b849b189a4ffc624514d843645349068b70a29b066c628514b808601045fa82f5175145261e38c49086631440cd8b70a2630efc84383c71f163122896cc4d0a0e315288ac50918a9444612d9216a21716b42ce8421247144160998104a1ff167430a869aa1db43b40c4818b16c543ee023804b04d940662fb90190f9143b65cf819516cd426e01c85250a46024c076802aa11f01a40e847bf8f7e2bd25e6cbd9179a15145f15087879a0f4c62650818a421494991507f989214a45f5507d96a22d5c2438b3e98df31bc5c24e479c8e2f8a752cea5181141d659781c513e93a9e2d786231d4d41568e99025a4064ae257ec21f15f9408e10e857c9ff309046144fdd96a210346254fdb979e08ec5e94fd58c8e49727e1c34f1f4f0d045494f8b8a42148c25483bc97cb2f942948bf49e2315845774ed7a1964342753d24b0671391e88a8bca91ab16b42ce88d49c4714942918e228a574c3c2954e1f8b3a18543494c839906147c723800515d2320c72380051c3e14842dd862d04fe2bbc2ec864725c53a965c5848718053a7e2ce861502f21a6a735c5d92605391e70f921a9c470bfc83a4e1f8ad2147c2909410982b17cc60a4de98a3e149495b4c839b0634fc28f8b2f0a42320c59a4d838a3e14842bb4d3f800a2bca657c0f3268d320e2b08c86966312a421b4b0b8bce0eec9be4afd87ca15f257dc0d71a7d2b161f1909a90f3172c9ad487584e209fc40a43e187c2002a438c3430d0d21b63088617144921a64368ac510e2013402384bd087221d4281887f10d244848d2887890e30134023887110eb114c21c4871910e013402388690872140c4388f6909e221b2438c047009a10e42828503009221c443a84ef15af347c6e4818f1ca121c602680491f3a21b443884f11f1637222c8c3fb0b212b163228647111e29e42164a8d838a39a253cc5e50cb233f253ac06700d6133a52ac3d9267d29163158a418c8a4f122c1c2770b063ad2518c03b270528b61119080944b012402684ba936b1fb44da4a0388a610aa4dac9b515223e742808a708553198c1548626936b1fb42f58a650db2246648c8f9a932f0fb426f498f892a12646e6498186da3c4a4bfc0eb2339074e02681d28d9b4d74366939692ef114c2854965852218f49a547318692089c2f1873092ab193c956494789de44422c8c5eb08810ca627d8463255a473c19487fd0b221a7a4a2c7230c1d24be1eb83bc923b117c327858c92331874357490b83e64df2478c46122b5239e2e093f091ab028c214457d8a42147c2be471788c61c5a411c5bd0bb61f3611383490e631cc43e6860324891f3680685fd0e611f262de86828f8b087c18c4211842248aa3e0c08705ba0b6410b91908f4736c40c78d108ef73dec3c4846309f64aa486647758d1e1f042fb4773811a00aa368c67b0ee5199e043803b00720b6a332c087254e04349218faa8c87021c038803b007201bc9fc46418ba21602309c1cb04333f6c2ad82190aad160e20e8372893f1f14769443b9a1a36b40c78e30814b02945154395948e114454740a588a229ca043c0870cce0292163c34325e10a06883872b0e82192c14c8394837f0d3c1b841298fba1b1470f40a58502185c0528f9b15b9029609481bf0b8602941a1935b0fe6) (ReplayFast.packedGroup 6 0x3ecc1fd83f10b4209b447f88b306ba223c27e815511d2198c25d886d22ca4c6c49688d10ec2244a136c04b008e16d42d4826c877f01347b88047009217bc7d983fb07e24a7c86e85a104de0efc33184bb22ca21b427f931b11ee4a9447643bf8a0213fc46b439987aa0e6217bc5cb1fed02d62e292d080b7022c08d86210c46147c2928615016a016c5cf817502d605e45d88b8301fa2e9c24487b916c602e417b8ba3176a4adc5d08fc70a524cd217bc05b017602e45d683e51745016e05a808b0166016c0ba82f7077e2f6c05d8b6722222f521dfc08b016a016c0ba82f702de2edc87685250a3e4adc08d838302ea0f94723862302de16bc0bd833917a6167430a869b0a420efc3dc8433179a043421689e7068e2ca217bc0b500b6022c0ba817b0a3e14945e780b916ce1ee408681d51fb62f2a02dc0b50116015c02d811b05ee05ac0b98b8517be037c24481070dce1d542128bcf0172031c5b38bdb08662f642578be0884b022c5e98b8502360e0c311851f0a4a185495b88bf17960b744808b6685ef02d404586210c4603f43dc8aff0c42188c07e82f7016a109405d85050f01109631185af02f20ce43dc851f0a4a2d8421292b716d6141499b442582361ee45bc848902f22dbc74f86230c2a3f1c59f8b6885ef02d408d85af0c46147c2928615084a4adc45f892f167a05e474f8fc706720bdc5bb8b6116de2da42438b3f856a26b41a489d285ef188c05a8425117e24bc59e81790c2a149428f92b71f8e046c05d878107ca0bdc6388b9517da30cc6368529056a3f7a3c0c19517890bde292851f256e046c7f5877307ca1e045cb8b87265a2e6c24082f68f03046c1c1851f090e1e046308c2d17d641fc99a478181be1e0259ec08b15ff43b45db492f8a4a147c95b811b07061854045862302d605cc5ee8b8517962d9c5e982dd090e240615a80bb139e2f6c1f28e46917f02d404580b30c42188c3dc80fd02d62fa2212c08b084a2f3c5ee8b850172031c06f8b6717b610cc5ec878189321e02212c0b50c42188c0b580fd0f7210944808b77093222fa480c491017602e46038c090ee6126460248bf96d62dcc45f9336884b016c21280b916c2037c3c08b768f7300dc2928523125d1e0602d811b090e4172212c11b070630245c58ea50723037c82e40b5872202fc05a80c10116046c1c185ad0b3a148421287b90f0214143b98b9f16ce2f3c5ec8bdf17c20f941df849b081e2f342148aa68f03030404587808f731e0430d86210a0a2d9c21984ba8f032f6c2838c6a884b186c31084b5072202fc05a811b0f72109457f8b3d0f022e044808bb0967b046c2908b7718120f941df8b8118da2fdc2078aa695ff046c1c18ae78b5a16742144781817e02d4045805700b6046c28f852115ce2d9c5e78bd907ca0efc1bc8499179a0eac5538aff0eaa0e243c084c895cf046c2848b81120231ea212c7b90722030408d83830b5a16742128bad18b2318c24c8c6302363194480c40f09022a523dcc391016a030408d85210a461dcc9d68bad16ea318c6348c67092e065c5e287b91726121c7f6439181162d141c88b5315ce2d5405d890116792b9e28288be92030e445a9808b168a24042838b5e9203046c1c18b5b1682186c31085210a462d5c25a8497275a2d740cb8b430f7241f47f648bf9fd61dca1c8cb410c3618841d0839116b612ec59f808b168a046c30d85a50b5a188445f85070d5e13845ac8c8309122a0245fc49b02360de402b805b070641f45ab84c924421e021c8c08b168a0e4459e8169175e2d0a1c8cb410f722d0c0cb8b5a811702f40458391168206445ad4391817a022c5a58c1307ca2d7405b8b3d077e2d242198b530a8a22fc0238caf072122fe08d851f0a4200ec4808529168d0e4605e808b1686022c05e818d16b5022e062808b1696305405991111885022e04583910b4a16b4220439182362d2c1f280b701162df4292851f256e2da4294877307ae2dec08d851f16f23e741c88b8f1f162d945bb84d509022b621c8cb7b03222d8a045c4330b3a2d2c5dd81730c2a1a6c08d8047117e18842d684e1171e00dc045902101ba0efc1f285250a3e4adc30d852109762f04573839117062e645c38b89172214a42a2849b15fd2b9e5d8819118e90e4602b805b0236147c24481070dce1bb43aa875117ca2b6457384ef07212f9608d838320fe4dac5f24bc1976a064463f43298ca20a641944bbb9696022c5dd80b3031a2f0412d80b097772d2c0598bba87cb0f948114bbb8162096c6234b4b81862d2c5dd819118212eee5d18b8f177606346084c4b8786418a5f8c3c720c52fbe28f852517e24adc5f74b31819a2cc25e4c21f20c91bce242905d26a203743798bc89207147c29085690ac6240a5a5c0c3017a2d2a620c49900a52eae5d58c5c98531b6435d4c1b8c5a455260ac0c52689300e638934918c1046e08d85a50b5a147c62f8b7f23252fd699485630ac22c025f4cb3117a92f5e0969364975f06645ad4bab98da12645d84633990e3054635452b8c66170c2954b8197022ebc24a849717552ebe62d849b175d2f0e09d91e2971f012407986f296e30f647c5411b97d22f5c08d8bc3031a314208dcbe917ae046c5c787b916e2064c6284be9989e046c5c785ad0c4216bc311859d02ea05a40bb84e708522f0c61490ff0672)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x427a414c319071201c40378781063601b41468037007600f47328cb5047a3a4a18cc78105ee00440378037007600f403888bd10a23b2c4358643105a0c640e28c9b1cca103c73347818f0220a21b1c62d00221914038806f00da01cc00a86a30ffe1e7433491410aba0d8a414c2f7117a3c74212886b278220b23c0c42500e201bc0368073002a20a40378071063a3c1c01b803d106212243c08cc2906300e401b803d1ab2103c6494829807200f4418476180de01b401c803d00e201cc4658829002a1d84418c831090212146ac4831807200f46b084871e8d1d86038806f00da01cc4148015119600443b088f90f6a1b24401922312411d86418807100de01b40398829002a00f43b0840f0f0310347a58f410a063cf23b0c83100e201bc0368073105200543b082411ec2133c3c089b90b5a3c8c117835a906301c4037806d00e620a400a8037007a330c038806f00da01cc4148015119600e401b88310912324a418c037199520a6465862f00221914338806f007200dc01e807110ba15ec321883d063220a465a8c8f169a11fc24392469053232c2bd864300e201bc18c8039007a01cc1da84cf10523bd427589b911f120a601c803d076a103c2058eff0a063c2a3b0c8cb00de00e401d803d00e21d842bd8643063234e473284891ccd1d86465882900e201bc0368073002a00ec3b04829807200dc01d803d191632742448c9e8fcf3e5434183491051190e15086428f7307149c441f5a3ea0a9c82381f50cc23dda3b0ce75007600f42078e7088530fc4214473b8b7a1a1a373c199032a3612202ccf3032e33521fac3e527a10c1e11687e6802301bc036807100e60c1c0088405002a1b9c39d876106b224c4467806d007200f40388f6909e213b445788fd07ea1e04494828d04fe4a723b0c6e700e201bc00888cf063a00e401e8d531dee1224785473b8dce0c1c008840511160f94421833f00de01c418e8ee68dcf0044140c005119d004618382810ec21b9c008800f02ce0fec39d878180de01cc85184ce8e770164428886b00de0044090873b116a1ae47cd88cb08ba18ac6ca4761860e0a0400286e68e77196c91b46e78bda0044007891902cd0a0618382810dce21ac3ec885100de004488c8125116a046487a92ef11711b9e3ec806f00e64464267873b08a21b9a39dc06f0022049401c803d109221bc25f81191a4e36dc2448dc28dcf00e401e8855097e18267a28d5f09124242140c307000a0a022bdc85d08a2220a294c3bf08a2139643b82f711050efe42b82f710b90d8e93388c0850321ac1df836310a20a6435c88cb118e0d0c31590030b7a0a021dfc86b00e201cc1df885109ca0bdc46388bd0b0218b42b485bb24ce230432385d904fe4b8a272c86b077e214443588cb068601bc03884e5063a021c3158343007600f4113915f0fe21fac3ce8fb1064218249f28669118215742b0852889cb3b741ad829f0ccd0efe037807105c20c6c1df934d11950efe038807305ee231c45e85810ad23bba183c3bf09ca0c1a294c53d11790c1e183885100de01c418d8361002204846d0811926be22d2272c07100de0efc183831b007200f403980052066196c26783b4860f1974153874906c201bc008807106a60c74183935f02450efe0378071119e0efc8fa87491e3a0d4c0b18931000a0c749da88fc877f233c43083bf0cdd101643088cf08a2222a1dfc8610c8648c4150888a85c718e468d422f8cc6021c14f86d0802b08bc1fd90a30a5208bc9bb83bf01020b8c09186e700b223941fd867b007600f427284e10c2e189430e8015088624a42df840521ce246c2bd853d12220e242af8f39093636e22bdc929123617642bd82f7126218d47d04405829a00ec02c92671e0a10149d4835d11160014287816d1f921fbc42189310c7a443a00ac5ef002a10dc1de9267080a4ea4002850a8a530efc040873b00b222bc280852911291cee01b803d14051b9e28083fb09ca1fb40a6886f0dce238417b88d90712109441790251f211b9e278918a8a533e7411744af87123e42171c059077e020411783fb119e140485188b4845f0efc040805905964ddc11782e3095e13fc46784ff00b224c431a84ed0a5247d4695888a8a5313b402c814d02ce08b496d833d02da00148e485110fd6114c3c48255115d12be1df808126ee0b2c78e8167045e0b8c01c803d00b213fc44588cf02aa37e469684891bf50bde31f8c8085c7016447e850111a60b8c17b8f1d10e50bde21282f7106110961ac83e485ef411c477873b25710b8e02c88fd208e23bc2ef864d11f218ac17182f710e50b8e11692db067a172c81d422f877e020402c835d045e0b8c43988fd0a02234c82388ef0c9a177c21288f9068640343fe86c50c561f2447a44258cc619dc45c9051206e20c43ff91c50f3a450447543e5810e0a7c8b742e3845e0efc04084ff00b213f44728663119e01641ae888b006e00f41f2884305c6280c45743e59906021c14f913d22de0cf4294422f86ba0efc04080590c2e18941f284251116233c257884322de0cf42948c8d045e22ba294cd3d126112be002815505c647e44579083223e1fdc498926b125110961df808109fe0f9630b803b007a016447e850111a6411c45c88ef242223ac29e853f0aba173c47a88f90c6a39aa1dfc0590092011c0268f71077e) (ReplayFast.packedGroup 6 0x20242ec13118811d8642e87611d8e102c75e4761881e1d8242eccad195210246534859997e08f47364857801e3a9c417485586a60b5a428cb170f91199e0228666909b19cc47842398b1608e2332c0250cc919f632582e68a4b19f483842a98a4a0aa2247c639091d21262e290c284bf171412f484389fa41ba404c345101120f62e28d069073021c7e44781825a1e02009c087002520de1a7887883eb0d740fa446788ce265a41ac0871dd520c60439146905f021c8b8482d810e4a9a415c087257d0b5e04382d685bb021c16e42d9810e0b62414c0871949209e2f789948aa70f1c2a9422b845641ea410c49124d1206e62f928a8973197c25c4815810e3f1a408c2932619203631d90c0901318ec90944738c6211ca403c5c125bd1f9e3188ef88fa718c471941b78ce606da3d3c62d27a9026e2d6809a8f2b4ccc08d421d801e0f9c10e90a48f03037c0824667818a312a321ce3d1e6a064c689430d861a0c1407b93e6802f005c0bf45f79b92065468f458386ae0eca00bc065002e029a2bdc48901be04b493b44b78c22185c25b44e58b9e1052212c3550765107609b866a87cb114c88d8439019249e21dfc0f3283d0b6e04382da86330bc418a42f7801e4e3a152c37907820e3a140c145273d06be00785791f7101ce2e087a680e34f04574406d9bea1c7a01ed2671e2100ee14883f48073021c15282dc806f05b409d80f302422f0c98c80930e923e740b3401386aa3eaa008c63509da44a46a7400f802600dc008803910120d0c0078811084a3b5a007c013006e004401c88090686003c01d803d250216e4212806c80df0d3c2e5806da1964d6a01cc27100260d3c2e5803921961a0a01cc62b002500de18c800e8027003c04380390076431414080130af6232a009c00f05020f9419e80111036021c13889210bba004c3c0841d06dd004e1408011103609dc140890d00220efc036807100e6160414582f7000a232a007c3bf001e24a414089310b7a0044410801304ee0d3493587f30fee1e943a38eb508860dcc0d181af119d003e212828109ca2484008881b00da01c414585eb002601bc01c8037001e00ec01e80b102a20c7445385bf1d32395c69d8e93194633ec15a840b0326160a272c01100da01c414583bf00de0c742728e9d000a231a272c013069a4e62009c3bf10861394009905a89cb0efc002882c802720e40088807077e210c009807100e6196432e81f9106e15fc746882688ff06641ed44299d5e32cc1208e60884b004443a43f58c76470a17bc5691db50a061df82f70d720a0217bc2f7002201bc01d80711ab60c741fa8811151a201a1fac011216a01c40378d5b063a43c21dfc795077e0fd4321842887eb0efc3ca85f70ff60fd441c43bf8f2a0bdc2fb847f27be0efc27287fb07ea20d21dfc5f727be1e5417b847f1d964dfc1df842510690fd61aa83f4885319142fb8039006e21f441c82930cce422c19e87fd1f2e10a4849479588fe24842fb82770c8a11fc49085f70bc64f7c3fd908b121a20f440080870f4a1e0601d803d1d5a14f42dc93e28ec3103475c46fd810e3eaa333c293200d190e1ac83f48bef17dc1fa847f0022206c1ac85f780222054008880d0022201c23f881b05ee20440368039007600f4038828b038a09fc72d8d370912397223fc47f0a5316f42ed862b0c8a40c223fc8c7002220548bf87eb1ef6461223cc6fd0f6911de27686350b9244a43da402d871213c4016436384fe42649d143078bb617da159c5db204d00b68cd90ab1f2100560208bd680230044159862b005a005418388511d9621ac321882d1f2a0d440e2829127250c1e00a836300590056008807100de01b40398477002a19148d8830688ef0acc008847708f221248de87eb1ef60bf442c447988ee00b41598643104e3e543f990b123a615a442c447785660d3c01682b3002243443f8879d0ce2191428b847f0c5619a48a0866b181e157423b87d3051e11e4333883723ae20ba23cc06f00e20c6a23bc06f007200f4038847908ee0c6c6a5447f9f2a0d441488fbe860f0acc2e5862b0d060cf43a483e50fcd00b600882b30c5601bc036807100e6457c3f58f7b005a00548f7402d80220acc315915f0fee1d1c3f8879d0e5a0d3c2e58645049600b41838859271a3a841b7903b06e20f4c09b820b04fa15d417487950082018a183c07100de0c6c00882b30cfe1a74036827f0d760a3474e42b380220c1c465806f00da00e401b807100e60acc441857b068200548f787fd100a3e5c3a3917b06e205340d1817e85670c1c159883d06330d4c1fa42b380220c1c465869d00de00e401e807105620c7435d8d531dee11fc61080110c8a18bc338803b0912121c7c287dd0fa20acc7334307860e14a418c93c1060e14a4038806f06320ac418e81c500761d841a58e628ec300e401d803d1cca34e4733848906ae21aa18cc0110c8a18b418c83f5278e20e2214c14d03090c6631680110c8a01bc036807100e610a4415835510ca3b2c42680150d461ffc3ce866922820c62214c5d3006e00f4214452985ee0c1c44e85290dea20d2294c2f7002222f4317867100de00e401e8071056241441a5831d10ee0d5c60c8edf1a8e1d24243847f1e2a215a18cc55d24ce2282183c76106321e0417b801100de01b4038807310521914294830721b6)) (q (ReplayFast.packedGroup 6 0x3f5a04dc123012644045c1867910ea0d6c44582db0136100445081cb0ba9026e2f593d9013603ec52a80a2804b01645c185eb24be42349ff8167086e00942da81fb2799048e2f58679060210f493d83f90b4216b432c88751796153207ec075011e2ebc14685eb0cf21a749898bbb01fa44048df8361209208b49e682670c2219642bf81fb02e600a45e685990a7a2f1477740fd80ea023c28383f924be19648df832b220249ec43a40a38cf2189c7e58bb6811f140c03a808f027e048c6a8805913b610fa047c5eb0cf2141c5d7808f07ce4ea42bf857d0b02497c0fb8151179a17444139338811f2f3c03a8baf051a29d428385eb0cf21a7404783f102a22f345b280a326722e1c07e8b81171635f45b582630ba2107c1228bc5168e2cfa047c5070f2e01d4283808e979f2ebc28385eb0cf24c4c82593ab03ee054499c8bcc83ef1e5c6bd4097a09617ac9898bcf01621aac0118021012e07dc52a854f086d023e2f58679087a16842d6808e979f1adc30d8679209644d42d18f7e97172e2c70c4bcd88564a1c1f883df10360dec21b4bcb810e0d6a046c08d014d10862ce85ad084103f6311862101f92e1644582d8943b158c2168aed058e28725b2c14b177612b45c38438967f2d945c28b3f0912390470d85f31c7d2ebe03f8bca89ef13dc5d7407580f201d4267457f87ce15fc5e5c07b099d2f16002934084af095c5c74bbb82962e46a0c93aa971f3f848fb84ce970711bc5c84b8197062e3c2f98b81032206246f3425784ae096c12283f8970b2e147224bb78a4616b41de4bafa5560d92155ce53192e392472782ab1c852ae62b485631571099e92f85ed00b2099a165d3770596059a134c5ed04d12eb61af92009747358c2b489e697433a646ed819919f507ce13b81f2973f16f497b8b9e9653158c2b48b28973f18dc3e44b8980422e22155cd87081a0aaa5ccc031006a00bc64843bd877a11c224dc86f086d0aae24d82aa9723008c7584b8f971e06240c68dca971f35d40c88e0c87f310e41ec83f8971738ec2f98e36971300940b340fd81fa21aa5c3c05926712e0e5c18189031a36fa5c2ce210be6393a59fcb3f16c92de60c98cd2967f3f647178b3f16f10fe62f5843d08720fe41de4b839c0e06446b84b7780822dda5b2cb651a652e066b5818d1b352dfe0c481911bf92dee6d5818d1ad913e6377873d09f12d9669885f31a692cfe2218b3f0be62d925bccfd9002a36025bbc0450086362a5bacd131c7a063c6da4b5b818a2d6a5b9c3c9071d2dbe16580a696d73f4494c836496d32da47af83c71e9d2da61e883c31ead085610a821b05a92d9e6ec8cf5032a36225b2ce1d1c4a35e41e8801496c7063c0c88d0096c334640c78dc096b702dc68c4b53842a086c16d459f87ba167a5a6c1a9035602025a5c5bd0c564062371c1971db1167e06a86e2811f023c0bf44278b3e16c42134b499dce0db47184b4580962d125a3c0c3018e392242ec04110b92d16445802b036a0b72371c2cb0dc52d0e0228bf0968320b40904b3f9a6a00546c34b3d88124d5a58bcb170416080c7404b179cee081474d430b8616029a585c1d307ce44da57fc2e7026219aa373c4050dce06240c68cde880b2bfc373840495ff338c6b4819b1bad2b165628aff199a10246624aff881610347a44ac59e7e33242078f5a951b37242448dba885310a442ccca110b1280e0aa87891f6246547c0432982aa0ca24ffc50f0a161db60a380d905ed1d3e2e58730800310241e480c108921db43b5874f0dba00049b949db803e02c24cbd29b260d2656043918283e70cfc0f946e783161b9a4b1c2731271251e28b81c51b4514de29b92cc9263012c1098080925f0e648c9839e83ab06e40ea492d88ae115404044418b42166c023804d088118f631c863d13d522fe45f83f4925337ac70485f31c2101c64ea807114d124862d1859b21f5246e6b9818f19cd244e4d8829113fd10be130842f0b6d244604382a106aa2ffa486c5010d4521c6622887092031ae46ad48ff8416014a47ec2910ce6118c3e8c1190fa21cac8f048f98c5a48d247bc389222647f247ac6970d32186490244078bb6089c13f83410d421c3492487c3080d23c631e8293123923be2ef85db234d23b62df87a5080e1eda225c3eb0bb64334225880091d709fc138896291cb0a7c16b48e1806204cc06186c291b3085416b470d844e176c13f870d280d234e6c88b7f07c9233e2cd86ae91970fac4a384ef260922ce2e583da8faf29cc4be937f13b50dce34486030f91023e04780a683e70dcc85987d6801f475c585821303e60eec33085e719fa22cc2589089023e04fc437800f0881231e3f987eb0fee3fd47d88caa918319cc97a441b8836028c1c9485786a6215a45fc72521623e4245ec2bb219e092223ec34d068626aa072c0e508fa041a007c00f158922e60078ea6916b003c71141d3801e074a274c00f09d122ce0078dde915f003c60e48a7801e3dca1c9c00f07250ee600783b888b7003c22d48a1801e32da200c00f080122760079180912b003c850488f801e4962445c00f2519220e007909685ff003c17f487d801e3ee243cc00f21c921de00790e290eb003c8704873801e42923e7c00f0f9d21be007903e82cb003c0b2486b801e4082432c00f1fa521860078fcc8057003c0154081801e) (ReplayFast.packedGroup 6 0x31dc5cb848714c5242608d8c7b174e2f4a46fcb510afa0134024851f0a42237c48489150ac2300a06dc0db07c6220a5e2cbc514c62f8a5e9d21b14c7147c290934114c52df60c98b7c94c7147c2908a62979f046c01a8c7116fa00fc0294bbf881231aa5d3c48118e52176240885c8c47188c08d4b9588122e52573c17b15cd2e5654e9109158d188e2408489172916be2d7862306723fbc5e68bbf174e065c61c4bcd869e48ea5e5d33d26852f1608d838318dd23762a288dc8afb01ac034857c911f223c5654bbb8a4219ec1fd9206976f191496c866a968708145a14bad806200bc6474983930609dc58d4b9988920f3c1e483d11e851b9e32890a72081075600289d4837307540dc86e6872b0e54578494992ae25c422889489317158c2b4898a902709fc4094b8f838a171c1244b8b8c8a0a4c8ec927290a3118c4284b89862a39a25c1c4630f152e060028ae096ff422c7f9900496f3088c460449b925a126a353c1e10d4d01d603a850c96ef3b2c50c4b6b8b8209cc123c223048d112e225895296d33da46b284891e95207e891881e8bf34b1c2fc809d07d23e32052c0a515a92d9e93c842b2072446a594cb2923e52a261148a88925f2a542288a0c86fb0df449744938c560a641638d952006124c395867c8f3f1e7c65e47f58d921fd48f34b659e4236c424b8f288b2b0a4c31886750b292d8e2e586829697158c5a54b618d8a20da39dc22d050902ee05d8ff08b63420c3fb873a8b4f422c7cc85cc855b08c415681ba887b169c2d8843c848b091475b4913922638e25aaca1d1ba92d2610b81ce968f0b2418e4b3f87ba45922a7c8650a9d2c5e8908f249227244c542cb7f1add28760cb8d7e9303260475b49a19e520db476c4913831236ca256c4ad122524a61cf839d00fe4d4a48dcf631b9212647a948cf810e4af2450c0d50119223e52c8ecb1429222e316866890a3176c7d784de904f18d43e447cd8682299a3d1c5cb0f991e5e765845115e51dd6548923114911b9e2e893f48ccb046c207840916a91906322829325ba3e12185c0d506150c061ef83008c67046c1e683c118c117de318862f13a51756023804d08711666437843c8b0f161c6ee87fd0b1e4212256c29905262682129c25304ba16da1fcccf107f2371c0c78d1c88e30de41e083aa880b12b4202891b03222de207dc3f108e1026e04d80fb278515fe2ed8850861b1894186453599b633ba25cc00f097112b60a686e6880f16fc20344a386a6199221fc65d1759093e2ee824e885f18fc3ba44179a3e39440c58e0a87fb10b42af8a8487f306440c98cdc848b0914797428388720a0c21e804d111d0b7e1ef800a850710e425182678b5a169421e42659b5234240cd8f0682cf3d749388ed8804b00947ac8ccb08163d1a082c383023609941308416812f403c80b8306804b00946618409198d0096206840f1e7900560129163002a05149c3905b270217ac30880750afe4cec26784ad07f20f7c52a911b0b420ff41fd80b120be096c131853925061a4c0b48175012e24a2039c1bd00e503f607e8dd91b12065c72a40fd887e06240c68dcc817b49ac86f8f8481471a5c34c8611119d025e0518ac5175203f405e809681fb3db40cb8dce817b4d042f984ed04ce2ac204bcdc1032e3d7200ac02501fa025c0129169002a02f40698097004a458c2f5851107c648e47bc80a681f7064c0c88ce0817b03ec22980152472009400a80970a7a02f40128097011d03ee01280970a2102f60b98e4d0135025e04b8149095a0f9204bc015004a14148b1923907f1005600a802522d2025a04dcd891caa066c67a4097812e00948b1938101362ebca06409b85be0fe204bc015012e03ec00a802522c612f482d93810c3a19747cd8457017a10cc2bf9283252604ac0c3817f0126440419582631706059c2cc80dd173204147879121268209fc04d410596ee2c5c1ad82b11e1e287429a809b05061b3c37481051aa5095e2178f7e817b009482d861d1f3619749c0801522c62ebc0c3817f06562e0c5c4836527fe02f494f826881fb49f46a840fb804a00542884097a6d205fa00ac02522c614142bf8015171e095c88b4015829201d426783df095a00948b1857f175e141433c8097270217ac1fc927d14aa35449d585a11efe098c58b80a301f63c0400a809b091217cc7a6401581fa03ec5b48015017f02fc0608ec8802b00546d6454d84ee14f66758b6319ae366a29ac3cd078e3cea21fcd770322383a20fd0bb24310c061f1842a83f71e8c71a41f98e7a1bba05ec1fb0fb207e205bc0b7017a322216dcb611c950b3e0968dac84cf099c76d42ab86b60602133ce7b0a8a3b12122c5f31e6d07de6ad8535022105c62fb8e0a82472d2474e40fd9966333c2f98cc881f735146b385f31ab9028e7ad8ed50be63daa04dced51a8a1224760408f96ce023c674818f1aed025e290851f1f9e18ca047c18b03123382012c50300ea00940a285eb011e03b40b884ad087210dc049910107f641240b3408f80ea1ae40129387028a17ac34e8baf095a133c283828d223610e421b8e8b07ce0f7c91c80970b42060c1ad82cf25022f145c082aa804b140c03a86b9011e17ac33c8a75175e141c14680fd1706048c049910100b22eec01286ab04c6098405188751796026a051c3f1223629549ff854f0c82))) (q (q (ReplayFast.packedGroup 6 0x4ebc839855d154a40242c181bd1022293a34ac5fb15561ae44b08a0d0d2a257c8b18aa7202a2aa234ac5fb155624bc34a8a4e92c317ec55586b924f924be2fd8aab0d7249f449745fb955225842fd4897912e293c1a18897149e4b045518897149e1c6c74b8a94912f0d3c322862b112e172c822903b0bc62a9c0fa895e912f283444b8963149d225e506898b137e194444b498b8c6e457c32887f10fd61fdc3968f7b0e8e47843de8191236d225e44b88af152a406c5514963a07a258631a8a948d2b0d5c1b0869486e73e5c36283728d2b25844b18341149e0d3c55586950db22a524b1c69d1e26001454a4961937e2584969831492c33b741a68aab0d723bc2406c5611019251e2b18b9e9227118c27e8a029217198492749099382101c4f54807825229c2323c647062910be40381bd085d240e8b0902a91ff0d3c8af827f208523f647e85610ad2264a47ec98b131923de24c84971df5237e7868e31032236b23cac79501f9186e30d84ff0a022be246ecf351c7a06446da48d592ce27249cb8abe919f28d42288a7c9173021c9e748b595ba29ec2288a3290e318ac2fd483186a620c2437c961181d21ae27e910290bb179c8b392f30776242c236886e90af192c8f0485189fe20ba387c4ff0e1d20be3da86c91006488a415cb7714bd131613f84c4903f0a444a347b1949a48c450547af92c627423cfca4d097e293a3cbd09905f9182e11491c70c1623023cad10101351e168cb809a80b7016ca19477380b6233a129c05b04a50c2e02d830a8ed7016c9c5425780b6095a386c05b132d149602d8524845f016c11746d180b61b42379c05b200119ae02d8c0c8ccb016c417400780b6001a15fc05b057d191e02d93848583016c160464180b64a6a31cc05b105518ce02d8f7e8c4f016c7f345b780b616da311c05b0c4d0b4e1698a688c43176c2ef8b328bfb0d0c43845998bd616622a3c5470bf9186e59184fd161d12361fd848c8c2b19a447f866a8acf191c2b386688bfb2c4427e8b248bef284c7658a568b5f2c8c5198ecb14f516b690a913e81d3191c2b1879f01d1167640f859c8b4b17642b193028b3b191c28f457d8fb20ec22a3c4ff255d148e0028af08a43287c3cb8a648a3f176491644e1a4ce10b21bcc91306f22a145aa44d9867e2e2a210c4fb10a1102e2f18b7e837318640dc438b8d7234fa1bcc18d1439046e19f864080fb01f408d436d86821c32186c61d0619099e31585f682f713bc80890590bfa0fac30390ef09b104e63258afe8253195c47e411b80fe2c2a045c63911ed016e08d808b00b614142ea405b80b6046e045811b06da05ec133817b06da22d4045811b0b3a1854094838b027212043118b5702ee05a4207869b1172102a09cc36d0116046c1bc81388717022c1b68e9f071504a60bd811b1b0631c4240842116ba103c094836d0a3e2a642ce8415153a11cc4de442182f6046c6c18c7109020f2c1b6808b1d3e05d45cd81290de610242488c690ee62b32205cbc718662ea41a184ed14a10de620786650a122d7a094c36d0c36188428f852115362a6454f86470c5a3f544de8857149a04a4334417b82f6360c63b808b0b3a18545cb8a6302ee1a6c6148c7a86db022c08d838308421424282890884cf141c2828bbf0b5d05ee045850718f5022e30d8621011605ec02dc2670afa0134025804911be2fbc481863300b6046c01a8c71176a2174630426796a215f4026804b0092148463b8bf918ba2eac46e417b944a29d2045c11b0706147c2ce85210c2a022c34d8e1f0d7215dc64182670a060db41bc8a630c4605ec573852282f7298c311811b0902103c0bd8b5686f3046c5f18c7118fe12045be8c7f0b5a1884270861b09622a021b6c61b0c4216745cb8bc50ee612d420a8fee84cf022c30a859d0d361434133836d14c6046c1c184210a461024332848902f62e4a1b6c5210a3e15dc2d285ad17c610dc5b88bc084cf046c1c184210a42147c2bb8c6518ee148c2058b592472099a045c36d0116151c08d83830b3a419c28185ad0c4213841bc45af8a46486a2a3c08b06da140c63d436d8116046c1c1842106da360c5fd8b710ed6151c1c58be28a8f046c1c1842107162f02291c5210a3e2ae455d856115810de61c5921a86db022c5ef8c7517f62dc40c88bb08273147c29093248117046c30d85ad0c42147c29085770f0a2e9c1b684e106f21dcc2198491096a114c09c838b125a2f8c63881ff01160f2c2408137179d0de65d3878502360e0c2d6851f0b3a148c1bc8d9711aa05bc0bd886b021a16ba1bcc5ad0c421384290851f0aee046c1c58c7109022b321b6cba70a42147c2bb811b070610841bc83a10ed60e2c5f18c7118d212042048a9f15322a6c54e862b0b86191c2ec85470f5e1ec436287c70d060db465e476b8c423e6a1bcc11b070610845d385210a3e15dc45a83790717147c2908b2914c61e5427884ed155d0de608d8383216e2f8c6388c6918c2022c240840906f20e2c381876b17312f1663a85210a3e15dc63b8c6d0c3618842588c5d092a2fd25d3c9090a42147c2bb8c771852298a3c2c5210a3e15dc08d8bcb172e2f143118a6318e2143463f8b7d18c22b341bc849508061e125bec43316f92b3663f85ad0c421384638861b0962318424a8a95159a13bc56a4b978a42147c2bb811b18da) (ReplayFast.packedGroup 6 0x9b449086f2894b21b4267449b885a212c0f0880a88d70a9c863439b87360ed2234cb610ff9112635087c3056510d627688b68847013402484e7137211a49d8886909763b2c331884e87ef001446841ad85e24be48a181ad06cd0f860c183f7030d084e35c9162815f3ba45bd8191031237c2007c00f23ae0f9c81a82130cbe179c67e911b099a47544968081086e10e41f085a1015e12e410686170a7d003e8eb90350426197c2f38cfd2412003c23684cd093504768eb90350426139c08e892d10b9107e14391e9017d0f96138897a87af1bd44d6434988a62d9a054c277068616f433a85dd04520d2434185ff0c06107c34480a90e6e1e943db8eb507d240721a4c2290bba19d43f987eb1fea1e947d88ea31d6a363c0548443121d0c8611383490b620c821eac24f08590e46899869d07221a74291800514ce4dfc4b980590f3228821c8c00513a50db671591ec863325fc0c242fb92f213bc3fa42a58bb6170413f82270d420d041b687c30bf1080611184c0835b196c3204125911212ac6a840f987d6108205bd2410e46378a047c0f321f900ce075812526aa03e2001c0031a220124670801b02da33a40cb8d208037012404d4003869e000c67a80330036356c0b5806500d20d044438bb30e7608b487480be8037000c67a803302ea334419e8d0d00ce019400d806900d62d245b78cf7203e0ad41a7883e806732240328069047e0a3405f4003803601a4001839100060124670812f009a345c0258cf900ce01a40198201011e34541ea925719a20bec376859f0cce3462047c3d5011e33440019256811f0124670804d1a2e019c032806900d62dbc20181ac8007013468b804919c2019c032806900d6023c6688003016e2d6c2cf8b6f080634540d6c57b1a3d000e158804919c2023c66887810dda1d44018812f009a345c0258cf9003a2d0c691800319ee494468a81ad0a4e0c6415241ad8036423a001c2b1009233840478cd10f021bb437f8031025e013468b804b19f2019c0348003040206b412081c70cce418c64485271a320f0494b8d14811f34341648cf7011e0f561208c88811f01240d1816f011d0e460e78cf68633122468f42fb856a1e02084c2c9264103266d78122817f02fc6cf80c902123b3c09a8d4501d624ba084ceb7017e367c17d8109244e3a72084c0bf1b3e305c25584a50c46021c18c8e9c81f3129416040c992be03e47678505017e367c08484a9019237ac01b8438819302fc6cf80f91d9e04242548ec5094a132c25584911db214147648ed5182e3adc0cc82fb1a06188c06580871fde351459e8ec1280a32cc06493610015042607c8ecf017e367c09f81271d6e0bc474e40f9817e367c07c8d45270e03e46a2895f097a11ac248839109920f2c084439182d211ac76a8deb1db213543c1874d09e605d4659840f021103e64af8e9d1daa12f405f8d9f00923b6428589ff1db60f4c07c849126a237ac6d78eb681f33b6c1e980d91daa02fc6cf8bc31bd64d4424a8ec507ae04f49838127004e0be42a740bf92be1b8c05f81691a8902fe76a83911d9202fc68183e5025a037c07c40bf87ca0e44764816b196605a405f8d45025a037c1ea8ec507863b54083c40d08921bac08343d582d610d44868ec107aa0e44211939a87cb2434760839102d2351476a84851d9e0f7c4b0816b263217bc00583f108460f924b0ced90336340a486c1691a8a0e44764816b1966000476a40f9921a47ec07c490d82d632ca1c8ced90722066c2198d0287233b642828ecf1daa3b141e283911a8a065c0b48dea8723125c242839088d73b54767848102133b0460b890d1c4e05044b08d9f01d625fc7f18fef0ee605dc235850b1d6e0f7444a8109039b0e6c0e688e492c3243471381690dc71b8c6f5495f921a389a49bd285085124364868d9f03223b62497ceb702123a72486ce9d1d6e36bc6f5818d1db1218610f886091ef23dc6d34273844609cc12747d182da4122397c1e104e2088c39745fb89fa17ea32bc6570fa10b4e1698ae091e327344c58a18918f0cec0b692da914713c445d489187ce020410f8f8e8e2f13f438b48898c823ffa413d0f7002a143a3cfc343118e1f2236ac41d06e1183e2808c0f241e47ba27dc645257245dc9d744e78092435226ccd99106d107e20f8688898f0d0c41344c18b8209fc217c7130f4a10ba232c5d9169508261a5836e80e701cc2c186950c9e082480787ff0f3a20043d282b30ad2303c54c420980e61a5432788a3114e2acc27d86a30ffe1e746078a9c80e7131c03986950c9e082423284e5121a494c55d446588ca2a2c55944658d2a2a74039841509ca166c2d085010d2a193c55d86a30ffe1ff47cb917b029a139c30e856122a22b02104c4c70d2a193c80788050e8e072208dce83201d01ce34a811b00e627120e4c341257501ce327900f0ffe1e7440087131d96267c0e4855d0ac615a44e189c124ce0ecc8048937067a01ca0e4c1c91379046e34a864f067e0a4c8ec873f0c1e1e7439188f11122046c31893af09b2222426184c10b1a0dbc15c80c30412119436a44c78d2a140432791ef0ffe1e743cf84c713551e7e3cf8f84898f13943cf8a53098e295a34ac5fb15561a545568aa90bb60bf440087a5125e26fc2729437154924be2fd8aab15521a5455682fd0ffe1e7439186450c62)) (q (ReplayFast.packedGroup 6 0x253204cc4d312b202644ad865b0d72416a04cc95709a625642488581085a1fa432f91af077640d4007894b129a12c42598099023a08348698ec312a516064ab85631f3a25442ed864509fe40a434f44d389a6255c2488a450aba158c3f444d3929a256c32d84d28977019425d457b85de23922acc27711f915365299051138115268288a7a8a7f2744572851fa782299227dd10d09bd13a657590db16351336266818485b30a7c04393870ed60be416c44e78cde28da25cc6630ee5129613f844087af11cc53042a58236129425c85d3054a0f5a266c1a9022112e617e88050e8e18c452085630aba046c25c84cd24ce174c15287fb129913361cb93bd13f512e60e4842c894b160c13f85d3132a11ac95289ce88d70d2c3cb4201867a080208dca9d09722a842528a9f023625742358a4d27be1fec54c84251379046e27387ff0f3a1334505811b094a2a7c54e87a70b062a6208dc4b91542046c52644e7953a12e455085db2082282c266c46b099a2932235c4b908d513362528f1d153d13060d28374897312e435c84a5153d12e654e827f017e0a1c3ec8a0b110a496c7e08a4c894b21c454e4257953a43dc35c8871153d033e067825688d7046c55044498bb6112208dc31f0d3a1ec408d855d094a2a6c933846b12ba2a7c39885bd1539129608d8563153911ae08d855d23ae01ca08dc64502362a72037c46b15c22b741ac8adf00de297c23f84a512d511fe315879e88d70d6456f85cb06e60cf40378a5f0c561d3c341896b0fd63dec235435986e60d644e6847f00de297c9e08d2515b111fe570837306b227340378a5f0c8a4f0431884fb09364dd456c437395ba0dcc56f847f0ba62a5c13f806f14be089c1a083b315b24fbc3a2836e88ff0dcc56f83b315b21a6c043847313990dce56e85bd00de297c1a1827f10462b84252896b050e0dcc38c8a8908fe3aaa252c06f14be1e6402c8a1886e70d0c1b9446b80de20ac8f7903715b6411c540406f80de11ac4b58add04ee129425c8ae0894b1a74252806e89730a1c35c80be80df2b7c235896b04e201ba252cae115ba160c8398ad888d712942358adf07662b6456e907315c21ae428944a586ae129456f446b8e9211ac4e688f1062a0d347548ae088d71d247b7846b15c112de1a691ed20d23e1a252c87115b9126e149833f128a2042234c469205512661dd800f023a12ca235ca190ca211ac315904488d7176c56e445b8e7a018a220c287017d003e1dd800e886b16ac2d180cf0c65108e13b80be8007000c448441b8006166206dc00301b51006001876c87f3000c5c243f780062d321cdc00312590e4e001841a8643000c5e4421d800608720d7c003035d0bde00182f685ff000c27442cb800622ba145c003114d09b6001839283c3000c22d4171800610020b2c003113903e600188828103000c9b3406b80060bfa034c00310f9019e001887880cb000c43b404d800621ca025c0030f9d012600181648057000c01540478006020200ec62b0b7a1a0466c87f0803717642b1851f25f617d200cc2990641000e00180650baa011c0248019003622dc471801d02e209b427684f1262e0b2a00dc0470baa019402680490966141420240198baa006400d850309cd006600180650baa006400ec04700921424202401980d6019c26788b7003200740348d5b224204441cd401b888201340248693094a12da00bcf65131e3d52001c5d508a6019403380190516078408880170baa078407c844100061a74033804d00960124034806b0a124c9c8908fb50c221864314831d0b020c242ac83671f52006a145c5d508a60fdc001864f00ca108c282850907f20a2c2664423808e012420243f9919a23ec86d88aa87ef019438d43978ba60a9218dc5e726f909a64d08e5483c3110420a406580ca07842ea850900ce01a42208415063a01240238d7a83c3175407c850f02da110434c40f98a060782032c26900ca175422980f90a7e0b2c27888b71f3a22ea165c0031132108c44b40f991c622ac7ce92cf11f50196134814d00061754032816308a60a2c47d892501f222aa145c53f051501960328491029a000c34e804d0096011c220929f1f3619ac5dd86250c3a0da47bb850100963a2425c873309350196033806500d201ac165428b91462262136c8d7086a238a134c2690092011c1fc426980061754026801d009201ac0b48505096614241348453072e424445b4269809a01242808dc71ea212647b041e1894a1104349400380060fdc00185d500ce011c02480690a12078402c831b1af5078600185d50a120194023804900d20a2c00288c90a9a203a001c065009601a40018a7904d21524235826d051615ec1a984c1124a245442d881903c20d3c1388e788af71524136846b14f201a4032828b0956245442d883b1032195414885e10e5d09b61b0826c8a9309a493e806500d20a342a484ab124915260328069051a12ac42d934d10fd14fe27784ed112509a60328069051a0134025804727024a7c93e80a304d2449a252c06700d6129200dc8c31192152442940038006011c00d40038baa141427388e9009a0124001898f1b7a125c7aa439b863a0e6a001c0470006175402485051b8a066c7b244cd809a012448d44c180ca01a414584aa8973207448b81e110bd11ae32e835f08d512ae13f80be84db) (q (ReplayFast.packedGroup 6 0xf454984ed152215a43dc403d803a014423984610a2e19cc59c84ed23361ee42b087f1166a1f4c0fa8a48803b00f401789bb00a200b400e89f50ad2149c1f885250ba627dc276916b271214ac4ee81bd070646bc2bb8f66803b27d40288527005a13f44ee88d3235e27dc4f884ed003900f602889f5000a1292017c051005a00bc13f802d00a200bc293863d044e0d042b48f810a5e1cda017c5270c7a100c4fa90751256249c2e3894120aa1b34113833f0526118428b867304f209f445f83f5070e0e14392871f013e1c4c7d886d702062e3c85f8327011600bc0ab86df0e0e00f436040518a4e1344028807114d227541a385c3052618ec0aa910680e327540388a2309a2004c57a8351038a18ec05b407189a2004c57a8af300e2157c57781f5274a25d2038caf506a2071431d93d70f361fc45b1406d87da0fbc35e4051816a2bd201ec101036500b602881b70c76149c01e8071005a22c44568a5b0b8e07141498345044e15b40ac90d90486082c04f810300da0aea0acc3450526071431d92630e21027e1138345038a171c36986df013e4efc12441018a8607a204fc02f0141022e1138345052607142e3863b101222f40ac80a0805f0d1404283ef046900b6293803d00e2118402881b70a2e19cc1f585c5071213ac0e2802d095e022c3d087a9097a1d9c20884430386027c0178443111a040411385f10f21027e2b58100805f12bc3d487790c7609042e283eb09d60e243b3841108c2071404583d304be027c01780630ee215a422741c39f862a4c14988be807b00f40db81c315960d5c550866f142e1d242268966838706dc1a581c5154201442ae863b0a4e13b48cd87f30fe21c4c39188d52482285c9338de4807b01442ae81b70c7613440e1801315ea07141a884ef23361fcc3f887130e464e5c9208975007a288a0e1c1b70c7600b40e284af069620f412f87a90f56053404e87790e2a1c9c2479397248203fc0e1899d23ea292a0e1c3570309070627e877c80a306dc23981b700a2046c0e08af509de1ee20e0c0510a4e134405ac01300e1014656481b7212a1ea43bc884909d6118431d82410f361fc417183eb016a110c1e784bd018200bc028919b020224cc85641018716142a028c6730a2e11841f583890b8a21240db863b09d602d484a87a10f520b8c1e787790f120954042848f0202070c0ff80c1005e149c0eb844f0ed201443c885d706fa307c0e0405183fe075c02882250d7a307c1bb839d0383384c73293111ce506de29389c9108a21044ea83eb071213ac31e8461036e212484a82e3016a03043d087a9097a0f3c22187890ef209542478241104a1bb43ad906303fe07040eb844f03fe09ec28693ed1cbe4b2c72d41b7939227542e284eb07120fac0db84110ec61e6c60589f4836f27544e481b70f1e09543bb848f0a4e18f412088250dda1d6c374838908c213ac24583d31082211411c86cf0ad6113a11cc9c9088a27d20dbc9d509d60e24858876523fa08e44ea81b713e9090623084eb0712123c09a848a846f11cc548423588c2089c1498809064e1cdc39c90b10d923e4424484dc821f0e0c7c840138026043c11a890115e508d6009810f06b24a8c32291ef084a1ff4572902f0a2e171c929856115d61bd408d83eb0f7625c41168bb3029a137c27d845d0cbe1992087c013021e2bcc4e892a30c8a18c48f787ff0e461e742c1866915ca15841a587fb15d600ec4b881f5143d043e00983570d3a0e2c28991dd13a225c41438315069609c4747401389a6004c087858315d2273c3fd93bd12da3c7450d410f80260d642128ae9054a0fac0878acf0c8a09fc2e080970aba475c9a0410f8842053448840138b7608d4269852d010e0d549858aa10c5a15a400992c90f3642c43e387e325da3b4c9c68aef12ea07d45114013846a134c1ac852d06aa0a84043930b1542145c2c089110ad20fac13f8673037a08dc12082d70026239c0b7810f0bb21774577897503ea221495a8cb08b0315a413f85bb06de1d143d289a927dd14b623989d489a71ae426983570a25134e35c84a4860f0fc4292423586b218b415284ff0ad216ec28b85db2446200485887a5118214b411a830689632bdc8eb8b12895b18bc318862d139d0eee1cc942f226d08364da8a7a823b1a7408e8005023a1ae40dfca6710e2299208ec20d023a12443ec85ed077606fc54780150a1e281c08c8491241636b41c886af0c3e464410b883921e9112e2b0856315050eee897811d0fb23bcc3089163085a44846ad8697062a0cf41dd84fd1e190eee53b89b1095a2032106c67f037e17b448c41bf823a1f640df820d140e44ac533420d837e21ac08e41bf823a29f4437806e823b047488c8a7314ba44643ec89fd0c9618bc5848a6b08c219cc6ad8d25135e207c536411da23204748d18a5c823b1f6488c89fd0c561fc43fb879d0e8e3a8425e850f034606fa04cc09912a2253408e869d000a44ca08ec11d12b502f638e91ee8133253405e8099129e08344ad8ae312b21bd4272894b0896255a106c94d0d3a001431780bd0132253c6ad8e9512b102f64a68099129e303c3ed811d000a256c05e9163085902f604c894f023a001405e895108c619cc4ad89350a321f9c93e8942817b04744ad89350132253c3248b0912b2253425f80bd12ad047604c894f0c1e) (ReplayFast.packedGroup 6 0x3fbc1b98481007225fc78b837f061e0732027c14d1f12013a02ac0451e423ca45e18df7260e4e1c07b8d551e4e138c027c48500ad01167938f29008a2f0c6fb84d502764c1c9c380f71aaa138c1b98489273e3c5a022c5051e3e04ec24884cb09523c641e18ee7009602fc063804501a20204432821f1d0a3cac2f98545089e45641d640459e4e501465f4039a70e00e44bf4043890a3c9a01cc4b91fdd00d60b481971bed00ce1e283cb1e320dec78b40278066009c5d28c3d0a1200e45e84033806601145e8403380662ef4013804f174900ce01a8c27006630c41ef8027174a2cec61b819b16da3094065931904c217bc40d800b06f64d82019c027174a01145e8803301be039c05a8b8c806730bc0228bd1008601745de8055171a00cc0b58b4f186a03041e78485020d017602a8b8d079e01ea02ac027174a05a45de804f832e30da021c027174a125c61b4035808630c428b851b006a017a021c04300c630ba021c51b0a2e00d40278b8d00862dca027c0350a36145c0278c3b079a0e34031805c809f306402a8c2f0a36145c01a804f071a051417b80d5186a103c5a740638a0630f202ac5170a3600d40278055071901766178055881230d2027c14507920f046178c2b00d22ff40228bd101b228c45f3823d016d01160138ba50073064461b403580722f4401a83c9078230bc6158027174a063c2198b6c806b00e45e88753006a009c5d28041006606240c78bbd16da30945988bfd0186018c101820b040e30645f98c3b17ce06d417782630ca500e63a58035008a013c618848700722e32027c04f0ea61d2c01a8027174a0104019851d0a36017405980d7019603440318bfd16da2d3c02a820701062fcc60c8be70d7a042406f8b8c80bb14146178149009e1d2c3aa8035004e2e9402e8c2b0a6230da02ec753004e2e94020803307b2074c0ff8063018e2ff407c8c18809f0f241e68c2f1876100460c40458ea61bbc0138ba5008a0e9c5c640458e9600d401cc027174a010428e851b02ea05a45a78bbd010a039c35e4027814204040508039011e2ef40708027184e00cc28c920b092201143ab8471185612a4618848724fe027a022c039004e309c381809f1862013c021c489186900e65e880a1007230c49a78bbd031a30da01cc0a112fe2e340138c2700660f2c243805d0e061d4c3c186ef0992024424880ea804f02844bf8027185e02f45fe85190a2e022409d920b21fa010c3b780391876082c1e885f30ae900e659d80388087028404490fd241604ec4bf8b3b008630ec01ccc1908da1f1401c82bf0cbe03c2021c6ed014202249058043177a25fc5c68031017a2ff40138c2f018e082c0228c31245230d2044c043177a02844bf8b8d17a202243768c4905620c5460c4089804e30bc050851b0eb202246a8849109524e446154089804e30bc61883cf008602844bf808909224be460c408998622e345de807ba6a230d2021c0a1228a3062013c0a1008630c403d8bd1011e3ffc4bf80270626061203dc043186202840d1934f1ffe25fc013831302f9010e1ee811f008601ec09e8c1880f702844bf8047215e03540be404383fe01ec03b811f17a20f7405e8bfd0142147428d90af0242049c4bf8bbd003e03742488b8d00623064190886518762fcc1e98043020623845b680890d79047e1ee80bd17fa0284019851d0a3604ec44a808f01b207fc5de920b21fa25fc248801f01ba2e340188c190642219461d8bf307a6010c0818b6d017202247fd41038a3a10cc2a98c2a820325fc5c640eb85122ef205ecc1915fa028660c82f11849027e1e5805c80bf0f2c1c784811869017628d8517090e0e3a02bc4d500dd0136107804c808b12a461580450066015c1e3838080af146c28c8491095230ac1e383aa80ab080c1028bfd043a30ea027c51b0a2e2dcc05e40338a3a146402e804f17a204cc0978b8d18322e9401982e105ea3fbc5f9924d013d00ce0278bd1025e2e940998b8d183204dc618812b167600ca027c05f009e023c5d2812d02d22e32027cc19177a013c5c6812d174a04d4618805f16760154043812480ab017c18a404f80be015c02a804f0a3a146c0ba8c35169e02144bf8ba50262039c61886bd0db6028420680bd8a0a30ba04fc51d0a2e027a02fc05700ba147428c82e100be30c409a8131171a2e9460c816901d60bd417c8bbd17e6079c38286dd0179027e15882c9013d02f659d8175186a2d3c04280a126e6100c2068c27185e2cfc160405f85c20154027805d0a3a146c28c805f174a04b45c6810117e6079c38281690179040660c82ef184902f65de80e70d7e021405bc175169d02d60b48bbc813f071c5f3405f85c20154027805d0a3a146c28c809f16da017c06e80f3177a022435f8c190e0a0bd40f38bf280bf0b8402f805d0a3a146c28c930724aa124461583ab0eba1c240f380b6813f017c02e851b0a32032c05a930724aa124461583ab0eba1c2404f80b797e60bd460c40b580be0174095851d0a361464013811f13b6092c60c82f505f22fcc0f2870b0ebe0ea461583d910c2153a04fc51d0a3207940f3824b05c202c400f8ffe81172d4c1464071817a20da028c05115d100f60d382e8805f3254644818f1931007600e8051000a107a00ec03d003a00b402880051f6d007600e802f046d00f600e802f00a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2bb405080e90742164203bc2770452093c39b87cd0b99006e2de8343053e016432e85eb26c60024054811b12d20bec7c3864900de1fcc3f581710e360fec3d987a51f62053400d832512de088430984f680cf016434e80050cba002c35c80990bd6299453385bd04ee0d3c41b822308ca0f543f9404f8b123e8a022c6b90d3a148a00fc9e3130e4dfc53e400b801601148cc801f008a013c02dc35302d203ea027c067008b007c022878702da19b2022c01f0016011487e920b011e03d432d89910675011600f83150016141c284804520960bfc027805b0b561aa419d8625096a035202dc2ff20961adc32d80d4809f412c06580b10bd6025489a4045808a1f4498c404582b605b498f841a803f0114005801f00b635ec9bd87210511011600f805b001638a46f6818b1a09007e00f800b009e1e1c022850d26f635441bc4045808a17ac89a404f80164dec02d801f0016013c21f809324be02c49619197211a01dc28681fd002a0ec4714808d0232385c0788dab09fa260a078c1191cfa36ac27e8984811b25ec73e8b06809f1c841df401fa6be023402c82890016497c824833d26be016c00f86b90db203c428684430866013c5688ad315aa272c2ec8946809f013c6d38dab092a3692078c05926be005425e86b9143e2744569826706da3a82046d35f00b6002c8fa8fe924da01d66f68d491c51016e00f8721062900961388970803f002c012801f0542016c3908855256247fc880405b804a007c150800b0d72016c42a80f32286019e1a9866c80b735ec02d8353020d016e11685ed04d6016444240258016497c005801f004a46e42d185ab065a08c498986b70cb60a2402d82c91af6011403a910080b7056c1508831030e4ac42d68217011a46ac1c980e0804b002c8ff401fa332002e1af83610016007c02d83530049016e18a805b12fe05fc99c806719ca37c40c98dd280cf019c676818d1a15019e0c581991c59016e18a80ae804b060c0c0933912fe101200fc00b06c20d7c35686b90cf214240d580252672016c38d80b10b42168c00f8437176643f418a85a1050e019c87484c501e213bc36588ea80cf376ca108e98804b1424005836106be1aac35c810101ee021c15083530cca0b2c5d987c100ce4a54119810d02ea00ac1bf869d004a040e002811a804b0a1c3b08025098a13f402a40f7850e0c545d090e911d603dc27784f1098a26e402a827f0f5e12dc1d841018d5a054207dc2a10f8103561438ba1098a015427e8df11a1606546d5400b86c20d7c356816306560cbc00581692632023c3e08287062a1ae434e8265000a054408d806f09de274c874921c80171b6433c86ad06be057c198832b02060d841438163029a1aac35c806f0202199422e8107267244048cb80d500f2002c08d876101f643a2083c2870a6a14f41a790e88203040499c919707c21432081c09f269e0c2c2864101862a35ea06ad339232e061c6c980d5050210aa07dc62b119503de1518dee81e337bc3f28f0681db29bc1ac40eb8aba158c27040e79476039c0758005143503ae0758a3d0c56039c51f91630b4a28e2075c0e7147e1ae41098d5b147215dc18a90ea81cf039c07680eb1402101c1cb8a1081db039c50d86f51422101c5008851051628ba075c0eb100a1d1c4d1827f041103ae07580e781ce28f2075c28b1f4a28ba073c0e7145e13fc0bd8a111436114c5719157144e19348d68a3881cf176c3f687a31401033615080dd019a483439d8fe481c3074445c40658542021c16b82110376057c03240df886612ca06ec21b11b1011e1878311008d03666ab82b51cdd002622980fb00120fc45c386ca81ab114c07d800907e20ebc9af8cfe81a3436c4f040cf9646007459740c98ff23da45ca8f4a818f051c7c940bd810602de27884ef00dd020e04185fb156d02d64da861a81672e8c94740a1a202465c03c83bc813f023c4bf81868123050c440408985aa0b7414f93aa810302048484085938a02141ab89ab0f32267c25287d9139211242ae856324ce270a042c9c51f7a27042b484ad094a00c41a089ab1e3a144c4cf89c90bb6500a016c02d157d020e2808694810312145dc407d869e00c203dca29262901a60e0878f0f26420c3054063a3be161c364811b21f2172430086072365017e1ad8bcd00610176129828680af49f41b2405584fe0f92027c11311ed01162d98434808701e403e4039810e0a0a019c9d108a226da018c03100722d9401a80310066010c790403380623c8401c8db1006a355406f8c3f20ba0f3c1e583d3078a00cc78f8f171e563c6420c84311e263b9c067840103f5010e0218d54806300c471a80391b6206447944031807236c401a8d55025a00c402081490a0a3c7c7948f271f3e065c0658df71e264c640b58b3104c632fc05f8e85018210341018ff107860f4478c8f2b146210a201ac0391e52011401a8db0808b00e46d88e35008a00e4076816f03f63c4c59889371dcd01160c48df6807300e471a8f29209a06347898df71662032201cc0450a1601540228f2102763c9c01c8df702d2415c6aa816b090a32fc229811b081e3c5c1ee92d4807301540a68f891e4e3ca426a80451e42013c6aa805700de3c9c0228f21187e120478b83dd22ca00e202bcf29008a3c8402a8f27009e35540a68f8909aa04ec61f81e108b2) (ReplayFast.packedGroup 6 0xdd42ed88010f4a402c06285c10c8a025c2b185710ae6157419e83b30ffe1cb483993bd01d61bd400991a10962214403991d7157103ae0d2855d067a0ecc4f3883305d204648eb89d681c709fc14380e3062a03961b58e9081c70dac60040c384fe011417e92a5100a039c3a383b3067a0dba059c045001248c411380b30bb609fc17e92a51002039c07283b28167002491883b1008b011407180b30186191404c87fb2116102c4db81d909ca2a0c929855d0ac2242c216404581660112061c0b3008a030c07180b30c8a03c41178a7b01d64fca078c0e30166030c3228009016a47bc075c4e51506494c2ae856109c1030e12580f10bbe038c05982e10c8a19dc0759037069618c440087ff0ffa20145db87b30e461e747cb8747157a4ebc2b392b90daa0dc41b7855d0896159443d80c30c7e402436786c3037a4c8437486f10df60adc15e8295052e078c9d091d1090a1c047438e7f035a3632078c0e3016603ac0228645085a499c2ae93af0fb63dec8f780eda7e60832075c045136d038e05980eb1e3a191407680f1127a205c1a586310516160c4c2898d09fe4fcc91f81c51efa02c440087ff0ade15b406190b10e461e747c882bd07ea3e140718487246503c607686450ff6422c20587ff0f3a0d5c4f681d9076627a4485855d111503b6153831f0c8a10944ca83551802166c2dc85d301da145c078880124a615740798ac111de264c11188c105162c6a079c6610aae08642bd40f18c8a422c8f789b509fe2612076c98d164e102c33081d90432156c2ab93eb05ad03ae05986450a32177c78e80eb084a26542dc85d3201a200414580f124a603b44c640f18a3215042b088fd01db2aec5bc8b1481d7160c2ef864501d640343ff879d275e45044f440eb8a8223f43fd8d62816702cc1d9835701660ecc2e0827f0bb6191417e8097100215742b180e50402089c2708098816719140598569056623e43e340b381da02cc04385c104fe176c32280f105fa025c40088050ac61e943a3900b0886072438985c114a603ac216930b0132198419e827316d6027493c40f1880e170413f8645012e15742b180eb085a02643308b2b081503b605980870b8209fc2ed864506aa4c2c17e92a5012e20043ff88050aba15cc2b885630f4a1e743a3900b06ea031414580130c5e303c20e80ed10a212c2076c89b113e3fc2059c27f001202cc839846b01d902ce13f8f1d254a170413f864501e224ec205809703b2157448580b281e309fc23540ed93660e5c48440e981d60262072c5c1067a10ba06aca7701aa002458c91f11629035653b806f01da4144073927d163102c684c86a28153087c9d5406389fe018a050ca7b08a201ba04fc0090d7502560948694811f4da4287408d813e0c6203bc7df167101ae6d08e2903223bb2033c055017d014e0048d3e808b0d04004923107621aec1c5804500a64b0403384e50dea2c545598413163612643078af880d340dc24c8b1a80cf002435d8045082a002435d868f0b9e48c41d88045045e0e2c14f8677106a0b641db864522f6169c8418805206e47bc280897b11b62c1a029c64506824b041ac822f00a62b4a022c0090d760e2c322831f008a0cfc318829320a2476424d853f0fb606f49b793ae808b002435d838b24620ec44e880450c2e3e6c54589e0808b18bc322867706824b044f08045123a16344ec845d21463e2415483ff00d501161a092c113c21914147804513b2014e28086a30ffa3e5c1db9178808b198c368401f89de17f2005c11d0131002634e800500161ae40df869d000a002435c801f0762288431583430b7a1a0c3f58fb120d63534037401f8d3a0014004800b0d72007c3cc8394803f0a64325862b0686124c16390030e561d043ee867d02720bac1b78371271a082c06183d300a6062458288c480370d3c3e6400980161ae434e80050012299c00580590012026434e800514ca09dc32e862b069e1f2423287f309ae10b2004c6b90d3a0024291801b0d3a001400f85c900cd007e02c80090d3a00144b8801b0d3a001402283da8013006c34e80050d72007c23f86b90d3a001400d801f00124dfc4e940098d721a74002801b003e17741148675045e01bc23f849900122bb412b85190ac616fc1f58317093d007e02c801f0c7208bc22e897300de18ac0aa88cb00cf002412b401f80b224e400f86370b7a0a4c19f9107008b05340aa8f8900dd007e02c89728037016434e800500161ae40338675003601140348939067e0a4c03b87d70722192400f863102aa13f42318595127e0c8a03bcd9924d501a6022806908fe274a034c01503e64d740d187370e72420c28687a50d921fdc221926b1d6a1f5c1c885890382007a022c04500d227cc1c88b0d052618c459086490e2d01a656980691d9a2742034c0690b9219243158343034601dc2e6873521061c8c3ce87f7083a1a144e882930b0a0ae423180e503f213ca03bc62b029a274493780ff055501a68e689d0808b266426c893c8037011400d863908ba019c02c869d000a25c40048069023601bc2e485550e3501a60aa804f116625ea027c155068613f448987eb26b6162c0274045808a006e03380590d3a001400586b9003625cc56a85dd0012046c2df807700de0fac03440778012046c2df85eb00b225cc13b865d08de1c6c1fd814d00ee)) (q (ReplayFast.packedGroup 6 0x1292007c00f003a49f4016801d001e00f405f80130b3617b47da82711291004e00e800f1ab60c5401e80bf002600b46928b0920a63084611804d00660d5c7db88a111e900ce1d8864b0092463c0508033221a14fc984865708a229b2026c00f003a356c18a802d184630848298d25009200f405f8b091972014c026805080a70c54611803b00aa118c409831500920ec41488c210cad01461d8864b014200cc11e834b221a4b5a01ec01d04de00b40078d5b20da15e414387d9223201341d881271b5a046492d8a70802700b400e800f1ab6004c1378287007a1f6402689b724b6269201ec01304de00b400e8d25001e356c584906d050e1f6488c8c21007a013600e836101c500f61d880490142496c4034013803a003c00986b1223d00ce40980330af9004e016801d001e02fc6928d5b1612013401e89d115ca004c28f403d807a00b400e8d25001e356c584805313c227a4275838900a1014e0298b1504e213ac4c68f0b0fb20c52029c5c50712306c02884eb163600ec2f2865904321f640e28b8880a33c2c7a4932b244a4de2026c00f003a02fc01e8ac51a4a356c86480459e163c042068cb8807b00b40078d5b003a34940248b0915762acc4e288eb0a2e1f6488c8095076100b601e801d001e356c58486770146143c285816d02ee00b488f86930b361abc35a861d0c8e2c5c040806500dd00b6007801d0146084c0168d25161219dc30886910d5e1acc2d485ed00ba00ec05f80550ab213f40f6402d803a003c016403d803a003c00a802da2321292011c65d1169007600e8045010a00f40078051203e1a6434b859b0c2200c40118073005a132c029804d06962712026c27f017e4db40264053805a0144022805307c10136026855715722c0a016c00f005a142a011c051001e00f4022901f005a008c5628ed1073e24a428a807f27da10a2011c08500a2003c01e901f003a00b402981ab014e008c1ce84ff1ed23d742048f4a80cb3c346f984d51e15014e028802d008a003c28a8053244a034c0914053801e407c06a887480a3003c016851103460cf400e808509fe3df200ec045010a00f4007801d13d60d2c0288357006101460428045007a014a016c085008a014400e803d09a200b4009800f0cde039c78e841e80a3003c04284d1005a004c1ab8fb70c8a00c486d804506960192016c045001e00f404284531e4a014401684eb01863d22016c44300a200b40598a5720a22712061c05109a20e2406180cf018a27a2059c0b3005903168288a82818713ac13f80bf20da3c2a059d2a10a99014608d80510a7e101c1eb89ac810302043044053803a014a042c0b3007a003c6ad80c306ae3edc03780c513be279404290d313c103161a580308187003c6ad80b3007a031406880c520e6030a071c00f06ae3eb206ac14503ed03464f28a7f27762c8a062c0d513bd030e03780cf0a922782059c0b3001e44740b687ee8167003c28780b3027e052c46f40b3801e3e749414065801e0212029ca8713d63c6c5974045801e356a01ec00f224100ee14384c5017d009e1438422801f003c0298027001e00140048a6904fe0d044d381d50dea139408d858115d1009e007800501a1003e01d83570076030c059804500120ecc0078087132a2444985859b0b46009c0328c01018a18b41d9864507620dac05a91ef213a494c1e9855d0ade0a2c8f787ff0e5a0ec4488864501c600f2032c65f0cca086403240e380e6436c009403d849615040a6864511e6128c0af80e315f204642a884c30079038e948927503e20ee2062c3b3157619141458b1521b62b92013c0270076003c06186452422021c9858ac1051613a2013c03b001e24440a6808726160ecc0618b27157640dc3fe902f05162c5412a8ae4801f0ecc06180450c8a19c418a80270092003c2bb80c506963b8c77283b10522038c4838905164e177c81b856526b22edc37387ff04fa04c408c879d0dc21852071c2910696030c322867124224c2445f847b15d503164f4921113d90126316863113d1003e02283150012003c024834b06d63b72024c28710260392007c0c30766009c02283150076191433b822d0bd20ec400786110c321a2c10c822b067216dc0a683e90092034406289e127e613fc230878a818b1914338834b0522398c37081c50ffe2c5427f87bc804f145c013834b13d1003e02280c300760ec498583150166002406880c5097a427400780b4818b0ecc3228671018a271455d834b01c64c22068c28b002503161d98645018a197c05a91ef213a200425f90b113b212bc58040c58d36166c1d986710cee03141da862702220a2c504855703b203441a5896501c73b8c23a8ee0818b0e641dd81eb0ab500ee06180b3008a19143388009140a031428b862d0076038c18a89b7231e4c241a588bf1dc611ec29040e38186011401d8087261617dc059800901c647bc3ff879d01d629ec7ce8a71181e1482075c64521b6148201dc0b3008a030c50280c50d1e105401d40e3936a13fc53d403b867a26dc01d871f0e463dec39487430f7a290c42b40c5816601140618a050c8a2a0c2e7863f07660cf406289b7108e1ffc07687bc818b02cc06184e51505030e05980450c8a002413f85c101864e8c1b190730ffe0cf404b879d0766031429d8a60818b038c1258363051609fc9d188050e8e) (ReplayFast.packedGroup 6 0x355c0b58cc11e660ac41a7811107ee00a4015840d081e3cbc1ee8f2c805703ac64280a280533ccc20183011e6204d424284f9021500860b881690056355c7998035067a00a401083f9000601dc798403580ba00ae778833d004a00ac98f821b039e1eb49f4402b84de4f8483c4025817e009411f8cc0804b00ac158833d130238f4778834f00063cc40ba8d5702d604d47998dff104a1214377873d004a3cd2015cef1067a260471e80031e620d3c01581751e66355c242806480573bc419e89811c7a000c798834f067e05d406c8d5702d6031c799817d090a017a012c4d509e9006e156802a800700d410b85070292067418e919105860fdc26583df0076000c3a48afb017e009402a8b688007141c01a821702920c74161819d0356000c01d803107ee0f7c26581d32322141400d804300b205ac5b4808300f231f416c818e810734bc5ce819705b234a203cc48918ae380c16c8197151901661ef8301158a06bc02c8167069e02ca02cc48d0105010e10b93ec807700d410b83f707be05240d5831d0586067400191910a0e141402c865d15f61abc2cd89892356008405381ae806b141c01a84cb0086012c0d5804700f2044402489b9054e231c116803a80f3014c02489b906ba00ee01280bb083e40b401d40438996012c28385051f3a02a418a804300a606141b34043822205041228f330a42056427685ae806b06d403c82ed029200d41ae8043175e0c72021c1ab0a0e20540d94035835600d403c82ed01120bcc283850506d201241728815008e05c418083df0086021a044c5070e4201640248815035606ca03cc07901ae086c1464087958a021c5b4811a80f304440da850700f20c3c05f8049054e231c11680551e6901e608881b5006a052418e80890a0e14140d183f700f20f9c1ef8179060206cc172926702e2021c06441b582922e42064c1670191015602a841e804b009405f41b3808e0c3c14283e307be0c040d7c0bf158a23aa0d6c04d017d06961a783410255067610b8b4683370edc8c640d981b200c20c9c2e1069e01343ba819186a600c20c7cdc91ed2065c705418b801244ca0c4c00924f9061602d91ba8307069408a819c82ff044402bc00900ad05ee27691c882a30024413403382a201ba012c27f0049005e077865b0cba00240888361002e143c6a885110f0a03f200bc11106c2005c98c865d0cb6482c004805b062a00cc786819b1a1900ce18a8dac802f1fb4088865d0cb6482c1b08009006605fc00a817b007613f47078017032a3484219850a82ff0ec408c817b9b9a13f401d414180b64662088c009270100ce088865b0065044632e861f06c23c247f4835302da0c5432d865d051201aa019c04d006502c63d2871304fe165c2c783ef280e402c1669026812b05fc04a811114b605ec0a089f9016208bc48186948163044452d817f012a05ec268886310ce26ac23e8f9d0d2a193c280902b0ffe1ff4402879d0d8a1d1c3428f85275e1b547be860f01620f4c279820b034e116a0bfc131012905ee528811b012a13b4088806314b5050604a811114b60d3c1b18a56826318d408d41118012416c0298a57002a002404a862b0d2a196432e842d13f21674413920b131e2082077c00920b503861f9826c800f038c0708a7f164601bc31a80050222350c13f8a37017e04c458f9267035e038c0708a7f06862c8c0378005022218d46a18a3702622c7c7b8827f098e1fcc3898227280e02740779287084e49e4003842a8263038c0708a7f16460d0c13f846481df027403780e302622adc6ce8ac518f24e6c4768f710bb22c7a070c0e3069e03844f28353170200c2070c0e10fd63ec407792b914fd04465c0803a81df038c1a68b2304fe013423284a5163e07d415884e700dd03867ca80e2807b00f407f4087869217bc04182df158900d60ba817702d200d428390f5002a03bc1408505085605040d18baf099e0f9c0438ac50d2a416c01184fd0191021e043929517660a848ee85a30a72038201ac2810a0e14140bb842b006a2b1434a811b0c1e0d3c07540ef82ee05a40a0817b01de04420bec2a7066903be07784cf00ba0ce42d585b514a905ee28380348107020c0a240bb8266110201fc03f01750156280805480ef121400d400f801e01da064c00f01910566007839482af003c6144151801e233a0a3c00f0c41051600785468287003c44740a5801e029209fc00f0f7d04f600782668277003c1fe4139801e3e9a09bc00f175104ce00790e88263003c86b412f801e247a096c00f115104ae0078a068253003c51a4127801e28aa092c00f130d0486007897c823f003c53e4113801e2c72086c00f13e504260078af4820f003c5254101801e267207fc00f162103ee0078a9281ef003c59b40f5801e2c32079c00f148d03c60078b2c81db003c4cc40eb801e2b2a073c00f167103960078a8e81c7003c59240d5801e2c82069c00f166503460078922818b003c4fb40c3801e27ba059c00f158d028e0078ab48143003c50a409f801e271a04ac00f14b102160078ac28103003c4524073801e2bc2033c00f15a9019600789d280bf003c533405d801e2f32029c00921ed014632d80091de50136007809e8037003c00d4049801e017a01ec00f0232292a019c28700cd00b61a080308027003c009401d89821b0a009c24b013e))) (q (q (ReplayFast.packedGroup 6 0x3acc19b804d0036096c91e9239020a06e4038401b80ba1d240378eb3055e1332000c04d00ba1d24037831502d205ac5d6803700ba056c0af81a9008e032c6d68f0b1aa60104167807300fe07fc000850501be114c0298f0c800332e478580451e0200040608ef71fe20f441e18f0f1dfa14dc498837b003501ce65c93ed047e02fa038c0bf047639a2037c01700b9011e19e816500b900b656b91e3082d000e0018f9b0c3a189430b846f0e3605840ae83fb21461fb433d804d005a23740b4816d006201743e08b450619000e7cd861d01de189430b83fb214605c43f6871b0cf601341b4836703de00b41849293008e000a016c70d011d000e001850a802b13fc28081291f3a049a004c01700120054018802d0fb2069200ac06f002e00540bf800f002e00243ec8023025604a4093815509fa05440b68e0e80df003c315806f03460542037c8ff001d0056007806f1f3a0052037c0090e3605b4287406d89fa05542318649053204648e7872b05cd01a60aa811d026d01961a780a480c703749f64059869e15fa02ac1030061012e026807c808f011c22a800f009a012c2554047809a143c0a5839b042e036c05f8055008e0c5416280fd02de2162023c04d08ae1154023809101f90156007804d0a1e052c941839b042e115c0a8805505e6026c3ca80fd0866024c17284ba80ab0c5407e836706561bf2029c0bd0289013e026850e8087012413f84a5017e010c1ae82a723ea05b4027821b27ee190a027c579009e415c18282590c85013e181825916e9010e13f80bf0af244ec0248017094a0cf4778836f04b645cc3a187410e7e34346f9872d0d8a3dec0cc8195106e488c0628857020d007612e825b0872129c00e403f9d061a9201cc00f002a00e2013c24b004d00ee1a7903a807300244bb402d802e05fa012c00920a5008e0049118803b10f401c400f805a00745798017003a00b45798023001e299400480251ffa2b4c886804e804b0074012802d804613fc0164035880613bc031402b8ba2072c0704023801e00d4011801d15a600ac2498a64805700ac011801d001e0b2c00b89d113162bca011c023006b3e74015c01d00dd008e00e8a1f00460074012c18915e5008e00e8ad308d2003a00ec02300560074012861b005b01c4007402580460074012831f016a00b4015800f0c6a058c0b2833d0b964ecc90f83b10fd647d47bd902b12f50096011802b003a0094538864f016a003c31a860c805b00b4011802b0bc61e8c007402d804600ac00e800f0c6a02d48b091ca8047005c01680090316008c82d402d801e13b4004801d1a82005c53884fd1ed100ae00e8b0f001e00ac30d8b230c6a0d3c8cf8ac9005a033c2e889f51a822a4427685cb23361fcc18394410e26266c8f4809d048d00b6007802b16463504548834f000a0642015c7ed152200960cd800e803b3e7400e805316460014007834f006205ec3f584db152200941d8802d159200ac20f402d801e0d3c0bd87eb09b62a443fb87470f12307c8db835313e900ae00783070ba2064c067402580a600745918053003a003c1a7817b0fd6136c548800509da107c1ae8f32803b003c1a7902d003a00943fe86c5243d00967ce8068803b003c8168f9d069e18d41d882d1131629ec4f0835302ae00c2007c04d001e009400e83530e9202ea00ec0e5003a039c01580d525820cf4016401da1ee0072012c01d21ee003c08680250056035407391ef0ffa3e5c96280e501760d7479a400f806a003c0128f0d2562485418a91bb00b60d4c28780f904d1009601580d5004a13fc073402b9f3a0072012c053003b007401d80f301ea1404012401d8056039400e814d007e039c78191ee807f00ec0c480f280570074015816301a900ae01480f509fa00740a6803b01e61c84073864f27e61ff4817931507d602cc22983e90ef61e841ae874923fe14940b9810d0ba210ac08780f08053013405d401d807603cc00e80258312039a00ec0f50a021c6c06a80f50c9e00ec079801d005200941d0831b03b21a8c0158b82804b007407a803f0ffa40bc98a83eb004a00ae2cb80f5003a255402a8133005500fe8f580f4804b010c07a84630c9e12742508115022e00744aa803b01e604bc06880b308a6381c2238769007e00948ae9314804b04bc068859700da076c0d880ed0fc2009201fc3cf0c9e00fc892805900f61be42c790f28053035400e804301ea118c327812f01a2034c0a390770f9620043fe88030f6640bc37b931503060fac0598453005212743ea854b040a0f4c02c8e0520723804240807280b300fc892819e8053035400e80f501a641dc3fe902f262a0fac1f7846712aa193c02a80ed00521b1a02ac03b01e647d483580e4805303d41d1907710061bdc09780ed03ba077c01490130156069c0cf40298166114c07a8183007604bc06881a1005200fc1438de0803b010c07a84630c9e00ec079812f01a205540a9814f01ca47d407681330bc61a8c3638801100a07647fa8747145a065405584a120c20e841e2831b01a607741d281df0d7a0072021c0f50c9e1dfc3ff86a280770b8401d803501cd00ee07a91a100e500d600b8158805703b465d80f48053080c05c824d227100968fa80e480430094778802104361eb2010c021067a061c778803505924fa2010c021067a009401a8169042a) (ReplayFast.packedGroup 5 0x12ac0d5801b004204fc14f806302ee022a010c3530542018a00ec01d027e00a400e801b021200141a982a1237600c40ad802104fe20a405f8579019a037403181e105b500a600e801b021200140148353054246ec018815b004220a413f80bf007b0334031809a803b006c0848005003a00a4827841e803b006c084803d000a02ec13f80bf08a625dc00e8f2e807b010401e8003021203fc22f8033000e006c08480050176413c07d813902aa089c8358fa301621cda01ec041001a0424002803d0086482c6a884530a29010e2298dc0808300cc07f801b0212100c01482cb000e1ed470a878c8037006c02680488073000c003401b80360d3c026803a8037005c0848017000a006c01d40378fd61e243f9834f08f202c47c140258bd6009401c4029804604fc01180370bba04042ec80f7208e00a201bc023001a00a401b800301c603ec0848ebf0f1e0fac24c80f70a324b9201bc023027d00ce00181448053008c07f80fb001a000c07183eb03821e4c841906a8047008c00680030052002c0048033024201b40924033831200dc0018032806f000c0118069001a00a4005818900120a6403680370f26420c0328322806f00340368ebf00cd00a60c4824b06ca0442011c02300ae4dea006c029001a03ac00b8003012a028c00482e100a201b434a4029801a00a404a834f001e00dc0068103069e00ee0218030806f0d4c02a402980520034315834f044e2d8c3f58fb11f02000c55b40298262005c04a8d4300110036007811b001a176c31a80290e1e140434a8003001a16f41a7803b24ca2ac424c8a0e8053003431a8058801b00a4020809f0006028c01b800d014213fc84287fd1f2e4b1404a835d009a3cd2020c00d014200a48278003014613fc01b86a50ffa3e5c8358094801b003401bc5db001d003600180a309fe0b8434e8fbb0ffe050c00686950e5a000c0518651006e027c14890bd03b240d40428519109a046a01bc2e10d3a46ec08d82e100b618bc5db84bd009d0036170850100823eec3ff872d23da027c40186f70efe1ff408c86510d3a000c05184630652210c2508095006e46ec2cb859307de0fb40a6860503061f2c0d081a7001e0f14328812d0102046c241940105360a7436086bd001a1b94361875f015a09d435383a88083140434e858f0006028c19480950f7a00de17087ff0ffa1cb481791ed262a3dd404f401b869e0d2c062400180ba1d2418a8001003600dc9a7808d1b2648e201bc05d0e920c54000801b045a00dc1998b3100ba1d2418a8001009a048a01bc05d0e920c54000801b065e01aa00dc749030225fc057400180ba1d2418a806f0002)) (q (ReplayFast.packedGroup 4 0x4600285db027a2eda005c00906960cf413f80050bb6002c352803f10021e9480584430021004e0d18374802315748eb88710006158c06182a10a1a018c0d6400b8b8209fc4388003000a13fc4dc800b012e194432680150932044a005c0031372001427f88710aba475c2b181128013000c0268007832200ea001c003000a001c00584ff001200d4417805e801714a408f4009800a17042ed84ff00120d3c2994009800a002c2ed84ff007e421440087a52016110c4028747001a09fc1b78005000e09fc19e805d001200440268885017d0046026802701d100260d1882d236a00440048013013100460d180050d3a0d9c4bf8d0f27b201d2005c0050bb64214402874704fe0dd2004c82d0aba2394933802b0275001e2ed827f0d420d0475d4005800a005c00482e10222000c1b2824b000e0034011800b016e0062003c025000b001400d801d000a0d3c2de801f0d0e1fac003800305a5001e002834f0b7a007c34387eb0f121fcc00884030c6a000c00380370162353c0c688fe803f001400f84ed0071007e008800504fe0d3c53482270006001c0aa906b04a21cdc57487130ba2510a008c00504fe006c006801d000600141a785bd000e02dc1f5801f0d0e29a43fb84770d1a004200ec353009500160848005003a110c2888109000a) (q (ReplayFast.packedGroup 2 0x1a946a88e59100a1d1c009800b000210ea005c00910e2013405d8003000e0cf43a48d5104fe02fc2bc8003054200142ed869d001221c401986a510021e94805844304fe02fc066806301ba1eb40168061005e1034006400984fe002400584bd067a21c4001804d017602fc3a48579110a00441508b410079) (ReplayFast.packedGroup 1 0x7800104fe00142ed804d05fa200440287a50e8e402c00984430a290006004827f10e2000c00285db0d3a013405d80bf000e15e419e80330e92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30760 : (runProg 6 (evenMask 217) (s30760,get4 s30760 0) p30760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h28 h31 h32 h60 h64 h78 h86 h96 h103 h106 h110 h111 h112 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30760 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z973 4),Z5425,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1917 117),Z6456,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2917 57),Z7371,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z174 68),Z4413,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u22 Z1198 22),Z5572,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2147,(R (R Z6705 u64 64) u111 111),Z2147,Z2147⟩,⟨(R Z3179 u64 64),(R Z7586 u28 28),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z450,Z4674,Z450,Z450⟩,⟨Z1387,(R Z5803 u120 120),Z1387,Z1387⟩,⟨(R u15 Z2420 15),(R Z6979 u111 111),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3495,(R (R Z7722 u28 28) u64 64),Z3495,Z3495⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5286,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u65 Z1700 65),(R Z6100 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2718 u120 120) u124 124),Z7196,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4250,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5471 u106 106),Z1023,Z1023⟩,⟨(R Z1971 u110 110),(R (R Z6529 u28 28) u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2942 121),(R Z7430 u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z250 u14 14),Z4494,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1268 121),(R Z5671 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2215,(R Z6805 u64 64),Z2215,Z2215⟩,⟨(R (R Z3233 u31 31) u64 64),Z7644,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4714 u120 120),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1469 u31 31),(R Z5833 u120 120),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7035 u64 64) u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3564,(R Z7762 u64 64),Z3564,Z3564⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),Z5319,(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨Z1765,Z6178,Z1765,Z1765⟩,⟨(R u117 Z2740 117),(R (R Z7239 u28 28) u31 31),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4309,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u22 Z1093 22),(R Z5499 u120 120),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z6570 u31 31),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u121 Z2979 121),Z7466,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4570 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1317,(R Z5698 u120 120),Z1317,Z1317⟩,⟨(R u60 Z2250 60),(R (R Z6855 u31 31) u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3321,(R Z7666 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z583 68),Z5207,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u22 Z1502 22) 32),Z5962,(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨Z2613,Z7110,Z2613,Z2613⟩,⟨Z3615,(R Z7809 u111 111),Z3615,Z3615⟩⟩,⟨⟨(R u22 Z877 22),Z5357,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u4 Z1822 4),(R Z6258 u31 31),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 (R u22 Z2757 22) 53),(R Z7282 u64 64),(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4366,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1169,(R Z5545 u106 106),Z1169,Z1169⟩,⟨(R u57 Z2089 57),Z6646,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3040 121),(R Z7511 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4614,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R Z5767 u106 106),Z1341,Z1341⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6916 u64 64),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3376,(R Z7692 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z634 78),Z5252,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1594,Z6030,Z1594,Z1594⟩,⟨(R u60 Z2668 60),(R (R Z7167 u110 110) u111 111),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3671,(R (R Z7843 u110 110) u111 111),Z3671,Z3671⟩⟩,⟨⟨Z935,(R Z5393 u120 120),Z935,Z935⟩,⟨(R u68 Z1860 68),(R Z6338 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2819 53),Z7337,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4198,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),Z5430,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1935,Z6474,Z1935,Z1935⟩,⟨(R u57 Z2922 57),(R Z7387 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z186 1),Z4417,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5577 u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2154,(R Z6730 u64 64),Z2154,Z2154⟩,⟨Z3183,(R (R Z7602 u31 31) u111 111),Z3183,Z3183⟩⟩,⟨⟨Z464,(R Z4680 u120 120),Z464,Z464⟩,⟨Z1391,Z5809,Z1391,Z1391⟩,⟨(R u112 Z2500 112),(R (R Z6988 u28 28) u110 110),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3505,(R (R Z7728 u28 28) u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z706 15),Z5291,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1729,Z6118,Z1729,Z1729⟩,⟨(R u53 Z2724 53),(R Z7201 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4258,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R Z5477 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1975 u110 110),Z6538,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2946,(R (R Z7435 u28 28) u31 31),Z2946,Z2946⟩⟩,⟨⟨Z281,Z4507,Z281,Z281⟩,⟨(R u121 Z1276 121),(R Z5676 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2224,Z6823,Z2224,Z2224⟩,⟨Z3242,(R Z7648 u110 110),Z3242,Z3242⟩⟩,⟨⟨(R Z545 u79 79),(R Z4718 u120 120),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1473 u31 31),Z5855,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2576,(R Z7052 u64 64),Z2576,Z2576⟩,⟨Z3572,(R (R Z7767 u64 64) u111 111),Z3572,Z3572⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z5326,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R Z1788 u39 39),Z6202,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2744 117),(R (R Z7244 u28 28) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4314,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u22 Z1101 22),(R Z5505 u120 120),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R (R Z2052 u39 39) u48 48),Z6602,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7477,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4576 u106 106) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1328,(R Z5704 u120 120),Z1328,Z1328⟩,⟨(R Z2264 u48 48),(R Z6873 u64 64),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3337,(R Z7677 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z590 68),(R Z5218 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u22 Z1509 22),Z5978,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2635,(R (R Z7119 u28 28) u31 31),Z2635,Z2635⟩,⟨Z3620,(R (R Z7814 u64 64) u110 110),Z3620,Z3620⟩⟩,⟨⟨Z892,Z5362,Z892,Z892⟩,⟨(R u4 Z1831 4),Z6286,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2761 53),(R (R Z7289 u64 64) u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4376,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1178,(R Z5550 u106 106),Z1178,Z1178⟩,⟨(R u121 Z2121 121),Z6666,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z7521 u28 28) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4620,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5778 u106 106),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2347 u111 111),(R Z6931 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3413,(R (R Z7700 u28 28) u31 31),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z679 78),(R Z5268 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6046,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u60 Z2677 60),Z7173,(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3689,(R (R (R Z7850 u64 64) u110 110) u111 111),Z3689,Z3689⟩⟩,⟨⟨Z942,(R Z5404 u120 120),Z942,Z942⟩,⟨Z1871,Z6370,Z1871,Z1871⟩,⟨(R u117 Z2845 117),Z7341,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4230,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),Z5448,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1945,(R Z6482 u111 111),Z1945,Z1945⟩,⟨(R u121 Z2930 121),(R Z7397 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4475 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1239 57),(R Z5583 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z6740,Z2189,Z2189⟩,⟨Z3202,(R (R Z7634 u28 28) u31 31),Z3202,Z3202⟩⟩,⟨⟨(R Z490 u106 106),Z4690,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1423,Z5816,Z1423,Z1423⟩,⟨(R u112 (R (R Z2504 u110 110) u111 111) 112),(R Z7000 u64 64),(R u112 (R (R Z2504 u110 110) u111 111) 112),(R u112 (R (R Z2504 u110 110) u111 111) 112)⟩,⟨Z3530,(R (R Z7738 u31 31) u111 111),Z3530,Z3530⟩⟩,⟨⟨(R u15 Z712 15),Z5302,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1738,Z6142,Z1738,Z1738⟩,⟨(R u53 Z2729 53),Z7228,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4282,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),Z5483,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2009 103),Z6549,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R (R Z7443 u28 28) u64 64),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R Z328 u79 79),Z4511,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1288,Z5682,Z1288,Z1288⟩,⟨(R Z2236 u111 111),Z6827,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3259,(R Z7655 u31 31),Z3259,Z3259⟩⟩,⟨⟨(R u4 Z555 4),Z4730,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1487,Z5862,Z1487,Z1487⟩,⟨Z2598,Z7070,Z2598,Z2598⟩,⟨Z3589,(R (R Z7790 u31 31) u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z825 1),Z5332,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u103 Z1797 103),(R Z6218 u110 110),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 Z2749 117),(R Z7256 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4330 u106 106),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1153 u31 31),Z5524,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2056 u48 48),(R Z6618 u111 111),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3012 57),(R (R Z7485 u64 64) u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4588 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1332,(R Z5756 u106 106),Z1332,Z1332⟩,⟨Z2295,(R Z6900 u64 64),Z2295,Z2295⟩,⟨Z3352,(R (R Z7682 u110 110) u111 111),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z613 15),Z5227,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u22 Z1518 22),Z5998,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2649,(R (R Z7125 u28 28) u111 111),Z2649,Z2649⟩,⟨Z3637,(R (R Z7827 u110 110) u111 111),Z3637,Z3637⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z5378 u106 106) u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1837 4),Z6309,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2785 117),Z7295,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4388,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 (R u22 Z1184 22) 32),(R Z5555 u120 120),(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨(R u121 Z2128 121),Z6682,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7543 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4631,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,(R (R Z5784 u106 106) u120 120),Z1373,Z1373⟩,⟨Z2365,(R Z6942 u110 110),Z2365,Z2365⟩,⟨Z3422,(R (R (R Z7704 u28 28) u31 31) u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z5273 u106 106) u120 120),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z6070,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64)⟩,⟨(R u60 Z2683 60),Z7182,(R u60 Z2683 60),(R u60 Z2683 60)⟩,Z3696⟩,⟨⟨Z956,Z5411,Z956,Z956⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6402,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2865,(R (R Z7350 u28 28) u111 111),Z2865,Z2865⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4240 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R Z5465 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1962,(R Z6493 u28 28),Z1962,Z1962⟩,⟨(R u121 Z2934 121),(R Z7425 u31 31),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4484,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1248 57),(R Z5666 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,(R Z6792 u64 64),Z2198,Z2198⟩,⟨(R Z3208 u110 110),(R (R Z7640 u28 28) u111 111),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u15 Z512 15),Z4705,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1444 u124 124),Z5827,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7026 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3538,(R Z7753 u64 64),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z720 15),(R Z5308 u120 120),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1761,(R Z6158 u111 111),Z1761,Z1761⟩,⟨(R u53 Z2736 53),(R Z7234 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3747⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4298 u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u22 Z1082 22),Z5494,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z6558 u111 111),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u57 Z2954 57),(R (R Z7458 u31 31) u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4558 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1311 u28 28),Z5693,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R Z2240 u111 111),(R (R Z6838 u28 28) u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u112 Z3293 112),Z7661,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u68 Z574 68),(R Z5198 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1498,(R Z5871 u120 120),Z1498,Z1498⟩,⟨Z2607,(R Z7084 u28 28),Z2607,Z2607⟩,⟨Z3595,Z7801,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z845 65),Z5338,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,Z6245,Z1805,Z1805⟩,⟨Z2753,Z7270,Z2753,Z2753⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4354 u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1161,Z5530,Z1161,Z1161⟩,⟨(R u112 Z2067 112),Z6630,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z3036 121),Z7502,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4598,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1337,(R Z5762 u106 106),Z1337,Z1337⟩,⟨Z2316,(R Z6906 u28 28),Z2316,Z2316⟩,⟨Z3359,(R (R Z7686 u64 64) u111 111),Z3359,Z3359⟩⟩,⟨⟨Z619,Z5233,Z619,Z619⟩,⟨(R u78 Z1545 78),(R Z6014 u110 110),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2663,(R Z7149 u111 111),Z2663,Z2663⟩,⟨Z3645,(R (R Z7837 u110 110) u111 111),Z3645,Z3645⟩⟩,⟨⟨Z917,(R Z5386 u120 120),Z917,Z917⟩,⟨(R u68 Z1853 68),Z6322,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2807 53),(R Z7306 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4400,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 (R u22 Z1193 22) 32),Z5561,(R u32 (R u22 Z1193 22) 32),(R u32 (R u22 Z1193 22) 32)⟩,⟨Z2140,(R (R Z6697 u64 64) u110 110),Z2140,Z2140⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7568,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4642,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1377,(R Z5792 u120 120),Z1377,Z1377⟩,⟨(R (R Z2374 u14 14) u48 48),(R Z6970 u64 64),(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3467,(R Z7713 u28 28),Z3467,Z3467⟩⟩,⟨⟨(R u78 Z692 78),Z5279,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u1 Z1663 1),(R Z6086 u110 110),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2714 u120 120) u124 124),Z7190,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3713⟩,⟨⟨Z966,Z5419,Z966,Z966⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6434 u110 110),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R Z2883 u64 64),(R Z7362 u31 31),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3885,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z976 4),Z5426,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1924,Z6462,Z1924,Z1924⟩,⟨(R u57 Z2918 57),(R Z7376 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z176 1),Z4414,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1202 32),(R Z5573 u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2148,(R (R Z6706 u64 64) u111 111),Z2148,Z2148⟩,⟨(R Z3180 u64 64),(R (R Z7587 u28 28) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z456,Z4676,Z456,Z456⟩,⟨Z1388,Z5805,Z1388,Z1388⟩,⟨(R u112 Z2497 112),(R Z6981 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3498,(R (R Z7723 u28 28) u110 110),Z3498,Z3498⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5287,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1712,Z6102,Z1712,Z1712⟩,⟨(R u53 Z2721 53),(R Z7198 u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4251,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 (R u22 Z1027 22) 53),(R Z5472 u106 106),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨(R Z1972 u110 110),(R (R Z6531 u28 28) u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2943 121),(R Z7431 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4500 u120 120),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1270 121),Z5672,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,(R Z6818 u28 28),Z2217,Z2217⟩,⟨(R (R Z3234 u31 31) u64 64),Z7645,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4715 u120 120),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1470 u31 31),(R Z5834 u120 120),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7036 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3566,(R (R Z7763 u110 110) u111 111),Z3566,Z3566⟩⟩,⟨⟨Z758,Z5321,Z758,Z758⟩,⟨Z1773,Z6186,Z1773,Z1773⟩,⟨(R u117 Z2741 117),(R Z7240 u28 28),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4310,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u22 Z1098 22),Z5501,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2030,(R Z6578 u31 31),Z2030,Z2030⟩,⟨(R u121 Z2981 121),Z7472,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4572 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1325,Z5700,Z1325,Z1325⟩,⟨(R u60 Z2252 60),(R Z6860 u111 111),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3327,Z7668,Z3327,Z3327⟩⟩,⟨⟨(R u68 Z586 68),Z5208,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1504 32),Z5966,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2622,(R Z7114 u110 110),Z2622,Z2622⟩,⟨Z3616,Z7810,Z3616,Z3616⟩⟩,⟨⟨Z879,Z5358,Z879,Z879⟩,⟨(R u4 Z1825 4),Z6262,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2758 53),(R Z7283 u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4373,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1172,(R Z5546 u106 106),Z1172,Z1172⟩,⟨(R u57 Z2095 57),Z6654,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3041 121),(R Z7512 u28 28),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4616,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1355,(R Z5774 u106 106),Z1355,Z1355⟩,⟨(R (R Z2344 u110 110) u111 111),Z6917,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3380,(R (R Z7693 u28 28) u110 110),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z635 78),(R Z5254 u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1597,Z6034,Z1597,Z1597⟩,⟨(R u60 Z2671 60),(R (R Z7169 u64 64) u110 110),(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3674,(R (R Z7845 u64 64) u110 110),Z3674,Z3674⟩⟩,⟨⟨Z938,Z5395,Z938,Z938⟩,⟨(R u68 Z1862 68),Z6342,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2821 53),Z7338,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4200,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z989 4),(R Z5444 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1937,(R Z6477 u110 110),Z1937,Z1937⟩,⟨(R u57 Z2927 57),(R (R Z7394 u64 64) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4418,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5579,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2157,Z6734,Z2157,Z2157⟩,⟨Z3195,(R (R Z7631 u64 64) u111 111),Z3195,Z3195⟩⟩,⟨⟨(R Z466 u14 14),Z4685,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1392,Z5810,Z1392,Z1392⟩,⟨(R u112 (R (R Z2501 u110 110) u111 111) 112),(R (R Z6989 u28 28) u111 111),(R u112 (R (R Z2501 u110 110) u111 111) 112),(R u112 (R (R Z2501 u110 110) u111 111) 112)⟩,⟨Z3506,(R (R (R Z7729 u28 28) u64 64) u110 110),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z707 15),Z5298,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1734,Z6122,Z1734,Z1734⟩,⟨(R u53 Z2725 53),Z7220,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4266,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),Z5479,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1976 u110 110),Z6541,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7436 u28 28),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u15 Z289 15),Z4508,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u121 Z1277 121),Z5678,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2225,Z6824,Z2225,Z2225⟩,⟨Z3244,(R Z7649 u111 111),Z3244,Z3244⟩⟩,⟨⟨Z546,(R Z4719 u120 120),Z546,Z546⟩,⟨Z1476,Z5856,Z1476,Z1476⟩,⟨Z2581,Z7056,Z2581,Z2581⟩,⟨Z3574,(R Z7768 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z5328,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1789,Z6206,Z1789,Z1789⟩,⟨(R u117 Z2745 117),(R (R Z7245 u28 28) u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4316,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,Z5508,Z1129,Z1129⟩,⟨(R Z2053 u39 39),Z6606,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z7478 u64 64),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4582 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1329,Z5707,Z1329,Z1329⟩,⟨(R u112 Z2273 112),(R (R Z6878 u110 110) u111 111),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3339,(R Z7678 u110 110),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z592 68),Z5223,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R u22 Z1511 22) 32),Z5982,(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,⟨Z2639,(R Z7120 u28 28),Z2639,Z2639⟩,⟨Z3632,(R (R Z7816 u64 64) u111 111),Z3632,Z3632⟩⟩,⟨⟨Z899,(R Z5373 u106 106),Z899,Z899⟩,⟨(R u4 Z1833 4),Z6294,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 (R u22 Z2762 22) 53),(R Z7290 u111 111),(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4382 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1179,Z5551,Z1179,Z1179⟩,⟨(R u121 Z2123 121),(R Z6670 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7528 u111 111),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4626,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1367 u31 31),(R (R Z5779 u106 106) u120 120),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2353,Z6934,Z2353,Z2353⟩,⟨Z3415,(R (R (R Z7701 u28 28) u31 31) u110 110),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z680 78),(R Z5269 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1604 u79 79) u96 96),Z6054,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2679,Z7176,Z2679,Z2679⟩,⟨Z3690,(R (R Z7851 u64 64) u110 110),Z3690,Z3690⟩⟩,⟨⟨Z950,Z5407,Z950,Z950⟩,⟨(R u53 Z1879 53),Z6374,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7342 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4237 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),(R Z5450 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1949,Z6486,Z1949,Z1949⟩,⟨(R u121 Z2931 121),Z7403,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4476 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1242 57),Z5586,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2193,(R Z6745 u111 111),Z2193,Z2193⟩,⟨(R Z3205 u110 110),(R Z7635 u28 28),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z493,Z4692,Z493,Z493⟩,⟨(R Z1441 u96 96),Z5823,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R (R Z7008 u31 31) u64 64),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3531,(R (R Z7740 u31 31) u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z714 15),(R Z5303 u120 120),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1744,Z6146,Z1744,Z1744⟩,⟨(R u53 Z2731 53),(R Z7229 u31 31),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4289,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5484 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2010 103),Z6550,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2951 57),(R Z7450 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z334,Z4512,Z334,Z334⟩,⟨Z1296,(R Z5683 u120 120),Z1296,Z1296⟩,⟨(R Z2237 u111 111),(R Z6828 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3260 u111 111),(R (R Z7656 u31 31) u110 110),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u4 Z557 4),Z4731,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1495,(R Z5864 u120 120),Z1495,Z1495⟩,⟨Z2600,Z7076,Z2600,Z2600⟩,⟨Z3591,(R (R (R Z7793 u31 31) u64 64) u110 110),Z3591,Z3591⟩⟩,⟨⟨Z833,Z5334,Z833,Z833⟩,⟨Z1799,(R Z6222 u111 111),Z1799,Z1799⟩,⟨(R u117 Z2750 117),(R (R Z7262 u31 31) u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4332 u106 106),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1157,Z5526,Z1157,Z1157⟩,⟨(R u112 (R u103 Z2058 103) 112),Z6622,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R u57 Z3013 57),(R Z7486 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4590,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1334,(R (R Z5757 u106 106) u120 120),Z1334,Z1334⟩,⟨Z2297,Z6901,Z2297,Z2297⟩,⟨Z3353,(R Z7683 u110 110),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z614 15),Z5229,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u78 Z1532 78),Z6002,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2659,(R (R Z7127 u28 28) u64 64),Z2659,Z2659⟩,⟨Z3641,(R (R Z7829 u64 64) u110 110),Z3641,Z3641⟩⟩,⟨⟨Z914,(R Z5380 u106 106),Z914,Z914⟩,⟨(R u4 Z1838 4),Z6310,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2787 117),(R Z7296 u28 28),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4390,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u22 Z1186 22),Z5557,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R Z2131 u106 106),(R Z6686 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7544,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4633 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1374,(R (R Z5785 u106 106) u120 120),Z1374,Z1374⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z6943 u111 111),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3424,(R Z7707 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z686 78),(R Z5275 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z6074,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u60 Z2684 60),(R Z7185 u111 111),(R u60 Z2684 60),(R u60 Z2684 60)⟩,Z3708⟩,⟨⟨Z958,(R Z5413 u120 120),Z958,Z958⟩,⟨(R u117 Z1903 117),Z6409,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2878,(R (R Z7352 u28 28) u64 64),Z2878,Z2878⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4246,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R Z5467 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1963,(R Z6502 u28 28),Z1963,Z1963⟩,⟨(R u121 Z2936 121),Z7426,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4489,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1250 57),(R Z5667 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2207,(R Z6795 u28 28),Z2207,Z2207⟩,⟨(R Z3209 u110 110),(R Z7641 u28 28),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z517,Z4706,Z517,Z517⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5828 u120 120),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7030 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3540,(R Z7755 u110 110),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z723 15),(R Z5309 u120 120),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1762 u106 106),Z6162,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2737 117),(R Z7235 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3749⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4300 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u22 Z1087 22),(R Z5495 u120 120),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u103 Z2026 103),Z6561,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z2955 57),(R Z7459 u31 31),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4560 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1313,(R Z5694 u120 120),Z1313,Z1313⟩,⟨(R Z2241 u111 111),(R Z6845 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7662,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z577 68),Z5202,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1499,Z5914,Z1499,Z1499⟩,⟨Z2608,(R Z7107 u28 28),Z2608,Z2608⟩,⟨Z3596,(R Z7802 u64 64),Z3596,Z3596⟩⟩,⟨⟨Z859,Z5339,Z859,Z859⟩,⟨(R u103 Z1808 103),Z6246,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2754 53),(R Z7271 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4356 u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1163,Z5531,Z1163,Z1163⟩,⟨(R u112 Z2071 112),Z6634,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z3037 121),Z7504,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4599,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1338,(R Z5763 u106 106),Z1338,Z1338⟩,⟨Z2318,Z6907,Z2318,Z2318⟩,⟨Z3372,(R Z7687 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z631 78),Z5234,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6018 u111 111),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2665,(R Z7151 u64 64),Z2665,Z2665⟩,⟨Z3647,(R (R Z7839 u64 64) u110 110),Z3647,Z3647⟩⟩,⟨⟨Z918,Z5388,Z918,Z918⟩,⟨(R u68 Z1854 68),Z6326,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2808 53),(R Z7332 u28 28),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4405 u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u22 Z1195 22),(R Z5562 u120 120),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2141,(R (R Z6698 u64 64) u110 110),Z2141,Z2141⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7577 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4644,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,Z5794,Z1379,Z1379⟩,⟨Z2413,(R Z6971 u28 28),Z2413,Z2413⟩,⟨Z3477,(R (R Z7715 u28 28) u111 111),Z3477,Z3477⟩⟩,⟨⟨(R u78 Z695 78),(R Z5281 u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1689 65),(R Z6090 u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2715 u120 120),(R Z7191 u28 28),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3716⟩,⟨⟨Z967,(R Z5421 u106 106),Z967,Z967⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6442,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R Z2885 u64 64),(R (R Z7366 u31 31) u110 110),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3886,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),(R Z5427 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1926,Z6466,Z1926,Z1926⟩,⟨(R u57 Z2920 57),Z7377,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z180 1),Z4415,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5575,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2149,(R (R Z6708 u64 64) u111 111),Z2149,Z2149⟩,⟨(R Z3181 u64 64),(R Z7596 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4677 u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1389,Z5806,Z1389,Z1389⟩,⟨(R u112 Z2498 112),(R (R Z6983 u28 28) u31 31),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3500,(R (R Z7724 u28 28) u111 111),Z3500,Z3500⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5288 u120 120),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1720,Z6110,Z1720,Z1720⟩,⟨(R u53 Z2722 53),(R Z7199 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4252,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 (R u22 Z1030 22) 53),Z5473,(R u53 (R u22 Z1030 22) 53),(R u53 (R u22 Z1030 22) 53)⟩,⟨Z1973,(R Z6533 u31 31),Z1973,Z1973⟩,⟨(R u121 Z2944 121),Z7432,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z269 78),Z4505,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1271 121),Z5674,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,Z6819,Z2219,Z2219⟩,⟨(R (R Z3235 u31 31) u64 64),Z7646,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z543,(R Z4716 u120 120),Z543,Z543⟩,⟨(R Z1471 u31 31),Z5837,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7041,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3568,(R Z7764 u110 110),Z3568,Z3568⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5323 u120 120),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1779,Z6193,Z1779,Z1779⟩,⟨(R u117 Z2742 117),(R Z7241 u28 28),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4311,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u22 Z1099 22),Z5502,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2046,(R (R Z6585 u31 31) u110 110),Z2046,Z2046⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z7475 u110 110),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4573 u106 106) u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1326,Z5701,Z1326,Z1326⟩,⟨(R u60 Z2256 60),(R Z6862 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3331,(R Z7672 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z587 68),(R Z5212 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u22 Z1505 22),Z5970,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2623,(R Z7117 u64 64),Z2623,Z2623⟩,⟨Z3617,(R Z7811 u64 64),Z3617,Z3617⟩⟩,⟨⟨(R u22 Z882 22),(R Z5359 u120 120),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u4 Z1827 4),Z6270,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2759 53),(R Z7286 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4374,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1175,(R (R Z5547 u106 106) u120 120),Z1175,Z1175⟩,⟨(R u57 Z2099 57),(R Z6658 u110 110),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u60 Z3060 60),(R Z7514 u28 28),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u1 Z396 1),Z4618,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5775 u106 106) u120 120),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6921 u28 28),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3385,(R Z7695 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z644,Z5256,Z644,Z644⟩,⟨(R (R Z1600 u79 79) u96 96),Z6038,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u60 Z2674 60),(R (R Z7171 u64 64) u111 111),(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3675,(R (R Z7847 u64 64) u111 111),Z3675,Z3675⟩⟩,⟨⟨Z940,Z5396,Z940,Z940⟩,⟨(R u68 Z1863 68),Z6350,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2843 117),(R Z7339 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4214 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),Z5445,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1939,(R Z6478 u110 110),Z1939,Z1939⟩,⟨(R u57 Z2928 57),(R Z7395 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4419,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z5580,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2160,Z6736,Z2160,Z2160⟩,⟨Z3197,(R Z7632 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u78 Z472 78),Z4686,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1393,(R Z5812 u120 120),Z1393,Z1393⟩,⟨(R u112 (R (R Z2502 u110 110) u111 111) 112),(R (R Z6991 u28 28) u64 64),(R u112 (R (R Z2502 u110 110) u111 111) 112),(R u112 (R (R Z2502 u110 110) u111 111) 112)⟩,⟨Z3527,(R (R (R Z7731 u28 28) u64 64) u111 111),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z709 15),(R Z5299 u120 120),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1735,Z6129,Z1735,Z1735⟩,⟨(R u53 Z2726 53),(R Z7223 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3737⟩⟩,⟨⟨⟨Z35,(R Z4274 u106 106),Z35,Z35⟩,⟨(R u117 Z1064 117),Z5480,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2004 103),Z6542,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R (R Z7441 u28 28) u111 111),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R Z304 u39 39),Z4509,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 Z1279 121),Z5679,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,(R Z6825 u110 110),Z2230,Z2230⟩,⟨Z3246,Z7650,Z3246,Z3246⟩⟩,⟨⟨(R u4 Z548 4),(R Z4720 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1481,(R Z5858 u120 120),Z1481,Z1481⟩,⟨Z2582,(R Z7059 u31 31),Z2582,Z2582⟩,⟨Z3575,(R (R Z7775 u31 31) u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z814 1),(R Z5330 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u39 39),Z6210,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2747 117),(R (R Z7247 u28 28) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4322,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,(R Z5522 u106 106),Z1135,Z1135⟩,⟨(R (R Z2054 u39 39) u48 48),Z6610,(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,⟨(R u57 Z3010 57),(R (R Z7483 u110 110) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4584 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1330,(R Z5753 u106 106),Z1330,Z1330⟩,⟨(R u112 Z2275 112),(R (R Z6880 u64 64) u110 110),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3341,(R Z7679 u111 111),Z3341,Z3341⟩⟩,⟨⟨Z599,(R Z5225 u106 106),Z599,Z599⟩,⟨(R u32 Z1513 32),(R Z5985 u28 28),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2647,(R Z7123 u28 28),Z2647,Z2647⟩,⟨Z3633,(R Z7817 u64 64),Z3633,Z3633⟩⟩,⟨⟨Z905,(R Z5374 u106 106),Z905,Z905⟩,⟨(R u4 Z1834 4),Z6298,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 (R u22 Z2763 22) 53),(R (R Z7291 u64 64) u111 111),(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4384 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1181,Z5553,Z1181,Z1181⟩,⟨(R u121 Z2125 121),(R Z6674 u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7530 u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4628,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1368,(R Z5781 u106 106),Z1368,Z1368⟩,⟨Z2354,(R Z6935 u28 28),Z2354,Z2354⟩,⟨Z3417,(R (R (R Z7702 u28 28) u31 31) u111 111),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z681 78),(R Z5271 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1620 32),Z6061,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u60 Z2680 60),(R Z7177 u28 28),(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3691,(R (R Z7852 u64 64) u111 111),Z3691,Z3691⟩⟩,⟨⟨Z952,(R Z5408 u120 120),Z952,Z952⟩,⟨(R u53 Z1888 53),Z6382,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2847 117),(R (R Z7344 u28 28) u31 31),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4238 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),Z5452,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1954,(R Z6490 u64 64),Z1954,Z1954⟩,⟨(R u121 Z2932 121),(R Z7423 u28 28),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4478,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1244 57),(R Z5663 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2194,(R Z6763 u64 64),Z2194,Z2194⟩,⟨Z3206,(R Z7638 u28 28),Z3206,Z3206⟩⟩,⟨⟨(R u15 Z500 15),(R Z4696 u120 120),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5824 u120 120),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u112 (R Z2506 u110 110) 112),(R Z7015 u64 64),(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3534,(R Z7744 u110 110),Z3534,Z3534⟩⟩,⟨⟨(R u15 Z716 15),Z5305,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1750,Z6150,Z1750,Z1750⟩,⟨(R u53 Z2732 53),Z7230,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3743⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4290,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u22 Z1077 22),Z5486,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u103 Z2016 103),(R Z6553 u110 110),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u57 Z2952 57),(R Z7452 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4554 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1305,Z5685,Z1305,Z1305⟩,⟨(R Z2238 u111 111),(R Z6831 u28 28),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3261 u111 111),(R (R Z7657 u31 31) u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u4 Z561 4),Z5194,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1496,(R Z5865 u120 120),Z1496,Z1496⟩,⟨Z2601,Z7080,Z2601,Z2601⟩,⟨Z3593,(R (R (R Z7795 u31 31) u64 64) u111 111),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z840 65),Z5335,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1802 103),Z6226,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2751 117),(R (R Z7264 u31 31) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3797⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4334,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1158,Z5527,Z1158,Z1158⟩,⟨(R u112 (R u103 Z2061 103) 112),(R Z6626 u64 64),(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R u57 Z3014 57),(R (R Z7487 u64 64) u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4591,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1335,(R Z5759 u106 106),Z1335,Z1335⟩,⟨Z2299,Z6902,Z2299,Z2299⟩,⟨Z3355,(R (R Z7684 u64 64) u110 110),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z615 15),Z5230,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1533,Z6006,Z1533,Z1533⟩,⟨Z2660,(R Z7136 u64 64),Z2660,Z2660⟩,⟨Z3642,(R (R Z7831 u64 64) u111 111),Z3642,Z3642⟩⟩,⟨⟨(R Z915 u86 86),(R Z5381 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1848 68),(R Z6314 u31 31),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z7298 u31 31),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4392,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1189,Z5558,Z1189,Z1189⟩,⟨Z2137,(R (R Z6690 u110 110) u111 111),Z2137,Z2137⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7561 u110 110) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4634 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,(R Z5788 u106 106),Z1375,Z1375⟩,⟨(R (R Z2371 u14 14) u48 48),(R Z6945 u64 64),(R (R Z2371 u14 14) u48 48),(R (R Z2371 u14 14) u48 48)⟩,⟨Z3427,(R (R Z7708 u28 28) u110 110),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z689 78),(R Z5276 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z6078,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64)⟩,⟨Z2689,Z7186,Z2689,Z2689⟩,Z3710⟩,⟨⟨Z961,(R Z5414 u120 120),Z961,Z961⟩,⟨(R u117 Z1905 117),Z6418,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2880 u64 64),(R Z7353 u31 31),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4248,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),(R Z5468 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1966,(R (R Z6517 u28 28) u110 110),Z1966,Z1966⟩,⟨(R u121 Z2937 121),Z7428,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z228,Z4490,Z228,Z228⟩,⟨(R u57 Z1251 57),(R (R Z5668 u106 106) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2210,Z6798,Z2210,Z2210⟩,⟨Z3211,(R (R Z7642 u28 28) u64 64),Z3211,Z3211⟩⟩,⟨⟨Z529,Z4707,Z529,Z529⟩,⟨(R (R Z1446 u96 96) u124 124),Z5830,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7031 u110 110) u111 111),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3543,Z7757,Z3543,Z3543⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),Z5312,(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R Z1763 u106 106),(R Z6168 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2738 117),Z7236,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4306,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u22 Z1088 22),Z5497,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z6565 u64 64),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u57 Z2956 57),(R (R Z7460 u31 31) u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4566 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1314 u28 28),Z5696,(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2242,Z6846,Z2242,Z2242⟩,⟨Z3317,(R Z7663 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z580 68),(R Z5204 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1500,Z5954,Z1500,Z1500⟩,⟨Z2610,Z7108,Z2610,Z2610⟩,⟨Z3613,(R Z7805 u111 111),Z3613,Z3613⟩⟩,⟨⟨Z864,(R Z5353 u106 106),Z864,Z864⟩,⟨Z1815,Z6253,Z1815,Z1815⟩,⟨(R u53 Z2755 53),(R Z7277 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4362,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1164,(R Z5542 u106 106),Z1164,Z1164⟩,⟨Z2083,(R Z6638 u110 110),Z2083,Z2083⟩,⟨(R u121 Z3038 121),(R Z7508 u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z387,Z4604,Z387,Z387⟩,⟨Z1339,(R (R Z5764 u106 106) u120 120),Z1339,Z1339⟩,⟨Z2320,(R Z6913 u110 110),Z2320,Z2320⟩,⟨Z3373,(R (R Z7688 u28 28) u31 31),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z632 78),(R Z5248 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1590,Z6022,Z1590,Z1590⟩,⟨Z2666,(R Z7162 u64 64),Z2666,Z2666⟩,⟨Z3649,(R (R Z7841 u64 64) u111 111),Z3649,Z3649⟩⟩,⟨⟨Z924,Z5389,Z924,Z924⟩,⟨(R u68 Z1857 68),Z6330,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2810 53),Z7333,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4406 u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 (R u22 Z1196 22) 32),Z5564,(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩,⟨Z2143,(R (R Z6700 u64 64) u110 110),Z2143,Z2143⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7579 u28 28) u31 31),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z436,Z4646,Z436,Z436⟩,⟨Z1381,Z5795,Z1381,Z1381⟩,⟨(R u15 Z2414 15),Z6972,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3488,(R (R Z7717 u28 28) u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z699 78),Z5283,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1692 65),Z6094,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2716 u124 124),Z7192,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3718⟩,⟨⟨Z968,Z5422,Z968,Z968⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6453,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u57 Z2914 57),(R (R Z7367 u31 31) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4190,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),Z5429,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1928,Z6470,Z1928,Z1928⟩,⟨(R u57 Z2921 57),(R Z7385 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z182 1),Z4416,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),Z5576,(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2151,(R Z6710 u64 64),Z2151,Z2151⟩,⟨(R Z3182 u64 64),(R (R Z7601 u31 31) u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4679 u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1390,(R Z5807 u120 120),Z1390,Z1390⟩,⟨(R u112 Z2499 112),(R Z6984 u28 28),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3501,(R (R (R Z7727 u28 28) u110 110) u111 111),Z3501,Z3501⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5290,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1726,Z6114,Z1726,Z1726⟩,⟨(R u53 Z2723 53),Z7200,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4254,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 (R u22 Z1032 22) 53),Z5475,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨(R Z1974 u110 110),Z6537,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2945 121),(R Z7433 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z277 u86 86),Z4506,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 Z1274 121),Z5675,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2223,Z6821,Z2223,Z2223⟩,⟨(R Z3237 u31 31),Z7647,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4717 u120 120),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1472,(R Z5853 u120 120),Z1472,Z1472⟩,⟨Z2560,Z7048,Z2560,Z2560⟩,⟨Z3570,(R (R Z7765 u64 64) u110 110),Z3570,Z3570⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5325,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1787 u39 39),Z6194,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2743 117),(R Z7243 u28 28),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4312,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u22 Z1100 22),(R Z5504 u120 120),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R (R Z2051 u39 39) u48 48),(R (R Z6590 u31 31) u111 111),(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z7476 u111 111),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4574 u106 106) u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1327,(R Z5703 u120 120),Z1327,Z1327⟩,⟨(R u60 Z2258 60),(R Z6871 u111 111),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3335,(R Z7674 u110 110),Z3335,Z3335⟩⟩,⟨⟨(R u68 Z589 68),Z5214,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1507,Z5974,Z1507,Z1507⟩,⟨Z2634,(R Z7118 u28 28),Z2634,Z2634⟩,⟨Z3619,(R (R Z7812 u110 110) u111 111),Z3619,Z3619⟩⟩,⟨⟨Z888,Z5361,Z888,Z888⟩,⟨(R u4 Z1828 4),Z6274,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 (R u22 Z2760 22) 53),(R (R Z7287 u110 110) u111 111),(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4375,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1177,(R Z5549 u106 106),Z1177,Z1177⟩,⟨(R u57 Z2100 57),(R Z6662 u111 111),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7518 u28 28) u110 110),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4619,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5777 u106 106),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2346 u110 110),(R Z6929 u111 111),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3412,(R (R Z7696 u28 28) u64 64),Z3412,Z3412⟩⟩,⟨⟨(R Z651 u79 79),Z5257,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6042,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u60 Z2675 60),(R Z7172 u64 64),(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3677,(R (R Z7849 u110 110) u111 111),Z3677,Z3677⟩⟩,⟨⟨Z941,Z5403,Z941,Z941⟩,⟨(R u68 Z1864 68),Z6361,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7340 u111 111),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4216 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),Z5446,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1942,(R Z6481 u111 111),Z1942,Z1942⟩,⟨(R u57 Z2929 57),(R (R Z7396 u64 64) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4420,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1235,(R Z5582 u120 120),Z1235,Z1235⟩,⟨Z2161,(R Z6737 u28 28),Z2161,Z2161⟩,⟨Z3199,(R Z7633 u28 28),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z478 78),Z4688,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1422,(R Z5813 u120 120),Z1422,Z1422⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),(R Z6998 u111 111),(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,⟨Z3528,(R (R Z7732 u28 28) u64 64),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z710 15),Z5301,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1736,Z6138,Z1736,Z1736⟩,⟨(R u53 Z2728 53),(R Z7227 u28 28),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4278,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),Z5482,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2007 103),Z6545,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z7442 u28 28),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u103 Z317 103),Z4510,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u121 Z1280 121),Z5681,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,(R Z6826 u111 111),Z2235,Z2235⟩,⟨(R Z3258 u111 111),(R Z7651 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u4 Z551 4),Z4729,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1485,(R Z5859 u120 120),Z1485,Z1485⟩,⟨Z2585,(R Z7067 u64 64),Z2585,Z2585⟩,⟨Z3577,(R (R Z7786 u31 31) u64 64),Z3577,Z3577⟩⟩,⟨⟨(R u1 Z819 1),Z5331,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u103 Z1796 103),Z6214,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u117 Z2748 117),(R Z7254 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4324,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1151 u31 31),Z5523,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R (R Z2055 u39 39) u48 48),(R Z6614 u110 110),(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u57 Z3011 57),(R Z7484 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4586 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1331,(R Z5755 u106 106),Z1331,Z1331⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6883 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3351,(R Z7681 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z612 15),Z5226,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u32 (R u22 Z1515 22) 32),Z5989,(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨Z2648,(R (R Z7124 u28 28) u110 110),Z2648,Z2648⟩,⟨Z3635,(R Z7822 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R Z911 u86 86),(R Z5376 u106 106),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1836 4),Z6302,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2784 117),(R Z7292 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4386,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1182,Z5554,Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R Z6678 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7538 u31 31) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4630,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,(R Z5782 u106 106),Z1372,Z1372⟩,⟨Z2356,Z6936,Z2356,Z2356⟩,⟨Z3420,(R (R Z7703 u28 28) u31 31),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z683 78),(R Z5272 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z6062,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64)⟩,⟨(R u60 Z2681 60),(R Z7179 u31 31),(R u60 Z2681 60),(R u60 Z2681 60)⟩,Z3692⟩,⟨⟨Z954,Z5410,Z954,Z954⟩,⟨(R u53 Z1891 53),Z6394,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7349 u28 28) u110 110),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4239 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),Z5453,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1957,(R Z6492 u64 64),Z1957,Z1957⟩,⟨(R u121 Z2933 121),Z7424,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4480,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1245 57),(R Z5664 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2196,Z6791,Z2196,Z2196⟩,⟨(R Z3207 u110 110),(R (R Z7639 u28 28) u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u15 Z506 15),Z4704,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5826,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7021 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3536,(R Z7747 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z718 15),Z5306,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R Z1760 u106 106),(R Z6154 u110 110),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2735 53),Z7233,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3746⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4294,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u22 Z1081 22),Z5487,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z6557 u111 111),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u57 Z2953 57),(R Z7455 u31 31),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4556 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1310 u28 28),Z5686,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2239,(R (R Z6835 u28 28) u110 110),Z2239,Z2239⟩,⟨(R Z3263 u111 111),(R (R Z7659 u31 31) u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u4 Z564 4),Z5196,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1497,Z5868,Z1497,Z1497⟩,⟨Z2602,Z7083,Z2602,Z2602⟩,⟨Z3594,(R (R Z7796 u31 31) u64 64),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z843 65),(R Z5336 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1803 103),Z6234,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2752 117),Z7267,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4346,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1160,(R Z5528 u120 120),Z1160,Z1160⟩,⟨(R u112 (R u103 Z2065 103) 112),(R Z6628 u64 64),(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨(R u57 Z3015 57),(R Z7501 u28 28),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4592,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1336,(R Z5760 u106 106),Z1336,Z1336⟩,⟨Z2304,Z6905,Z2304,Z2304⟩,⟨Z3357,(R Z7685 u111 111),Z3357,Z3357⟩⟩,⟨⟨Z618,(R Z5231 u120 120),Z618,Z618⟩,⟨(R u78 Z1536 78),Z6010,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2661,(R (R Z7144 u31 31) u64 64),Z2661,Z2661⟩,⟨Z3644,(R Z7832 u64 64),Z3644,Z3644⟩⟩,⟨⟨(R Z916 u86 86),Z5384,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1851 68),Z6318,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2806,(R Z7304 u111 111),Z2806,Z2806⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4398,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1191 32),Z5560,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2138,(R Z6694 u110 110),Z2138,Z2138⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7567 u28 28),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4636 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1376,Z5790,Z1376,Z1376⟩,⟨(R (R Z2372 u14 14) u48 48),(R Z6958 u64 64),(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3465,(R (R Z7711 u28 28) u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u78 Z690 78),Z5277,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1659,Z6082,Z1659,Z1659⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7187 u64 64),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3712⟩,⟨⟨Z964,Z5417,Z964,Z964⟩,⟨(R u117 Z1907 117),Z6430,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2881 u64 64),(R Z7361 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4249,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),(R (R Z5469 u106 106) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1969,(R (R Z6519 u28 28) u110 110),Z1969,Z1969⟩,⟨(R u121 Z2938 121),Z7429,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u22 Z244 22),Z4491,(R u22 Z244 22),(R u22 Z244 22)⟩,⟨(R u121 Z1265 121),(R Z5670 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2212,(R Z6802 u110 110),Z2212,Z2212⟩,⟨(R Z3232 u64 64),(R Z7643 u31 31),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z535,(R Z4713 u120 120),Z535,Z535⟩,⟨Z1447,Z5831,Z1447,Z1447⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7033 u64 64) u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3563,(R Z7758 u64 64),Z3563,Z3563⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),Z5315,(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R Z1764 u106 106),Z6174,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2739 117),(R Z7237 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4308,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u22 Z1090 22),Z5498,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z6568 u64 64),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u121 Z2977 121),Z7462,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4567 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1316,Z5697,Z1316,Z1316⟩,⟨(R u60 Z2245 60),(R Z6847 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3319,(R Z7664 u111 111),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z581 68),Z5206,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1501 32),Z5958,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2611,(R Z7109 u31 31),Z2611,Z2611⟩,⟨Z3614,(R Z7807 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u22 Z875 22),Z5354,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1818,Z6254,Z1818,Z1818⟩,⟨(R u53 Z2756 53),(R Z7280 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4364,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1165,(R Z5543 u106 106),Z1165,Z1165⟩,⟨(R u57 Z2086 57),(R Z6642 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3039 121),Z7510,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4608 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1340,(R Z5766 u106 106),Z1340,Z1340⟩,⟨Z2321,(R Z6914 u111 111),Z2321,Z2321⟩,⟨Z3375,(R Z7689 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z633 78),Z5249,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1592,(R Z6026 u64 64),Z1592,Z1592⟩,⟨Z2667,(R Z7166 u64 64),Z2667,Z2667⟩,⟨Z3651,(R Z7842 u64 64),Z3651,Z3651⟩⟩,⟨⟨Z930,Z5391,Z930,Z930⟩,⟨(R u68 Z1859 68),(R Z6334 u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2817 53),(R Z7334 u31 31),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4408 u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 (R u22 Z1197 22) 32),Z5565,(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨Z2145,(R Z6702 u111 111),Z2145,Z2145⟩,⟨Z3158,(R (R Z7584 u28 28) u110 110),Z3158,Z3158⟩⟩,⟨⟨Z440,Z4648,Z440,Z440⟩,⟨Z1384,Z5802,Z1384,Z1384⟩,⟨(R u15 Z2417 15),(R Z6978 u110 110),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3493,(R (R Z7719 u28 28) u110 110),Z3493,Z3493⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5284,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u65 Z1694 65),(R Z6098 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7193 u31 31),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3719⟩,⟨⟨Z970,Z5423,Z970,Z970⟩,⟨(R u117 Z1914 117),Z6454,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2916 57),(R (R Z7369 u31 31) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30760 ok30760)
