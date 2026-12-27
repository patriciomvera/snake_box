import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s21412 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 7822338308443889827870) (lf 90119) (lf 90119)) (node (lf 3959808043) (lf 1022425977802244128) (lf 3959808043) (lf 3959808043)) (node (lf 9003002018649834406036) (lf 999895885305741348) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3424597)) (node (node (lf 24740957921293) (lf 7822230230848925761582) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638579221) (lf 1044916486805815308) (lf 31339638579221) (lf 31339638579221)) (node (lf 1585320401054597152) (lf 990910677894496316) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 86870478536732)) (node (node (lf 954846693886673028) (lf 918836583800078394) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8523341855) (lf 999887087736193038) (lf 8523341855) (lf 8523341855)) (lf 7449927727) (lf 981896874993221639)) (node (node (lf 122606352326799) (lf 8456536142) (lf 122606352326799) (lf 122606352326799)) (node (lf 14698504331) (lf 999917874464882708) (lf 14698504331) (lf 14698504331)) (lf 3178765) (lf 98964502642716))) (node (node (node (lf 1597587) (lf 86869875097630) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 1022420481317765168) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 9076798002144061571270) (lf 6936768496512700645414) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408225)) (node (node (lf 81605370723245044590043142) (lf 95665967972398) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 9002857885867424759956) (lf 6936714439023520940044) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131407143297191) (lf 15571058750) (lf 131407143297191) (lf 131407143297191)) (lf 837756401169678366)) (node (node (lf 3825410071) (lf 8043735281518988918842) (lf 3825410071) (lf 3825410071)) (node (lf 1613893) (lf 6789077440436839301140) (lf 1613893) (lf 1613893)) (lf 2007267) (lf 116557158842452)) (node (node (lf 2617548835) (lf 981902374967394390) (lf 2617548835) (lf 2617548835)) (node (lf 8117504253868195217548) (lf 936831191234363414) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3326231) (lf 112158642372636))) (node (node (node (lf 1237127) (lf 837764095402262572) (lf 1237127) (lf 1237127)) (node (lf 34637904994343) (lf 118753900298302) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311374647496) (lf 990895283926171696) (lf 119311374647496) (lf 119311374647496)) (lf 3391851)) (node (node (lf 5436219409) (lf 837768491972378676) (lf 5436219409) (lf 5436219409)) (node (lf 1531963) (lf 846753699920838668) (lf 1531963) (lf 1531963)) (node (lf 909355) (lf 127558114476112) (lf 909355) (lf 909355)) (lf 954857687928700972)) (node (node (lf 14563942553) (lf 954875276826361932) (lf 14563942553) (lf 14563942553)) (node (lf 118210990497987) (lf 6936714443421567451156) (lf 118210990497987) (lf 118210990497987)) (lf 7852433461) (lf 9060728928)) (node (node (lf 810742502000967812) (lf 1022408384273760268) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912656949392) (lf 1044925284241145888) (lf 114912656949392) (lf 114912656949392)) (lf 3375413) (lf 1035947767908483100))) (node (node (node (lf 1384593) (lf 954857685445673004) (lf 1384593) (lf 1384593)) (node (lf 11879702673) (lf 15235530972) (lf 11879702673) (lf 11879702673)) (node (lf 121510733455565) (lf 122058139222072) (lf 121510733455565) (lf 121510733455565)) (lf 3375481)) (node (node (lf 14161191059) (lf 98962758025268) (lf 14161191059) (lf 14161191059)) (node (lf 12685107381) (lf 999917873928011788) (lf 12685107381) (lf 12685107381)) (lf 1941613) (lf 95666437914670)) (node (node (lf 33537319477269) (lf 981896877409255500) (lf 33537319477269) (lf 33537319477269)) (node (lf 14564270279) (lf 1044936278552281108) (lf 14564270279) (lf 14564270279)) (lf 1810621) (lf 94564711235612)) (node (node (lf 3825541157) (lf 1022405086275698708) (lf 3825541157) (lf 3825541157)) (node (lf 1744981) (lf 1044938478380875808) (lf 1744981) (lf 1744981)) (lf 3178821) (lf 6862999530218191224862)))) (node (node (node (node (lf 548875) (lf 918821193858514974) (lf 548875) (lf 548875)) (node (lf 11611234443) (lf 124809469231136) (lf 11611234443) (lf 11611234443)) (node (lf 1761367) (lf 7969822192339821985828) (lf 1761367) (lf 1761367)) (lf 3424599)) (node (node (lf 112711552835723) (lf 837765193437495342) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538661720085) (lf 990874390789013516) (lf 33538661720085) (lf 33538661720085)) (node (lf 1859779) (lf 127558114312252) (lf 1859779) (lf 1859779)) (lf 102263507337244)) (node (node (lf 5838725143) (lf 918836585008037946) (lf 5838725143) (lf 5838725143)) (node (lf 1548449) (lf 6936768483318561112078) (lf 1548449) (lf 1548449)) (lf 16040911023) (lf 117656804573262)) (node (node (lf 999887088878010510) (lf 963886875201421396) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 44535388872717) (lf 6125039690877872898070) (lf 44535388872717) (lf 44535388872717)) (lf 3162383) (lf 963872580610506780))) (node (node (node (lf 172037) (lf 783720899605282860) (lf 172037) (lf 172037)) (node (lf 97318390243469) (lf 124809335144496) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798002144061472918) (lf 7674692302657953431590) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3514795)) (node (node (lf 783705509597364358) (lf 954858786970566702) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3825623079) (lf 6789149493632830849036) (lf 3825623079) (lf 3825623079)) (node (lf 9076843046387410583718) (lf 1044949475913236548) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 963857190736281630)) (node (node (lf 5972893717) (lf 963872581281824826) (lf 5972893717) (lf 5972893717)) (node (lf 112713432342723) (lf 999881590580625428) (lf 112713432342723) (lf 112713432342723)) (lf 2023635) (lf 981902375571374166)) (node (node (lf 12013854883) (lf 119853479100506) (lf 12013854883) (lf 12013854883)) (node (lf 8707854109071898083468) (lf 7674737329858134196246) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3211553) (lf 6711525404))) (node (node (node (lf 335897) (lf 7896125292435443646508) (lf 335897) (lf 335897)) (node (lf 97318524477583) (lf 127558584156230) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311240331416) (lf 990906279042613296) (lf 119311240331416) (lf 119311240331416)) (lf 3285391)) (node (node (lf 14026940559) (lf 837768493180338228) (lf 14026940559) (lf 14026940559)) (node (lf 11585104750433446281258) (lf 999902480764993548) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 109412288176133264657432618) (lf 15571075292) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 94566926286892)) (node (node (lf 14698143891) (lf 1035940071326990412) (lf 14698143891) (lf 14698143891)) (node (lf 1035937878814244998) (lf 990882087907393556) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16577781975) (lf 783713199668314140)) (node (node (lf 127005338443943) (lf 76972458229772) (lf 127005338443943) (lf 127005338443943)) (node (lf 5839167571) (lf 7674638256163890004000) (lf 5839167571) (lf 5839167571)) (lf 3522869) (lf 8456536092))) (node (node (node (lf 1646761) (lf 963864886713696300) (lf 1646761) (lf 1646761)) (node (lf 1466419) (lf 7674485122781442850828) (lf 1466419) (lf 1466419)) (node (lf 121510666338508) (lf 122060556140600) (lf 121510666338508) (lf 121510666338508)) (lf 3473785)) (node (node (lf 1466515) (lf 954862083492184116) (lf 1466515) (lf 1466515)) (node (lf 12685107373) (lf 666610814337318926) (lf 12685107373) (lf 12685107373)) (lf 7315693645) (lf 918833288956182580)) (node (node (lf 1279055281669775380) (lf 112158642569292) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 15638012101) (lf 990895282047123476) (lf 15638012101) (lf 15638012101)) (lf 210015244730430) (lf 918829986595848220)) (node (node (lf 12416524455) (lf 1022420479438716948) (lf 12416524455) (lf 12416524455)) (node (lf 48933972254741) (lf 990899680899006496) (lf 48933972254741) (lf 48933972254741)) (lf 3342661) (lf 810734800788160542)))) (node (node (node (node (lf 1138823) (lf 8043735266125826129950) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 1022424878559035428) (lf 12550758539) (lf 12550758539)) (node (lf 122610110881991) (lf 7969840206738331500580) (lf 122610110881991) (lf 122610110881991)) (lf 3359067)) (node (node (lf 918828891447050372) (lf 7822338317239982850094) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973740197) (lf 6493974566855176880140) (lf 101716973740197) (lf 101716973740197)) (node (lf 13134604257418382426148) (lf 120959567183934) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 117656804573212)) (node (node (lf 118208171532435) (lf 954865381221711930) (lf 118208171532435) (lf 118208171532435)) (node (lf 103366442483872) (lf 936826793187852302) (lf 103366442483872) (lf 103366442483872)) (lf 1657385143260282928) (lf 126452897726542)) (node (node (lf 53328528777233) (lf 981901275455766612) (lf 53328528777233) (lf 53328528777233)) (node (lf 121509793849485) (lf 990879889018322966) (lf 121509793849485) (lf 121509793849485)) (lf 3195157) (lf 1035930175722176540))) (node (node (node (lf 1220741) (lf 7822230229749414133804) (lf 1220741) (lf 1220741)) (node (lf 130303739076749) (lf 1022424879901212728) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973401685) (lf 6936804530807277813808) (lf 5973401685) (lf 5973401685)) (lf 3457381)) (node (node (lf 2214731791) (lf 981880382721572910) (lf 2214731791) (lf 2214731791)) (node (lf 4228177943) (lf 7969786150348663422988) (lf 4228177943) (lf 4228177943)) (node (lf 128108541313192) (lf 1044949476047454278) (lf 128108541313192) (lf 128108541313192)) (lf 86870345105438)) (node (node (lf 10268893333) (lf 8486484160886587736122) (lf 10268893333) (lf 10268893333)) (node (lf 7822338331541218279556) (lf 6789122476433113088020) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1728691) (lf 119855693693018)) (node (node (lf 55528894308389) (lf 119855223963738) (lf 55528894308389) (lf 55528894308389)) (node (lf 53331750412365) (lf 999913476552523798) (lf 53331750412365) (lf 53331750412365)) (lf 3260709) (lf 116554675683356))) (node (node (node (lf 1253511) (lf 918828890439909420) (lf 1253511) (lf 1253511)) (node (lf 1071953480082866318) (lf 120960238706768) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 190223699632202) (lf 999917876343930928) (lf 190223699632202) (lf 190223699632202)) (lf 3457393)) (node (node (lf 11879587985) (lf 7896125296833490157620) (lf 11879587985) (lf 11879587985)) (node (lf 103366643826858) (lf 122055186432012) (lf 103366643826858) (lf 103366643826858)) (lf 1941675) (lf 810743599364210734)) (node (node (lf 14698373267) (lf 954875277900152908) (lf 14698373267) (lf 14698373267)) (node (lf 4899528773) (lf 7674638249566820237332) (lf 4899528773) (lf 4899528773)) (lf 206715971371064) (lf 86869874556956)) (node (node (lf 1035920284480454790) (lf 124809469067276) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14430150867) (lf 6936804522011184791584) (lf 14430150867) (lf 14430150867)) (lf 3473723) (lf 774706003769131038))) (node (node (node (lf 9597722763) (lf 981879285223211052) (lf 9597722763) (lf 9597722763)) (node (lf 12550840499) (lf 6789068428839538032652) (lf 12550840499) (lf 12550840499)) (node (lf 122610177982622) (lf 936852081955291196) (lf 122610177982622) (lf 122610177982622)) (lf 3416479)) (node (node (lf 46732801187861) (lf 963869283015376948) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058221) (lf 7305586271203111387150) (lf 12685058221) (lf 12685058221)) (lf 1941677) (lf 98964972798004)) (node (node (lf 34636831121431) (lf 116554675683406) (lf 34636831121431) (lf 34636831121431)) (node (lf 5302231115) (lf 120956211675156) (lf 5302231115) (lf 5302231115)) (lf 3514795) (lf 95664222879772)) (node (node (lf 15637749925) (lf 1022405086409916438) (lf 15637749925) (lf 15637749925)) (node (lf 134705007239381) (lf 990910676015448096) (lf 134705007239381) (lf 134705007239381)) (lf 3391821) (lf 837756397344473118)))) (node (node (node (node (lf 1204363) (lf 981871586628550686) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 124805710331942) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441649815) (lf 122056797044772) (lf 119311441649815) (lf 119311441649815)) (lf 3490139)) (node (node (lf 43433863667727) (lf 918829988206706734) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025301) (lf 7674566187574735667212) (lf 134702591025301) (lf 134702591025301)) (node (lf 131407277777095) (lf 127557308121150) (lf 131407277777095) (lf 131407277777095)) (lf 9060515868)) (node (node (lf 963857191877664902) (lf 102261292908602) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 13356277955) (lf 999917874062229518) (lf 13356277955) (lf 13356277955)) (lf 811059) (lf 981901273039798279)) (node (node (lf 10625756950164750401552) (lf 1035944469373681748) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 130306155323533) (lf 6936768487716607623190) (lf 130306155323533) (lf 130306155323533)) (lf 3162391) (lf 963882476215304220))) (node (node (node (lf 188423) (lf 837764093925867564) (lf 188423) (lf 188423)) (node (lf 8707709976289488486540) (lf 1022431477239513148) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510288921) (lf 7231970450385677025328) (lf 6510288921) (lf 6510288921)) (lf 3408231)) (node (node (lf 3288473613) (lf 95664223289390) (lf 3288473613) (lf 3288473613)) (node (lf 466969) (lf 828739301411323916) (lf 466969) (lf 466969)) (node (lf 892971) (lf 990910679236673616) (lf 892971) (lf 892971)) (lf 837764097616855084)) (node (node (lf 10805780629) (lf 102263037886522) (lf 10805780629) (lf 10805780629)) (node (lf 954875284611965060) (lf 7969714097152671875092) (lf 954875284611965060) (lf 954875284611965060)) (lf 958549) (lf 8926298208)) (node (node (lf 99517413531813) (lf 1022395190134030348) (lf 99517413531813) (lf 99517413531813)) (node (lf 6510223433) (lf 6789140497428692369440) (lf 6510223433) (lf 6510223433)) (lf 3457325) (lf 117654187327516))) (node (node (node (lf 1253509) (lf 94564711514156) (lf 1253509) (lf 1253509)) (node (lf 3288719405) (lf 122060287008856) (lf 3288719405) (lf 3288719405)) (node (lf 14832853195) (lf 990895284463042616) (lf 14832853195) (lf 14832853195)) (lf 3391859)) (node (node (lf 1543675923) (lf 954862082686828596) (lf 1543675923) (lf 1543675923)) (node (lf 33539064438813) (lf 990906276626694156) (lf 33539064438813) (lf 33539064438813)) (lf 1859787) (lf 954858787440328750)) (node (node (lf 119859250970770) (lf 963882478899740748) (lf 119859250970770) (lf 119859250970770)) (node (lf 5973286981) (lf 7674674278363839266836) (lf 5973286981) (lf 5973286981)) (lf 2007261) (lf 918828887084204060)) (node (node (lf 2751782949) (lf 1022418280012775438) (lf 2751782949) (lf 2751782949)) (node (lf 14698602707) (lf 846764695037116448) (lf 14698602707) (lf 14698602707)) (lf 3277117) (lf 7527055295275178770462))) (node (node (node (lf 1171595) (lf 94566456524844) (lf 1171595) (lf 1171595)) (node (lf 12550824083) (lf 7674512144379207122956) (lf 12550824083) (lf 12550824083)) (node (lf 193520556769360) (lf 7969930291925018607676) (lf 193520556769360) (lf 193520556769360)) (lf 3441023)) (node (node (lf 83418980840616371656237060) (lf 981883683269722164) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 69823216705583) (lf 6493974567954688507918) (lf 69823216705583) (lf 69823216705583)) (lf 1040495) (lf 102263507681338)) (node (node (lf 10805829783) (lf 117656200593486) (lf 10805829783) (lf 10805829783)) (node (lf 13758980291) (lf 7674737328758622568468) (lf 13758980291) (lf 13758980291)) (lf 3227913) (lf 98961281417244)) (node (node (lf 8560118009301034123428) (lf 1022408385615937568) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 134704738771093) (lf 1044926384021225508) (lf 134704738771093) (lf 134704738771093)) (lf 3457359) (lf 837756398552432670))))) (node (node (node (node (node (lf 155655) (lf 7896125284738862252062) (lf 155655) (lf 155655)) (node (lf 11745468587) (lf 1022431475360464928) (lf 11745468587) (lf 11745468587)) (node (lf 9002984002601856041108) (lf 1044931881579446308) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3490133)) (node (node (lf 42334217805837) (lf 8043591159733843034158) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538930286629) (lf 6789077436038792790028) (lf 33538930286629) (lf 33538930286629)) (node (lf 827491) (lf 999917877149237308) (lf 827491) (lf 827491)) (lf 94567060045852)) (node (node (lf 954862087049461892) (lf 7822338323837052616762) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823216607263) (lf 1044923084009897998) (lf 69823216607263) (lf 69823216607263)) (lf 8523735119) (lf 112159112331340)) (node (node (lf 10671546511) (lf 126452293746766) (lf 10671546511) (lf 10671546511)) (node (lf 1679437) (lf 122060555845652) (lf 1679437) (lf 1679437)) (lf 3195149) (lf 918836583665713180))) (node (node (node (lf 1597603) (lf 86869875130398) (lf 1597603) (lf 1597603)) (node (lf 90673421238057828838834188) (lf 124806381420592) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8191327264458147414166) (lf 1044931881713664038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3440993)) (node (node (lf 96216999387275) (lf 8043735274921919152174) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002839869819446395028) (lf 7674584201973245181964) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135805189808295) (lf 15571075134) (lf 135805189808295) (lf 135805189808295)) (lf 918821194462494750)) (node (node (lf 5972893719) (lf 954865382027067450) (lf 5972893719) (lf 5972893719)) (node (lf 55531042086981) (lf 6936651393026784149524) (lf 55531042086981) (lf 55531042086981)) (lf 2007251) (lf 116557293060180)) (node (node (lf 11208532131) (lf 117654455844950) (lf 11208532131) (lf 11208532131)) (node (lf 8707800064226900869260) (lf 120956345892886) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3391773) (lf 117653516173340))) (node (node (node (lf 1368199) (lf 8486340038001930223660) (lf 1368199) (lf 1368199)) (node (lf 26941189316623) (lf 15571116094) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311374647448) (lf 999902483180912688) (lf 119311374647448) (lf 119311374647448)) (lf 3441003)) (node (node (lf 9731956877) (lf 7822257255745224917044) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550665770) (lf 7674692288364302270476) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 811083) (lf 127558248693840) (lf 811083) (lf 811083)) (lf 954857684640038919)) (node (node (lf 14564139161) (lf 963882476215320652) (lf 14564139161) (lf 14564139161)) (node (lf 127008023060679) (lf 7231862348601457147924) (lf 127008023060679) (lf 127008023060679)) (lf 2007253) (lf 8926511204)) (node (node (lf 810742502202318980) (lf 1022413881831981068) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14027423888) (lf 6789149504627947126816) (lf 14027423888) (lf 14027423888)) (lf 3391797) (lf 119855223881756))) (node (node (node (lf 1646737) (lf 954857685714108460) (lf 1646737) (lf 1646737)) (node (lf 11879686313) (lf 15571116252) (lf 11879686313) (lf 11879686313)) (node (lf 14832853205) (lf 990906279579484216) (lf 14832853205) (lf 14832853205)) (lf 3408249)) (node (node (lf 1237139) (lf 98964502855732) (lf 1237139) (lf 1237139)) (node (lf 12685107373) (lf 122060555780108) (lf 12685107373) (lf 12685107373)) (lf 893029) (lf 95666438127662)) (node (node (lf 33537319477261) (lf 112156897706060) (lf 33537319477261) (lf 33537319477261)) (node (lf 15638012103) (lf 846758097967349780) (lf 15638012103) (lf 15638012103)) (lf 134156258083004) (lf 94566456066076)) (node (node (lf 3825606697) (lf 1022407285298987028) (lf 3825606697) (lf 3825606697)) (node (lf 48933972369477) (lf 120957016981536) (lf 48933972369477) (lf 48933972369477)) (lf 3195205) (lf 7527082316872943042590)))) (node (node (node (node (lf 548899) (lf 86867861684254) (lf 548899) (lf 548899)) (node (lf 12550791339) (lf 127558583844896) (lf 12550791339) (lf 12550791339)) (node (lf 48934106488855) (lf 1044936279626022948) (lf 48934106488855) (lf 48934106488855)) (lf 3227993)) (node (node (lf 112711552868493) (lf 837765194645454894) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593337380) (lf 999881590043754508) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1859747) (lf 127558248529980) (lf 1859747) (lf 1859747)) (lf 102263641554972)) (node (node (lf 84023517438318590189256710) (lf 918836585276473402) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515697) (lf 7674638246268285353998) (lf 1515697) (lf 1515697)) (lf 16040902830) (lf 8926265422)) (node (node (lf 1318945) (lf 963886876946251860) (lf 1318945) (lf 1318945)) (node (lf 12249124497688531386380) (lf 6789122477532624715798) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3211535) (lf 981886979388424220))) (node (node (node (lf 303109) (lf 783720901618548780) (lf 303109) (lf 303109)) (node (lf 103915728511117) (lf 127558583975984) (lf 103915728511117) (lf 103915728511117)) (node (lf 9076798001593970114710) (lf 999902482509824038) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375461)) (node (node (lf 783713206178758790) (lf 8043744282121173909550) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4228325415) (lf 6789194529629104635916) (lf 4228325415) (lf 4228325415)) (node (lf 9076870067985174806694) (lf 1044953873959813188) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 86870479077406)) (node (node (lf 3825475609) (lf 8486466146488078221370) (lf 3825475609) (lf 3825475609)) (node (lf 117111478853827) (lf 6051252713483388846100) (lf 117111478853827) (lf 117111478853827)) (lf 2023603) (lf 117656670437462)) (node (node (lf 12013887651) (lf 1035947767908532314) (lf 12013887651) (lf 12013887651)) (node (lf 44535523106831) (lf 990900779739562006) (lf 44535523106831) (lf 44535523106831)) (lf 3244321) (lf 8456355868))) (node (node (node (lf 598057) (lf 8043699245025388494892) (lf 598057) (lf 598057)) (node (lf 792729753094504590) (lf 972891875365814352) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1794139) (lf 999913478297354288) (lf 1794139) (lf 1794139)) (lf 3375473)) (node (node (lf 10805715085) (lf 837768495193604148) (lf 10805715085) (lf 10805715085)) (node (lf 11585104751532957909034) (lf 1044938477038698508) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1958125) (lf 1035922479140667399)) (node (node (lf 12550660235) (lf 112158642389068) (lf 12550660235) (lf 12550660235)) (node (lf 8486466154191170060422) (lf 1044925283435839508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 25233883224) (lf 86866653331484)) (node (node (lf 127005338427555) (lf 1022431474018287628) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107603027) (lf 7969786161343779700768) (lf 6107603027) (lf 6107603027)) (lf 3359035) (lf 7527046288075924013086))) (node (node (node (lf 7379454317793767374980) (lf 981879283209945132) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 434227) (lf 999877191997177868) (lf 434227) (lf 434227)) (node (lf 122610245099679) (lf 127558114279480) (lf 122610245099679) (lf 122610245099679)) (lf 3506553)) (node (node (lf 1728659) (lf 954862083760619572) (lf 1728659) (lf 1728659)) (node (lf 12685058221) (lf 7674512145478718750734) (lf 12685058221) (lf 12685058221)) (lf 7315693613) (lf 98965106835508)) (node (node (lf 1279055281468375052) (lf 1035940072937799756) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 14564335817) (lf 999902481301864468) (lf 14564335817) (lf 14564335817)) (lf 1720444884832075838) (lf 95662746484764)) (node (node (lf 15637749927) (lf 846758102060990484) (lf 15637749927) (lf 15637749927)) (node (lf 12544308436063486623764) (lf 999907979665391648) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3162439) (lf 810734801056595998)))) (node (node (node (node (lf 1204359) (lf 954849988864278558) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 1022431475628900388) (lf 1417261) (lf 1417261)) (node (lf 135804653084887) (lf 990895283120865316) (lf 135804653084887) (lf 135804653084887)) (lf 3391835)) (node (node (lf 918828891648401540) (lf 7896125293534955274286) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103916265447589) (lf 6789122472035066576908) (lf 103916265447589) (lf 103916265447589)) (node (lf 107598678076771388835266596) (lf 122059078811710) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 119855827861532)) (node (node (lf 711652314142883974) (lf 963872580610670650) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1597507) (lf 120955809021966) (lf 1597507) (lf 1597507)) (lf 202317387923504) (lf 9060728910)) (node (node (lf 10625473221738958618640) (lf 116554944217172) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 121510062301381) (lf 999887088273063958) (lf 121510062301381) (lf 121510062301381)) (lf 3227925) (lf 102263037575196))) (node (node (node (lf 1351813) (lf 810742497369554988) (lf 1351813) (lf 1351813)) (node (lf 6936768500368374268044) (lf 1022431476971077688) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510288983) (lf 7674674293757002055728) (lf 6510288983) (lf 6510288983)) (lf 3506533)) (node (node (lf 3288473615) (lf 981880382990008366) (lf 3288473615) (lf 3288473615)) (node (lf 1515577) (lf 990888684440387596) (lf 1515577) (lf 1515577)) (node (lf 128108541313192) (lf 999917877820325958) (lf 128108541313192) (lf 128108541313192)) (lf 86870479323166)) (node (node (lf 10805780631) (lf 981886981804605498) (lf 10805780631) (lf 10805780631)) (node (lf 918844288368394372) (lf 6936696429023057936404) (lf 918844288368394372) (lf 918844288368394372)) (lf 1108019663920054450) (lf 119855693725786)) (node (node (lf 55528894341157) (lf 126450683117664) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465229) (lf 1044949472826228758) (lf 5436465229) (lf 5436465229)) (lf 3162407) (lf 116554944118812))) (node (node (node (lf 1384583) (lf 963864884029276204) (lf 1384583) (lf 1384583)) (node (lf 1071953480082833550) (lf 127558584238160) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1558312547387064394) (lf 846777889176649784) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3482023)) (node (node (lf 14027071633) (lf 918833286473154612) (lf 14027071633) (lf 14027071633)) (node (lf 1548349) (lf 127552744570892) (lf 1548349) (lf 1548349)) (lf 1958115) (lf 837765197128482862)) (node (node (lf 14698373259) (lf 954875279644983372) (lf 14698373259) (lf 14698373259)) (node (lf 5436416071) (lf 990888684977258516) (lf 5436416071) (lf 5436416071)) (lf 1040507) (lf 783720896249823260)) (node (node (lf 1035923583082487942) (lf 127558583681036) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698586323) (lf 828750296527601696) (lf 14698586323) (lf 14698586323)) (lf 3506491) (lf 774706004037566494))) (node (node (node (lf 1155211) (lf 94564711661612) (lf 1155211) (lf 1155211)) (node (lf 12148170915) (lf 6936642381429482881036) (lf 12148170915) (lf 12148170915)) (node (lf 14967062686) (lf 120958896029756) (lf 14967062686) (lf 14967062686)) (lf 3359103)) (node (node (lf 83417800140907063963435012) (lf 963869284760207412) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228341807) (lf 990874390923231246) (lf 4228341807) (lf 4228341807)) (lf 15906480301) (lf 98964973010996)) (node (node (lf 34636831121423) (lf 116554944118862) (lf 34636831121423) (lf 34636831121423)) (node (lf 6107537483) (lf 122055723302932) (lf 6107537483) (lf 6107537483)) (lf 3383707) (lf 95665967710236)) (node (node (lf 12416589993) (lf 1022431474689376278) (lf 12416589993) (lf 12416589993)) (node (lf 121510599237781) (lf 999917875270189088) (lf 121510599237781) (lf 121510599237781)) (lf 3440973) (lf 7822257243650597011486)))) (node (node (node (node (lf 1335435) (lf 981871586896986142) (lf 1335435) (lf 1335435)) (node (lf 33538393350157) (lf 1022425978204897318) (lf 33538393350157) (lf 33538393350157)) (node (lf 135804250415255) (lf 1044942876695887908) (lf 135804250415255) (lf 135804250415255)) (lf 3539291)) (node (node (lf 81604190059559036492267526) (lf 918829989951537198) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702322458773) (lf 990879888347234316) (lf 134702322458773) (lf 134702322458773)) (node (lf 135805324288199) (lf 120960775290942) (lf 135805324288199) (lf 135805324288199)) (lf 8926511132)) (node (node (lf 1253401) (lf 1035930175722340410) (lf 1253401) (lf 1253401)) (node (lf 13624713411) (lf 122060555796494) (lf 13624713411) (lf 13624713411)) (lf 679987) (lf 116554675683333)) (node (node (lf 10805829785) (lf 116556689080404) (lf 10805829785) (lf 10805829785)) (node (lf 121509793800333) (lf 7674674279463350894614) (lf 121509793800333) (lf 121509793800333)) (lf 3211543) (lf 981896874993221660))) (node (node (node (lf 319495) (lf 7822257251347178405932) (lf 319495) (lf 319495)) (node (lf 8707709974640019669132) (lf 1022435875286089788) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103971162662587912732344344) (lf 7305757426680649449520) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3424615)) (node (node (lf 5435957261) (lf 95665968119854) (lf 5435957261) (lf 5435957261)) (node (lf 3825639465) (lf 7674674273965792755724) (lf 3825639465) (lf 3825639465)) (node (lf 909411) (lf 999917878491414608) (lf 909411) (lf 909411)) (lf 837764097751072812)) (node (node (lf 12416393365) (lf 1035930175722520634) (lf 12416393365) (lf 12416393365)) (node (lf 1630279) (lf 990879888884105236) (lf 1630279) (lf 1630279)) (lf 958517) (lf 9060515936)) (node (node (lf 6641602578041397330052) (lf 1022398488668962828) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6510223377) (lf 6936714450018637217824) (lf 6510223377) (lf 6510223377)) (lf 3522861) (lf 117656200593436))) (node (node (node (lf 1384581) (lf 94566456344620) (lf 1384581) (lf 1384581)) (node (lf 11215841098488869093392) (lf 124809469689944) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967070931) (lf 999902483717783608) (lf 14967070931) (lf 14967070931)) (lf 3424627)) (node (node (lf 10134659219) (lf 963869282075787316) (lf 10134659219) (lf 10134659219)) (node (lf 33538661785629) (lf 999913475881435148) (lf 33538661785629) (lf 33538661785629)) (lf 1859755) (lf 981880385204600878)) (node (node (lf 119859250970762) (lf 981896875395989580) (lf 119859250970762) (lf 119859250970762)) (node (lf 5973352521) (lf 7969822183543728963604) (lf 5973352521) (lf 5973352521)) (lf 2007229) (lf 94563234840604)) (node (node (lf 3288670247) (lf 124804099719182) (lf 3288670247) (lf 3288670247)) (node (lf 14430134467) (lf 7674692299359418548256) (lf 14430134467) (lf 14430134467)) (lf 3309885) (lf 7822203200455068467230))) (node (node (node (lf 1400971) (lf 1035922480751755308) (lf 1400971) (lf 1400971)) (node (lf 837768498751226002) (lf 7969660049559096819724) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 193520556769312) (lf 990906279847919676) (lf 193520556769312) (lf 193520556769312)) (lf 3473791)) (node (node (lf 117110136283283) (lf 98962758172724) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823216705567) (lf 6936696425724523053070) (lf 69823216705567) (lf 69823216705567)) (lf 909391) (lf 102263507894330)) (node (node (lf 10805829775) (lf 119853479051342) (lf 10805829775) (lf 10805829775)) (node (lf 14698520779) (lf 990906277163565076) (lf 14698520779) (lf 14698520779)) (lf 3260681) (lf 981883680853491740)) (node (node (lf 1400875) (lf 1022413883174158368) (lf 1400875) (lf 1400875)) (node (lf 121510330671253) (lf 6789194542823244169252) (lf 121510330671253) (lf 121510330671253)) (lf 3244369) (lf 8486340030305348829214))))) (node (node (node (node (node (lf 548871) (lf 918821191845249054) (lf 548871) (lf 548871)) (node (lf 11611234467) (lf 1022435873407041568) (lf 11611234467) (lf 11611234467)) (node (lf 9003002017000365523092) (lf 7231952429390097743908) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3359063)) (node (node (lf 80999653353768227677749252) (lf 810743596881182766) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538930286613) (lf 6936651388628737638412) (lf 33538930286613) (lf 33538930286613)) (node (lf 843875) (lf 1044953873422942268) (lf 843875) (lf 843875)) (lf 95666437472284)) (node (node (lf 954862087250813060) (lf 7896125300132025040954) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1548473) (lf 6936723447322287325198) (lf 1548473) (lf 1548473)) (lf 8523735087) (lf 112159112544332)) (node (node (lf 14966579351) (lf 8043744303011894837332) (lf 14966579351) (lf 14966579351)) (node (lf 44535388921925) (lf 127558113984532) (lf 44535388921925) (lf 44535388921925)) (lf 3244301) (lf 102259816349724))) (node (node (node (lf 7158066364012550996100) (lf 6641611587432091074604) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 1022425978875985968) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076798002144061571222) (lf 7674674288259443916838) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3473761)) (node (node (lf 6420178585566483398790) (lf 954858784957300782) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857884217955877012) (lf 7969732107153134878732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076870068535266394310) (lf 1044943978355015748) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 86870478929950)) (node (node (lf 2214797333) (lf 8486457139288823463994) (lf 2214797333) (lf 2214797333)) (node (lf 97926090784102505085681668) (lf 7969669061156398088212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2007219) (lf 116557159055444)) (node (node (lf 11476967587) (lf 117656200675414) (lf 11476967587) (lf 11476967587)) (node (lf 8707854109071898132620) (lf 122055857520662) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3490077) (lf 119852807864348))) (node (node (node (lf 1630343) (lf 837764097147093036) (lf 1630343) (lf 1630343)) (node (lf 34637904994319) (lf 127558584139844) (lf 34637904994319) (lf 34637904994319)) (node (lf 977398781112287384) (lf 1044938479454617648) (lf 977398781112287384) (lf 977398781112287384)) (lf 3457387)) (node (node (lf 10805715087) (lf 7896044232040197341236) (lf 10805715087) (lf 10805715087)) (node (lf 11585104751533025091634) (lf 7969840193544191967244) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 811051) (lf 122060556402776) (lf 811051) (lf 811051)) (lf 981879285692973100)) (node (node (lf 7969822190145161576596) (lf 981896874993238092) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 127008023044291) (lf 7674584206371291693076) (lf 127008023044291) (lf 127008023044291)) (lf 2007221) (lf 9060728932)) (node (node (lf 6912598055) (lf 1022418279878557708) (lf 6912598055) (lf 6912598055)) (node (lf 14027391120) (lf 1044926383752790048) (lf 14027391120) (lf 14027391120)) (lf 3424565) (lf 6711672860))) (node (node (node (lf 1384601) (lf 954857687458938924) (lf 1384601) (lf 1384601)) (node (lf 11879686289) (lf 15571116254) (lf 11879686289) (lf 11879686289)) (node (lf 14832853197) (lf 999913478834225208) (lf 14832853197) (lf 14832853197)) (lf 3424633)) (node (node (lf 12013723795) (lf 7896161325630509187124) (lf 12013723795) (lf 12013723795)) (node (lf 1548475) (lf 127558113918988) (lf 1548475) (lf 1548475)) (lf 893005) (lf 95666572345390)) (node (node (lf 33537050976269) (lf 112158642536524) (lf 33537050976269) (lf 33537050976269)) (node (lf 14027399365) (lf 7674692292762348781588) (lf 14027399365) (lf 14027399365)) (lf 210015244730478) (lf 810743593928343580)) (node (node (lf 11342766245) (lf 1022418280415428628) (lf 11342766245) (lf 11342766245)) (node (lf 48933972369429) (lf 122056528609312) (lf 48933972369429) (lf 48933972369429)) (lf 3227973) (lf 7822230222052832739358)))) (node (node (node (node (lf 1138821) (lf 86868130119710) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 1022418281489170468) (lf 11745452171) (lf 11745452171)) (node (lf 1540279456911474710) (lf 846766894060372004) (lf 1540279456911474710) (lf 1540279456911474710)) (lf 3277145)) (node (node (lf 774698310208405636) (lf 837765196658720814) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93091568025198314593337364) (lf 1044917586317459468) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64328208785445) (lf 936856480001851454) (lf 64328208785445) (lf 64328208785445)) (lf 9060335644)) (node (node (lf 118207768879251) (lf 8486421110491804434490) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515681) (lf 7674674275065304383502) (lf 1515681) (lf 1515681)) (lf 202317522370640) (lf 9060483150)) (node (node (lf 53328528793629) (lf 981901273442500692) (lf 53328528793629) (lf 53328528793629)) (node (lf 12249124496039062568972) (lf 6936696430122569564182) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3244303) (lf 102261024309276))) (node (node (node (lf 565253) (lf 6862999537914772619308) (lf 565253) (lf 565253)) (node (lf 130304007577741) (lf 846777891659677752) (lf 130304007577741) (lf 130304007577741)) (node (lf 1777753) (lf 936839987327385638) (lf 1777753) (lf 1777753)) (lf 3391845)) (node (node (lf 1187857) (lf 963865984212058158) (lf 1187857) (lf 1187857)) (node (lf 4228325399) (lf 6936768482219049484300) (lf 4228325399) (lf 4228325399)) (node (lf 15638249672) (lf 122060556238916) (lf 15638249672) (lf 15638249672)) (lf 86870479110174)) (node (node (lf 5972959257) (lf 963872583295090746) (lf 5972959257) (lf 5972959257)) (node (lf 117111747289283) (lf 6125039689778361270292) (lf 117111747289283) (lf 117111747289283)) (lf 1859795) (lf 117656804655190)) (node (node (lf 1351717) (lf 119855223930970) (lf 1351717) (lf 1351717)) (node (lf 12322920481182758551566) (lf 999907978994302998) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 3277089) (lf 963886874261880860))) (node (node (node (lf 79791760605869320014184452) (lf 918828888426643500) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1071953480082866342) (lf 120960238510160) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1558312547387064394) (lf 1044949474571059248) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3408241)) (node (node (lf 11879456909) (lf 918833285265195060) (lf 11879456909) (lf 11879456909)) (node (lf 12685107379) (lf 936825693676224524) (lf 12685107379) (lf 12685107379)) (lf 1941731) (lf 94566926499884)) (node (node (lf 14698143883) (lf 7896161338824648720460) (lf 14698143883) (lf 14698143883)) (node (lf 1035945575395639430) (lf 7674593213570546450452) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 25233883192) (lf 86867861291036)) (node (node (lf 783718705347707014) (lf 1022435872064864268) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 6107619411) (lf 990888685782564896) (lf 6107619411) (lf 6107619411)) (lf 3391803) (lf 7822194193255813709854))) (node (node (node (lf 1138699) (lf 981879283478380588) (lf 1138699) (lf 1138699)) (node (lf 3959857203) (lf 6051198665889813790732) (lf 3959857203) (lf 3959857203)) (node (lf 14967062742) (lf 127558248497208) (lf 14967062742) (lf 14967062742)) (lf 3187075)) (node (node (lf 1220629) (lf 954862085505450036) (lf 1220629) (lf 1220629)) (node (lf 1548469) (lf 999880490666328078) (lf 1548469) (lf 1548469)) (lf 7315497005) (lf 954862085975212084)) (node (node (lf 1302559) (lf 963886874261880910) (lf 1302559) (lf 1302559)) (node (lf 15638077641) (lf 1044938477575569428) (lf 15638077641) (lf 15638077641)) (lf 3416479) (lf 954858784151683100)) (node (node (lf 11879653541) (lf 124809334915092) (lf 11879653541) (lf 11879653541)) (node (lf 119311307530437) (lf 990906277968871456) (lf 119311307530437) (lf 119311307530437)) (lf 3211591) (lf 810734802801426462)))) (node (node (node (node (lf 1335431) (lf 954849989132714014) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 127558583877668) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610110881943) (lf 999902482375606308) (lf 122610110881943) (lf 122610110881943)) (lf 3440987)) (node (node (lf 1171471) (lf 8043699246124900122670) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 6936696424625011425292) (lf 101716973625493) (lf 101716973625493)) (node (lf 1892455) (lf 120960238354494) (lf 1892455) (lf 1892455)) (lf 6442680327)) (node (node (lf 7895918115861830975622) (lf 981886979388588090) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4765294659) (lf 999907978457432078) (lf 4765294659) (lf 4765294659)) (lf 958563) (lf 963886877550231636)) (node (node (lf 87046200935750735069642768) (lf 1035944469373648980) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 114912724033677) (lf 1044923084546768918) (lf 114912724033677) (lf 114912724033677)) (lf 3277077) (lf 112155421147164))) (node (node (node (lf 1613957) (lf 810742499382820908) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488486564) (lf 1022435875017654328) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510288981) (lf 1044936280431329328) (lf 6510288981) (lf 6510288981)) (lf 3539301)) (node (node (lf 5435957263) (lf 8486484154289517969454) (lf 5435957263) (lf 5435957263)) (node (lf 466997) (lf 999895883695128588) (lf 466997) (lf 466997)) (node (lf 128108541313192) (lf 122060556255302) (lf 128108541313192) (lf 128108541313192)) (lf 783720902088310828)) (node (node (lf 12416393367) (lf 102261293056058) (lf 12416393367) (lf 12416393367)) (node (lf 954873085387358340) (lf 720657308400746516) (lf 954873085387358340) (lf 954873085387358340)) (lf 2007157) (lf 119855827943514)) (node (node (lf 88253503491431971867082756) (lf 8456536160) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6510223439) (lf 122060555862038) (lf 6510223439) (lf 6510223439)) (lf 3391789) (lf 116556688949276))) (node (node (node (lf 1646727) (lf 981879282807193644) (lf 1646727) (lf 1646727)) (node (lf 1071952929991475342) (lf 120960775381080) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14967087323) (lf 7231970454783723536440) (lf 14967087323) (lf 14967087323)) (lf 3539313)) (node (node (lf 14027202705) (lf 918833286741590068) (lf 14027202705) (lf 14027202705)) (node (lf 33539064504365) (lf 1044942875085275148) (lf 33539064504365) (lf 33539064504365)) (lf 1958091) (lf 918829990421299246)) (node (node (lf 102265185779850) (lf 963882476886474828) (lf 102265185779850) (lf 102265185779850)) (node (lf 5973286983) (lf 6936804515414115024916) (lf 5973286983) (lf 5973286983)) (lf 1007707) (lf 810742494416699420)) (node (node (lf 1035923583015338118) (lf 1022408384407977998) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916739) (lf 7969822190140798730272) (lf 14295916739) (lf 14295916739)) (lf 3522875) (lf 774706005782396958))) (node (node (node (lf 11476770955) (lf 1035922479141093420) (lf 11476770955) (lf 11476770955)) (node (lf 12148170899) (lf 666609714825691148) (lf 12148170899) (lf 12148170899)) (node (lf 14967029918) (lf 122058407657532) (lf 14967029918) (lf 14967029918)) (lf 3383707)) (node (node (lf 83418980732527781374738436) (lf 981883681256456244) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228341791) (lf 999881590177972238) (lf 4228341791) (lf 4228341791)) (lf 1957999) (lf 918836587491065914)) (node (node (lf 34636696838159) (lf 116556688949326) (lf 34636696838159) (lf 34636696838159)) (node (lf 6107553867) (lf 127553281441812) (lf 6107553867) (lf 6107553867)) (lf 3178761) (lf 837768490630152220)) (node (node (lf 15637815465) (lf 124809469149206) (lf 15637815465) (lf 15637815465)) (node (lf 134704738771141) (lf 122060555943968) (lf 134704738771141) (lf 134704738771141)) (lf 3457357) (lf 7896044219945569435678)))) (node (node (node (node (lf 1597579) (lf 86868130267166) (lf 1597579) (lf 1597579)) (node (lf 33538124849165) (lf 1022431475763118118) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609976631495) (lf 990906278237306916) (lf 122609976631495) (lf 122609976631495)) (lf 3318163)) (node (node (lf 81605370651179753903570950) (lf 981880382318821422) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 6936804533563976614036) (lf 999887087601975308) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135805324288167) (lf 122060286918718) (lf 135805324288167) (lf 135805324288167)) (lf 9060728860)) (node (node (lf 1677910037) (lf 102263037739066) (lf 1677910037) (lf 1677910037)) (node (lf 13624729795) (lf 127558113935374) (lf 13624729795) (lf 13624729795)) (lf 13651140117477859147826) (lf 116554675683335)) (node (node (lf 10805829777) (lf 981902372954128470) (lf 10805829777) (lf 10805829777)) (node (lf 130306960629901) (lf 7674692293861860409366) (lf 130306960629901) (lf 130306960629901)) (lf 3227927) (lf 112156629106716))) (node (node (node (lf 581639) (lf 8043618180232095678508) (lf 581639) (lf 581639)) (node (lf 8707709976289488437388) (lf 127558584074300) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311441764553) (lf 7674692308155511570480) (lf 119311441764553) (lf 119311441764553)) (lf 3457383)) (node (node (lf 3288604689) (lf 95665968152622) (lf 3288604689) (lf 3288604689)) (node (lf 12416622761) (lf 990893082486964236) (lf 12416622761) (lf 12416622761)) (node (lf 1007727) (lf 1044953874765119568) (lf 1007727) (lf 1007727)) (lf 918828890909671468)) (node (node (lf 14563877013) (lf 102263037919290) (lf 14563877013) (lf 14563877013)) (node (lf 98530627489893313900199942) (lf 999887088138846228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7852564565) (lf 126452897726560)) (node (node (lf 774711505958748292) (lf 1022405085738827788) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 101553310987325458780586000) (lf 7674584212968361459744) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3244337) (lf 119853210615836))) (node (node (node (lf 1646725) (lf 7896161321232462676012) (lf 1646725) (lf 1646725)) (node (lf 11879702701) (lf 122060287205464) (lf 11879702701) (lf 11879702701)) (node (lf 14967070923) (lf 1044938479991488568) (lf 14967070923) (lf 14967070923)) (lf 3506547)) (node (node (lf 1220755) (lf 981883680853704756) (lf 1220755) (lf 1220755)) (node (lf 1423171021246464044) (lf 1044949472155140108) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 1663147) (lf 981880385338818606)) (node (node (lf 119859250872458) (lf 981896875664425036) (lf 119859250872458) (lf 119859250872458)) (node (lf 13490512069) (lf 990893083023835156) (lf 13490512069) (lf 13490512069)) (lf 1941725) (lf 963864884028997660)) (node (node (lf 3825541159) (lf 1022431474152505358) (lf 3825541159) (lf 3825541159)) (node (lf 14430134419) (lf 990895282852429856) (lf 14430134419) (lf 14430134419)) (lf 3350935) (lf 8043564129339985739806))) (node (node (node (lf 1663115) (lf 6862999539014284247086) (lf 1663115) (lf 1663115)) (node (lf 1482805) (lf 990873291277369356) (lf 1482805) (lf 1482805)) (node (lf 193520556703776) (lf 999913479102660668) (lf 193520556703776) (lf 193520556703776)) (lf 3506559)) (node (node (lf 117110136316053) (lf 98964503003188) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243487) (lf 7674566188674247294990) (lf 4228243487) (lf 4228243487)) (lf 909359) (lf 112159246368844)) (node (node (lf 14966595743) (lf 119855223881806) (lf 14966595743) (lf 14966595743)) (node (lf 13758980235) (lf 999913476418306068) (lf 13758980235) (lf 13758980235)) (lf 3293449) (lf 98962489376796)) (node (node (lf 3154485291) (lf 1022418281220735008) (lf 3154485291) (lf 3154485291)) (node (lf 9003002018649834406084) (lf 6936768495413189017636) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3375445) (lf 837756400565698590))))) (node (node (node (node (node (lf 155659) (lf 918821192113684510) (lf 155659) (lf 155659)) (node (lf 12550774955) (lf 124809335013408) (lf 12550774955) (lf 12550774955)) (node (lf 9003002018649834291348) (lf 7674674287159932289060) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3408215)) (node (node (lf 81000833945388945089052676) (lf 810743598894448686) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638464533) (lf 7674521151578461880332) (lf 31339638464533) (lf 31339638464533)) (node (lf 1892579) (lf 122060556173372) (lf 1892579) (lf 1892579)) (lf 95666571690012)) (node (node (lf 1237015) (lf 8043699252721969889338) (lf 1237015) (lf 1237015)) (node (lf 1548465) (lf 7305658328797149446158) (lf 1548465) (lf 1548465)) (lf 7449731119) (lf 116553870327815)) (node (node (lf 14966579343) (lf 963886874932985940) (lf 14966579343) (lf 14966579343)) (node (lf 44535388921869) (lf 6051252714582900473878) (lf 44535388921869) (lf 44535388921869)) (lf 3260685) (lf 954865381221548060))) (node (node (node (lf 106501) (lf 6862972516317008347180) (lf 106501) (lf 106501)) (node (lf 95119232770189) (lf 1022431476434206768) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076770979996205891734) (lf 1044936279760240678) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3490145)) (node (node (lf 711647915559436422) (lf 954858785225736238) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002857885867424645268) (lf 999889286625263628) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076870068535266394278) (lf 990906280384790596) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 954849991481524254)) (node (node (lf 3825410069) (lf 954865384040333370) (lf 3825410069) (lf 3825410069)) (node (lf 97926681115941660810297348) (lf 990874391325884436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2023651) (lf 116556688949255)) (node (node (lf 12013838499) (lf 117656200708182) (lf 12013838499) (lf 12013838499)) (node (lf 8707854107422429315212) (lf 127553415659542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3522847) (lf 6443089948))) (node (node (node (lf 335889) (lf 7822338316140471222316) (lf 335889) (lf 335889)) (node (lf 34637770711055) (lf 124809469542470) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311374549144) (lf 936845484885524528) (lf 119311374549144) (lf 119311374549144)) (lf 3539307)) (node (node (lf 11879456911) (lf 8043618184630142189620) (lf 11879456911) (lf 11879456911)) (node (lf 11585104751533025091626) (lf 990895281510252556) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 614443) (lf 127558114541656) (lf 614443) (lf 614443)) (lf 94567060471852)) (node (node (lf 12550660243) (lf 112156897558604) (lf 12550660243) (lf 12550660243)) (node (lf 963880284776317062) (lf 7969732111551181389844) (lf 963880284776317062) (lf 963880284776317062)) (lf 16443416757) (lf 126452897923174)) (node (node (lf 88859811084653856798556166) (lf 1022420478901846028) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912656949392) (lf 6936768493214165762080) (lf 114912656949392) (lf 114912656949392)) (lf 3473717) (lf 8456503324))) (node (node (node (lf 1646745) (lf 963864884700430380) (lf 1646745) (lf 1646745)) (node (lf 797232803100295312) (lf 5903597691702104670220) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832804045) (lf 1044949475107930168) (lf 14832804045) (lf 14832804045)) (lf 3449251)) (node (node (lf 14161207443) (lf 8043735278220454035508) (lf 14161207443) (lf 14161207443)) (node (lf 12685107381) (lf 127558248136716) (lf 12685107381) (lf 12685107381)) (lf 892973) (lf 837768495663366196)) (node (node (lf 1279039888305586188) (lf 1035940071327170636) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14564270277) (lf 7969840197942238478356) (lf 14564270277) (lf 14564270277)) (lf 1720444884832075838) (lf 837765192095219740)) (node (node (lf 11879653543) (lf 846758100450377748) (lf 11879653543) (lf 11879653543)) (node (lf 46734814781461) (lf 127554086748192) (lf 46734814781461) (lf 46734814781461)) (lf 3260741) (lf 8043591150937750011934)))) (node (node (node (node (lf 1204357) (lf 86869874950174) (lf 1204357) (lf 1204357)) (node (lf 12550758563) (lf 1022420480512458788) (lf 12550758563) (lf 12550758563)) (node (lf 122610110882003) (lf 7674692301558441803812) (lf 122610110882003) (lf 122610110882003)) (lf 3342681)) (node (node (lf 918813498284261508) (lf 918829986730311726) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025196665124454420) (lf 6051252709085342334988) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 13134604257418382426180) (lf 936857579513495614) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 116557158711324)) (node (node (lf 118208171548823) (lf 918836587021303866) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450145) (lf 990895281644470286) (lf 1450145) (lf 1450145)) (lf 202317522370608) (lf 9060515918)) (node (node (lf 53328528777241) (lf 981901273710936148) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912724082829) (lf 7969714098252183502870) (lf 114912724082829) (lf 114912724082829)) (lf 3178773) (lf 102261292744732))) (node (node (node (lf 1155205) (lf 7527082324569524437036) (lf 1155205) (lf 1155205)) (node (lf 103915460010125) (lf 1022420481854636088) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287348821) (lf 999913477626265638) (lf 53332287348821) (lf 53332287348821)) (lf 3424613)) (node (node (lf 1140973581) (lf 963865986225324078) (lf 1140973581) (lf 1140973581)) (node (lf 3825524759) (lf 7674638245168773726220) (lf 3825524759) (lf 3825524759)) (node (lf 15638249640) (lf 999913479773749318) (lf 15638249640) (lf 15638249640)) (lf 1035914784774340638)) (node (node (lf 5973155865) (lf 981886979791339578) (lf 5973155865) (lf 5973155865)) (node (lf 117111747322053) (lf 6493974571253223391252) (lf 117111747322053) (lf 117111747322053)) (lf 1859763) (lf 117656804900950)) (node (node (lf 55528357437477) (lf 1035947767908565082) (lf 55528357437477) (lf 55528357437477)) (node (lf 1712209) (lf 990906277297782806) (lf 1712209) (lf 1712209)) (lf 3195173) (lf 981901273039798300))) (node (node (node (lf 1187975) (lf 918828888695078956) (lf 1187975) (lf 1187975)) (node (lf 8781442908838841073806) (lf 124809335406672) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 190223699632210) (lf 990910677089189936) (lf 190223699632210) (lf 190223699632210)) (lf 3441009)) (node (node (lf 14026940557) (lf 7822338320538517733428) (lf 14026940557) (lf 14026940557)) (node (lf 12550824107) (lf 120955674804236) (lf 12550824107) (lf 12550824107)) (lf 1941707) (lf 94567060717612)) (node (node (lf 14698373279) (lf 954875277631717452) (lf 14698373279) (lf 14698373279)) (node (lf 1646665) (lf 6936768486617095995412) (lf 1646665) (lf 1646665)) (lf 206715971371064) (lf 86868129726492)) (node (node (lf 8486285992611741450374) (lf 124809334849548) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107586627) (lf 999895885037305888) (lf 6107586627) (lf 6107586627)) (lf 3440955) (lf 8043555122140730982430))) (node (node (node (lf 1006739467) (lf 8486484153190006341676) (lf 1006739467) (lf 1006739467)) (node (lf 483379) (lf 6493920523659648335884) (lf 483379) (lf 483379)) (node (lf 122610177982622) (lf 882808885621538876) (lf 122610177982622) (lf 122610177982622)) (lf 3219847)) (node (node (lf 46731190542357) (lf 963869282746941492) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548461) (lf 6124994650483552600078) (lf 1548461) (lf 1548461)) (lf 1941709) (lf 98965106982964)) (node (node (lf 18144022421519) (lf 981901273039798350) (lf 18144022421519) (lf 18144022421519)) (node (lf 15638143177) (lf 936830091722735636) (lf 15638143177) (lf 15638143177)) (lf 3449251) (lf 95663954444316)) (node (node (lf 12416524453) (lf 127558583746580) (lf 12416524453) (lf 12416524453)) (node (lf 121510599237829) (lf 999913477223612448) (lf 121510599237829) (lf 121510599237829)) (lf 3375437) (lf 7527109338470707314718)))) (node (node (node (node (lf 1597575) (lf 954849990877544478) (lf 1597575) (lf 1597575)) (node (lf 33538393350181) (lf 1022413883576811558) (lf 33538393350181) (lf 33538393350181)) (node (lf 135804250415303) (lf 1044938478649311268) (lf 135804250415303) (lf 135804250415303)) (lf 3473755)) (node (node (lf 43432789811215) (lf 918829987938271278) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702591025317) (lf 720652910354235404) (lf 134702591025317) (lf 134702591025317)) (node (lf 1612349146651181094) (lf 122059749982270) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 8926298140)) (node (node (lf 963853893275631750) (lf 102261024473146) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5570601027) (lf 990906276760911886) (lf 5570601027) (lf 5570601027)) (lf 811091) (lf 981901273039798277)) (node (node (lf 10625756950164884619280) (lf 116556689047636) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 121510062301325) (lf 7674593214670058078230) (lf 121510062301325) (lf 121510062301325)) (lf 3326229) (lf 954875276826345500))) (node (node (node (lf 122887) (lf 7527109346167288709164) (lf 122887) (lf 122887)) (node (lf 8707655931444491223180) (lf 127558584041528) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510288969) (lf 846773491130138672) (lf 6510288969) (lf 6510288969)) (lf 3359079)) (node (node (lf 2214731789) (lf 981880384734838830) (lf 2214731789) (lf 2214731789)) (node (lf 466985) (lf 6936804511016068513804) (lf 466985) (lf 466985)) (node (lf 15638003880) (lf 127558248611910) (lf 15638003880) (lf 15638003880)) (lf 810742499852582956)) (node (node (lf 14563877015) (lf 1035930175722487866) (lf 14563877015) (lf 14563877015)) (node (lf 954875284410613892) (lf 7674566191972782178324) (lf 954875284410613892) (lf 954875284410613892)) (lf 958565) (lf 1035947770123173978)) (node (node (lf 99517413499043) (lf 126452293746788) (lf 99517413499043) (lf 99517413499043)) (node (lf 6510223437) (lf 127558248218646) (lf 6510223437) (lf 6510223437)) (lf 3440941) (lf 981902372551442460))) (node (node (node (lf 1187973) (lf 94564443078700) (lf 1187973) (lf 1187973)) (node (lf 1450033) (lf 124809335472216) (lf 1450033) (lf 1450033)) (node (lf 14832853203) (lf 7674692312553558081592) (lf 14832853203) (lf 14832853203)) (lf 3359091)) (node (node (lf 1204243) (lf 918833288486420532) (lf 1204243) (lf 1204243)) (node (lf 33539064504349) (lf 7969930265536739541004) (lf 33539064504349) (lf 33539064504349)) (lf 1958059) (lf 95666571952174)) (node (node (lf 119857371824266) (lf 963882477154910284) (lf 119857371824266) (lf 119857371824266)) (node (lf 5436416069) (lf 7231952420594004721684) (lf 5436416069) (lf 5436416069)) (lf 1007675) (lf 837764092583575580)) (node (node (lf 1384489) (lf 1022413881966198798) (lf 1384489) (lf 1384489)) (node (lf 14295916691) (lf 990893083829141536) (lf 14295916691) (lf 14295916691)) (lf 3244349) (lf 6641611579735509680158))) (node (node (node (lf 13624254603) (lf 94566456492076) (lf 13624254603) (lf 13624254603)) (node (lf 12550824099) (lf 7231790286609372577804) (lf 12550824099) (lf 12550824099)) (node (lf 53332287299617) (lf 1044942878306500668) (lf 53332287299617) (lf 53332287299617)) (lf 3408255)) (node (node (lf 83418980840614172431630340) (lf 8486484157588052852788) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8523341883) (lf 6125039686479826386958) (lf 8523341883) (lf 8523341883)) (lf 909415) (lf 954865384510095418)) (node (node (lf 1288063580436160534) (lf 981902372551442510) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 6107521091) (lf 7674728321559367811092) (lf 6107521091) (lf 6107521091)) (lf 3211529) (lf 918833285130780700)) (node (node (lf 15637881001) (lf 127558583762966) (lf 15637881001) (lf 15637881001)) (node (lf 119311307415701) (lf 127558114082848) (lf 119311307415701) (lf 119311307415701)) (lf 3490125) (lf 8043618172535514284062)))) (node (node (node (node (lf 1335443) (lf 1035914782559698974) (lf 1335443) (lf 1335443)) (node (lf 90673421184014633310388236) (lf 127558583894054) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 135804653068487) (lf 122060555976740) (lf 135804653068487) (lf 135804653068487)) (lf 3375457)) (node (node (lf 81605370723237347941498886) (lf 95663954706478) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9002857885867424759972) (lf 1044923083875680268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 128108608413863) (lf 14899970110) (lf 128108608413863) (lf 128108608413863)) (lf 783713205641134110)) (node (node (lf 2214797335) (lf 7896161328929044070458) (lf 2214797335) (lf 2214797335)) (node (lf 8338874188302428700867) (lf 5903633724897170210836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2023669) (lf 116557293027412)) (node (node (lf 88521290481808) (lf 981902373222563926) (lf 88521290481808) (lf 88521290481808)) (node (lf 8707854109071898132676) (lf 999902481436082198) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3277079) (lf 112156897542172))) (node (node (node (lf 1171591) (lf 837764095133827116) (lf 1171591) (lf 1171591)) (node (lf 1433647) (lf 124808529051710) (lf 1433647) (lf 1433647)) (node (lf 119311441764505) (lf 7969840213335401267248) (lf 119311441764505) (lf 119311441764505)) (lf 3359083)) (node (node (lf 5436088337) (lf 1035923580263383086) (lf 5436088337) (lf 5436088337)) (node (lf 101716906541208) (lf 1044936278015410188) (lf 101716906541208) (lf 101716906541208)) (node (lf 909387) (lf 122060556337232) (lf 909387) (lf 909387)) (lf 918828891043889196)) (node (node (lf 12416458905) (lf 1035930177333149754) (lf 12416458905) (lf 12416458905)) (node (lf 98531217821732469624815622) (lf 1044923084412551188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7852564533) (lf 8926511200)) (node (node (lf 810740302977712260) (lf 1022407284762116108) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14027423944) (lf 990882088712699936) (lf 14027423944) (lf 14027423944)) (lf 3309873) (lf 119853479051292))) (node (node (node (lf 1253521) (lf 8043735273822407524396) (lf 1253521) (lf 1253521)) (node (lf 11879702697) (lf 127558584303704) (lf 11879702697) (lf 11879702697)) (node (lf 999920078253867210) (lf 936849882932035640) (lf 999920078253867210) (lf 999920078253867210)) (lf 3252619)) (node (node (lf 12013707411) (lf 98962489589812) (lf 12013707411) (lf 12013707411)) (node (lf 1423171020843745308) (lf 990910674673270796) (lf 1423171020843745308) (lf 1423171020843745308)) (lf 1071986468854513834) (lf 95666572099630)) (node (node (lf 18143888187405) (lf 8486484170782192386124) (lf 18143888187405) (lf 18143888187405)) (node (lf 14027399367) (lf 999900282278576148) (lf 14027399367) (lf 14027399367)) (lf 1941693) (lf 94564442800156)) (node (node (lf 3288670245) (lf 127558583697422) (lf 3288670245) (lf 3288670245)) (node (lf 14698569923) (lf 999902482107170848) (lf 14698569923) (lf 14698569923)) (lf 3547567) (lf 783713203023888414))) (node (node (node (lf 1155085) (lf 810743595673223214) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 999880490532110348) (lf 31339638579237) (lf 31339638579237)) (node (lf 1585320401054597152) (lf 1044949475376365628) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3539327)) (node (node (lf 810731505810817156) (lf 98964503035956) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8523341871) (lf 990879888481452046) (lf 8523341871) (lf 8523341871)) (lf 8523735143) (lf 963882479503720524)) (node (node (lf 122606352326807) (lf 8456503374) (lf 122606352326807) (lf 122606352326807)) (node (lf 14698504387) (lf 990910675210141716) (lf 14698504387) (lf 14698504387)) (lf 3326217) (lf 98962757812252)) (node (node (lf 3959791659) (lf 1022420480244023328) (lf 3959791659) (lf 3959791659)) (node (lf 8117540287063797563540) (lf 7969786163542802956324) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3391829) (lf 918821190637289502))))))
set_option maxRecDepth 524288 in
private def p21412 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21e0138086821700e408540f7805203da04dc0370135027e01b809e813b00dc04e40a1806e02820e3c03b038d03e601480f881eb00a407a46378aae334a19fc03d067d0cf601e833c8b6b19c42da45a38ce2168a2f8c6710be117fe33885fe8c5b19c431646298cea190a302c6750c6d179e33a86048bcb19242f345b18c9216c22c3c6490b0d177e32f85e48b27197c2c945c98bbe17222ddc5df0b75169e2ef85a68c0718a430145f78c5217da2d2c6290b49191632986448c5f194c328461d8cce19922e2c6670b89180633386008bd3199c31745dd8bba17a2307c5dd0c1d176e30e85da8b7f18742df45e38cde178a2d9c66d0b65147632e851c8c87195c28e44c98c8e13222bfc643099101362bf804c8afb15f402645778aee01322bac575009917562ea85df0cfe348a6bfc4f7092f121424b46138cee19c430984528587155c16142cb8aae0b2a162c55705890b262ab82c888a31554228444f8aaa113a229c55508a5124624184908927120c249422389da088a6b6c4891ad935460208d509a8b00fc6a24d1583ca345268bc0431a2d344e0228d129a5f081c6974d0b83ca342a680c0311a01340e0188d02845f01cc11741cd808607320e8c04303a1075602181d4869701141a5434d808a0d321a4c04506910d1e022834683a7010c0e941bd806606f2668c04319a102460178090811f00bc047431f89120c7a081c03102050406018810081ff00c407f40a9807e02a2055c03f015512ae24384aa822b010408a41178082045a08cc0410231029601f80a4814f00fc0534093805e024a089c041022535f601881048953121c25444a7890e129a252c487094906ee01981ba838700cc0e141bf806606fa0e0c03303810cce01a8332866300d41984337806a0cda19ac03506690ce601a83389ad300cc6b441cf8086073a6bdc45502b135e626d8211041e14cc6bbc3db07ba00926bacc2118620abc5cc4d73808a108a6b8c3d1080535be5678b7102be2f8a6b6c36106ce0c7a6b5cb8302be2b8a6b4c053002a06fa6b3c0110026055a6b2cccd0c5514062428501038a125a2dcc6530b71358e1ba8cce9ac30f3422745f98ca617e2318c55704020bcc16145c78c62194c2e3456f8ade14726afc1d9143d357632986308af3197c2bc804c8af701342bd81b49ab704d40354d59882210640c445998cda166232cc6710cb214726abc40b0e11164633785909aab16ac0cc4d5381b2042a6a8c1370225353e29f865b8cce196c28e45c38ce2170a2c4c66d0b11182e305865f0b55160e33785828e6b0504068806a8e671cd4399806a8c1b17f41f545fb8e721cec035457b8b5e15da203c04d0af618320adc60b0cbe17ea0acc15b003205621ffc3ff0a46101a6a6c18d08f9352e13c827706f915a62ab82f70ad133be23e861199de1842304c6670c1112be1e984ae8b6f155c2db4d498bbe175231ec6530c7934762ab82f71a39351e2ab845089ff13fc2b24d45818e029a196c52504ee0ff419680249a8713b40418c709a830da4035444d879a113269fc5ad1a7b15ec0264d3b893e12ca322c645099134e61d985109a6f19d43084d35897e1592313c06300ce067a2b6c5f10ada188423e45718ae2189a221c4f90ac911062a18400885310bc20643d78882019c22143d587aa0f5c0124423885214a421145678a0a154c17f85668c7f07d425941cf890e122c0e745738ae618fc26446198ae21862339c5730ce6339a699c6710c250df61be837900490f0e1e186129a6300840ab4d2f85d213c411a463b8c7619e2696c489091600922fac6530be934ae27383b306e2020c1c54d29999a192a693c4f31789349627c8d238aa6159a690c20b04a118ee333863a9a3f135c17282d08c8319042644d1d84de0b0a68dc20104de0b2a2b2c5530ac9346633986750bdd345e0e6850903a1345602181cd0a1233ca2bdc6490af5344e18c8348854f00cc0f281a3037d0a7614e8525054d037e07080df0a65344613882d09a1f14ac29884209a1b103c20985329a17068c0de4d09853a07c42594d078542151c19a4d0583ce079411a4bc5840e137a5e0cbc503b22f02681c0dd01fd340606e813b01fd33fe20f841d0a6533f61af83c499f701141b1806a845f08bc0464cf9811a023c2798234811b00bc04645af8cde16ba679c1e50086068c0e845f38086079c0e945eb8cda17aa2dbc2c90a36114a111c1b305b6088a2b5c553060215aa2b7c65b0cce173a1c6c55305f633cc1634223864614f40418483092618bc2b785b70be6088c263838c99ef05240a680248b9719d42e54cf58aa609bc1658cf399c6159a678cce508f133be33a861e878715b433b43bf877e018c1e14c7187620dc41c54c6f98de2b041c48c7099db0ec423e45cd8aa617342e9856d0ae219dc30c8565097e1142111c4ed044533ae27882ef0471337e241853f09d6337a674c271054916762ce865f0b19339e2a985030ac90b1e2a982fb05b207fc1634ce5999a187a0bbc10902ed338e33b8ce18ce21732111c0830445337e0d9849299bb0ec423c4cdb86d212d266cc18d08f5335e2a985690cee15b4309837309da335428b844c99ab154c28281fd0ace132433b86418ce21902669c26f0591334613b81d0999f15541e5844c999b19d43394ccb8a86158a257c46308bd12b62568069095d) (ReplayFast.packedGroup 6 0xf1a4e7ca07139e057c75089ec9c9f033c7274ead8af23ab211bc5bf04b507ce0a1806b03e607bc11b4ebf819e0f0252dc14d029234b2523c1ef037d27d65238a5b081627d275ec0dd00e634b275dc48700ce01942584eb987e637da75bc37508a13ad61b68eb381aa0f1269dc3631a75101e203843a9d63132c26882509d5f036c07f4419826e10641b084449a7707ac69d44a389460742756c5ab032d3aae0f481d0822f036c09881169d53068c0dd4ea783ce07d4254420f84ee083c16845dd895617742524ea5876e0ed44474ea389e608ea750c13d1a053a7e5648c150432310a74ec4351cc7398c23d4e9596022e4c0ba8be49ccb39943304e8d86f6117a73dc1ef038535e62a48d789bdf121c2a48dee9cef100c1cd84009bdf0f446f74d538cc2153a308c6111aa537166e286229aab3a1c286476f8c5e14323b4c5791aa91d4e172877309f21d4c2b286790c3a13e43b78e7b1d2a152c21a876d1d0a1da47468e769d0b119c66547538ee613e43b78e7b09a2138427784f10ed21d4c3b883b70a1a36847424e8d89c2139c74687529d37118c6654e999bda1242746c76f0ee613e47468769076e139474bc50d1d2b192c749cccd08853a466f6854a9d1b1dcc27c876f1cf63a44665876d0ee210d4271854b0cd235743178491091e143428781ad06420ebc12b8e8c9d231dbc73d84670eda10d4747c4431b27364c33c45c38b86198a746ce47073d3a2e69184c105850f962e2861d0cb60a341f2854e9d131534743c61d0c9d3a163b2864f036617a42484e839aba185a740c5f70c650a0614086289cff09ac3144e7d8c4611e273dc5370ee139e627c84e51cef0edc2864e7583fe0b0a739c2570a1d39c630c867d0885043627c810d1a4539be11a823b04ca023a0bbc30102ed364633d86791aba1874248854d035a3642733ce670cf539b61388ce9053e04ec080462d8c5a1932708ce110cf139ae2488ded0a9939a61e884469bdb18b433146559aba37b22ddc5bb0ca906de11e8239036e08240124e678c5e143a732cccd0ac9398e67285649cc334a42b24e5f876e11e2086cd290a19039e00f8019021a380a072c0e701ca14ca72ec1cb1cb7142412640d987d2036407b43a9899613541d143a18752133c1d0439d873a0e4426f4e59804e02ec2ba4e578936105c1a54e55816e009c01c80d90aee1644193c15f01e906c60d883269ca70fa418a83249ca301942234e4f872e0f1a726c0cf078911861bd84608a53147c29484009c97132c26a83a490bb10d4219885c9c9301a403083c49c8f133c26e82349c8b13c41ccc5450ac50e3e1c7839909bd0fd60fb8dea87db0fb41fa85329c870e4c1e04e4181d201cc166815c9c7f09d415f4e3d81d214ca71dc021068d38e606c80f49c6f069c0df429b83e2007c06f829b037d38d60f281cc800f03cc00380849c67126c2594e3181ba0402717c073011d38b603284b69c5701ec0ab409d80de027404385830b1538a618c83349c4f0fcc0804e2580be111a711c3f50669388603880c3014d387e28c8e1d9a46338c1614e1b80ea3866067808e9c2f07b40df4e1583de06f2709c4950965350601a8d409c2318742a64e0f8c521982706c0b301622f2257cc0bf016a2be2705c029005a00ac5a14e0986b6294a703cbcd189f313c23b8c489c0b14e429d88ec9c0735dc2124e018c3a19e26ffc1a1036937f611481bc9bf727bc1448a149bf315642a18335073d37de09e8d7c9beb10bc0788df387920faa2f3c0cb012510a621785e7085137361e48dcc9be3026458845e788f6179c30f4def8a8e14ca6f6c1ad092137ae1b784b69bd306cc29f84909bcf0c046924de584d6196a6f1c3030a0a348a6f0c2e31b59377e10182389bbb080c1284ddb8406137a145c1b3051537661e5844e9af309c46bc8d109baf0b342994dd5878611426e9c5ff0ced37462a485329b9f130c2294dcd82121036218840c9b9704c4089463b8c7614026e4c549094d371e1058da09b8b18742a74dc38bae164c0794d3f9a6e11420c9cd3f032537060348065089110a61e484289b7f137411c4dbd85ea0b1613782c483a707a40e94dbb80c201940cf4db987a210026dbc05f078d36d609981129b67017c2244db185ce158a6d7cce508f536b610382d09b5709c42994da983fe0b22300c6010c3a196c1f582810a9d369e1038da09b4b01d40464da3836e08d26d0c2e11a2134d66668d3508a5367e00d827a9b3b18642274d9b87a60ff2106c5090949028e10680a304a1366619983fc8bbb07ac0e6404d864a17740264d978a6e123a6cac6050cc1364e30e854a9b230acc14f4d8f8a6e15326c6c1f7096916fe2df857c9b1704ec07f4d8984160b426c3c27b003605526c2c0df01fd360e03c80a684c3098412f806a88c311846c0c3d308bd358613682ca9aa710d423c4d1b81a6067a683c3cd19f30dcc2294cf588ce0cd2669c37508a5333e132826300d519d630086148ce3038c089466f8a7210d42a5466d86e61142333c3d908bd199610082ca8c73190431c465f8862152a32ec373199d0cb613c832c8caf00d468345b786e616da329c02f19f1194617b8cf48c9300e46a946478aa63582226c5550899190e1798d1a820b00bc082448f8906123a079c02901e506d601581b4864b00b41924327805a0c9a042c0270109)) (q (ReplayFast.packedGroup 6 0x182c23b8c3d1c8631020ccc0ed01be0f840718b990092075c06b8019144203dc2c78599033230e40708c3f1dca05b462183f5057e017c09f80a7178e3c7c58443f586d2004c007801f00320f5413a8547080214cc22a84b30a9211ba070c3690286038479642999bde12ca0ccc0df01c62e640eb8199187e050c796836f01c3178c2598e3f1bdd037e0708b4f188a3c8413e80df1876038c5cc80211df230e40cc83f5187d03866228f2104ea075c00f8a2101c20a6478785331842127624e81d08333102c025804901b20fa42c785950b2e17ac2f2860f1e6210ea003c199000e16a279ac39b188117b609d82be8bc7050c15f41b1862a012c205833f0bda16442f181b09e43075c6228e3b857e019c25b44a3893e074206fcf3701be2d3c71d8f2081bf075c00f8a210276037c15f8f0f0946308271dcf35187e38ec2048f3701c62e640258049008e075c0108a21188a3be461c83e90c1611dc61e8c4319fe33f402f8e3e8c17182c0cb4e3b81c62e64024804703ae008479d81970b52164471d806706ba0afc61c827d01b13cee23b8c3d06be0d1a79cc1cd18413cde2ac8c40832f06640cb815f1c422ab279ac14306c21114799c41118853cc602581d7062a0cf419f8325092a0ec4259836d187906c6025804901b20fa40d84f2f9df230e2796c1431e570dbc2234f298736023a793c14306de1112792c0cb011d3c8e0538b089e430c345e34f1f82de3c760718b989e370f841f4833118713c661868c309e2f0d4c19e4f15871231041f78c38823305e408c4e2182da05bc7108b089e2701c4061808e8d631acc358806a9e230dac2234f0f83ba0764618829517f93c3603986529e1703747134f09801e004c035400d801a00440354f0781be0402148c297052214ca003c583000d0f0606983c09e0b0dac781c411068d3c061cd83ef06613bfe01e831500993bf61b683c69df70a440df407780ea01dc26f4003805206642d485ab0b2215e400180f49df30da419a4ea983ca3aa206ac02901a93bde014812906b6035277ac0c301193bce1e8842a9de300bc065806a9ddf0dac1e04eeb86a20c5419e83250bc617b2722c2f11c8917861a780630bc2394c1c1808e9dcb102c0854ecf86d212da305c60b0875389e09e8e269abf00b41ac8d3c945f15140df4a0d881627da4f1c9e3141a28bc14489e493bb02c44ee4d058482096a507c62f0c2d176e522835714a50d366af8a1485bf0a246ff40d59a7a165407a408585de136c278808501aa08ec0f6823881ab13c426d82ef010a3414032806100a61224290856305be3b6c50780d50bb2149c2968487042601cc7178ebd1a5a119c1cb80e308923b3c0f689ef0692109c1a685db02c23b945174ecf80ca014c26d85d9199e08d2042c4f10a420bbc2b180d509b614bc04280110026013c7678e2f08ca08a2767c05100260044278852105de158c26d852f091608ec0df82a10202118c114c2d102b9021627882ef01aa3b3c76d8a0f09b617640428229147a0584775408589e20bbc06a85211db6283c26d85d90a5e122c109823b037e09f415080dd1a5a01b40428eed947a370e0b189d28bb300cc017823a85bf3b6c50780d509e2148417784db0a5e122c109805500ba01a47678eed045208ec0df827d05420374696806d010b28f416f85d90b0e274c05b80848453084c11480731d7a34b406b8a3d1dd628dc09289e31b860b7a776ca3d02c605844e98eeb9d7a27ba767c4db0a5e122c2908239046a3af47674ee9827a0fcc2244cf599ea0cca767c2a1037d283e4f4830f0a5e136c17784f1046a03542908a0f05420a9c7674ee5890e12b41428a3c9d9f121c2568a37090e12b45218a3b8556287a507c4f109b60bbc11c80cb0a42158c09c8ece93d3121c2568a0a93c7283c4f4828313c5283e1428287141d28e651c84771475035606a8edb890e12b22bdc397011d06860d0857a9d9f037471784670201035618680d49d5b02dc05f89ca800f164400340d589e20bbc26d80d5061608d24e3c3fb07360cda06ac4f10a420bbc2b180d5138e393e1cb83be938f136c185823881ab0c2c06a45db87ae3b843d887b90862297a2bec57d138e057c4f4457d82c23b9206aca33052a09f40f780d505de121c245821303a2282c1a6cedf14a6287c4f7803b024a00a405f8a491db60d4c2ed857c86970044027808e81ab13c429082ef0ac6136c06a834d061608d40f9c2951465035602284db090e12241af834b1c9e08ec11c803303de03540f98ecf00d50d36243848b09120d2403481d109e2136c177830b047214842b18073090e12241a480630a5a0d841a6805d008a149c0478d2d08ca3ab407184249d5b3b7c243848906920d841a7847302da282c5298ee113de02fc76e8029024a3ab2773c07101513b960b189ba9dc73a1c2874ee194a611dc52f4edf9456076c50f4edb9db628f276ec03b143d3b6e0b082de9db30d84224410d89c6043276bc1391af93b562d285d29d5f0374081413182623aba519c48b148d28c65198a3107122712769c019011d3b4608f810a9d9f04d4766c5270a5a121c2448349084d295e243848b03a1293e527847714ad3b2e0f881be8ceb19d41f54ec9879a113a763c48907de0cd2343c6850d0e01aa762c3931d870d941994ebd80623af2760c13b1af927b61b280cf072a) (q (ReplayFast.packedGroup 6 0x606100865082ff2c6465d83ab1965041e279808d074103de0be845e81eb11ac33340f3823a38e2005c00b1e3903be0758e3c81cb01bc077400b80160394618400b820e002c1598d7503d63112077c0af010d039600581f71889036611384de81ab0e3c047400b81ba002a04bc36100d5020601e8768809705fc0cf400b80163112007c0cf0af5002e5a78013012e002c0928129178e03dc61f400b812e02045a780d70026003c0058c3f06de03dc5e3804b00d6111c061840916123c7c06a86491e3903562cd859101ea0f84224404b826e050c24e8b988017025c2228081169e012c06b800f0042035407a858f0b2a16cc2f280d901ca0e0c79a8c3906b2357c72983251876002c1b18cfb1a7612cc6108495038e08fc0778bc701623b9c58440ef826604fc6ba40e5969e020422280970042035406c8ed281c30db425b40d98096035c05680cf1dee30f206ac3e107d230e4620836907360cc204bcb4f0102111455680d9012e038461f8129096e012c06b834f06da0a5c06a40e1888a012c06b8013001e00841b78e231872038c5cc811d01c201ac22380ad01aa0d447998c3a81c30474025814105222f1c61d83511ca9025e5a78a21012e04740948127173230fc618849f01c9025e55680d901022d3c06b8013001e008407a8097015a02dc05d80af178e30f4584836d053601ac61f813301e630ec07080ee81e72e642c7859901ae0064772816d014d03be00c8013001e00841a380a70302039a04bcaad01b2020406b8b4f088a012c01080d5069e025c1c180f306b203ba079cb4f01022ab406c80970706111406b804b01aa0d3c0108c3f01e630e419883ef188103ce010835106ae0cf461d40ef866630e204bc44501ae012c06a834f01ea16542c38013001e00845108087001201bc58480e301d603a45cc8533012e30fc72b8c3b06a630f40648596812f035c02580d5069e03d40148021012e30ec070c49b069103665a7802107c2036461f83e91e5d03661f0808101b22ff45a78c4106de03845cc8137067d038608e836f0052035c0d88bc7016e038407982871862050c22440e180720dbc02580210b2a34f41488c3b06a20d4c61c8c3d07260cc2040c0d9169e02041f080ef01c62e640708197187e06c60a08448832f03841f0802107d20cd461c40f786de0fd2077c0ef07c200a402580d7003200845e3815f155a3104071823d173200e40708e2101ee30fc7808c39032e30f41ab8d3d0b3e0a647684197819e0e5c70d865281ef0fa478d839b187102065a780290096035c00c81b101c62e6408e8081178e057c5568c411c4203dc61f81b5187608f40cb835b06b230f461c83931c31065e08e80390052012c06b80211a7a16b42cf8ed108123cec0cb423d815a02fc7178397187906d601c835508163b942cf85a11a7a183c0c8843a81ef2f1c710811d007200a402580d7003200847808c39052230ec1a880f7011e017c0568d3d0b3e111c2048ed081ef0d441c183971dfe02fc61e4081969e06c40718b99023a03645fe80290096288407580e9062a2ab462080811e1202b40698c3d01ee30fc224844707e23c541f785331872105c1ab8eff187503de0698c3d015a047401c80290096035c1ad8d3d0b2a03dc1438f1881032d3c06c81b101c62e6418a8aad1882047401c8bfd0052012c06b801f028204fc61f8c31053a0a1c07b85950b6202040da8dff0016308404b84a31875025e1aa80968103012c04080831a7a357c1ad8c39187a0e4c21b88d2846708cc268823c862b04745fe804b01ae0064009801f1de2032c046813f0ca6084c6188203050e03dc2ca85b11bfe3ce20d8cf1d01c30dbc61f812906d230e41b18c3b062a0db461e834f00c6035c00c840b036217ac2cc8f171dca0eac07040d981b23c7224fc41b1e59111600f803d007630ec2518c20867f111420a8c42867b30f47828c42853705040698f0885230d8c0108f031885037e02f82be81b3036461d8363020e007c0df827501be342424f8d7481bf007c0df836300422884259849b05220f741a340d9969e047401c80290096035c00c8013001e007c010829b01be30fc06c8c3906d23be419983e107aa06fc13e854701ee100473b859507262ab469e8297817630f206cc11d0052007c18a80d9012f102c01c804b01ae00642c785950bd6166469e833d1dca02b404b80e182da3c8a06fc29b169e047401c80290096007c510836f01be30e418a85a90aea17ac0df80e104ea0a5c684849505320cfa2d4c013001e02b42cbc06b0286127661882ad186d0a6e1aa8351187e037c61c429988120f5a14bc27506de0064009800f003e3c9c14b84b31aee3742070c27506de151c15082991e59037e1b7801f00423be40df827501c2195a06cc0df01b106c608e8039009600641b68369187a30e472c85e11559037e13e81be8097012c6188c4503c22ff40ee8c2103ae007c51080df093a0a6a06fc1b101bd0fd60a08ef08363012c13a81998a8a0a8206fc01f009630c40f08bfd03ae06fa025cc450026003c00f801901be0f540eb8a2103322d3c0258c3b06c6128c61081d917fa06fc7198290833303ec2f6404b803e038c5cc81d7033209f42f18c3f0816012c61c81bf057e2ff40338e130361012e0eb80df07c2038c5cc804b0092011c1b485e3187e0afc02f813f178e) (ReplayFast.packedGroup 6 0x190c1f2466585520bdc13786651e210b0e16c82c29e23373447d466585520bdc137854505da3c3c7888eff09e234ec17b826f1a4a0f8c33b88b919c2199269dc25d1a75191e17b826f0c8e3492788c2a903fe0bdc1378de505b2165627c85949dff37344394de58f8a37361f18d249b9707fc2ca4223844621da32fc01f02a918a607886291e5918261d989168553245c154892f12723c4422142a992720aa430489290792110c6e586788c1324e415483010ff2290448b89091c6624d2154c9390a72349433d86790c7a187430489370a9a35fc1548f348c13349433b8d331dfe349433c865f0cf635746e686088cbf187432f89289b9b29044848e59126918262438d250cf218242a985390ff2373449483d90a92379479ac3e31269379628d851904d237942a285329b97182430e840d9b960ab42064f338a9211ac1ec842b084212940878574886314e42184f318aae25fc45d85078402141a797c5691b9e19e425d865a9d233a442f54f2d8b820a32520c37b08ca03d2218c3c90862290432d464799c60b2a2b7c453098e130c2b782ca8787191c1e185649e4f0fd40ae4dcf8aaa159433c8dcf0ced3bd629c83c91de93c960398f24851f06cc6f485c7051d3c3e2778f0e90670b5c16c88328ccf0bec3334b4183660b6c5a04e1d85f214141008e1c9e4714e41e484310c521832790c4e309f219ec13f862f1066221478fc2590a1d09fe271853904fd3c7612c8c2084ff19ec33c83e31aba1874248827f0a993c6e27384e51099357e32d861508a50f8e24185530a7219ec33c8d5d0c3a0f8c32d457384b213f46af850e8a0f141c1b885729d0b0dd474244d789ae08e21efc37f07be117a318c26d0c613c6627186449e2f14e42a64e6f8a42165c14f4d699ad239ba46fc8d30766237a111c965136a1f1c11188fc9e2b00cc01882a49e230f0c6b14f0f88ca158a6e7c65b1a66373a745c5cf0cf23a2a321c4c50c853c160c4807901513c0e1b384489e03148c2154de59bca232277fc92f1ac6245a77dcb13174605bc5f14e4387ea390a77bcda30bb918461da86111ac538b62ba836f1c593bd6707865e9bb713c40428dda9dcf31e42b08cb89dcb18bc3124ee3886a3b4e29c8e911cb13b4612b81ad1a5d3b1e1bd83a49d4701dc0484e8981e21bca742c5070c890f8e2a583e30bd53a0e0218045095539d61b9838a87cb09ac1f243eb81da0faa301c083158d1476301851c9cd70f64299465f8a72197a6e5c5391b95399e27d8e349cb30c8c2f54e578016057c5568e5580e60572729c019020116ee2dd85109c8703bc0ae4e3f80ce38b271ec1b31c0138e6271850c9c6b0ecc2864e3389f6138c19183b31c5317ac316c62d0a19351662c8ec116d134ee1018d451a76068c11a4e2589c63b8c5fe4e2383f61912710c5570c2a186c32d8d49098a0b2a1f2c53907c90cc61b383309c3f00cc0178232870f0e1c2884df9864637e2110c08309da088270cc1ed0379384e5b48ac702be2f72706c16517b904ee09d8e309a7313ec69c4497838a125a700c4e31cd52a060b08163150137fe03b808e9bfb39bc039823a9bf3138c2f5862d0a1d37b606680928a7b0d9c19a448f8a7a138c1e5832306e6123c74184529a630074698431b86360cc26e5c4310a9d368e0228345004935d606781969abf18b46f446058c0a192a621cc4308bd354603e80730749351611c8f13049534ee11c8f131bb93476020803f031134561268d4504a9344e6878d510855125e27b84971b2a1532685c3a1074a00d41be45b78aaa0f2c32c44c986e613243228d490c2e16da309c565079a184a32ac53709c6308469282570cf6195411a4d0984e2342406e8ce91c2a0a82684c2711cda06f403281ef02020a82102c2051b4532ce6ae862f0922085c2874c45841634421efc38100490dfe1ef837f08bd310e29684de987b081c11a4c3b9c22349261cc1f7096d308627c84e31cce34925fec53f0cad2e662798ea31c2e08e258cce890a1d2c26275853f0cae37b46f44af981060b6c5504ae980e60242510c2ff0ecf195c33fce011a4919c615384448ccf09b416a8e748caf0ad42a64003824a000a196c5310659194e2928de08c9313bc6fc40e780b2039a06dc0db1b95190e25d8e1e858709bc16140f9824e03e2307c17d033d0b7e0ec82de864f0494193409d815e027219ec2e70679182e0a08f108bdb07bc77d45eb89c6365a2f2c1ed1bf9178605a8e0c8bbf030457c45d5823a19222d9c5570c85041609c81048b631d4c3b345ad80e23bd22d4c35d1c51169e0618ee68b430d9c763459b89de3a120d1c1a31a2916661ae8d128b2f00cc685459585ee175468e42c383fe0bdc16143f184ea0fc22c7c15f16a9161e27189928af711441e18d228aeb0dbc22441bb83da06ea251c1f5096d127e0678092893b152425444958072048c2bc40c98192061c6c14325825e15e2002c02d0bbe15e4002832488ff03340cb40f9850e03e2222c4cb09ae08d21fac07d00f6137a1f8c27300490e3e0d18e34868f119c1df425380c63892125c25309ae092a19fc48509ee15ca19ecd110a8a13442b1431584060974758823885370264574417782ee169c33f856a820f041c1cf429989120cd214bc1330ce10a462218ce508fd08f60628d82838f00740108154836b032c0cbc0730119)))) (q (q (ReplayFast.packedGroup 6 0x151e74888f1064219ac2a3839e930b1e8476987c88f3713dc3cd45c39a5625f22dbc0f70b6e26144d843e38a720ad41f185c30a9d2616111843501ee16dc27188f10cd218bc4be894789f60ed428648eb85e6221a2dbc22304de14e42db86630cdd229e2808d950cdd211e30e83b51cf91e6e6aa866e8e4723fc38cc4831c1e23c238bc4e51a711c0627d83b51c71195e25784cf1995191e4c6843313090c6618c83328b9b0ed42884595876e1394288457b89f214322b4c46b13d5151e2b883b9875e11e207ec54707fa100419780fc859701cc012427b81de09ea161c33308090ade29d865681ef0c5c17b8d450596166c07b82b70f7a1e6c1db810d0f7d0ade17b8d250cf635746a282cb0b360f8407b83b9058604342f583b7005a1c0415b42c385ee349433b8ce105863514165859b01ee21b471985b311650ee617b8d250cee3384161867b1aba13e46a282cb0b3603dc2ab886b12b613c427289a90906043447585ea85970b2c18bc2f70ad10b2e17b8d250cee338416580f70f5e1c5c38c898d0586217c2bd8e4508d20e0c4c782b785ee349433d8d5d0cf209bc2ab84830a6e308461d810d0bd6196c06082b9056e0ee418b804c8af70bdc162cd250cf21874162456984de17342bd42cb81ee088c21a853905ee349433e857104de37347978de512f50b164c78bfd11cd03de6a282f70596166c2a183d308c6332c26784f10c8e2ba40ff85690cf619e433b867d1aba18746708571058a165407b84310fa621cc3f5884e886317ac4788321085a0ff207bc0f7086116563af87611c961d62218cbe302c62b3a165cd4505ee10c41658d250cf219dc30e8ce10e4616523f5c3b71a99165617b8d450aae3ce42ca8947114e349433e8571021a353440a42cb8862351417b8d250cf219dc30e8ce105961c8e78785451e6e0b145fe82d70f650b2e17b8d250cee338433d863d0862351413785571e720b0c3f58545059610b44a38433108e38cc391810d114f0ed41db89408e471c8c3908989114e11ac28089eb1331251e692867b1aba13e44c9894f0b0e2184241810d0bd613c4475c3851c461952165cd250cfa15c433b8ce10cf2187433d85f511e2264c4a888631c660b2c47548f18a6e152a3f5c2f71a4a19dc6708f39058619e430e8d4504de1d9c7988e330fd62ff416b88eb9c3a229a3f5c8cf1c9623aa218c4310446351421a82f704de3734692867d0ae214e433c861d0a9e0ad43f585451e1e23c2165c4e51e76131c16547eb8efe33643f544319a8a10c42a28f0f128e088a79dc3b70902058c1c5494785ee349433e857104de373421a88f188f20ed41db8946919b0edc4664431844610d429c82f704de155c6928dcd0cf218742a782b51e76235452083d7086223c279dc2f7086a349472fc67d0ae2397a3b3c99311d214dc3b3459585b2165279cc7b10f66392c3cb4847908e392c4314cb38a6e32ca79bc8e911b223ac1da810c9e6b19f42b88de49e670b643bf4f3190c62ff4418456f8aae14e41e5856e9e5b0d9c202457b85961304263857a81fb03f40354f2186421012788c53709d2124277fc20304693a2e21984789cb30dcc7104e4b876e0432710c51708a537961da84788b2b07fc2ca43e38a7209bc1f14d4585a60bdc692867719c20b1206fc06101bd2e662a4834308410606282818093d70f642a4865d1d1610822b7ce210add1996796865d890e37422e0c3b30f4d088616c822087c70ad407882d705190af62658e4b074e0d941e242a981e20b6c5b4429b857a06f2111c2a907c20f8c72c88fd0446194c3e38eaf01e2197445d897f0b8226b40a9814f104202ac17e829a8b8309ac29c85b70cc62ff44da422387c6396447e826b056a0aa4172853907c221dc3e38eaf01e20b6c4f58b63051a279c2e08e7f079626b40a7882105fa22ec6c485251e1e088a247c05f04cd0f8e72c848f09e20aa417286530ac637841348207041e0f841f184691bfa053c2f681bf03da36ec18843e39e1e110c29c867707c616dc4d4465d9bc209e410382e5041e38cc12e8f0f173234bc04482a70bda055c125817b0621123e72c848e8b6f34cc1e58453098616da247c2a907c20b94757848f0cba22144148b091171197617f85671e421f1447d8f3110e5123e15482e51b1214941348de51dfe0c04332814f1a8a1974439848f1099197629c8f110cba123c30a87c511f6171407882b505b60a32788c8d31612258a77fc4f90a723c3c6a283cb1b9d37961548d8904d20f847578de51e223bfc798c0f105b62d8a72cc2a905ca083c1f085451b4e34221c3c4e504b20e1c10f4d45935223d4584886a827f04fc0cf4665903a1f4458487e88c67112421345f788ea117a1f2cdc711610aa61f289b50bee0f2c154826f07ca155c29c84830cb618546b1897e8bef0f944d682a904de0f9429c89b50f8e120c27186651a8a11944b28e590c5618cc2fb8f311c6621dc695897e9c6713c469d466585a60bbc17688770cca23f26a2c2a907ca0f844da87c712fe38cc4b28f0f0a8a23f415a82d701e235121f2c2a904de0bdc69283e30cee13e41f28539135216dc26286509e5f0f2c13785571e5d3cb67998e8b84e60d1467b4dd187b23742332c0f1051d190e1bd84651e1e148c22f43e58cca0aa41f282d705ee09bc6f243e5856a0bdc13785571d16) (q (ReplayFast.packedGroup 6 0x5944ff8561140d040651c80dd02020fec79c8f3b140e037408083fb09b21334244813902fa340c79e8333074a35446968da702a93cf60be86269e77037408083fb14c13ce606e810107f62984503813902fa346a080c29900ce040279bc179033d3cd6293852d008201142134e539ca60232774c397093d295e433808312a910561b58ee88597134c26d84870916295c6dd817b04a20752124c48b091200bc16541cf83ce09240e74137826e10542234a45843a1d5251dc6630a9528e676d8a4493ef28dc50a82831479275e05880bd13ad1d1601f804304a9071604289f7038a121c51c82ed095a1d1451d8a369473122c04281c113ee071424384ad146e0aac50f8dc3147215845314dc3890e122c0f381d085470a8c3794d2d9d7a013c0cb4a4389b614bc18382d093ef121c2568a42838b0c1426d84d306161d1c126830d1db6121c50f8a3d1456282c52181c504821b8c15889f701c634b40398dc30ee538267048a5e9d8b12247624747890e122c75546e5890e12241a441c58e8e07143724f31828e052c69648eb91d6232a6d4cda912a538660fa8de29427122c70c4a11942626fc1c48a109e5f1364266848919ea0e941994cdb890e07dc66d4e779cee0cca51cc4cd09b608d451c8a2a9e3f0c842014a398a4214bc14f8a37142a28f4141821710690e561ca833287ef0fdc77a4983947227fa27bc4f709f6260a78cc1eb039d3bfe1db88769deb0d9c14c4e91850a0a1c6094e8d8b6e3a261b583c49d0f3a2434d4e858446265a6e8cdd10ced2efe5df8bcd04322a6a6a9c53919a634d46a94e7d87a21102737c15902aa0f4c00d83de996b32fc58d83ab1969397e2328e3987b23a324a3cf3519cd13fe27f89470cf5388e02080450855344e2958d129c230ddc2294097808a025a319c1130c65383e06f831098e70b94787852505a12dc62788562959f31cc567816516e138360788b808c5315541e585410c5137ce0af8ac0949713c45254de981e22dfa671c4f90aca338c1644de589063c626f1c487096537566ae85ec9af315141c781cd03d20a7a2cbc1bd053d12ae0d98aa0894f01e40c442a38a8a00cc01882a2885315141388f151af10d8e2cb84ab06c6129a084c1090851146e13a87f6834300ec0d0444f8592146c22745078906141c3258e669a7310cc69c4dd19a663ada6e6c4fd1e3d141e2ab85069b8b13741cf447b99a611ea11ec17b047936ce185829c9b5309d44874d9581ee24526c8c67f11e135b607b89229aab06440b44d4599a6294269acd371a69336607b891099a710d41114c7186e6184a52ac42d14a3110c33c861d11e129362178df2927f07fc31b493b8c2e114249bc2011d0924c62ff8620925719ec6f149258ae211f248dc45106ea25ca1b1c36303e212da31dc63b0acd243620a83d68ad315a433c48439c22110a3fdc27512791c5e27d84fd11410a4613a878a83b324dc49f8291124a07643fd84f90e2e3a723c8ce5f08851c5e0c687908523210c1d7892b12621c5c48684630a8607643fd89370f2206341e9893f123610042168290923713bc1bd846301ba055403983a7065e0f1402f84c31a05210e0ec8717121a166c184892b126213bc23084630a860f4c6a8815501ba100407481d90ff624dc3c8818d12360ed45018d0d08e91c5e495893108c607643fd89370f2206341c183b709ca11f431285f50c5e246c1df8d4306e213ec638871714a22934421864500fe095c0fd8cea92570764225815883b324dc0ec8ccd088624fa0ecc1d912561984219893a83b324dc0ec893e8ceb358c07883cb0ce9076648d81d914aa24c44f5c37513d5295648d81d90aca19f42b8867b0bea290448687910762350c23c8843086a13c44928a4b85de3a6a4f5cdd50ac924ee478893a83b313e449f401f8036007c0ae41a183b20682115c22b08fd115e29980ef08ae05724d0c2e90add261609c8d028f370f34669476f86e619123a2c52f1cdd1c8e0af8e0c81cf014407345ed89d637a20d3c1a70bd9199629b8d908c0314ec300461584ba3bfa303c061096d15be2788cca818f3c140638188898b0b5c16c8834881b35ac5fa43e38c2a186c32d8d49098a0b2213ac40d079209d407b8223086a1eec1f188f30cca130c4ac8ed3134d130e232844d89de0e62206c56f07c2088c21a827507ae103424180f712d20edc1df8a4a881b088c21a827507c20f5c52a84650986120c3a280f7081a26c4699844c8adf155c1378ef50e89103621a85390cc6153c15a860701ee09bc2ab87230a8a0bb47878719136210342b74745844609d407b826f0aae14e421a8719134d19961e583c9134115a630e866e8a8f33846d442758a8e088c13a856919b116de0318db28ad30edc27284351da603dc411818d0902260431284fb0edd09d629c85b70a8e03dc111843507c6261413a88d71da623fa13ac5390b6e03dc1118435130a0f842a289eb19b213941db879b07b21d143a189b7090e37442b4866504ea09cc26a814d19ee368c6b68339063d33664f585390b6e03dc1118435130a25a24f5c5390b6e03dc111843519b2261607b846506f613bc4f5839985da0e622a3c2230b6e03dc21a8539130a11941bd84ef0a8e1f224a3c62f128d34e627188f11d0e251a66cced3108f23c4423894a93d7151c4c088ff076a0ad44cccdc508f1) (ReplayFast.packedGroup 6 0xf1c08083b715ba1b3410c851285431bcc2a28031006a152c2a6842d0566100c29882a285330ffc734840484b70f4c01880350a86096a14bc4831a9d0a4e0d98af8851f086c600425b88c6101212acd47098e113a127cbb905122f42124c531080904d61778100822b04d408a424782562d6a0ebc72500b201742b0844919a63a1c0188b7e839f09d437c419585d2040209ac7251b8e1bcc15a805b00b20afc018869b1d0e2d7c1728031005e29c402c805716aa183c0b18b30822b1c9413a86fa8203080c27885d881fb010c01f84dd09aa0952072c35d06310326121825a815b088c3d84095812a1e12053c2251b49025604a87930a8a1dd429a80a599ce19e430e809d856a153a04accd30a861e1a040c28716d901b630e8bfc8093149c296842706be3b32023c139033d001e05b80b1000e3ab44dc80c913a1001e05f8047000e02940e78a1d049227cc1588a3e808f02c40248007008e277a024c00700e202b4054825d08fd011e1b68e18800f02f405f89d70202289c038800f1451000e51c80030b42056a001cedb013a01b4024804703ae000c51c815b1d8a02542458ee113de020451981bd04fa0a4c1098a3d02c2029c00389d2814f000c0368081091617943a38ede813b01b400181f301031d1c1a6406d94be28e42438599012a28e40ad8ec514a602fc770812d1c121224524803d0102274c01382470aee15e42c185ab032a05b404e8299066e018c1c1808701ca01b405389de813b02540968a3902b63b14770808113a6091c52980bf1c12292401e80270af216ac0ca816d0aee164400183e107f6101c4f78409013a0c9c09a80d702290206524803d012a28e40ad8ec514a602fc770812d1c1212244e3839b13de0cdc01483e1049d000e51c815b1d8a382404a848901fa02040018a5f14a6274c77080bf138e0e6c4f78337066600a41f0835d149200f4127c40704920272040c1d7090e122c51b81dd03a2287a001c24f012a02dc07e8a3902b63b14704824701020f841fd800313dd020604a80b7004e28e42d480811491091e04a8a3902be091c4f7424f812a28e40ad8ec51dc1091e1fd829900ce38c211fc09d0d2107ae0ef81e3142a07cc51b415b9db6298a09bc53f051d04661ad83bd02b610ea080c0bd016e270a07ec12d018b04ac51a40a5817e277204eca5f141a292204ac09d012a298a050c0f70f11025614b8095013a28e4184830d061e148426d852f099a122c24480a107f6271c14c8ed7047201a42cb40a18a5e148415080a513c602844f740a5891606fc0bd8dba814328f451584db099a08d450a85ad042e274c0b28754812b027404a89de813b28e404a809d06d2386466d89d909a6136c4ed82511e320aac4ea409d94720da470c848906660a5c26984d909b6133401f80c5013a02842d08141074a35040bd807103d6093405240a194720a5c04e80a106d239dc79740a1818a00fc1b48e1909120ccc77c84d909b6133409c83fb1a820e942d681f1061208d204ec297018a28e41b483c4812b28e408080950142027207cc4e31c51028651c80a1090e166425680f394a60eac52440db81ee1a2a050c0a1147102762438599091228041d58a0314120d94762839505320ccc4de8383004e02bc07285850b2602741fb8a0506aa036c4f8849503ae378c50540db830a036a04ec3e10a5a14844f0840101e604dc4f840958202027451c84870b3228e407c8369090e12cc04a84d309b607d40f58a251436093c121876a81f31b94524409d820228e408c833b013a294c050c365013f034c1e2409d86d2027405780b3013e0e5470c89c2813b12241b48333070602742c2858d01ca027c76280d3072a38644e180f9014205b42c440f9847e090c78c89c0813f12241b48333012a03f204ec48906d20ccc1c18037012a027c0b6809d01f203f64e5839b01fa1a3477881f503d6160451382431439027e04a824708de027c03785811d8a034c2c4409f812a11bc123848906d20ccc1c18037013e162c2c180870b0203e61ca859309123be41f08369090e12c46c681d703e227144df802b01f20c944dd83f71399162607e819e8b0312241b4833309a6136c4e5839b0d1a03f43b58cf51de111be1b48e18848f0da470c8247047e3c6450b82451431091e121824708dd0c961aa832488df0da4243863f14450cee243848914060d941ca8333137a0e0c03780af010e16042c4809f047e282c78c89f9048618fc4fd411982320a5e51c8a0709120a5c5054119820228e408c833b14c205f407e8f3886770e6c3ca83b70f4d046651c810106760ebc69685a1023205f42378d7a8233149c2968421023227d43d14d2d89b2133424483a506660da45314cf583d6093a07ec0350a5a1224033806500a2017c0a0829901fa0cca2cec59d0ba903f607e852d0a420cbc20081391e1203fa1cac48906ca0e52080c10114c228e42448a65052f0da467a411982660462124c04101c60922080c101147214b4290829706ca3b1414c8401140e05f40698141033d0a5e0808a391a5a0a5c372c35d0dc911be26d852f06120b4214bc17d0c4e0a6414b817d0a4e14b424485211e7a0ccc79d8427080211542374f3b89b213342d08141074a3ce6065819e9a5b28e469685a1140d34b60808a391a5a282c73bc52d091214841b48e771df134b608089e1137a))) (q (ReplayFast.packedGroup 6 0xaf626a82bc887714ec71e438999a6191a043c53b1cfd002629b8e00800b15147364001871200142c280870002002402d43bd9baa19ea1d5c5411be90db62a48e82869b110c6b285ea845f08bc38986b307561d02117c43b077a005c02a844f069a1ab411786a306660ec424a86a706da11d4222842d064912561918ca688df0114021805300aa12dc24e434d8876113c1da834d089d03260ed85bf0191116628f8523084d0d3601f834c889f10ec00b8055045e0ccc37e86a500a2013c0cf868d0696063454d8bed07122fa2117c3bd009e004c008801700aa0dec2778ec7073e0cd42cd822b045e0554697808c875700fc1da834d962e011401f8041089e0eac1a68baa889f011401f8041175e0d360ba834c88770ef4386836d08ea088c38f843b0e76005c02a833314aa11161ec80450082366c28f842688770f6438685030d5601140218011008210ec21385490a521cf42b5867b0c7a140422286df0996134468a444580a2013c00980111d8e03fc722808c88770144029804f00aa29542fd43f7881605fa1dec47307790f9e5d683ab17610ef61b6803f00821a9458d8bb502ea327a1cac045007e2fbc58083ab17d50db6022803f19690d76039845502ad0d561388dee869b324458983ab19290a861ab8ca4853310cc478428b89f618bc71a425b876e341c69b861f1d15068e12e8ddd0496068c22242399336075e13681ff05aa17b431585cb0591065613582b50065007600e802102b904061db8608810313c41198239034a06fa02ec02f0082356a02dc02d07120d5c026405989ba0e8a02bc4e30a0d00ce29f828a806303c421a8b7e805f00bc01885610ab60bb414c81d6806300bc3a1853709c6040437184fd00b6017425b803100b21bcc01986cd0542095c185850f0c9e17a4248808118ba0a245b040338202015c019805b042609640d982671805016601787430a6e138c08086e309fa00c4019825b053a1b341598259163100d62aa84c8805f065401a810100b2015c017803300b60afc1aa8267069a0b941ae86c90de2096415a8c3117f60874555435d806a14dc1ae825914421ada1aec03505fe30821aac0f7006a0bfc27882ef1c3e176412b820718421be20cac25b032a0d3601a82ff01ee1ae478e86f8866f14ec510432785120a1c55b42f18a8a33a2140c26d1c39073e22c815c806b00d40e7810109f2096c35a82f105ce0a02178c101006a096c35a84f9039e1514018803319d20a066e586d284b700c401982f11b66387a0e7c545020200c401982d319d203dc369403582021b44370855300b2015c02d805d09f2138c0e786d9006a06cc35a84f10d0e0a04177810109e2096c36d86e10906166c2ec86d503f6081c26486d28503040416982d70bb2081c36940358202015c018802f006600d402e828105a6166c36a832714da2d0c1c483c716890c9e08086e10a7e0a1470042818202015c019805b00ba0a0413382ef096e305a140c10109f2154c14086b505430bbc70f4281820200bc01982810b361b5457c86848503040412d86db0dc2138c24182e50da607fc26482a10da9073e08086d102021b8427184f90a7e00c4017803300b6017414086b505de08cc12b84b7039e2c64040c28301010a0608086e10366073e08086e109c614fc2418553006200cc01a805b00ba12dc70084911696306c31583e7050106560188033026b15141708ce8822b13e42874101839e065408a81010aa604d436086bd0d9214e419386c507960cdc35b854505da3c541348cd30e310cde09a86c1064e1b141e58101056a354a193c4ef005e00d41bd8465074d073e0ca8327022a1c0c39083370de2040402c805700b601740e782b5041631cc399833b8796354a19bcdc7039d0c9e0808115066e0c9c19d8d4502010cee29b803100661bb414e82b310850c9e19b8115006200cc19d8b4101e20c9a19dc1150d1e0cdc0d9827d022a016402d82bf00b200c4019805d0892334c5a38c11050a302219bc10105ca0cec19b80f70d110cee17282ed020206cc19d433785ca0bb40808337067703dc373433785ca045402d805d066e1bdc07884b7006200cc5a5433781ee04020cac195026a0cdc1918059006200cc01a805b067609d435c8dc705ca0afc35b82b516ae30141448c5486770cdc1918101005e00d402d805d06760bb41a6433b866e09d4191810100b200bc01a805b00ba0afc19d86e705ca0d3625b84f91bf22b5410d8c76867700cc01a82b50675065619b805900b6073c6e38195057e1bc436482b50d2e00c4017808301e229c219dc1b318090cde08a810101ee1bdc6e386ed064f040407b86f70e42065458486c0854713e4638411585460a8408080f70dea371c37482b5022a14dc42142a385460c9c12d8730864f045408082a314aa04043858031006a0dcc28186130e56150c6b842a382020a8c08a432599ba0c666728ce6854713a427c83b71d2d0456150810100b2015c018803300b601743818739078e0edc07b86f91b8e1bc415f82b5180e2d6414482e518ad040608a810105421c1214cc059006200d402e829885430164018803500ba150c23382988203016c02e84b7020209f402c80310066016c15f82b518162d841448c5d0ac231aa080c05b00ba12dc08a87430a6e13941c18057005e1bcc15086691aba18bc78882ed0e7e) (q (ReplayFast.packedGroup 6 0x1d5231ac2d505b20bdc3c0462982120b547994101820224241da89008c07303c10c8ac28bdf0864562403585b200d22e4c2f712fd08e647688650472249a2e1c4d109961d122ddc2ff06021f5a2dcc2ff104d150617b85408ae715cc49c82f3117515ce17b82ff111515461a880c8801b0034784815c806b07fc27680348a830bcc415425599c234cc12a44858cfa15c467644458a8219d21c3cdf316c50cfe0c68e9c82131d8443c80f710820b9427c810910da159433b8d330cda213c2cd8dd910c504264398879067e1f4c0c68de70cfa15c4084847c84e709cc0de433f90f203dc0a78840814b14ec05241ab8356137a084c3b510b1002616d8844800b00240028445021223e4272837311c60a2c49d4109888a0e0c17280051b8e0cf46888da708d207ec2728109116e20ac45d87530aaa0dcc1db825b010622bc73a83550bde0cfc45f410989ca07ec27e810910ee21c412d855506e621a41aa887b090a18e4280410989fa139412c8109135a1f0c1db85110c9a17c42e1410986e60e1c0844445888a0b94004800511f2235c2aa859b11da38141e58cd311fe15cc6c48551110d15ce002800911f2155413487188aa323c427187190cd209a43178de11b9a20d2222c2e5041e371c6d385510b3611122a8c27110a2139c4b4889b10a2144c3278dcc89d70dcc1db84ea8a2714dc2f4861d092215340d682b3053d13ae0c68cef08a1125e1c38965076a252a1c3c3b7076625fa154c20719d509f613e82b505520e1c55c8a9305620584541813114e10e1e0b2816316622f4c09882b117150aa655481631785090e5b58287182908ee77f885083db2cd40b18a74815713941db8512801309f400281c505ca02ac10384f1001226c429d82b5047625a4154899b0a8606544da8d3b054e22f41db825b092e269c4db83d10a9214cc1df8e37034e30940f68c3319d6090c7898b0c855308ec00283e1015613c41728469055108ee004853b000a26c4172859b1336334c3e48675130100260558009035a08ec0cac4f1040e0b940ca423b9a5e095c27882e5040e08ec00281c51bc214942b18e2508d213d41ce41958b3637f2055c005032a0e1c4d887c305b602aa1c3c19504d60e1c15a82e50f920b6c27587c904fa266c078862913ce3b0451644eb89ce0b942cd89b512d20edc1b980831cea34fc2f74387961206520fece810715065643b887917fa19a4317870110b50426273855503fa13f412c85110c9a34cc7108640815717b431a85c90329001600282e501560424525859b029e2ba41c387c916121d8a1c3c38705b6180c5848968870f21e443b88510faa0edc5fe818d124a19aa084c2e501560424191c4f10553194c2b14009856a0022084c0050212266c584886482130b94055800504fa0e1c1918d891d5e14942b184e1055204221c3ce8504fa1d8c078814f1d5e1f540188b85031a15d40a08b3a864709f475782a90f921d4c275857282131f240d982b519a61542055c4630212119400282e50aba0c8c0a788171a7622a417e88a9102e265c4a983b702a625d405583bf1be10c8e4cb8953076e1ed4432808305b62ba410fc3bf15850426232810912d2088c6698005056a15041db89988213119408487a11dc61f1a084c46502122594669884682130014078846508c609f4191814f1d5e3a14345818d1d0a0edc1df8b77166e189c19c40058cba042474283b709ca0e1c4768dc7115200143da84fd0d2206b4432808303fa09642dd821e870f042432e8e851dc61f2434881090cba3a141db8cd3070e20d423c86250bea350c4714387821219747428ee3076e334c0a78dc7000a06b43478083070e1894240818d10450e1e27285f50b7218bc1c584bf070e22f2347c68f1d091a4610382e50d22344447f46918cba1a446d388ec8d2319747428ee302111a3e4328ee310f11a2e4118ee3102d197608483831496118c0a78ae9067a1e0447e88350fda020c1db818d15ca2b6454d80d31df90426172868b0d1e235c4a98545029e371c13887a11012226c4b2818d114e25ac32e810912b11a3e26188fd11da23fc2718cd30c56238a002c2e502a20012345c59b08c60cf446b468989de13c4344849f0aba31ea344c55d158d1a1e0338db6844f3cb420040d591d60bdc17f887c80ef033c113807701a918ae27d83b50c5512ee25f84bb1abd1a166ce867d1a491996208846c8c8f2b4410e8c188c7f150c20145518a6e3a642a8462b88f2184e772850c8c1306740cd806a8bf715543b7437986f20c7a28ec027005600b40148b4914da0e6c5a143c9875615041e4851c8bb33b5416445cb80e60552017c02f1e61025e01780968b7f00bc73745ab805e3bda2d0c02f19ed0f7e01783de8b2f00bc6d143f1805e0fc22c9c02f14b506de01781b68b2300bc701458d805e35da130c02f04c1162e0178cce8b1300bc39a4585805e352a196c02f06590df6017837c87ab00bc1ea4583805e33ea012c02f004901ae017806a8b03086c10b8aa28ad714b47908002810f0adc04386608a9713ac659453f82c2395a294c5311a25068601581a08a0f138c7334503844635b2274c555126d04de2758136826704cc79b404b8266012a264c537187512ce1e78e10896313e438b44958a8a36aa14fc545053d0a962a282a4870f131c1c3444f8a8a1992222c5451a11) (ReplayFast.packedGroup 6 0x1c6202dc0bb00b506a62a485aa832725fc1d98964827b15ac1a94027860a009a087ce39077d02e607b8756805f147c78040298a063a12013c027087a10fc01481870ab60b941768d03058610fc68182b100f2060c0c3815d01de1524256869d1941009e2ad8029030605ec1b380b5030e00fc0b685b705ca0bbc17685ad005e05241ec80f51c72164c1ef8e8d1e0a137426a831b0162093401381a9039639ac2568417054e1ce45fb86e10b821bec0c9402f80f2060c0c3815d005e0dbc2ba80651d7612d42a480ee80530c24014402f976e31b41568ca2805300a409e8794805300bc014843d08d6156c1614029805e11ac71c814d029216dc717846b1c720dfc1988027077e03d426c816d1ab202e468e81890ab639ac012810f035211242ba86cd069e1ce42e08028805f156c01782b107a202e46eb82ed0ce900be01780b98826106c0c4402f8ab616dc017855f05ca0bbc0cb80b91c5a1ce439240b98e7e0af47214029805202cc5f780b903250b360428d0c805f156c017818908363a341df83d10562375c2268674805f3a341e883bf1d12013c15884130ab61014017844d07d900be166802f1a1918b631684908d3b31b41568bb681b7036c34e47d39a4a34a408a40bf9096096444a40bd8fa602fc05e8c4a8fa72f3c0608bee8f832d445b78d0516991efe07b878a8f6f085c10d8a8e8f4711fc385479585da340a3c4ce610a211dee27184e7021109ce13981c28e6303740ae45bf8e6216fa3bac0d31d111dbe24a81588ec3052c3a9c2770049177e03982cd02a902ce2ef80b286970d2c2c58dec8e0b1254382474997da2dec0af8ad88e8f2e440ba8afe8e8b1d1c3a28a6f02c62d3a3a3cbc715220594597474582be0584556405989a2016239fcef50e7d1d0e1288eb100b1197e00d865e8e732fdc5c2815f15c919ae3a18bcc823f1ce408f43ed8cd60fb23a1cab302be2d4a39fc4cd09b20e7a139c19904e60a7239ecbed18f6058c56c43f187e2066237ec5e10dfa0ecc4054367827a38c2090c03902410c6e1b3831a81e703cc4ef473b966e059454c473995022b2c0af8b6c8e6b05840b18a788d2f01a472841079512057c593408b8112022c08341e783ce1a5a161c3d306fe11841614733844a08b426f473180220552395cbf715ca058c64447258b823302391c107011d1c865fb8c8902c22e1238bc4cf1b7d135e26584d68e171c5c3858b3a8cb314ec32c8a3a8e2f384c0b1816114f91c2e3918a9a823f2f8459f8165153d02d608f80b48b8317041db83b50f291c1609e8d84834b06940e0470389c613de29b8e9911e10f5627c84f68463326463382ad1765036611880d8849f00941ea831e817304940958b60807b093c5958b3105062cca01bc03d006e2d941438c0e807b00dc1428283168900de6038b590512315a014c03d007600dc5834027805200b40138a76816302c405c46e1854232c41a88ca8824300f437040b5816a2c7c0908b308dfb178440246fb807a00e45d446f991be1bde1da88cc8de32c5c0b98c96854f12b41538c35054e1bc237ac03b00722e22058c0bd016102e605880c101722a62015c0290056009c53646d583de0afa1a9cb03172a05d45f342a186a60a822b5c6d516390ac6290856a85570aac62f8ba1055e30b2155c2b117360aac5cb42b1855a0ac461242498a4a0922379c4d11b891ba601c86e88ddb00b405f86ec8bbf02f42ef40b38166177a08fc125023d02ce06080b2854f077c0f182a718151bc637882a7854e1b32378c1e118051bb61ab87688dd300ec01b8aee849f093c142828717751b9e1db83b50df91b9623b8c508d8b1b1421342478d4e091a05bc47714f502d60938125023a2e2a058c0b1016e02fc55740b1952202ec5e440af816202d405745e1876e0ed43ff40b5817602d453340af953202bc57e40b1816e02fc0588a68823f04ac08f8b208bbf17842ef8b0a82530494094465d9d4a197444b40b381662bf2371ccc108ee331a370c03715e11b7e0b78b288db705bc5454129825204745c746d9823e04b459246d582de05cc5d3404d805a0132369c4cd09b20e8a368c03b006e2bda366c6cd0da2076c61346d1986a1b360ee81e318451b2604b836f04191b160c284208d833adc4b846bd86020bfc3ec467f8cfe19ba342c3cb0d091ae62a484268d6f0ed41db89448d6b1f0c16087bd05ca1adc33d86790c7a187435a877b1b8e16c428087c10d721edc14c87be8d731a4c21446b799ce1e9235acbfd0f7d15465bc8b770aa22d32000c35700011ace1e584bb1b9d0bd61b283c685e70bd41798748890b121467346ad8a12376a355c3d1087a100a353c129025a04bc598407b80f201ec12846a5873638ba351c5451b61123e032848e8d37110c6e98a4c8b7313e41e145418a8216e234bc1a903a11a463d082f70f05089e03380ff044d19061db86408b7316e4422466b81de19aa253c4a702b91a3e1358dce8d1734cc336467581de14cc335cd9f02b9180e2c086028cd305940b18b3c8c732dcc63a8ad102ca18e2323ce9f051f0a3c10b821d15690a3e1478aa68c732dcc63a8c190c8e18e21c3c94512f62374149885483db07b454b8bd902ca2cd20f6c38702c207b232ec3b3113d17062e0879c8ca70bfc2d846418766215a2e3cac916d6057c5ef40338066171c66f46398512))))) (q (q (q (ReplayFast.packedGroup 6 0x90c62d4629990e3c2c2e3460b881a17de2b085c78b8e19a454e816114fd064e62d8b9f055e30aa0a0c60b0281028e68b80a282830504795830902fa10b41eb859b032617be23186568327064c4da89a30b7226a20c9ca510326330a2d0cb7502ca2b4a26ac4cf09aa0dec6ff4587886a25b2296c2a702522ce2290c5210a5a3c7c00144d380060c84369417382e630da244c43312d905ce5608c5318de2d8c0b98c0c86ff14bc50982a4867300f423b803685fb10cc17e432794e60c9c55042fd886a2532142cb7b18c60a1463d4241886a10cc47241db8482076c11b41538dbe2bb20a8c02302a211b453041518046136c26c84cd09a6310c244848b0b4211d2011c02304460ce417e800502a2054c2c383e91325054e002859b0ade1b64643844309f219ec33b854b1a6617ba0a8c0050446054c0a8837f0cae00942c3899304ee110c29b8843089e0ad447442fd8052195c17e42a38f721e7415187bc85fb0d3c17e8c868bdf268c4d48d0712c516fe54e86db14d50bf65fa82fd02c6037472a8ae28b5701cc398459581ba16fa19cc3390e3211b229ac6790c3a19ec6ae844f0a6210c219cc023067211b225cc3df07d314dc27c8443108619ec159862f1ce60c4219cc33907d2113457483bf069e1cf4249c10101ee125a1f4c45b067211d40a483690b36150c220822715d2362c1a78311077b128c395436984463a14430899311d20ef422143398ade00a20b7c16f0e8e3bea196c6411099053648480f712c904ee247831080ef0c2c14f4023827601dc0a68ae30046164c6438cad17ea33140b1832d0ffe0da2196c6cd0b25008e5718593190e0d943668339066a1ffc22684ef0046007438585630a4a33146d6832d0382087460f414d8276164c643807713da1b340a682fd195a33141b4cb8307d20da2242c59b0ade024a1b4c4330f590cb6219875c85ab3914040429994a2042213fc725182217bc61f414d81ba01cc6ba879502ba37846d3832d1d5d04ee03b846c8143019c3eb4077829a028403b813b0b261c6409d827f0ad6065c30386e284ff16ac5748484827735d438586cd027501de050814d16e213c45258e450a4604ec18580770e161174039827f01be1c8c3718369187109fe525813b0e16391472484b8814302840a88153029e2022050c27f029a16542d5830b05321134574863501721d8421980a08533381c2c9845d0b5639ec16a84430ef619ec33c8d5d0c3a0a643c2821715d23c3c277839f0a6a025419084930c510a663ae82990211165613f814d0b2a11341df45959aea1edc1df84ef074e0d9406f83c484ff05345b884f1149639142918525061601dc6f0845d012a16543788475030e18d413f8ddb0ce2092a13fc2f90eda1d943b5877104fe339a2cac14d0616391472480810973393403382be85fb2fd40b08b8285e70bcc17e414d8bee164c38c85f7029a0c4423f856b0b5612e4242c4850e7915ae2778ec6890b04042b5843305b211dc4348853090a212225cc5f7029a0c4412b86f10b56165478784b90c6b1eac3e48d390f7516562a2809505aa18d43ec44b989f2110c33d86910c5e165216ac7930ec60b543c0414d8bee164c22e8b71149639142928eaf0622378412b826504ba1bf40a68185028a162c25c870b0e460da437144b9827a12c41da84b88bef1edc18885f71aea0efc75984ef06ca0e9a2fbc5f7029e0c4475a82570f6e0ebc5b884f114961ffc1df8eb306ca0e9c11284df09ea1c8425cc09502e2110c33d862f0a2212e432845f7862217dc3f6815302a22026107802508ea0dfa3f6c257075e071c3f687ff0f461dec0b8878989f21e222fbc7b716e2148c2fb47ff9c623abc22686868fdb166c2a18ec31b350bf62d882ff05f91f6617b87568faf017c1e247b786f60efa3cac0cf1c5d181e03186068ec32b7c10d87608f0b1c943c28c4f177d1e162c084770f6d1d866278bca8dc71b8c5fb473f89de0cd41d347258e4a2ac410e8bfe8e4b086c10b8aa485fb0bf43a8456b8ad6058c5f84719829e11d237ec4750b251bee00d81bc863f0d941af831e8de3326c64a847717c51b86732854c80ef117c2c984d500ee391a36cc86b10ce0a8c42646cd8b360efa34ec435064911e649884788bbf334c219898a8b5732045ee847718f5164e5fa8cbf08ee331203bc0770e2d15ae5748ade88372dcc63082871831105e3fe8275102d0fbe0cb840c87db36bc6734107820e2e421efc9b501ee24d21a8c965010621da1a7c7c701ee1e3215ecc4b185e090464b41df83be076c5fc4173850e086441741718f6a09d43c9416f82e605c40b78b1282e72e8c0b98af2804f0c1c013415b8b2e3bca09ec7ab01ee1e12064cc2d1622323464783510191009e2b08026821f0fbc78140bb8952142a013c15b01760f6401383090ab6157c17782ed05ca071c09e843d1d420af4202810f1d8e0cca13dc41304f6343215ec2bd15d2343471c410f821e104c68680ef1b0d04f62db8e8d1bee0d3c6c181971d8e38b474687390b822fb4378890d02790d3e6fb8e8d0b6e10b41a981971d8e1bf43a4834e86a7088c409434f8ea2251c3a540bb804e02ea198ccf1088502ee1728158800302ec000431b828e1d82123c125048d073e03e81ce8587139c6e642bd81d2177a153c1250db109362728e66819300ec06441cb8a6e) (q (ReplayFast.packedGroup 6 0xbbc2b083091aea103214bc3b509f60f5c65d8253871227ac2ef40e1806202942cd846708da0bbc172830904a6164c72480e11991029604e8031052e11b41df8cbf0ac231f40528325076311f41d5ce930c3d0c960b1816115b62df4717805f1a05029600288f305ae24b2018c033013a0294018824111ca236c4a380050e4900c605283d7013a0c944b6814f1226161c16b83ab1dce0edc4a184651d5e00c21d5c0a1077e35f42328030864b0ed405283d7013a0c942328eaf029e00c448f80f713150c96052809d077e0c9421a85df19ce19ec317870113110c9604e83d71972158463c82d7029e2414192892c814b027423c80a5052f0ed41db8942814b11e41df846314962ba41d58309060a029437887490262318c1568bae813b00cc04e8297076a3a2c30f8ccd19ce34e447f43ab88c6195c0be873c814b118c244409d852e00cc1d8809d08da0f5c2198a5d014a0014222826d07921902052c4330149027601983b107ae0a5c219842f000a0eac23283b519720ee4311861d01390eae1df83b5075632e449385610e810ec6019848508da0a5c2198547077e13dc00286db05ae1a441d88cbf0ac231f22a3c46d0b36119c17782e506123314129c4ef04a63a2432880dd1aa2057227bc433128d12160a78463149600cc23c8ae9077e0a5c219842f001212141d88c7b197212261848ea10e91121669c896888f3118c1e985430292089c23c805f04a603fc220447989de118c1e284851d8d10be0198433128e0a5a1e4c42f14b20f221c3c0f71205076648881d9114e222214bc03309120e1c27b85b9079a112c48e847905ae0a5a27bc5b900090e1e01983870913238c2198730870f12241c380330be6119c2cd814105a610cc27b8a5108862464084867704da151a27bc85b13021dec0d984f68be712241c380330866186c525846315d217cc3c8874781ee24022f9c3bf1296216c24b85f28c3725f43c889448be7020c56c4489870e00cc1eb84890e8e17cc236896f122a297452c861a8e8f238c07b88c08be700cc2f984651d5e1d1a3aecb7f17e2057c56f474789120f5c6f489750a763a3a2f9c5f30065122621784888be717cc4a589410a7603c434d45f3877e0f5c2f983b70e8e110c33e85711d151d1e48e84330e830b5c63c45f3877e15841db83d70756122465c438785ca083c2f981950b360704574814f070d17ce01980050be60904398ca5111c117ce757803307ae053c236896f085e38321d5c42f075511164938933085e111223ccec912f90eae23c83aa83a70e3c2f981d304663c94188409d8a76027212ac2d904a91c9613a88c48e33110c33d86771aba34cc2f68dd91311002626280088c1b34d430646018c0219e237ecae1170215840b28c828dbf0bbc32146db9266096c48746d984ea23b2369c68b0ced18b6271862c8d9b2d745eb815f1579163e55b858f17a1094628482508d2f04c4681805f1e090f0e1328e0e806b0dcc01a82d907851906476899112ea0b5c32045159a3234aa1e1c51507851a464a589610c82235a1e1c5170a320f0a30dc26d0c351a3e13a89748ce303dc450465984da1962320c3cd052e1e6a30dc0f11e45181617f87d28957140430282c287c7181428642a3844623a2149c4f301b20e8a019c0330f8e0a4c0a782e5015a166c15143c387c6114a149c34f006700cc149800486d32b8c2b08ac885d3150c2318d9a85270ba40198293029e0b9c62284f904460da42cd8987078626321b4c4f91e362ba436c8369078622b44aa8a5706e60bfc4e48cd486d322c412c82ff184226a2174c0331b4e0a4e149861b052600cc17488ef10ce0b6c172820f0b362ba44d181c114ae12aa174c1950c350a4e174836905d2190401984f905ca083c2cd8ae903821b6414983cd0aca19ec33b8d331aba33e446985ed12c50a4e47a895b052626a2174c64105d2154c111899311d2263424183cd010d0ba6019819585d2166c0ca806104c638bc1544641829e00ca30dc223130d0a2e272828a806700a401989390c3624a449783cd09f2110c33b8d330c82119c22688c90a761a3a30dc03312720f4c2318543088619ec33c8d5d0c3a10c449a429784da14ec1f14033806603dc4d289ad079a0a5c47e82ed0b36259467c861b1a9216cc45d8e3310ee0b6449f42978aae0b5c136853b07c633e44b2859b05de21dc0ff82c90b9e0a5c4da43e38aae0f8a0a0c2ef0add00ce2a1814108c6366c1908003149603dc3a0887705b209bc01988fd05da19c432b403390ee0ad401989b48ce305f4011466989f625fa328c46d07dd18a62f18310897311b42e34141885a05043e38a510f89121624282ef032d05060a0825307ae12e431489a1032e0b9419e8ea10e1518a612983d708ce38bc1f984b9029e18a20cacde1032a369c71b44b987ae12e4169859b04a61a5c0a08e2f0ca237ac395465187ae118c1f9825309720b4c2cd8e2f0c530504236860a897312e423683d704a6050433486290b3611341778ea107dd18a63348253028238bc32886288cd30f5c129814108ce158471786288973094c1eb8e8908c6050452581970ad619a4750839905da138439e84b9092d19a6385874905da040424b832d11be07fc1368ce28ca30bb4750840c8c8324a44848d07125d07260e48e5a8c6b0ba45b8422b845603342cd8e2e8487) (ReplayFast.packedGroup 6 0x4842ba8ca28243007c0e089850b36048205ac01f0ab2066c004810f038205e4184830f061a002c05a8dc1039a064a05ac179130a00c41e8859b02e615cc09380b50541049e00f82cb03aa152433a4009803e05e42ac855d06120c3400580310846049c0b18193016e002408f82d91186231c34288ca82c707542a484a10355049e018800b02f2108c4c2855906120f442cd80e5080500f601e883305b620fa090c0b708360a3c64b83b7105d047e41682751061002615a800882370ea43a140d981ca343a06ac3c90df102de05b8540819333ac2d48058816f0b6c06a40b5850e1bda059cbd5024e04ac59c40af86ae32aa037c47702c22e0202dc24108ee320a005c00b02fa016c37c8561077e01bc1dc80e080df00c402d846907a215741df856100161be40c2817d1d72340468180dd062201940378195041e052c2478d890a561b142cb81e7055501be1df86f9003e0aac6e18d171e4d016e0be800b006215842ae85590b360a8c015818f032201bc1c8805b041e026c053847f148619946e08deb178a09740e6849d0a15026e18880df034e065a02dc3910736393c039815d01d2016c05382cd08fd016e039815d01d2007c2cd8eaf030e05f418880df032e084c04281a301de33fc19285491d56142c1498e0b00b603540648c4680df00c400585610b3600ac75782a302fa01bc002820f028e052c04d80e108ee0ed4398409b814239241c982bf06223acc02a835f004a16341bc406f8ac2166c7578031001600ac2be817d0ab201bc188809b0826103c33a409b8b363abc015817d0546026c0ed80e0813702bc217406f8ac2166c0be830b01b20c2c04d800b0ac2166c0158eaf054605f403780e1015f05840b180b680b700f402d818103b1016e1da88e280570a8c01583b508fa188430f8d33199a016c6b1809d11d9016e22188f8807b23f407b88c880570a8c47188d909f23a72005c00b0ac205f41dc8185030e05f4018800b08d215642b080b300563ae421e84a3023d00ae018800b08d215842ac817d030e0614059830b077e0f441f0855d005603b468180dd07f6019c0328051023600f40028195041e052c52184a3091e00946c4820b062609a429586c50b2e0c740f384df0dd213d415585650cf219dc2e285a304fa14ec146816b0576016c63b403d80620f441858185003a00f4243852706921b1201ec01f077e3c9c68b8493055500ae018817d030e0614059830b077e02bc1e883e1081202d40f680e1080606ec0ca820f0382039401e825300560484200842f0b1e0d6c15d840683770c2c00f8101050e0b5c12e81bb064d02ce1df83110566340407084970a7602cc21682890a9d02ce1df83111a02038401883d10a42100c05982a7041e051c0a580e5004a1ae41958d8d023d0a9e00f8675050e1524755824a81c3038439a873a8543315c1578b9c850f125c143810085133a4c330428785ae0a0432e400b8ac205f401885590b36002c2098665081e370406c8287072211fc042825d0e6619d4285820f1bd6073424e4287806205f42cd800b1d1a103c06c830b1b82104c757818503da0a1c10781bf04a60c9a143c55909a619d206ccdc10c51002e018859b1d5e15640be800b014e03640edceb5023d029e039847f010a0974053850b0a9203bc0ae820f1bc2165c29886c481b30c2c2cd8eaf02fa036410781db1c2e094e01e816102c629c41418a6c83b70c2c15a858e81b305f42cd8eaf0616061c00f802901b2076c18a8263039a09f20edc1bb079200da06cc30b0b1e385c143400b8062166c757855d02fa0c44005820f028e052c06f80b30b1a0df401281a7032e094c06c41a7834e378206cc31107460ca461c811e8167014c02882be801705f4188800b0137028472482be8017007c0be83110062166c7578559030a061c059809b00e60e6c1c8815d01d200a406f808d0426068c005808505ae03bc67f85490242142c0ea80d91c1604740ed8161054e2bac2a88b5083b72cdc1448bbc823b0764014400b842603a4059800b130603bc67f85490a16075406c8e0b095a077c63f8121190a0a8423b8bd9171a2ccc08e81da813705f400f83110566166c757806f001208cc765811e80130b6c16b800910760cec41e406f82fa00c42cd8eaf0e8a07b40c380b3030a10240b6802901c210bc54a8afb171a2ccc03782450b3a026a217c477080107661da81d887930b5c16d83c8846f16b412e85a683b708dc0ed824516090f2641f83b510710ce62d4842681c32d941e480e0834f069c61e43278b1e00f4193815f055a2c8a143c339050d10065b3815f15890abe1578c288793057c56143b995d20f0c717438997fa0422192c885110621fc30888808453158c3858525039f01cc11441ab890e0fd407784570352073c0d5431f82623ae4212410386b6101a073cd7d020637dc073428796ce0a1c608431987a61002053c0cd014e0e7214bc89d115634e44594253863e0f12120c5930ac22f7a070cbed0ac22f6a052c35f078102761da831908f900c601980e10062027405288db12da161c4bc89770a7603c41e5860c814b0384018846d052e02846be8e4909f60294192824104a60e5c25c830f0101094e1eb82531989090601880e1014235f404e846d014a0f5c1c4839704821bf21c4c3d7198a090612083890bbe1c6442e432588da))) (q (ReplayFast.packedGroup 6 0x29401b8ddf03a6046a01bc01d001200c4520817908d6108c052830d08c60f642128549095a053c184817b130a002c645802b8b4212b405b824b01aa33cc01b811f0b02313200ec0090062002c23584631d5e17da005c00b00121194792400b801200c45208561077100260058985001605f401e800900160c24018808900560f4421e859b1996150c268840506660394779852b05a20072015c00b061200240188089007a066c2248361005e158c27784d100aa1dd4187830d031605ec758802b041e052c168858d0a5610aa01ec00b02fa00f2038c3bf19fa13bc22c8562807b00c40048e7d007a00c404480b4807b002c184800900620ffc044806f0ac613442118045033a01f4187830d031605ec0388eb10056083c0a5810505a100ae015803d050901c627783a10de6158c28f8070811305e4005407d877e33f427785630a3e148c210407182f201c4212406f8a3e148c212400f884601142a48e5d0b21002e005801f001e002c00480310e1635d4067806f19fa393474486c500aa0f6c1ee8e5506363782037c51f16e1003e005800f003f0284681400f85ca007c2ad80310016003c004806f139e09ec206406f8062002c007800905ca007c2ad860b030a0124037807d02ba004c044407d85ca002c018800f0ab6157c1df80091b72007403e83a706ca0cd2044c58d0d7212b439c406f883e107433a400f85de35d2005c00f001201bc750800b0f46098c6f5872080df002c0078009006201bc38581311d5e340c03383d10ade166c2a1848f07fa0ccc072801d084e14ac6c440718a620f740e7406f801611fc131822d044a0334185800f001200c42b1822b0a3e148c75786c5045204440a285830e41003e183800b8012003c00580598e163404188400b80163a84005800f001200c42ad855f05ca3abc1e883fd1a06037400e801f00ce014468583328017003c00480310016156c4e7830505de0b9402c83d1081a104c33a40598d9a35bc2db83ef030a0ab4083400b801200c473e8305001e002433586cd03c601643a480b1006210243ae806f0b2611dc0c2800a80df088c38d871d020500665b881bf003100e627884ef15d1003e0398009007201bc007801d003e00ec2b78b710b6e370429e8723145e391a007c3110286003a037c009007201cc018806f0ade13c45b8809b0a3e148c00f86c50b520c445238e4707861c8a037c0391c1e065a01cc0090062390418282ef05ca156c2d681971caa16ac08e806300c200e42db805b8562343201cc03102220024005800900620f742208029149e03bc2a484b50dc500667238648801f1b54059400b97222f5c1568be2801300e41a38009006200e42ac800f00163abc305400f872e3afc00789ed08d21a1c00c80ff0d5500e600480390016158402d85c702620374253405b801200e4005805b1a3a1584018820f029616342fb8eaf1a060c7c0ca852b1b12123a02dc0390012002c02d8d010c1500e62ac85610012002c018803900de08dc08e406f9a3a0334107814700e608ac23f8e2f0d4a00942c6825d06f2031c20c80a6807315742b08009001600c404d803900b6050c08e8f130b36370415f405b80121584188403b80e60234574859b0b6d00e601880090ac2157404d800b081205b4188811d0b5a030c0388f1304263ca42cd839101523b040c1801f1caa12b4755802901ae0224523851d0076016c05e803880b7063c094852d02462c7a01dc1df17821b9429f8b50807302bc02d806f007600e45cb406f8af234f42de859f0f82042c0b08b9c80b701bc02d40af8dea090469e85770b3e16bc057810b163e0b7c5c3411d8312044472a41058a561642059c30501be065c1038f0c815f2e242ea8b2c811302246548359197902261ad80ae80b3091c35380b280130c3c184855d001201641cb8ebf1c36003c24f8069046a006c0df405980120c24005803100b211a41c88089041e051c0bd817900e606d40428de11a4e068c29585310a16165c215408982f200c4004800b033a065c042855906120164234808902ba03bc2a4830d061e0f740bd81a3024e0e441cd810508d2062c2858293032600ac01b82d7023902a635680a882430ed4064c68f123901662cd8f2480131564184819d001600c44c28179019200240bc855d0612066c005803102b611a4090805907460b442c2852b0a62388a0adc1790612066c00580310b36056c08780e50845056e018800b02f20c24004820f028e052c0ad859b07a20c3c15481c1000a05ec4c28559061a062c31f86ab085a12b40b181810c1207e40ea8d2109ea061c37c8230830f00dc16d8e63065906060c086ef07da1baa0c0c03705b61b1c1db86be82b715240ad4163895a322a004c179130a1564184819d001600c400480c98192058c0b5c36b0361058e67e842281930f442cd8eef05ea100a004c17902f615642ae8309061e0c340cd800b006200246758085062a135c721854902c611a40648059021e108a0b1c23319e6166c08dc2ab007b0a1c37c400982f205ec187819b001600c4004803d08d2046c090c10f016b16a4211403d8062002c186855902f60024187824b1d520b2c00f801d130a0c240c583d10b3619d42a481d100d20ccc31f842d016a00f406a877b07aa184c24040b598fa090c37c400986120c3c186819b0016002405a80b7007a) (q (ReplayFast.packedGroup 6 0x19ec31780cd10921e6400480cf120a03466e382c31125033e07b8958819b25544ac80cd05fa29444ab40cd92b2065407b890481970a2c3ce40c58ee603dc2d840c38b2a0c6203ec30100f902f607b8920817703dc3c140b781ee20da05ac4fd1bc902ce4548275111900be2d985d10ba617ec30c8e588003000401740b180023612057c0011bfd02a6000876e814f000475140a580020fd2051c0011e0d026e000839c812f0004299408b8a362042044c2f70ca5021607b87f4810305b40ac4025841e009203ec2ff0fb9002e292852b001635c203bc001092a3612039c153167901c607b878680cf03dc3f9401b812637b4030801a80b30b8413882f1033207bc6f0820f0379006e78980910126092c00d80a28053019c014404b88ca15aa024cdcf097a12ea014c0690d91001e1718d3a8003121c2568a6300020144027805500520124224846700963bbc0034049800200a40258048805300a4532404b80020144027805300aa136c297802105a2000a024cf3500520114020823e800f00fc022802901e61a32001c4550019000604d8049061e012c76d80490a5e000402c808514263ba4185829f147a28544fb8a4513a50006000804b1db6012400183210bb60164039808b00e2282c6e180971dba3b8400340738616012202cc04b009214bc007808500ed00060258edb00920164000808514260dfc774830b13c61d5451e8a15043a274a000c0490096016476d800306420214509837f00e6134c505830b13c601f43be877f0eee3b8c5188a1103c20002039c08508fd0166297848b001e01642f282a480970c1c024c0730102062c09c8089075e10540698d1b009601240e283b10065022603980851db6158404080a509160c3426980a7001e07044fb8088814f01cc042856101020c3409c852f09160a7c0de80610c1d029609c80cb0bce166c729408180e63b6c05280851dd215840e2831100060acc0f98a2b147a020408484f9142a123437040a580e63b6c2b08f0b13d2029475e8eec814b000c5158a5314be3b840f5812d0d2a1bb2039c561010a121c25680a50a5e122c03981c0814b136c29784cd054a08d40078a2b147a28546fd82170ea901ce0398198800f000c016800680ef284c03b40018006294c00089d281373b6c5324097946e077450f408b8a5e3ae414f8085142502263bb877d076e294a040c217043626fa03ec12502562792003c0070ed101ce2458e1480e301c40628a0480e304bc09689fc808f00e42b1403b82b238ac688402980aa014c6f1402386de109a010c2ed001d007e24d84ac80331fc407b880e801f003c00f852f09b60064168401f803e003c004802101963c940da802900e60d741ce82791a3d00860048047001e0b9400f807d15d2166c0cb805f009e018c277803b1aea00242b180230a3e148c03883350b520084319407180e20e7a03ec009008e003c039c2e5064501c622e847280b315f44de89ff02ca278200fc009003e011e22a8472803f006400f830f047a003c0048dbb008e082c6c4824b04a23342023c0091b76003c15481c3000a0c344c28acf0b76110c33c861d008e0b6c1c4404798b231045b48ac7161e304c7488219048a209200fc0190e160164681806707790066172800f8012003c00f8d7b1a06020402380191c7e1caa00fc00f061e003c01b8019003e033400481c708ba115422d865f0b9611fc717801301c6098c12e80cd149602145b887330a3e0734038808b0a7a025c0a8407199fa3ad405d401f88aa1c2a00cc307001f002400c800f00fa340400f405b80ce01a415f401f80320c1401b845500561c82007c019001234046bd800e8033002402d86271b7600dc0e384550cbe007c0da8f2500e20064004805b0c4e027a00fc009006e115402d86271b76007c044807300e215ac25b8ae5191203540b28b7a80e711540394089806e115422e8009038e016c31383c10612166c39f40739b760c2416a40718612016e01b800908ea007c22e845500b61c2c2af8d6f00e201cc1df83a706ca071c19a4073874a1d2424b810105f60222038c70b004e39f202dc03708aa11740048475003e172c07480e300b601cc74680cf1aea0bbc0384073801201cc0e3831105de157c0cb8091073e018c19a40978a7a0ce202dc54300b639f2044c5e106a5007e00480371d423abc22a8d0300ce116c0e3801f0a86366200fc089006e13bc232801f1d8d0226004808181ba172a023c0d1008d01f6065813e80df0edc775403d81ee1fba01bc00902b100960a58024806309d4499402f87f21c12015c1f71c7500a61038da4803b19c4444400b80160c7a007c305061a1c2a005c3d101cd0026018800908d6002c07a800f061e0c1c00e85ef1d5d007626c87a30e16099426a400f801200c400580f5099e11ac007817903360c24665856300de3b64017400f801200c400580f509b2133c0078ea1003a1c2c66585b709a90076018800900163a842358e3905de2ba4206400f81ea0e0426e846b1c720efc0a783d90b2600a4220854302621a5c6cd8423001e1662005c01d061e00740bc817b130a00240a7800b006211ac1ec819b033a0c341848a4108c600dc0b58dc10aea043c04b842b01021524139802b18fa05cc24b82f7020100de004814f006200740bc830d08d61574520830900160f6421284230a92) (ReplayFast.packedGroup 6 0x159433b8d3300ee18e403e866d0d7901de03b8d01015204ea07ec03b01e70024073c2e50b36039c00240c785ca083c0ca81c10b360014063800901cf039c35a40c788e238ac06e863900fa1af404cce710cd900ee172859b000a00ec073827105ca166c00289a908860264227403b85ca166c00280e705ca083c0ca80e901ba166c6e382711af2031c01d40e984e20b940cc829b0269031e08b83bf0d6e11b414b82bd061e031a073ce71001902fe692867b1aba0b9424184e30a6e30846c8810d0bd6124412b81ad1a5e334c02c859b017e0edc1c288b119aa21aa06dc86f11ee17b44d740d581ee1f8205ec00f0dbd026627284e312b901fe31785f509ca0e2c288807f04ae377a046c3b519de3ada039c4c90f6501be4a98073112201bc6e3838680df01bc40088cf056a0c04264895080e70e1c03982e104e2159c33c895109c6144a039c337119d01be004879680d7264405e805980de1514035805908d218d2035c06b1146264417f8d250cf618bc04c885f09ce096408d896e80df001403588a3066e239a035c0050f5e01ac4088dc7001101ae1808dc7058901666d3898f000a0b8c10384f30f5e002440883010ca9014e3a881030e96339c029867a80ab151429a40538c5e1c043a74003800603a2012c003004901460018608809f000c0a8404580060fc2021c00306350106001824e807f000c0db40218006350200bc00304c10056001858a8027000c2c44011800601aa006cec908a20dcc066400381b601cc00680110d52002408f80030e121cbc09682ed023a339c2cd85ef0dfe1b4c394401180221c4c08f800300dd0046006807300a2015409684470006047c022803f00820ed409280f28007004c001800d029e11b2001c0db004200342368053009e014402a800300b2014c027804304ce036c008808d002600242a2800d00e604b40288015002e0154226812b088e06f4199827f1b36039a021c0db009e004402c808d001a01cc096811f00a2010c01f805300aa03f42e1824b061e0c1c001873d074a1b9a02cc0db00260024175854500a2013c029805500062dc2009c129023e08ba006c073001a01640288053009e015435880f70d42036c022801308de1abc31d869f188a36240078528801b016400680db0012004c0088d1d08d60574622800504e2347c258836d0aca19ec33b863d1a66035475b86d70a021c4206ac7370c761b7202cc0db0042009c06a400d80a2013c0cf817d01aa036c028804f033e002402a82ed089217bc02880db009e067c004801300a60154006833d1c4e016207ac3af0f1101ce028804f02da067c07a807302da04a622a8d66823f013c02a83c481eb00fc020816e80e7013c02a83c500a2036c0b6819f008a0104039842302620634396870d00e6011401f804102fe03cc2058b1502ea04a2039c07301ea11840288055089103d60b68d6680e705b408f804f0022023c0b6801301ea389c0394131808a01045f58b9317e60e546ab407381b600fc02085bf00e6057c74a412d8066040a095c6cf01ee1aea094c0450082324c5d2840b1939049e2b48442824b0fdc657406f808a1c34020805300aa1c3c25b8bb714a20d346618cb719a6102c037411d808a010402880550892108c01f817f01cf334c219871481b7036c08e8681029e1a4c00280e70d19048e27183e8823b05b4028804f033e05b46b381230d06139c00282e50239048e1728011040e369c2788c731ad1047e028804f033d04761f48698823713ec2e640e981d21d4c0aa41119b263492087c67b0885041e0f1850e819711ac2f740ad8f4e1f1c08380ad0886166c065867a821719ec673410785ca0d3a082c0d71496042c3af810301ae04143d385ef0f8e339c33b8ce1020e035c082810b0bde0b9c1a7410b81ae04142f782ed0206035c08285ef0612118c6c0846115d2042c0618ea10f6e1d246b7849705f60402085c0d7020a0b942f7410581ae118c1e98543020a1f1c221867b0cf2357430e84310f89041e172877d0cce1e32082c10301ae008474d84e10b362ba42318105088621dc1a8800512720b64563410581ae150c010800f020a14d44da41058cee338406b8021001e150c29a8109058e0cf449a410382061d3406b800f104203dc22187f90cf609c46e3863d0fbe140440f8def08e9040e06b882102060b942f7859b100a04143e881071b8e1fa4584881c820f206441087df05fe335a082c0d705ca166c2788207000e20743ef82ff0ca9040e08188208187150c23180c2820703dc3fc40f5809e01541e3822e81c7038c0bc8db4815302a44c240f387ce2bd2077c4fd07c6140206bc223013103560208d728133265c04c881301aa0264409803301de229417f85051a4619ec31e80d712460b9c07788a50e3e10a407940998f6203bc4528303013226342828d230cee34cc36040f38a02265204cc09901ae248c27784650d460b9400786428133253c07788a50a0a25c404c837107660eb42fc892a81df03bc3d880091026265c180876681df035c6e3892281a711ac06b80f712fe26b41ba80d305da166c4b284510c2e18bc28389b481cf374422140d78446265c160850281ab00243d840d380121f1a068cb710211033e138844e819b1e644ac84f9019a2124221867b1aba18bc0678803071a241406888d10bda255a067c9590886)))) (q (q (ReplayFast.packedGroup 6 0x67404983d1061a05e403e808100ee020c02a83f3084a108c00f8abf151a0ab4569405589ca166c1ef80551a4a002c327857b049a1724080408183160c24040807d8b36021a03cc07900fa021e3a3809d029901f603e8081876e0ec203ec07701a6110c28a891680f311ac24b807b00f211f431286210bea34cc03e891d10b609544be407d9a560dc4228887080f7252c4b0808d12c90196184859b00560036006806480f3034c49c407781ee20fa036c1e5071e33cc0288029173101a6219879080cb001c3d04063879634d4330866e808b08cc02281be80bf002402d4031806201aa02ec0bb0f41012e2cd805d08ce113402f80270096340c73e405f80ba119c226846108ea150c1e98149044e012c07f84470631012e02f80a1032e012a02ec7c300021efa02dc0ad0ef21e04673867b0c5e1c043bf405999ce34a4380404f85de38ca023cc73000100a603180288087155c32c403b8aaa1aca016c3d1087a0d0c35c402b829e0002012c5450d5610f419780d8801b001c05d400b8c3a17a42a284310a62144a003c0ad000e002c00687b30d3a1f22006cee30e021ed4339864a8017001c056800b000e02b4380864b199a339c2728371001a193469984fb01f20c84315842d05d211443e1400b8f92002c6734007827a1eac00684e5000e1d6c01080c51b8e1de458487a8804309643c440078f5600341c184f10002053c00387a905e60432006c3830b81002e006867a8007000c00583cb0906155404340038042000c4654021858200840128009082d0096160817080430b042258080801723b400189270f6a002416b88171b7a01b42e740038896000600584e3000a0004221867b1aba18bc29b84911da20452000c0050002000c02c80d70016005400bc38309c6120c27c85530aca14dc528834d0cf619dc4218439086e35743178d33020e12442868701022a0eec00b83770e0e013200bc64508a608541e786c30099005606b806f0027043c006c62f1cf1002e0008003000a016427c85650cee34cc48d40038002035c09380048003001427c84430cf618bc00081950ef61432000c2e5000a000c0058471000212b42cd81951916110c33c861d0cf618bc27c82c10ef60454060800d0212086c5748ae6801b18bc31e8d5d0a6e365c6c788f10a9612440168357020e04bc14182dd0342175c6bf86cb0af1002e07e800380020b942cd8543000a000c0ca800d002a004c2218a51069a19ec21683210c7a18bc6b88e790e0225240058501111d004e1728195002600143bd80170c7621d412c8604802f001427c848305ca166c2a98829112e2c241b9888504e2368428981fb0afd005600a886b13562c2447a863b07c900563bd801512be392c73c82ff0c9e22d42f48dc701b5005627f80150d6e03bc44e4015988a00243d2400d800606540008109001a0b944d984ab1172004e62280090159000e00284f90002000c2b2867b0cf218f430e800d1366140415b88b91b8e23ea006c00509f2159433c861d0cf618bc172859b1cf2259c31d82b71132371c46a400389c614dc00284f900060004204854307c20b945288565069a210c097867b0cee0c843178d331ae2143408a81070182083c00581d5001a033c1ac80dd130a12cc3368eb702ae0464026807908ee1b42006c00500fa02fa005cdc7130a048a001c00505ca000c2958d8909f2166c2b2800b0cee01f434586bc8017000c20982e50a56002c1f98ccb09a20b42005c2e50b36083c0ca82d101d208440d280910c71000e2a183d1012e09e400184730a51000e21e80011a620d22000c2e50b36150c00183d106aa152404b827900420004034806504be3a9c0fa834b01620d140728d7108220c3c01285c705e6328a000c0210a86000c1e88549012e09e413b82e5000200941a286c5087a10fc6f58017039a12a2000c0030042150c1e88549012e09e41aa82e50b36000400984f1001a002c1fe40138002000c010854307a2152404b827906aa0b942cd8ccb032a0034005c473001500362a480e5001a109c24781128003150c00183d10a92025c13b8355037e0084172859b087a10fc000801700260d2c00a80428043150c00183d10a92025c13c827706aa0b942cd8021061a00ac5238d8b032a2ba401d81e9009e12741a28025008711cc31c860b05e500ee06f805b07a2178c02e8d7101ca1ae2010c2e50006011c665854307a2152404b827904ee0d542cd800500f606fc6978021068a0d0c072803b0a122ba4021807708e635c4323842d0531008613b8355059e0c4411e8251039a12743038e3f1bd60084307800a80f70b9400183d10a920184032807b062204cc307842a80f7000c023854906aa013c03d854307a2025c13b84a1093207e40ca81c080f7150c00183d10a92025c13c8277014a06a2027c20b0391011e2a183d10a92025c13c827706aa0b942cd84cb09a21574113803b00ca02c412480e50392177201dc549096e372425281cd00f6165a006c0e51d9e0832001c03b000603cc23885430c6a0014172859b008e039c27c85650cee34cc02780a9001a1f3c3f38b09103502a627c830102ee0334336899d1c96267a027c18b1ad63a84027400381fa00ec2ae82e51a6202a46c48509014a000a054c0051a6211c4172859b032a2ba410781c10aba150c06382d10a5614c400180a509ea) (q (ReplayFast.packedGroup 6 0x16002800d00b6001c3cf804f056a10ec3ac4005800a082c0234005801a016c001801b05de02e4221867b1aba17b4002401b8006166c038801b05223c3c07b80948037018c056400d800602b41768dc7001a130c2cd801780e2018c148400b8a2e1464024400581ee1e3a001c005000e000a002c005002e002c00840178016035c00289390aae005c001838300120bb42f789ad06e6006c4da804f117616cc10080b50ba1006e43b86690069005e0058005127200440698032802304140ac400b8016084c001838301060edc00b8011077e2b6460e80930122018437d401180060e0c1df85610aba000c1db800b0106005c00e82130706001400d801f0022029c27a893d006a26c2008c01700060edc0058083000a2b0c55182d905b624cc465825b09d624b43fe801106220a54070401f8ac2000c1db800b0106084c1c1800508c62ba456182d90045006e2b0855d00060edc005808304260e0c0028257061e37b40708ac31e160b6456b8cd3124e3a6c00f401780060edc005808304260e0c002801b002e00a42b0846315d200b45618aaf05b20c3c49380e119a60d9c56b402d80060e0c1df402980520efc56c4029893e37b462440178036000c1db800b01060e0c12c8217002e003c1098ae906d1005e001800b01060e0c00282ed0d123a6c0598213002d006e00280030016007c1db80830706006c17680368037085c109801b0126127c3038c7e803f0edc04184ed015619342f885b51cea0e2c49984c70441006e0d682170c062b2c3038efc8017007c00d800a803b139400e401b9496000c1c18005009e006a00ec5370c5a3c4425f81fc8037139400d89b1127a22f410084fd005d006e1db84e5096214343268d3319c200a42d988b700360072014c66d1265002e001800b05da007c27883b7000a00b401485371dc6249c31681ad0c2a22a402b8974805b13ec06440298ff6266a00fc005108a007c13a8864803f002c1768003076e0e0c00f87d5004a21c442d801b0211009623185ef15d205f41df873c803f1514275887108c603443f586250c5e141c42d400b80060edc1c180050012003c00f87d5001613ac43884630bde030c2578ae906123a843db8748803f0024002801f082e0014001801f00461b64001818d09e20bbc1db8d4d05ae09b4312862119c2168c31882c902d2130426380f100fe22a2011c9271dc624f200fc4f105de00240028e9b02b1002e004884510ca20d43ea84c519a603c40c681690902168c3104003800625a40058003000a13bc011801f08ce0e6401287c8803f000c00f800a804713bc002801f08ce05041cc804b001e00242308158803f09d44cd400b8006001449e4003800a000c4878005001624cc2aa8939003e0bb42cd892719a60f2c018401f806e1e4a005c00509861194005892d1c72003c3c9400b800a130c465893908661c0c0d98845017a1e4a001c00500061e8400588d70012075c4288159000a292c6d4400b8006138c3d0800505da007c4b08da91496118c42881ff05b218dc00585ce803f000c4b2894b00373adc5078700800713bc002800308ce166c0a0839905a6006c011801f07a2009c220826f01da009402d81370ec500962258036804721dc0eb88fc8037012c0078461003621c200fc01f086621a40eb88f2803f112c24181590012017c3dd83cd0085000e0118029003e000c17680d7000a05c4012802c806314dc33781cb0e06198c13481ad0bfe0fac152402d8006138c2ab853709061c9c43281ff05b209bc31b85d10b9e174c6ae861d0cb616942f584910a9a23c41e78359035a06bc15982b9053a01340768d548053008c00f800305da035c22684e309de14dc2418005005200b445485b30ba213a4064402d8406097430a8ddf013606b409084f50c5900a600f800501ae009630880c8804700142618025004602f40b84023898600143b18023047100962618005042608e401181d700b5008e26180091d5e0dec2328cd3001e190c71c845f06120f5c07585cb0eb9007e13a806a8037075c47c40178036087a008c01f01ae004426183bf08d60c340bc8017076a31945d882ad192d005e06b802b098603243a380f712223b8c48c40118316007c015801101ae0f5400b8e9d00d6027418b8910802f03240468030802300ac00f80d70a8a0c341848179033606740c5854901460a740cc853100520e3c0118011013e06e401284cb09ea0e64234801702420aaa00bce9d00d6005c04e8972804715241a18023095100a62a481790a12009402883430052109a012c1b906c5007e18480cb0002007c184859b02f20c3c0ce84f11a7600940478075015e08d40dc850b005a0142012c4f106120c3c1028e450a8a0c346758717046608240dc8051004a03ec1fd803f06820102012c6ab0656011200fc0650612166c1e8830d02f2066c0ce818b012601e400f829d033200940d6852b00220f04212806d03e210b402a8077055608ec1db80b680ef01dc43b405599160b6402a808300f60edc38183de80f72b3455d82ad150d0156487814d09f2398a00fc3090316166c03280790bde067404980ed003e015403d818b09ca0edc03e8871011a216a03ec30d061205e40c5808300fa0b64499856d1ce901f65608a85055a2ada02ac87706a224e40b3826f05b207fc2ec401f83160c242cd806500f2) (ReplayFast.packedGroup 4 0x15141768f0f1b8e003400986bd00de334c29c81108027002c000802b020a004c001400d8002118c19e400b800603dc176800b0b36000c00a800d1212245c085862f0a0e0f7a00ac00b000a0bb452580150bde166c080802508e90056176800b1d3600e4231859b000a032c32f83bf02021cf4186830f1b7608f40718eb1039a0aaa006c00305da002c2cd800d08861b4c4808059121500360018013120d002e00180d70016130c00a8cd3001a0404198400d81ee000a005c003001601ac22186771a663adc66c400b8006035c1768cd3001614e401d83cb067609a469a82b3033217f41f5400b928e3652002c003000a0034005805b05da130c2cd8001015a022433f8070801700340018005018a141400582e50002166c0a7856500a619e4181861d056a3c5c039400b803600340018005018a002c14082d30b36000c00b80ac8017006c0068003000a0314282878b003a166c3c38cd30015007600184430cf6357417787570bda1e3a00dc00d000a0314001844b08ca02b400d80951e1e0bbc18483070eae012c12c84e7003a03d4703401d804e0f5a00dc0030a0a0be41008d230cee33846b0400b8a76154c1e5856500161802006c007003600343ac401b89ce000c00280c50b820082006c4f105de0014003800300ba081c04486550f3d))) (q (ReplayFast.packedGroup 3 0x1c000800b000600f40818005001e001400180d50a760ad4135800d00ce03c401d869b0116397c042400d8b36119c1828c68800f001c000800b0006003407b81030026003c04c80690fee02142f7802701850036000800d0021004e00180010a060034033869d003100361db8003088619f42b88d4d000d00060058003000200140048105001a0edc00983ab1a99004e001800100160014004810505ca003c32185ef001a004c3f28815066e2c243ed804f0f99004e6698ed30d3a2032006c003001600040028009020a0b9400786430bde13e40378cd3067e201c3f18d9116121af402787ca8017000c00580010056) (q (ReplayFast.packedGroup 1 0x15c4007847b00dd003e0068001000e00440a6818d0016003c001830117ca0c242f781588023002c007800d000600442328301193d00460008158801b) (ReplayFast.packedGroup 0 0x2c000800900090006002800d000e00040018011029a06341808d250cfa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21412 : (runProg 6 (evenMask 217) (s21412,get4 s21412 0) p21412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h27 h46 h47 h52 h56 h60 h64 h77 h78 h91 h95 h96 h103 h112 h114 h124 h126 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have good : Claims4 f s21412 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4992,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1038 53),Z6322,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2185,(R Z7509 u47 47),Z2185,Z2185⟩,Z3710⟩,⟨⟨Z242,Z5198,Z242,Z242⟩,⟨Z1291,(R Z6746 u52 52),Z1291,Z1291⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7759 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,(R Z3976 u78 78)⟩,⟨⟨(R Z488 u78 78),(R Z5521 u103 103),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u27 Z1572 27),(R Z6943 u47 47),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u53 Z2819 53),Z4483⟩,⟨⟨Z740,(R (R (R Z5742 u103 103) u114 114) u127 127),Z740,Z740⟩,⟨(R u117 Z1917 117),(R Z7164 u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z3372,(R (R Z4798 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5041 u112 112) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1100,Z6454,Z1100,Z1100⟩,⟨Z2236,Z7568,Z2236,Z2236⟩,Z3759⟩,⟨⟨Z306,(R (R Z5267 u103 103) u127 127),Z306,Z306⟩,⟨Z1337,Z6796,Z1337,Z1337⟩,⟨Z2658,(R (R (R Z7792 u46 46) u52 52) u95 95),Z2658,Z2658⟩,Z4068⟩,⟨⟨(R u4 Z554 4),Z5543,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1712,Z7042,Z1712,Z1712⟩,(R u121 Z2932 121),(R Z4566 u114 114)⟩,⟨⟨(R u1 Z814 1),(R Z5795 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1972,(R Z7259 u95 95),Z1972,Z1972⟩,Z3430,(R (R Z4848 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5109 u114 114),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,(R Z6581 u95 95),Z1134,Z1134⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z7648 u46 46),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3803⟩,⟨⟨(R u4 Z353 4),(R Z5329 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1447,(R Z6839 u95 95),Z1447,Z1447⟩,⟨(R u53 Z2729 53),(R (R Z7838 u46 46) u52 52),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z4150⟩,⟨⟨(R u68 Z590 68),(R Z5653 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1793,Z7085,Z1793,Z1793⟩,(R u57 Z2956 57),(R (R Z4672 u112 112) u127 127)⟩,⟨⟨(R Z915 u114 114),Z5978,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z7409 u52 52),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,Z3563,(R Z4878 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5150 u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1216 96),(R (R Z6690 u46 46) u47 47),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2379,(R (R Z7702 u47 47) u95 95),Z2379,Z2379⟩,Z3858⟩,⟨⟨(R u65 Z422 65),(R (R Z5367 u103 103) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1527 96),(R Z6875 u47 47),(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2753,(R Z4230 u114 114)⟩,⟨⟨Z664,(R Z5686 u127 127),Z664,Z664⟩,⟨(R u68 Z1853 68),(R Z7126 u52 52),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u128 (R u126 Z3200 126) 128),(R (R Z4762 u78 78) u114 114)⟩,⟨⟨(R u4 Z984 4),Z6110,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2136,(R Z7451 u52 52),Z2136,Z2136⟩,Z3632,Z4938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5001 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1059 117),(R Z6338 u47 47),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2189,Z7517,Z2189,Z2189⟩,Z3719⟩,⟨⟨Z264,(R Z5224 u103 103),Z264,Z264⟩,⟨Z1305,(R Z6760 u46 46),Z1305,Z1305⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7764 u46 46) u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R Z3994 u78 78)⟩,⟨⟨(R u27 Z512 27),(R Z5525 u112 112),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6972,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,(R u117 Z2845 117),(R Z4520 u103 103)⟩,⟨⟨(R Z756 u95 95),(R Z5755 u114 114),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1937,Z7189,Z1937,Z1937⟩,Z3382,(R Z4817 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5066 u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1114,(R Z6478 u46 46),Z1114,Z1114⟩,⟨Z2240,Z7591,Z2240,Z2240⟩,Z3763⟩,⟨⟨(R Z330 u103 103),(R Z5276 u127 127),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u27 Z1343 27),Z6807,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2663,(R Z7806 u52 52),Z2663,Z2663⟩,Z4088⟩,⟨⟨(R u4 Z561 4),(R Z5552 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1739,(R Z7050 u47 47),Z1739,Z1739⟩,(R u121 Z2937 121),Z4592⟩,⟨⟨(R u65 Z851 65),(R (R Z5817 u112 112) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1976,Z7272,Z1976,Z1976⟩,Z3470,(R (R (R Z4853 u78 78) u103 103) u114 114)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5129,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1161,(R Z6646 u52 52),Z1161,Z1161⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7674 u46 46),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3823⟩,⟨⟨(R u68 Z367 68),(R Z5333 u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1472 u13 13),(R Z6845 u47 47),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u53 Z2736 53),(R (R (R Z7849 u46 46) u47 47) u52 52),(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R Z4166 u114 114)⟩,⟨⟨(R u77 Z638 77),(R Z5658 u103 103),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R Z1814 u103 103),(R Z7091 u46 46),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u121 Z3039 121),(R Z4734 u78 78)⟩,⟨⟨Z950,(R Z5993 u95 95),Z950,Z950⟩,⟨(R u57 Z2086 57),Z7428,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3570,(R (R (R Z4893 u78 78) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5164 u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1235,Z6725,Z1235,Z1235⟩,⟨(R (R Z2396 u78 78) u112 112),(R (R Z7727 u46 46) u47 47),(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,Z3862⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z5375 u112 112),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u126 Z1535 126),(R Z6892 u95 95),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u53 Z2759 53),Z4266⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R (R Z5697 u114 114) u127 127),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨(R u68 Z1860 68),(R Z7133 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R (R Z3234 u47 47) u59 59) u64 64),(R Z4772 u78 78)⟩,⟨⟨(R u68 Z1004 68),Z6130,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2151,(R Z7464 u46 46),Z2151,Z2151⟩,Z3641,(R Z4945 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5013,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),Z6370,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2220,Z7526,Z2220,Z2220⟩,Z3733⟩,⟨⟨(R Z279 u78 78),Z5248,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1316,Z6781,Z1316,Z1316⟩,⟨(R Z2582 u52 52),(R (R Z7778 u46 46) u95 95),(R Z2582 u52 52),(R Z2582 u52 52)⟩,(R Z4016 u78 78)⟩,⟨⟨Z532,(R Z5532 u103 103),Z532,Z532⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z7003 u95 95),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,(R (R u56 Z2883 56) u64 64),(R Z4536 u103 103)⟩,⟨⟨Z773,(R Z5767 u127 127),Z773,Z773⟩,⟨Z1959,(R Z7198 u46 46),Z1959,Z1959⟩,Z3413,(R Z4821 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5078,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1121,Z6502,Z1121,Z1121⟩,⟨(R u60 Z2245 60),Z7633,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3780⟩,⟨⟨(R u4 Z339 4),(R Z5285 u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u27 Z1358 27),Z6824,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z7821 u52 52),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,(R Z4118 u127 127)⟩,⟨⟨(R u68 Z574 68),Z5561,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1760,Z7071,Z1760,Z1760⟩,(R u121 Z2944 121),(R Z4622 u112 112)⟩,⟨⟨Z879,(R (R Z5827 u114 114) u127 127),Z879,Z879⟩,⟨Z2032,(R Z7280 u47 47),Z2032,Z2032⟩,Z3493,(R (R Z4861 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5137 u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1179 u95 95),(R Z6659 u46 46),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),(R Z7679 u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,Z3829⟩,⟨⟨(R u68 Z377 68),Z5354,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z6853 u47 47) u95 95),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u117 Z2741 117),Z4190⟩,⟨⟨(R u77 Z644 77),(R Z5666 u114 114),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u4 Z1822 4),Z7112,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u60 (R (R Z3076 u52 52) u59 59) 60),(R (R Z4750 u78 78) u127 127)⟩,⟨⟨(R Z967 u91 91),(R Z6018 u47 47),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u121 Z2112 121),Z7434,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3594,(R Z4914 u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5171 u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1268 121),Z6737,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z7735 u95 95),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3875⟩,⟨⟨Z459,(R Z5384 u114 114),Z459,Z459⟩,⟨(R u126 Z1544 126),Z6910,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u126 (R u117 Z2788 117) 126),(R Z4290 u114 114)⟩,⟨⟨Z711,(R (R Z5710 u103 103) u112 112),Z711,Z711⟩,⟨(R u53 Z1874 53),(R (R Z7141 u46 46) u95 95),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z3337,(R (R Z4778 u78 78) u114 114)⟩,⟨⟨(R u68 Z1012 68),Z6174,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2174,(R Z7479 u46 46),Z2174,Z2174⟩,Z3672,(R Z4968 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5029 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R Z6414 u95 95),Z1088,Z1088⟩,⟨Z2224,(R (R Z7536 u47 47) u95 95),Z2224,Z2224⟩,Z3739⟩,⟨⟨Z301,(R Z5252 u114 114),Z301,Z301⟩,⟨Z1330,Z6787,Z1330,Z1330⟩,⟨Z2645,(R (R Z7785 u52 52) u95 95),Z2645,Z2645⟩,(R (R Z4028 u78 78) u114 114)⟩,⟨⟨(R Z544 u91 91),(R (R Z5536 u103 103) u114 114),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u65 Z1689 65),(R Z7028 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2927 57),Z4559⟩,⟨⟨(R Z784 u32 32),(R Z5774 u114 114),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1966,Z7228,Z1966,Z1966⟩,Z3422,(R Z4840 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5104 u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1126,Z6546,Z1126,Z1126⟩,⟨(R u60 Z2261 60),Z7644,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3786⟩,⟨⟨(R u4 Z346 4),(R (R Z5292 u112 112) u114 114),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u60 (R u27 Z1404 27) 60),(R Z6830 u95 95),(R u60 (R u27 Z1404 27) 60),(R u60 (R u27 Z1404 27) 60)⟩,⟨(R u53 Z2725 53),(R Z7833 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z4134⟩,⟨⟨(R u68 Z583 68),(R (R Z5571 u112 112) u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1764 u114 114),Z7077,(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R u60 (R u57 Z2949 57) 60),(R (R Z4650 u112 112) u114 114)⟩,⟨⟨Z901,Z5954,Z901,Z901⟩,⟨(R u56 Z2047 56),Z7400,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3531,(R (R Z4869 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5142 u103 103) u114 114),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u56 Z1186 56),(R Z6677 u47 47),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u77 Z2330 77),(R Z7693 u46 46),(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3835⟩,⟨⟨(R u1 Z389 1),(R Z5363 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1508,(R Z6870 u46 46),Z1508,Z1508⟩,(R u117 Z2747 117),Z4214⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R Z5679 u127 127),(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨(R u4 Z1833 4),Z7122,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u128 (R u126 Z3196 126) 128),(R Z4756 u78 78)⟩,⟨⟨(R u4 Z973 4),Z6058,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2121 121),(R Z7444 u95 95),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3602,Z4925⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z5182 u114 114) u127 127),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R u121 Z1280 121),Z6742,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7754,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3883⟩,⟨⟨Z466,(R Z5396 u127 127),Z466,Z466⟩,⟨Z1568,Z6934,Z1568,Z1568⟩,(R u56 (R u53 Z2808 53) 56),(R Z4398 u114 114)⟩,⟨⟨(R u77 Z732 77),(R (R Z5724 u103 103) u127 127),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u117 Z1903 117),Z7152,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3353,(R (R Z4788 u78 78) u103 103)⟩,⟨⟨Z1018,Z6298,Z1018,Z1018⟩,⟨Z2178,(R Z7499 u52 52),Z2178,Z2178⟩,Z3684,(R Z4972 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4993,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1053 117),Z6326,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2186,(R Z7510 u52 52),Z2186,Z2186⟩,Z3713⟩,⟨⟨Z248,Z5200,Z248,Z248⟩,⟨Z1299,Z6753,Z1299,Z1299⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7760 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,(R Z3980 u78 78)⟩,⟨⟨(R Z491 u78 78),Z5522,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1573,(R Z6944 u52 52),Z1573,Z1573⟩,(R u53 Z2820 53),(R Z4490 u114 114)⟩,⟨⟨(R u77 Z742 77),(R (R Z5746 u103 103) u127 127),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1924,(R (R Z7167 u46 46) u47 47),Z1924,Z1924⟩,Z3373,(R Z4814 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5046 u114 114) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1101,(R Z6458 u95 95),Z1101,Z1101⟩,⟨Z2237,(R Z7576 u52 52),Z2237,Z2237⟩,Z3760⟩,⟨⟨Z310,Z5269,Z310,Z310⟩,⟨Z1338,Z6800,Z1338,Z1338⟩,⟨Z2659,(R (R (R Z7794 u47 47) u52 52) u95 95),Z2659,Z2659⟩,Z4076⟩,⟨⟨(R u4 Z555 4),(R Z5544 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1729,Z7043,Z1729,Z1729⟩,(R u121 Z2933 121),(R Z4568 u114 114)⟩,⟨⟨(R u65 Z840 65),(R (R Z5796 u112 112) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1973,(R (R Z7261 u46 46) u95 95),Z1973,Z1973⟩,Z3452,(R (R Z4850 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5110,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,(R (R Z6594 u52 52) u95 95),Z1135,Z1135⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z7649 u47 47),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3805⟩,⟨⟨(R u68 Z361 68),Z5330,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1469,Z6842,Z1469,Z1469⟩,⟨(R u53 Z2731 53),(R (R Z7840 u47 47) u52 52),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z4151⟩,⟨⟨(R u68 Z592 68),(R Z5654 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1799,Z7087,Z1799,Z1799⟩,(R u126 (R u121 Z2978 121) 126),(R (R Z4690 u114 114) u127 127)⟩,⟨⟨(R Z916 u114 114),Z5982,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z7412,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,Z3564,(R (R Z4882 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5151 u114 114),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1219 96),(R (R Z6694 u46 46) u52 52),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u126 Z2380 126),(R Z7719 u46 46),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3859⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z5372 u103 103) u127 127),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u96 Z1528 96),(R (R Z6878 u46 46) u47 47),(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u56 (R u53 Z2754 53) 56),(R Z4250 u127 127)⟩,⟨⟨Z666,(R (R Z5687 u112 112) u114 114),Z666,Z666⟩,⟨(R u68 Z1854 68),(R Z7128 u95 95),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u126 (R Z3209 u125 125) 126),(R (R Z4767 u78 78) u127 127)⟩,⟨⟨(R u4 Z987 4),Z6114,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2138,(R (R Z7457 u46 46) u95 95),Z2138,Z2138⟩,Z3633,Z4940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5005 u103 103) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1064 117),(R Z6342 u52 52),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2198,(R Z7520 u52 52),Z2198,Z2198⟩,Z3727⟩,⟨⟨Z270,(R Z5228 u112 112),Z270,Z270⟩,⟨Z1310,(R Z6761 u47 47),Z1310,Z1310⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7766 u47 47) u52 52),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R Z3996 u78 78)⟩,⟨⟨Z515,(R Z5526 u114 114),Z515,Z515⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6976,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R Z4526 u103 103) u112 112)⟩,⟨⟨Z758,(R Z5760 u127 127),Z758,Z758⟩,⟨(R Z1948 u46 46),Z7191,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3384,(R Z4818 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5072 u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1116,(R Z6486 u52 52),Z1116,Z1116⟩,⟨Z2241,(R Z7594 u47 47),Z2241,Z2241⟩,Z3775⟩,⟨⟨(R Z333 u103 103),Z5277,(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R u27 Z1346 27),Z6818,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2665,(R Z7810 u52 52),Z2665,Z2665⟩,(R Z4096 u112 112)⟩,⟨⟨(R u4 Z563 4),Z5554,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1740,Z7068,Z1740,Z1740⟩,(R u121 Z2938 121),(R Z4594 u112 112)⟩,⟨⟨(R u65 Z854 65),(R Z5818 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1984,(R Z7274 u46 46),Z1984,Z1984⟩,Z3471,(R (R (R Z4858 u78 78) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5130,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1176 u95 95),Z6653,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2295,(R Z7675 u47 47),Z2295,Z2295⟩,Z3826⟩,⟨⟨(R u68 Z371 68),(R Z5339 u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1473 u13 13),(R Z6846 u52 52),(R Z1473 u13 13),(R Z1473 u13 13)⟩,(R u117 Z2737 117),Z4171⟩,⟨⟨(R u77 Z639 77),(R (R Z5662 u103 103) u127 127),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1815,(R Z7093 u52 52),Z1815,Z1815⟩,(R (R u60 (R (R Z3073 u52 52) u59 59) 60) u64 64),(R (R Z4740 u78 78) u103 103)⟩,⟨⟨Z956,Z6006,Z956,Z956⟩,⟨(R u57 Z2089 57),Z7429,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3589,Z4909⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5165 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z6728 u47 47),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2440,(R (R Z7728 u46 46) u52 52),Z2440,Z2440⟩,Z3863⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z5376 u114 114),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u96 Z1537 96),Z6895,(R u96 Z1537 96),(R u96 Z1537 96)⟩,(R u53 Z2760 53),(R Z4272 u103 103)⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R Z5701 u127 127),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨(R u68 Z1862 68),(R Z7134 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R (R Z3237 u47 47) u59 59),(R (R Z4773 u78 78) u103 103)⟩,⟨⟨(R u68 Z1006 68),Z6131,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2159 u46 46),(R Z7471 u47 47),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3642,(R Z4946 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5014 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,Z6378,Z1076,Z1076⟩,⟨Z2221,(R Z7527 u46 46),Z2221,Z2221⟩,Z3735⟩,⟨⟨(R Z280 u78 78),Z5249,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1325,Z6782,Z1325,Z1325⟩,⟨Z2585,(R (R Z7779 u47 47) u95 95),Z2585,Z2585⟩,(R Z4020 u78 78)⟩,⟨⟨(R Z540 u91 91),(R Z5533 u103 103),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1659,(R (R Z7005 u46 46) u95 95),Z1659,Z1659⟩,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R (R Z4552 u103 103) u127 127)⟩,⟨⟨(R Z779 u32 32),(R (R Z5768 u112 112) u114 114),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1961,(R Z7199 u47 47),Z1961,Z1961⟩,Z3415,(R (R Z4825 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5081 u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1123,Z6510,Z1123,Z1123⟩,⟨(R u60 Z2248 60),Z7637,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3782⟩,⟨⟨(R u4 Z340 4),(R Z5286 u114 114),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1394,(R Z6825 u46 46),Z1394,Z1394⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z7824 u47 47),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,(R Z4120 u127 127)⟩,⟨⟨(R u68 Z577 68),(R Z5565 u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1761 u114 114),Z7072,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R (R u121 Z2945 121) u125 125),(R Z4626 u114 114)⟩,⟨⟨Z882,(R (R Z5838 u112 112) u114 114),Z882,Z882⟩,⟨(R u56 Z2033 56),(R Z7281 u52 52),(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3498,(R (R Z4862 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5139 u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1180 u95 95),(R Z6666 u52 52),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z7688 u95 95),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,Z3830⟩,⟨⟨(R u68 Z378 68),(R Z5356 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1500,(R (R Z6854 u52 52) u95 95),Z1500,Z1500⟩,(R u117 Z2742 117),Z4198⟩,⟨⟨(R u77 Z645 77),(R Z5671 u127 127),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u4 Z1825 4),(R Z7114 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4751 u78 78)⟩,⟨⟨(R Z968 u91 91),(R Z6022 u52 52),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u121 Z2115 121),(R Z7435 u95 95),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3595,(R Z4915 u114 114)⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),(R (R Z5172 u112 112) u114 114),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨(R u121 Z1270 121),Z6738,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R Z7737 u46 46) u95 95),(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,Z3880⟩,⟨⟨Z461,(R Z5389 u127 127),Z461,Z461⟩,⟨(R u27 Z1564 27),(R Z6913 u46 46),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u117 Z2789 117),(R Z4310 u127 127)⟩,⟨⟨Z713,(R (R Z5711 u103 103) u114 114),Z713,Z713⟩,⟨(R u53 Z1879 53),(R (R Z7142 u47 47) u95 95),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z3341,(R (R Z4783 u78 78) u127 127)⟩,⟨⟨(R u68 Z1013 68),Z6210,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2175,(R Z7480 u47 47),Z2175,Z2175⟩,Z3674,Z4969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5030 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1090,Z6422,Z1090,Z1090⟩,⟨Z2225,(R Z7544 u52 52),Z2225,Z2225⟩,Z3741⟩,⟨⟨Z302,(R Z5257 u127 127),Z302,Z302⟩,⟨Z1334,(R Z6789 u46 46),Z1334,Z1334⟩,⟨Z2647,(R (R Z7787 u46 46) u95 95),Z2647,Z2647⟩,(R (R Z4046 u78 78) u127 127)⟩,⟨⟨Z546,(R Z5537 u103 103),Z546,Z546⟩,⟨(R u65 Z1692 65),(R (R Z7031 u46 46) u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2928 57),(R Z4561 u112 112)⟩,⟨⟨(R u96 Z790 96),(R (R Z5778 u114 114) u127 127),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1968,Z7242,Z1968,Z1968⟩,Z3424,(R Z4841 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5105,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1127,Z6550,Z1127,Z1127⟩,⟨Z2264,Z7645,Z2264,Z2264⟩,Z3787⟩,⟨⟨(R u4 Z347 4),(R (R Z5297 u112 112) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u60 Z1409 60),Z6833,(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨(R u53 Z2726 53),(R Z7834 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z4136⟩,⟨⟨(R u68 Z586 68),(R Z5572 u114 114),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1765,(R Z7078 u46 46),Z1765,Z1765⟩,(R u60 (R u57 Z2950 57) 60),(R (R Z4652 u112 112) u114 114)⟩,⟨⟨Z911,Z5958,Z911,Z911⟩,⟨(R u56 Z2050 56),Z7401,(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3534,(R (R Z4875 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5147 u103 103) u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1203 u32 32),(R Z6678 u47 47),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u77 Z2334 77),(R Z7694 u47 47),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3837⟩,⟨⟨(R u65 Z415 65),(R Z5364 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1517,(R Z6871 u47 47),Z1517,Z1517⟩,(R u117 Z2748 117),Z4222⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R Z5680 u112 112),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨(R u4 Z1836 4),Z7123,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u128 (R u126 Z3197 126) 128),(R (R Z4757 u78 78) u103 103)⟩,⟨⟨(R u4 Z976 4),(R Z6066 u95 95),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2123 121),Z7447,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3603,Z4927⟩⟩,⟨⟨⟨(R u77 (R u65 Z218 65) 77),(R Z5186 u127 127),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R Z1282 u91 91),Z6743,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7755 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3884⟩,⟨⟨Z476,(R (R Z5397 u112 112) u114 114),Z476,Z476⟩,⟨Z1569,Z6936,Z1569,Z1569⟩,(R u56 (R u53 Z2809 53) 56),(R Z4418 u127 127)⟩,⟨⟨(R u77 Z733 77),(R (R Z5726 u103 103) u114 114),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u117 Z1905 117),(R Z7159 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3355,(R Z4791 u78 78)⟩,⟨⟨Z1023,Z6302,Z1023,Z1023⟩,⟨Z2180,Z7501,Z2180,Z2180⟩,Z3691,Z4974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4995 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1056 117),Z6330,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2187,Z7514,Z2187,Z2187⟩,Z3716⟩,⟨⟨Z249,(R Z5201 u112 112),Z249,Z249⟩,⟨Z1300,Z6754,Z1300,Z1300⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7761 u52 52),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,(R Z3982 u78 78)⟩,⟨⟨(R Z492 u78 78),Z5523,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6961,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,(R u53 Z2821 53),(R Z4510 u127 127)⟩,⟨⟨(R u77 Z744 77),Z5753,(R u77 Z744 77),(R u77 Z744 77)⟩,⟨Z1925,(R (R Z7168 u46 46) u52 52),Z1925,Z1925⟩,Z3375,(R (R Z4815 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5057,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,Z6466,Z1105,Z1105⟩,⟨Z2238,Z7582,Z2238,Z2238⟩,Z3761⟩,⟨⟨Z328,(R Z5270 u112 112),Z328,Z328⟩,⟨Z1339,Z6801,Z1339,Z1339⟩,⟨Z2660,(R Z7801 u52 52),Z2660,Z2660⟩,(R Z4080 u103 103)⟩,⟨⟨(R u4 Z557 4),Z5546,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1734,Z7048,Z1734,Z1734⟩,(R u121 Z2934 121),(R Z4586 u127 127)⟩,⟨⟨(R u65 Z843 65),(R (R Z5801 u112 112) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1974,(R (R Z7262 u47 47) u95 95),Z1974,Z1974⟩,Z3456,(R (R Z4851 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5114 u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1137,(R Z6622 u52 52),Z1137,Z1137⟩,⟨(R Z2292 u124 124),(R Z7650 u52 52),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3806⟩,⟨⟨(R u68 Z365 68),Z5331,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1470 u13 13),Z6843,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u53 Z2732 53),(R (R Z7843 u46 46) u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z4158⟩,⟨⟨Z595,(R Z5655 u103 103),Z595,Z595⟩,⟨Z1805,Z7089,Z1805,Z1805⟩,(R u126 (R u121 Z2979 121) 126),(R (R Z4692 u114 114) u127 127)⟩,⟨⟨(R u27 Z935 27),Z5986,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R Z7421 u52 52),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,Z3566,(R (R (R Z4883 u78 78) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5156 u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1222 96),(R (R Z6702 u47 47) u52 52),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u126 Z2382 126),(R Z7720 u47 47),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3860⟩,⟨⟨(R u65 Z427 65),Z5373,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R Z6879 u46 46) u52 52),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,(R u56 (R u53 Z2756 53) 56),(R Z4252 u127 127)⟩,⟨⟨Z669,(R (R Z5692 u112 112) u127 127),Z669,Z669⟩,⟨(R u68 Z1857 68),Z7131,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R (R (R Z3232 u47 47) u59 59) u64 64),(R Z4768 u78 78)⟩,⟨⟨(R u68 Z999 68),Z6126,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2140,(R (R Z7458 u47 47) u95 95),Z2140,Z2140⟩,Z3635,Z4942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5006 u103 103) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1065 117),Z6358,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z2212 u47 47) u59 59),(R Z7522 u95 95),(R (R Z2212 u47 47) u59 59),(R (R Z2212 u47 47) u59 59)⟩,Z3729⟩,⟨⟨(R Z275 u78 78),(R Z5234 u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1311,(R Z6762 u52 52),Z1311,Z1311⟩,⟨Z2580,(R Z7770 u95 95),Z2580,Z2580⟩,(R (R Z4008 u78 78) u103 103)⟩,⟨⟨Z523,Z5527,Z523,Z523⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6986,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R Z4528 u103 103) u112 112)⟩,⟨⟨Z762,(R Z5761 u112 112),Z762,Z762⟩,⟨(R Z1949 u46 46),Z7192,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3385,(R (R Z4819 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5074,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1118,Z6493,Z1118,Z1118⟩,⟨Z2242,(R Z7599 u95 95),Z2242,Z2242⟩,Z3776⟩,⟨⟨Z334,(R Z5278 u112 112),Z334,Z334⟩,⟨(R u27 Z1347 27),Z6819,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R Z7812 u46 46) u47 47),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,(R Z4100 u114 114)⟩,⟨⟨(R u4 Z564 4),(R Z5558 u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1743,Z7069,Z1743,Z1743⟩,(R u121 Z2942 121),(R Z4596 u112 112)⟩,⟨⟨Z864,(R (R Z5822 u112 112) u127 127),Z864,Z864⟩,⟨(R Z2001 u47 47),(R Z7275 u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3472,(R Z4859 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5131 u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1177 u95 95),(R Z6657 u46 46),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7676 u52 52),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3827⟩,⟨⟨(R u68 Z372 68),(R Z5352 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u77 Z1479 77),(R Z6850 u95 95),(R u77 Z1479 77),(R u77 Z1479 77)⟩,(R u117 Z2738 117),(R Z4186 u127 127)⟩,⟨⟨(R u77 Z640 77),Z5663,(R u77 Z640 77),(R u77 Z640 77)⟩,⟨(R Z1817 u103 103),Z7101,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R u60 (R (R Z3074 u52 52) u59 59) 60) u64 64),(R (R Z4744 u78 78) u112 112)⟩,⟨⟨(R Z964 u91 91),Z6010,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u57 Z2095 57),(R Z7430 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3591,Z4911⟩⟩,⟨⟨⟨Z175,(R Z5166 u114 114),Z175,Z175⟩,⟨(R u57 Z1242 57),Z6734,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R Z7730 u47 47) u52 52),(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,Z3866⟩,⟨⟨Z440,(R Z5381 u127 127),Z440,Z440⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z6898 u47 47),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,(R u53 Z2763 53),Z4274⟩,⟨⟨Z705,(R Z5708 u103 103),Z705,Z705⟩,⟨(R u68 Z1863 68),(R Z7135 u52 52),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z3331,(R Z4774 u78 78)⟩,⟨⟨(R u68 Z1008 68),(R Z6154 u46 46),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2164,(R Z7475 u46 46),Z2164,Z2164⟩,Z3644,(R Z4951 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5015 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,(R Z6394 u52 52),Z1077,Z1077⟩,⟨Z2222,(R Z7528 u47 47),Z2222,Z2222⟩,Z3737⟩,⟨⟨Z281,Z5250,Z281,Z281⟩,⟨Z1328,Z6783,Z1328,Z1328⟩,⟨Z2613,(R (R Z7783 u46 46) u95 95),Z2613,Z2613⟩,(R (R Z4023 u78 78) u112 112)⟩,⟨⟨Z541,(R Z5534 u103 103),Z541,Z541⟩,⟨(R u1 Z1663 1),(R Z7019 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2916 57),Z4556⟩,⟨⟨Z780,(R Z5769 u112 112),Z780,Z780⟩,⟨Z1963,(R Z7200 u52 52),Z1963,Z1963⟩,Z3417,(R (R Z4838 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5087 u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1124,Z6514,Z1124,Z1124⟩,⟨(R u60 Z2254 60),(R Z7641 u52 52),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3783⟩,⟨⟨(R u4 Z341 4),Z5287,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u60 (R u27 Z1398 27) 60),(R Z6826 u47 47),(R u60 (R u27 Z1398 27) 60),(R u60 (R u27 Z1398 27) 60)⟩,⟨(R (R Z2717 u120 120) u124 124),(R (R Z7827 u46 46) u47 47),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z4122⟩,⟨⟨(R u68 Z580 68),(R (R Z5566 u112 112) u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1762 u114 114),(R Z7073 u95 95),(R Z1762 u114 114),(R Z1762 u114 114)⟩,Z2946,(R Z4628 u114 114)⟩,⟨⟨Z885,(R (R (R Z5842 u112 112) u114 114) u127 127),Z885,Z885⟩,⟨(R u56 Z2038 56),(R (R Z7287 u46 46) u47 47),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3528,(R (R Z4867 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5140 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1181 u95 95),(R Z6673 u46 46),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u77 Z2325 77),Z7689,(R u77 Z2325 77),(R u77 Z2325 77)⟩,Z3832⟩,⟨⟨(R u68 Z379 68),(R Z5357 u114 114),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1505,(R Z6861 u52 52),Z1505,Z1505⟩,(R u117 Z2744 117),Z4206⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R Z5673 u112 112),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R u4 Z1827 4),Z7118,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 (R u53 Z3122 53) 57),(R Z4752 u78 78)⟩,⟨⟨(R Z969 u91 91),Z6050,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 Z2117 121),Z7439,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3596,(R Z4920 u127 127)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5173 u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1271 121),(R Z6739 u95 95),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R Z7738 u47 47) u95 95),(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,Z3881⟩,⟨⟨Z462,(R Z5390 u112 112),Z462,Z462⟩,⟨(R u27 Z1565 27),(R Z6914 u47 47),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2806,Z4374⟩,⟨⟨Z722,(R (R Z5716 u103 103) u127 127),Z722,Z722⟩,⟨(R u53 Z1885 53),(R (R Z7143 u52 52) u95 95),(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z3351,(R Z4785 u78 78)⟩,⟨⟨(R u68 Z1015 68),(R Z6222 u47 47),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2176,(R (R Z7483 u46 46) u47 47),Z2176,Z2176⟩,Z3675,Z4970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5036 u112 112) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1093,Z6426,Z1093,Z1093⟩,⟨Z2226,(R Z7553 u46 46),Z2226,Z2226⟩,Z3756⟩,⟨⟨Z303,(R Z5260 u103 103),Z303,Z303⟩,⟨Z1335,(R Z6790 u47 47),Z1335,Z1335⟩,⟨Z2648,(R (R Z7788 u47 47) u95 95),Z2648,Z2648⟩,(R (R Z4048 u78 78) u127 127)⟩,⟨⟨(R u4 Z548 4),(R (R Z5541 u103 103) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1698 65),(R (R Z7032 u46 46) u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R u57 Z2929 57) u59 59),(R Z4563 u112 112)⟩,⟨⟨(R u96 Z792 96),(R Z5789 u112 112),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1970,Z7251,Z1970,Z1970⟩,Z3425,(R (R Z4842 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5107,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1128,(R Z6562 u52 52),Z1128,Z1128⟩,⟨Z2270,Z7646,Z2270,Z2270⟩,Z3789⟩,⟨⟨(R u4 Z351 4),(R (R Z5302 u114 114) u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1431 96),(R Z6835 u46 46),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u53 Z2727 53),(R Z7835 u52 52),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z4142⟩,⟨⟨(R u68 Z587 68),(R (R Z5576 u114 114) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1787,(R Z7079 u47 47),Z1787,Z1787⟩,(R u57 Z2954 57),(R Z4656 u112 112)⟩,⟨⟨(R Z913 u114 114),Z5970,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z2052,Z7405,Z2052,Z2052⟩,Z3547,(R (R Z4876 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5148,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1210 96),(R Z6679 u47 47),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u77 Z2336 77),(R Z7695 u52 52),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3840⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z5365 u103 103),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R (R Z1522 u32 32) u62 62),(R Z6872 u52 52),(R (R Z1522 u32 32) u62 62),(R (R Z1522 u32 32) u62 62)⟩,(R u117 Z2751 117),Z4224⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R Z5681 u114 114),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨(R u68 Z1848 68),(R Z7124 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u128 (R u126 Z3198 126) 128),(R Z4759 u78 78)⟩,⟨⟨(R u4 Z978 4),Z6078,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 Z2125 121),(R Z7449 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3613,Z4929⟩⟩,⟨⟨⟨(R u77 (R u65 Z219 65) 77),Z5194,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1288,(R Z6744 u46 46),Z1288,Z1288⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7756 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3885⟩,⟨⟨Z482,(R (R Z5402 u112 112) u127 127),Z482,Z482⟩,⟨(R u27 Z1570 27),Z6940,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u56 (R u53 Z2810 53) 56),(R Z4472 u103 103)⟩,⟨⟨(R u77 Z735 77),(R (R Z5731 u103 103) u127 127),(R u77 Z735 77),(R u77 Z735 77)⟩,⟨(R u117 Z1907 117),(R Z7160 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z3357,(R (R Z4792 u78 78) u112 112)⟩,⟨⟨(R u53 Z1027 53),Z6306,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2183,Z7502,Z2183,Z2183⟩,Z3707,(R Z4978 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4996 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1058 117),(R Z6334 u46 46),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2188,Z7516,Z2188,Z2188⟩,Z3718⟩,⟨⟨Z250,(R Z5207 u127 127),Z250,Z250⟩,⟨Z1302,Z6758,Z1302,Z1302⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7763 u46 46) u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R Z3984 u78 78)⟩,⟨⟨Z493,Z5524,Z493,Z493⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6964,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,(R u53 Z2822 53),(R Z4515 u103 103)⟩,⟨⟨(R u77 Z746 77),(R Z5754 u112 112),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨Z1928,Z7188,Z1928,Z1928⟩,Z3376,(R Z4816 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5059,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1108,Z6470,Z1108,Z1108⟩,⟨Z2239,(R Z7586 u52 52),Z2239,Z2239⟩,Z3762⟩,⟨⟨(R Z329 u103 103),(R Z5271 u114 114),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1340,(R Z6803 u47 47),Z1340,Z1340⟩,⟨Z2661,(R Z7804 u46 46),Z2661,Z2661⟩,Z4084⟩,⟨⟨(R u4 Z560 4),(R Z5550 u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1736,(R Z7049 u46 46),Z1736,Z1736⟩,(R u121 Z2936 121),(R Z4587 u127 127)⟩,⟨⟨(R u65 Z845 65),(R (R Z5806 u114 114) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1975,(R (R Z7263 u52 52) u95 95),Z1975,Z1975⟩,Z3467,(R (R (R Z4852 u78 78) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5128,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1146,(R Z6642 u47 47),Z1146,Z1146⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7654 u95 95),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3809⟩,⟨⟨(R u68 Z366 68),Z5332,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1471 u13 13),(R Z6844 u46 46),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u53 Z2735 53),(R (R Z7844 u46 46) u52 52),(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z4164 u112 112)⟩,⟨⟨(R u77 Z637 77),(R (R Z5657 u103 103) u114 114),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R Z1813 u103 103),Z7090,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u121 Z2982 121),(R Z4708 u127 127)⟩,⟨⟨Z940,Z5990,Z940,Z940⟩,⟨(R (R Z2082 u112 112) u120 120),Z7424,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3568,(R (R (R Z4888 u78 78) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5158 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1231 u120 120),Z6716,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u126 Z2391 126),(R Z7721 u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3861⟩,⟨⟨(R u65 Z428 65),Z5374,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1533 126),(R (R Z6881 u47 47) u52 52),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u56 (R u53 Z2757 53) 56),Z4258⟩,⟨⟨(R (R Z674 u13 13) u46 46),(R Z5693 u114 114),(R (R Z674 u13 13) u46 46),(R (R Z674 u13 13) u46 46)⟩,⟨(R u68 Z1859 68),Z7132,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R (R Z3233 u59 59) u64 64),(R Z4770 u78 78)⟩,⟨⟨(R u68 Z1002 68),Z6129,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2145,(R (R Z7459 u52 52) u95 95),Z2145,Z2145⟩,Z3637,Z4944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5011 u103 103) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1067 117),Z6362,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2216,Z7525,Z2216,Z2216⟩,Z3732⟩,⟨⟨(R Z276 u78 78),(R Z5247 u103 103),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1313,Z6779,Z1313,Z1313⟩,⟨(R Z2581 u52 52),(R Z7776 u95 95),(R Z2581 u52 52),(R Z2581 u52 52)⟩,(R Z4010 u78 78)⟩,⟨⟨Z526,(R Z5531 u127 127),Z526,Z526⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z6997 u46 46),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R Z4532 u103 103) u114 114)⟩,⟨⟨Z771,(R Z5762 u114 114),Z771,Z771⟩,⟨Z1954,Z7197,Z1954,Z1954⟩,Z3412,(R (R Z4820 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5076,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1119,Z6494,Z1119,Z1119⟩,⟨Z2243,(R Z7620 u47 47),Z2243,Z2243⟩,Z3778⟩,⟨⟨(R u4 Z335 4),(R Z5284 u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u27 Z1349 27),Z6823,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z7820 u47 47),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,Z4104⟩,⟨⟨(R u4 Z566 4),(R Z5559 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1749,Z7070,Z1749,Z1749⟩,(R u121 Z2943 121),(R Z4620 u127 127)⟩,⟨⟨Z877,(R Z5823 u114 114),Z877,Z877⟩,⟨Z2030,(R Z7279 u46 46),Z2030,Z2030⟩,Z3489,(R Z4860 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5132 u114 114),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1178,(R Z6658 u46 46),Z1178,Z1178⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),(R Z7678 u46 46),(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,Z3828⟩,⟨⟨(R u68 Z373 68),Z5353,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u77 Z1490 77),(R (R Z6852 u46 46) u95 95),(R u77 Z1490 77),(R u77 Z1490 77)⟩,(R u117 Z2740 117),(R Z4188 u127 127)⟩,⟨⟨(R u77 Z641 77),(R Z5665 u112 112),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1818,Z7108,Z1818,Z1818⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R Z4745 u78 78) u114 114)⟩,⟨⟨Z966,(R Z6014 u46 46),Z966,Z966⟩,⟨(R u57 Z2100 57),(R Z7431 u47 47),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3593,Z4913⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5167,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6736,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z7733 u95 95),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,Z3868⟩,⟨⟨Z453,(R Z5383 u112 112),Z453,Z453⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6904,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,(R u126 (R u117 Z2787 117) 126),(R Z4288 u112 112)⟩,⟨⟨Z710,(R Z5709 u103 103),Z710,Z710⟩,⟨(R u68 Z1864 68),(R Z7139 u95 95),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z3333,(R (R Z4777 u78 78) u112 112)⟩,⟨⟨(R u68 Z1010 68),(R Z6162 u52 52),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2173,(R Z7476 u47 47),Z2173,Z2173⟩,Z3671,Z4967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5020 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1087,Z6402,Z1087,Z1087⟩,⟨Z2223,(R Z7529 u52 52),Z2223,Z2223⟩,Z3738⟩,⟨⟨Z290,(R Z5251 u112 112),Z290,Z290⟩,⟨Z1329,(R Z6784 u95 95),Z1329,Z1329⟩,⟨(R (R Z2635 u52 52) u59 59),(R (R Z7784 u47 47) u95 95),(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,(R (R Z4026 u78 78) u114 114)⟩,⟨⟨(R Z543 u91 91),(R (R Z5535 u103 103) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u1 Z1668 1),(R Z7023 u46 46),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u57 Z2926 57),Z4557⟩,⟨⟨(R Z783 u32 32),(R (R Z5773 u112 112) u127 127),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1965,Z7221,Z1965,Z1965⟩,Z3420,(R Z4839 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5103,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1125,(R Z6526 u52 52),Z1125,Z1125⟩,⟨(R u60 Z2259 60),(R Z7643 u95 95),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3784⟩,⟨⟨(R u4 Z345 4),(R Z5291 u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u60 (R u27 Z1403 27) 60),Z6829,(R u60 (R u27 Z1403 27) 60),(R u60 (R u27 Z1403 27) 60)⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R Z7830 u47 47) u52 52),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,Z4126⟩,⟨⟨(R u68 Z581 68),(R Z5567 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1763 u114 114),Z7076,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u60 (R u57 Z2948 57) 60),Z4632⟩,⟨⟨Z895,(R (R Z5856 u114 114) u127 127),Z895,Z895⟩,⟨(R u56 Z2044 56),(R (R Z7290 u47 47) u52 52),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3530,(R Z4868 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5141 u103 103) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1182,(R Z6674 u46 46),Z1182,Z1182⟩,⟨(R u77 Z2328 77),Z7691,(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3833⟩,⟨⟨Z387,(R Z5362 u127 127),Z387,Z387⟩,⟨Z1506,Z6869,Z1506,Z1506⟩,(R u117 Z2745 117),(R Z4212 u103 103)⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R Z5674 u114 114),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨(R u4 Z1831 4),Z7120,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4754 u78 78)⟩,⟨⟨Z970,Z6054,Z970,Z970⟩,⟨(R u121 Z2119 121),(R Z7440 u46 46),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3601,Z4921⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5177 u112 112) u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1279 121),Z6740,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2472,(R Z7746 u52 52),Z2472,Z2472⟩,Z3882⟩,⟨⟨Z464,Z5392,Z464,Z464⟩,⟨(R u27 Z1566 27),Z6933,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u56 (R u53 Z2807 53) 56),Z4382⟩,⟨⟨(R (R Z728 u13 13) u47 47),(R Z5717 u103 103),(R (R Z728 u13 13) u47 47),(R (R Z728 u13 13) u47 47)⟩,⟨(R u53 Z1888 53),Z7146,(R u53 Z1888 53),(R u53 Z1888 53)⟩,Z3352,(R Z4787 u78 78)⟩,⟨⟨(R u68 Z1016 68),(R Z6226 u52 52),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2177,(R (R Z7484 u46 46) u52 52),Z2177,Z2177⟩,Z3677,Z4971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5037 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1099,(R Z6442 u52 52),Z1099,Z1099⟩,⟨Z2232,(R (R Z7561 u46 46) u47 47),Z2232,Z2232⟩,Z3758⟩,⟨⟨Z304,(R (R Z5261 u103 103) u112 112),Z304,Z304⟩,⟨Z1336,(R Z6791 u52 52),Z1336,Z1336⟩,⟨Z2649,(R (R (R Z7791 u46 46) u47 47) u95 95),Z2649,Z2649⟩,Z4056⟩,⟨⟨(R u4 Z551 4),Z5542,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1706,Z7038,Z1706,Z1706⟩,(R u121 Z2930 121),(R Z4564 u112 112)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z5790 u114 114),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1971,(R Z7254 u47 47),Z1971,Z1971⟩,Z3427,(R (R Z4843 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5108 u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1129,(R Z6578 u95 95),Z1129,Z1129⟩,⟨Z2272,Z7647,Z2272,Z2272⟩,Z3801⟩,⟨⟨(R u4 Z352 4),(R Z5306 u127 127),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z6837 u52 52),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u53 Z2728 53),(R (R Z7837 u46 46) u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z4144⟩,⟨⟨(R u68 Z589 68),(R Z5580 u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1789,(R Z7080 u52 52),Z1789,Z1789⟩,(R u57 Z2955 57),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R Z914 u114 114),Z5974,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z7407 u46 46),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,Z3550,(R (R Z4877 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5149,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1213 96),(R Z6682 u52 52),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2342 u125 125),(R Z7699 u95 95),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3854⟩,⟨⟨(R u65 Z421 65),(R (R Z5366 u103 103) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1526 u32 32) u62 62),(R Z6874 u46 46),(R (R Z1526 u32 32) u62 62),(R (R Z1526 u32 32) u62 62)⟩,(R (R u117 Z2752 117) u125 125),(R Z4228 u112 112)⟩,⟨⟨Z663,Z5682,Z663,Z663⟩,⟨(R u68 Z1851 68),(R Z7125 u47 47),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u128 (R u126 Z3199 126) 128),(R (R Z4761 u78 78) u112 112)⟩,⟨⟨(R u4 Z982 4),(R Z6094 u52 52),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2126 121),(R Z7450 u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3620,(R Z4930 u112 112)⟩⟩,⟨⟨⟨Z228,(R Z5197 u103 103),Z228,Z228⟩,⟨Z1290,(R Z6745 u47 47),Z1290,Z1290⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7757 u52 52),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3886⟩,⟨⟨(R Z487 u78 78),(R (R Z5407 u114 114) u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u27 Z1571 27),(R Z6942 u46 46),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u53 Z2817 53),Z4480⟩,⟨⟨Z738,(R (R (R Z5737 u103 103) u112 112) u127 127),Z738,Z738⟩,⟨(R u117 Z1914 117),(R Z7163 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3359,(R (R Z4793 u78 78) u114 114)⟩,⟨⟨(R u53 Z1032 53),Z6310,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2184,Z7507,Z2184,Z2184⟩,Z3708,(R Z4991 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21412 ok21412)
