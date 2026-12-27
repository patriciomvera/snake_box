import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s36756 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473729) (lf 6125039690877872898070) (lf 90117)) (node (lf 2885984291) (lf 1135020364855738446) (lf 2885984291) (lf 2885984291)) (node (lf 118211393151171) (lf 1026940568519524406) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859787) (lf 124804636852246) (lf 1859787) (lf 1859787))) (node (node (lf 1384593) (lf 3309929) (lf 990899680899006496) (lf 1384593)) (node (lf 12685025451) (lf 1135032458745249797) (lf 12685025451) (lf 12685025451)) (node (lf 131405532684431) (lf 9371981919621785370682) (lf 131405532684431) (lf 131405532684431)) (node (lf 811059) (lf 140754334122032) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 138549069406332) (lf 1153030368069730352) (lf 1812127763)) (node (lf 11363716796102272647188) (lf 1144026466142371916) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1549287205720621080) (lf 9372081009808703979598) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 1108019664322756792) (lf 639588119208902668) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12550627475) (lf 963872580610506757) (lf 12550627475) (lf 12550627475)) (node (lf 4228341815) (lf 981883680853753908) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076771388835266596) (lf 1144046261780856944) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178761) (lf 990879888481452046) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204359) (lf 3375437) (lf 140752253534230) (lf 1204359)) (node (lf 12148056227) (lf 126452763508820) (lf 12148056227) (lf 12148056227)) (node (lf 7047028805) (lf 1144040757645852726) (lf 7047028805) (lf 7047028805)) (node (lf 1974509) (lf 1022408385615937568) (lf 1974509) (lf 1974509))) (node (node (lf 10403045515) (lf 3473779) (lf 990893084097576996) (lf 10403045515)) (node (lf 1062952877965000868) (lf 1144046255673950320) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1513271052548505616) (lf 1144026463994544204) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 1859763) (lf 118759873077336) (lf 1859763) (lf 1859763))) (node (node (lf 83418980840614172431630340) (lf 1035926877187244037) (lf 8560172056890246201400) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 139648580960340) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126020867820241050) (lf 139653010145364) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 208915598884972) (lf 6051252709085342334988) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 12684845205) (lf 1135009369605242938) (lf 12684845205) (lf 12684845205)) (node (lf 139650796044446) (lf 9298194940028278063156) (lf 139650796044446) (lf 139650796044446)) (node (lf 131407143297191) (lf 1022399588180606988) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326223) (lf 882783598598979598) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1220741) (lf 3424599) (lf 891797394923503642) (lf 1220741)) (node (lf 1384489) (lf 1035945571099918422) (lf 1384489) (lf 1384489)) (node (lf 6107521091) (lf 8486430117691059191866) (lf 6107521091) (lf 6107521091)) (node (lf 1040495) (lf 1022418281489170468) (lf 1040495) (lf 1040495))) (node (node (lf 1171471) (lf 3408255) (lf 140750106181670) (lf 1171471)) (node (lf 11142328850567661928462) (lf 1144013272002838580) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 12544308436063486623764) (lf 9298185946023162839116) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023543) (lf 1044959920871243838) (lf 2023543) (lf 2023543))) (node (node (lf 963857191877664902) (lf 113258757996598) (lf 120960776110168) (lf 963857191877664902)) (node (lf 3825639449) (lf 1135032461027147876) (lf 3825639449) (lf 3825639449)) (node (lf 69825364451407) (lf 1135030265761988694) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544902398014) (lf 828739303558807564) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 990879889287708812) (lf 123158993625164) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 14161584323) (lf 112155823800374) (lf 14161584323) (lf 14161584323)) (node (lf 16175145191) (lf 140752723214348) (lf 16175145191) (lf 16175145191)) (node (lf 3244321) (lf 990879888884105236) (lf 3244321) (lf 3244321)))) (node (node (node (lf 335889) (lf 3277151) (lf 990888685782564896) (lf 335889)) (node (lf 12416524453) (lf 125359358771207) (lf 12416524453) (lf 12416524453)) (node (lf 121509793800333) (lf 1008926175781404730) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303419314353) (lf 1022424878693253158) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3288473613) (lf 10603642887) (lf 855787295105073200) (lf 3288473613)) (node (lf 3557187603) (lf 963872585442574394) (lf 3557187603) (lf 3557187603)) (node (lf 119311441748167) (lf 1008926177123582030) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577798361) (lf 124809335472216) (lf 16577798361) (lf 16577798361))) (node (node (lf 14563877015) (lf 138546787041285) (lf 140750642462788) (lf 14563877015)) (node (lf 9224227824150620029098) (lf 1008908583192444980) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827491) (lf 9298185953719744233562) (lf 827491) (lf 827491)) (node (lf 17249050865) (lf 1153049057351761932) (lf 17249050865) (lf 17249050865))) (node (node (lf 855771900802187414) (lf 963883575726948357) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 918844288368394372) (lf 117653516222518) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909411) (lf 1022435872601735188) (lf 909411) (lf 909411)) (node (lf 3473717) (lf 990893083023835156) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286727) (lf 3178821) (lf 8560009908611962896406) (lf 286727)) (node (lf 12013838499) (lf 119852807913477) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 1144034160575987766) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1663147) (lf 103364428587034) (lf 1663147) (lf 1663147))) (node (node (lf 1646761) (lf 3457387) (lf 1153030366995988512) (lf 1646761)) (node (lf 12684976269) (lf 1144039658738401380) (lf 12684976269) (lf 12684976269)) (node (lf 130855776895118) (lf 927853679062138956) (lf 130855776895118) (lf 130855776895118)) (node (lf 2056437) (lf 1022424879901212728) (lf 2056437) (lf 2056437))) (node (node (lf 14161191059) (lf 927840488210939956) (lf 1044956071641022512) (lf 14161191059)) (node (lf 103915996995749) (lf 123159128031310) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101272265) (lf 1080981565829988436) (lf 15101272265) (lf 15101272265)) (node (lf 1024123) (lf 6493920523659648335884) (lf 1024123) (lf 1024123))) (node (node (lf 14698373275) (lf 981886982274367546) (lf 14698373275) (lf 14698373275)) (node (lf 8523341879) (lf 1135006070466052148) (lf 8523341879) (lf 8523341879)) (node (lf 9003074085041039229092) (lf 9371981942711529554020) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293449) (lf 990883187016384526) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3539277) (lf 7010483408616565243930) (lf 1335435)) (node (lf 15369314469) (lf 138546787287045) (lf 15369314469) (lf 15369314469)) (node (lf 13490512069) (lf 7600977394952135344186) (lf 13490512069) (lf 13490512069)) (node (lf 16980484301) (lf 124807187529760) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624369291) (lf 3449251) (lf 990896382632509476) (lf 13624369291)) (node (lf 1062952877964951692) (lf 1144052852273938439) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 6107619411) (lf 9298122895628379537484) (lf 6107619411) (lf 6107619411)) (node (lf 8389566565) (lf 12617277534) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147957909) (lf 1135006070465789957) (lf 1044956072177893432) (lf 12147957909)) (node (lf 31339772698647) (lf 1080981568917209174) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709890977997) (lf 1080990361923141716) (lf 123709890977997) (lf 123709890977997)) (node (lf 141304224719037) (lf 990879888347234316) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14832607387) (lf 1144016568860000314) (lf 14832607387) (lf 14832607387)) (node (lf 3825606689) (lf 9372080995515052818484) (lf 3825606689) (lf 3825606689)) (node (lf 9076843046387410583718) (lf 1022408384273760268) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277077) (lf 1153040261392826382) (lf 3277077) (lf 3277077)))) (node (node (node (lf 122887) (lf 3227993) (lf 1153049058291286042) (lf 122887)) (node (lf 7046766631) (lf 1135024762768031830) (lf 7046766631) (lf 7046766631)) (node (lf 14698520779) (lf 981886979388637242) (lf 14698520779) (lf 14698520779)) (node (lf 16175194319) (lf 1022425978070679588) (lf 16175194319) (lf 16175194319))) (node (node (lf 113810124955787) (lf 3539327) (lf 891803991993270310) (lf 113810124955787)) (node (lf 7583703081) (lf 10603888694) (lf 7583703081) (lf 7583703081)) (node (lf 1761367) (lf 9298239989218691383372) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 1022435875822960708) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214797335) (lf 119852807667717) (lf 17181409374) (lf 2214797335)) (node (lf 101716906541208) (lf 1144040759793533030) (lf 101716906541208) (lf 101716906541208)) (node (lf 1576329145188270158) (lf 9371972927815693402198) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 141304358887615) (lf 120958896668684) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 990895282853150860) (lf 1035940073407561804) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 8338874188302428700867) (lf 1026932871938015286) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789388489) (lf 124807187382286) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457315) (lf 7231862348601457147924) (lf 3457315) (lf 3457315)))) (node (node (node (lf 598057) (lf 3375461) (lf 990893083829141536) (lf 598057)) (node (lf 15637881001) (lf 131956428808304) (lf 15637881001) (lf 15637881001)) (node (lf 1062970472097464460) (lf 9371927876426256826426) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1153054011731837104) (lf 124805710594086) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 401425) (lf 10604306516) (lf 140750106263600) (lf 401425)) (node (lf 12148170915) (lf 1035930179480633402) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 9371927887421373104206) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248985305) (lf 140754334449752) (lf 17248985305) (lf 17248985305))) (node (node (lf 12416458905) (lf 139646903238710) (lf 140750776680518) (lf 12416458905)) (node (lf 9224227823600260169882) (lf 7600977391653600460852) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876195) (lf 9371981937213971415130) (lf 1876195) (lf 1876195)) (node (lf 1157564759124345056) (lf 1153002877996924942) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1318945) (lf 123159127375879) (lf 1318945) (lf 1318945)) (node (lf 1026932878649892996) (lf 126450682986550) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 811051) (lf 140752723279892) (lf 811051) (lf 811051)) (node (lf 3424567) (lf 140750106034196) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548875) (lf 3293509) (lf 7010555464011580047382) (lf 548875)) (node (lf 1351717) (lf 15033073669) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 138553498501174) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389533805) (lf 1022425977399590938) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812045835) (lf 3375473) (lf 140748226543648) (lf 1812045835)) (node (lf 12685025421) (lf 1135033558995271782) (lf 12685025421) (lf 12685025421)) (node (lf 5302231057) (lf 9298086866831360507980) (lf 5302231057) (lf 5302231057)) (node (lf 2056439) (lf 140752723574840) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 963869282075574277) (lf 120958897029176) (lf 12013756563)) (node (lf 103916265447573) (lf 1144027565653999694) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232909840411) (lf 1026940568519524436) (lf 52232909840411) (lf 52232909840411)) (node (lf 2072827) (lf 1153002877862707212) (lf 2072827) (lf 2072827))) (node (node (lf 120407194820747) (lf 123157785034759) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341883) (lf 9298140896832749518900) (lf 8523341883) (lf 8523341883)) (node (lf 65428391796839) (lf 9298240003512342544486) (lf 65428391796839) (lf 65428391796839)) (node (lf 3244301) (lf 1153018271159943182) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597603) (lf 3260753) (lf 990888685379911706) (lf 1597603)) (node (lf 3691307043) (lf 139646433132551) (lf 3691307043) (lf 3691307043)) (node (lf 15638012101) (lf 8412634134196832010298) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 1022425977802244128) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887797105876965343236) (lf 3391869) (lf 7305703377987562766374) (lf 9887797105876965343236)) (node (lf 7449485351) (lf 927840489888661556) (lf 7449485351) (lf 7449485351)) (node (lf 14430134467) (lf 9298140910026889052236) (lf 14430134467) (lf 14430134467)) (node (lf 7852564533) (lf 17181409379) (lf 7852564533) (lf 7852564533))) (node (node (lf 10256777027746147745798) (lf 1144013270325116980) (lf 891817192441036862) (lf 10256777027746147745798)) (node (lf 93696104730989123407757334) (lf 1035947771666677850) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353243) (lf 1144046255204073556) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131228) (lf 1153011673955860492) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12684894349) (lf 927853682484691020) (lf 12684894349) (lf 12684894349)) (node (lf 175926021586976) (lf 963872580610506806) (lf 175926021586976) (lf 175926021586976)) (node (lf 62129454243881) (lf 124807187365900) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211543) (lf 140747018584078) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1171591) (lf 3359067) (lf 1153011675298037792) (lf 1171591)) (node (lf 3825606697) (lf 123159933149274) (lf 3825606697) (lf 3825606697)) (node (lf 13893197963) (lf 1080966172667183162) (lf 13893197963) (lf 13893197963)) (node (lf 1144046262788341966) (lf 140752723410980) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 927828394321764486) (lf 117656804573189) (lf 846777896827027504) (lf 927828394321764486)) (node (lf 7583703057) (lf 125354929586230) (lf 7583703057) (lf 7583703057)) (node (lf 52232775720983) (lf 1080977167783460942) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023655) (lf 140752723673156) (lf 2023655) (lf 2023655))) (node (node (lf 3825410069) (lf 15032827909) (lf 140752253861950) (lf 3825410069)) (node (lf 11585104751532957909018) (lf 918833285130797108) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345441441) (lf 9298239994716249522262) (lf 141302345441441) (lf 141302345441441)) (node (lf 1153061709118554302) (lf 8560172032700990390284) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 88521357582479) (lf 1135019265209892940) (lf 88521357582479) (lf 88521357582479)) (node (lf 55530505183301) (lf 1144026463994478646) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175145161) (lf 140754333843470) (lf 16175145161) (lf 16175145161)) (node (lf 3309861) (lf 7010555462912068419604) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253511) (lf 3506533) (lf 855787294031331360) (lf 1253511)) (node (lf 352267) (lf 139653010145285) (lf 352267) (lf 352267)) (node (lf 5302214671) (lf 1135030263882940474) (lf 5302214671) (lf 5302214671)) (node (lf 958563) (lf 103365904982064) (lf 958563) (lf 958563))) (node (node (lf 10805715085) (lf 119857371734106) (lf 1153025970023153712) (lf 10805715085)) (node (lf 837768498751226002) (lf 927853684028194892) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108004270019068054) (lf 1135030265225117774) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16443449529) (lf 17181925596) (lf 16443449529) (lf 16443449529))) (node (node (lf 50031738707987) (lf 918836587491065914) (lf 17181671518) (lf 50031738707987)) (node (lf 1548475) (lf 1008918478797242420) (lf 1548475) (lf 1548475)) (node (lf 1876069) (lf 1035953273654001764) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 1153003977508569102) (lf 3227907) (lf 3227907))) (node (node (lf 15100813471) (lf 1035941170838618117) (lf 15100813471) (lf 15100813471)) (node (lf 56630687948871) (lf 981902372551442486) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 1022408384944848918) (lf 1941731) (lf 1941731)) (node (lf 3391803) (lf 891794096388620308) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 8560117995003019984918) (lf 1138821)) (node (lf 10773348921001831055364) (lf 125351037140997) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5973286983) (lf 1135032458745249846) (lf 5973286983) (lf 5973286983)) (node (lf 8389501005) (lf 140747823931418) (lf 8389501005) (lf 8389501005))) (node (node (lf 5033385995) (lf 3482023) (lf 846773497975144484) (lf 5033385995)) (node (lf 15906349221) (lf 1135039055815114757) (lf 15906349221) (lf 15906349221)) (node (lf 7583932433) (lf 1026932871938080844) (lf 7583932433) (lf 7583932433)) (node (lf 2056419) (lf 107764756799556) (lf 2056419) (lf 2056419))) (node (node (lf 46732801122323) (lf 123157383012404) (lf 990896383974686776) (lf 46732801122323)) (node (lf 103915996881045) (lf 125354929586260) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696388194831515674) (lf 125359358771284) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2072701) (lf 1153003977374351372) (lf 2072701) (lf 2072701))) (node (node (lf 10805797005) (lf 1080966172666970117) (lf 10805797005) (lf 10805797005)) (node (lf 17047216314) (lf 1080987067951743028) (lf 17047216314) (lf 17047216314)) (node (lf 108203214782563297027211302) (lf 16845865059) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162383) (lf 140750105985038) (lf 3162383) (lf 3162383)))) (node (node (node (lf 172037) (lf 3473749) (lf 1153022670011826202) (lf 172037)) (node (lf 1035920284480454790) (lf 123159664312325) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302231115) (lf 9371864826031473524794) (lf 5302231115) (lf 5302231115)) (node (lf 8523735143) (lf 1044959918857977888) (lf 8523735143) (lf 8523735143))) (node (node (lf 13758472331) (lf 3506557) (lf 7010591501604692099110) (lf 13758472331)) (node (lf 7449600039) (lf 123157383200820) (lf 7449600039) (lf 7449600039)) (node (lf 981902380672499858) (lf 1080987069562355788) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007221) (lf 1022424880303865918) (lf 2007221) (lf 2007221))) (node (node (lf 118208171532435) (lf 102263641554998) (lf 140750240579646) (lf 118208171532435)) (node (lf 31339772813353) (lf 125359359246436) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353229) (lf 9298140915524447191126) (lf 16980353229) (lf 16980353229)) (node (lf 9335178535360133824700) (lf 7969786150348663422988) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14832279693) (lf 963882476215304199) (lf 14832279693) (lf 14832279693)) (node (lf 4765294659) (lf 1080966172666970166) (lf 4765294659) (lf 4765294659)) (node (lf 13282128667113555558440) (lf 1022435872064864268) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3162395) (lf 1153003977911222292) (lf 3162395) (lf 3162395)))) (node (node (node (lf 204807) (lf 3490139) (lf 1153012774809681952) (lf 204807)) (node (lf 11879653543) (lf 1135026961187028999) (lf 11879653543) (lf 11879653543)) (node (lf 5167996941) (lf 8486466146488078221370) (lf 5167996941) (lf 5167996941)) (node (lf 7584161841) (lf 103365233893414) (lf 7584161841) (lf 7584161841))) (node (node (lf 2214731791) (lf 138547525812229) (lf 990893084902883376) (lf 2214731791)) (node (lf 1466419) (lf 139648580960310) (lf 1466419) (lf 1466419)) (node (lf 65427317907479) (lf 8412679181188222074958) (lf 65427317907479) (lf 65427317907479)) (node (lf 16577781975) (lf 124807858077766) (lf 16577781975) (lf 16577781975))) (node (node (lf 5973155865) (lf 126450682740741) (lf 8560181070686570725444) (lf 5973155865)) (node (lf 105016045559987) (lf 1144013269854765108) (lf 105016045559987) (lf 105016045559987)) (node (lf 140752589652128) (lf 1035951074228093018) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304359002337) (lf 120955675066380) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 105014032031895) (lf 1144026464598868044) (lf 105014032031895) (lf 105014032031895)) (node (lf 97926681115941660810297348) (lf 123159127375926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 893027) (lf 124807187431444) (lf 893027) (lf 893027)) (node (lf 3457327) (lf 792714904586289172) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253509) (lf 3457383) (lf 140750106132512) (lf 1253509)) (node (lf 1400971) (lf 1035953265466703877) (lf 1400971) (lf 1400971)) (node (lf 6375989263) (lf 9298185936127558189114) (lf 6375989263) (lf 6375989263)) (node (lf 974947) (lf 1044959919931719728) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 131951999623280) (lf 8560172052492199690288) (lf 1204243)) (node (lf 11363446580124630417428) (lf 123158993813580) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1777753) (lf 8855473096552094679118) (lf 1777753) (lf 1777753)) (node (lf 15638143161) (lf 140753059471464) (lf 15638143161) (lf 15638143161))) (node (node (lf 10671579283) (lf 927843786880041018) (lf 10671579283) (lf 10671579283)) (node (lf 16980091061) (lf 9298077846437966217268) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304280644) (lf 1080990369439416422) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3482023) (lf 6493974567954688507918) (lf 3482023) (lf 3482023))) (node (node (lf 15100813457) (lf 1080977169327194190) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821735768226848774) (lf 1080981565829988406) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958115) (lf 1022424877619511318) (lf 1958115) (lf 1958115)) (node (lf 3522875) (lf 1153049057888632852) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 6493974572352735019030) (lf 548869)) (node (lf 87650737709102135901454371) (lf 1144027564110495822) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 127007486173379) (lf 1035947767908483126) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859755) (lf 140754333909014) (lf 1859755) (lf 1859755))) (node (node (lf 1646737) (lf 3342697) (lf 8560172043696106668064) (lf 1646737)) (node (lf 11879669901) (lf 1135032459349426276) (lf 11879669901) (lf 11879669901)) (node (lf 130855776895174) (lf 9298239979323086733370) (lf 130855776895174) (lf 130855776895174)) (node (lf 679987) (lf 103366441852984) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 98964972421172) (lf 990910677089189936) (lf 10134659219)) (node (lf 103916265447603) (lf 113260301549646) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101272279) (lf 123159664312404) (lf 15101272279) (lf 15101272279)) (node (lf 1153056760108089528) (lf 1152999579327774732) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 14698111123) (lf 963872583764852794) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 123157382594612) (lf 516155) (lf 516155)) (node (lf 128108474179749) (lf 1144052858850623612) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211529) (lf 1153009475066789902) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335431) (lf 3440973) (lf 140747555454998) (lf 1335431)) (node (lf 15369281699) (lf 131948912214021) (lf 15369281699) (lf 15369281699)) (node (lf 729161) (lf 1135039055815114806) (lf 729161) (lf 729161)) (node (lf 16980484325) (lf 1022413883174158368) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 3506547) (lf 8560118002699601379364) (lf 11476787339)) (node (lf 1062946280492531852) (lf 1144046255808168048) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1728595) (lf 1008923977966075980) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 124809066807384) (lf 1728691) (lf 1728691))) (node (node (lf 10182981059645284720644) (lf 1035926879268028468) (lf 1153029269094957112) (lf 10182981059645284720644)) (node (lf 9002857884217955877012) (lf 981902377114878038) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126020867820175514) (lf 1080989262411497556) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1711436586065756268) (lf 6125039685380314759180) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14832328853) (lf 1135009369000722439) (lf 14832328853) (lf 14832328853)) (node (lf 4228325425) (lf 9371981916323250487348) (lf 4228325425) (lf 4228325425)) (node (lf 135805189808295) (lf 1022401787203895308) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178773) (lf 1153029266276384782) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1351813) (lf 3473751) (lf 1044956070164627482) (lf 1351813)) (node (lf 2751782949) (lf 1080981565829988357) (lf 2751782949) (lf 2751782949)) (node (lf 6107521035) (lf 8855364999165921312826) (lf 6107521035) (lf 6107521035)) (node (lf 909391) (lf 103365099675684) (lf 909391) (lf 909391))) (node (node (lf 9961593089371192508422) (lf 3441023) (lf 7231979452087373643814) (lf 9961593089371192508422)) (node (lf 11142328850567259275278) (lf 102265185058870) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 102762974708232082422267924) (lf 9371972922318135263308) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800679) (lf 140752723623998) (lf 8523800679) (lf 8523800679))) (node (node (lf 963857191810515078) (lf 5637586949) (lf 140751985410136) (lf 963857191810515078)) (node (lf 11511025036863824265240) (lf 1144039660281905252) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825364418639) (lf 1144037465016746070) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544365527102) (lf 8560117989505461846028) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 990895282853200020) (lf 1026932871938015237) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 13624729795) (lf 963882476215304246) (lf 13624729795) (lf 13624729795)) (node (lf 15638257865) (lf 140754333827084) (lf 15638257865) (lf 15638257865)) (node (lf 3277089) (lf 720657310548230164) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598033) (lf 3318163) (lf 792721501656055840) (lf 598033)) (node (lf 15637749925) (lf 125359359058020) (lf 15637749925) (lf 15637749925)) (node (lf 1062970472097464516) (lf 8486484160886587736122) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1153054011731837160) (lf 1022425978204897318) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 139277) (lf 102265185689658) (lf 120958896963632) (lf 139277)) (node (lf 3959873587) (lf 981886983952089146) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 8412697195586731589710) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577798329) (lf 124809066037336) (lf 16577798329) (lf 16577798329))) (node (node (lf 10805780629) (lf 138547391594550) (lf 1153049061109858372) (lf 10805780629)) (node (lf 9224227824150620029082) (lf 8855274923874838855732) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843875) (lf 9371972930014716657754) (lf 843875) (lf 843875)) (node (lf 17249050849) (lf 6493920524759159963662) (lf 17249050849) (lf 17249050849))) (node (node (lf 855771900802187406) (lf 963883579015348302) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8412634141899923931268) (lf 119852807913526) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909387) (lf 124809334915092) (lf 909387) (lf 909387)) (node (lf 3506485) (lf 8560117993903508357140) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548871) (lf 3195205) (lf 1153009475603660822) (lf 548871)) (node (lf 12013854883) (lf 119855693643860) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 125359358771254) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023323630321834) (lf 124807187480602) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7379454317793767374980) (lf 3506539) (lf 1044956070567280672) (lf 7379454317793767374980)) (node (lf 12685025445) (lf 1080990361923141637) (lf 12685025445) (lf 12685025445)) (node (lf 130855776862350) (lf 1008919579919499340) (lf 130855776862350) (lf 130855776862350)) (node (lf 2007267) (lf 1022435875017654328) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 98961684070405) (lf 140752253747248) (lf 10403111059)) (node (lf 103915996995733) (lf 1026933975342153806) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101272217) (lf 1135024762163740756) (lf 15101272217) (lf 15101272217)) (node (lf 1040507) (lf 7231790286609372577804) (lf 1040507) (lf 1040507))) (node (node (lf 102815008776339) (lf 981886982408585274) (lf 102815008776339) (lf 102815008776339)) (node (lf 1040447) (lf 1144013269855010868) (lf 1040447) (lf 1040447)) (node (lf 8707908163813707907236) (lf 9298240002412830916708) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326217) (lf 1153012773601722382) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3178833) (lf 720660609083113498) (lf 1597579)) (node (lf 15369412773) (lf 138547391594580) (lf 15369412773) (lf 15369412773)) (node (lf 14564270279) (lf 918836584202731578) (lf 14564270279) (lf 14564270279)) (node (lf 2072813) (lf 855771896774901792) (lf 2072813) (lf 2072813))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 1044956070835716132) (lf 7453250302387237781643)) (node (lf 3288686631) (lf 1144052852877934716) (lf 3288686631) (lf 3288686631)) (node (lf 6107586627) (lf 9371909871923351961676) (lf 6107586627) (lf 6107586627)) (node (lf 8389566549) (lf 15235252318) (lf 8389566549) (lf 8389566549))) (node (node (lf 810731505810817156) (lf 1135006071070359604) (lf 140752253812792) (lf 810731505810817156)) (node (lf 34638307581975) (lf 1135024764445753430) (lf 34638307581975) (lf 34638307581975)) (node (lf 139103322218715) (lf 1135033558256894036) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224653501) (lf 1153009474932572172) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805747853) (lf 1144016568389681159) (lf 10805747853) (lf 10805747853)) (node (lf 1441185969377509408) (lf 918836583665713206) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9076870067985174806694) (lf 1022413881831981068) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293461) (lf 120955809284110) (lf 3293461) (lf 3293461)))) (node (node (node (lf 188423) (lf 3277145) (lf 6493992592248802672672) (lf 188423)) (node (lf 3288670245) (lf 1135024762902249558) (lf 3288670245) (lf 3288670245)) (node (lf 13758980235) (lf 123157785247802) (lf 13758980235) (lf 13758980235)) (node (lf 17114718439) (lf 1022435873675477028) (lf 17114718439) (lf 17114718439))) (node (node (lf 711647915559436422) (lf 112159246352389) (lf 1153030367398641702) (lf 711647915559436422)) (node (lf 401425) (lf 117658348077110) (lf 401425) (lf 401425)) (node (lf 52232775721043) (lf 9372026965513663807564) (lf 52232775721043) (lf 52232775721043)) (node (lf 7986798647) (lf 124809335308356) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825410071) (lf 119855693643830) (lf 140753059151976) (lf 3825410071)) (node (lf 1531963) (lf 1135039058096914544) (lf 1531963) (lf 1531963)) (node (lf 141302345474265) (lf 8855473100950141190230) (lf 141302345474265) (lf 141302345474265)) (node (lf 1153061709118619886) (lf 140750105968652) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 88521357615255) (lf 1080976068271767557) (lf 88521357615255) (lf 88521357615255)) (node (lf 1613893) (lf 1035940071326974006) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 1022424877082640398) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195173) (lf 990882087907393556) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605869320014184452) (lf 3391845) (lf 828750298675085344) (lf 79791760605869320014184452)) (node (lf 8560118009301034123428) (lf 131956428824688) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707854107422429315212) (lf 1026943872825851962) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1153054011731804336) (lf 1044959919260631078) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 9731956877) (lf 117658348077061) (lf 990896383437815856) (lf 9731956877)) (node (lf 12148170899) (lf 1080966175754420282) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 1026943874168029262) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985273) (lf 15235514462) (lf 17248985273) (lf 17248985273))) (node (node (lf 14563942553) (lf 139646432886791) (lf 1153049061244076102) (lf 14563942553)) (node (lf 12685107381) (lf 918833285667848244) (lf 12685107381) (lf 12685107381)) (node (lf 1892579) (lf 9298239996915272777818) (lf 1892579) (lf 1892579)) (node (lf 3162371) (lf 5903633721598635327502) (lf 3162371) (lf 3162371))) (node (node (lf 158331889188880) (lf 123159127842894) (lf 158331889188880) (lf 158331889188880)) (node (lf 1630279) (lf 131948912214070) (lf 1630279) (lf 1630279)) (node (lf 614443) (lf 140754333892628) (lf 614443) (lf 614443)) (node (lf 3473719) (lf 990896381558767636) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 990888685111476246) (lf 286739)) (node (lf 55528894275619) (lf 15033475156) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 139653010145334) (lf 1646665) (lf 1646665)) (node (lf 7584194637) (lf 1022435873004388378) (lf 7584194637) (lf 7584194637))) (node (node (lf 2885787659) (lf 3408241) (lf 1153049058693939232) (lf 2885787659)) (node (lf 15906349233) (lf 1144040757645852677) (lf 15906349233) (lf 15906349233)) (node (lf 7583948873) (lf 9371873843126332932172) (lf 7583948873) (lf 7583948873)) (node (lf 2023651) (lf 140754334187576) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 981883680853491717) (lf 103366441812024) (lf 14161240211)) (node (lf 101716973625493) (lf 117658348077140) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696389844703002698) (lf 1080983764853276756) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2089211) (lf 5903633720499123699724) (lf 2089211) (lf 2089211))) (node (node (lf 120409073901723) (lf 123157785665594) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341879) (lf 9371927873127721943092) (lf 8523341879) (lf 8523341879)) (node (lf 57731273252903) (lf 9372026979807314968678) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260685) (lf 990893082621181966) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 1153018271965249562) (lf 7158066364012550996100)) (node (lf 6912663591) (lf 139647037456468) (lf 6912663591) (lf 6912663591)) (node (lf 15638143177) (lf 8486421110491804434490) (lf 15638143177) (lf 15638143177)) (node (lf 8523751535) (lf 1022435873407041568) (lf 8523751535) (lf 8523751535))) (node (node (lf 1207006482449645572) (lf 3416479) (lf 990888686185218086) (lf 1207006482449645572)) (node (lf 4228259855) (lf 98966650388532) (lf 4228259855) (lf 4228259855)) (node (lf 14430134419) (lf 9371927886321861476428) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 17181728956) (lf 7852433461) (lf 7852433461))) (node (node (lf 84023517546404981246148614) (lf 1144013269854748679) (lf 972881985733853246) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 1080983767940464730) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139103322218701) (lf 1144052852273938516) (lf 139103322218701) (lf 139103322218701)) (node (lf 9445872513900345131196) (lf 6494001588452941152268) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14832377997) (lf 112155823800325) (lf 14832377997) (lf 14832377997)) (node (lf 1441185969377509408) (lf 981886979388424246) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 62129454227529) (lf 1022421578413490188) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227927) (lf 1153049057485979662) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1237127) (lf 3391835) (lf 6789149504627947126816) (lf 1237127)) (node (lf 7046832169) (lf 1035947767908483077) (lf 7046832169) (lf 7046832169)) (node (lf 14698504387) (lf 1135009369000935482) (lf 14698504387) (lf 14698504387)) (node (lf 1974385) (lf 140754334023716) (lf 1974385) (lf 1974385))) (node (node (lf 927828394254614662) (lf 119855827861509) (lf 7010591507102250238000) (lf 927828394254614662)) (node (lf 16174686377) (lf 126454441230390) (lf 16174686377) (lf 16174686377)) (node (lf 48934106488855) (lf 1135020364117213262) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023639) (lf 140754334285892) (lf 2023639) (lf 2023639))) (node (node (lf 5972893717) (lf 15033475126) (lf 140750239809598) (lf 5972893717)) (node (lf 11585104751532957843482) (lf 98961684086836) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140752589652184) (lf 9372026971011221946454) (lf 140752589652184) (lf 140752589652184)) (node (lf 1148555360443678910) (lf 1153029266142167052) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 105014166282391) (lf 1144026463994478597) (lf 105014166282391) (lf 105014166282391)) (node (lf 55531042086981) (lf 113255335444534) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175145129) (lf 1022405086275698708) (lf 16175145129) (lf 16175145129)) (node (lf 3359023) (lf 7231916391796985692180) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1384583) (lf 3359079) (lf 120958896832544) (lf 1384583)) (node (lf 3959775267) (lf 139653010202750) (lf 3959775267) (lf 3959775267)) (node (lf 6375989319) (lf 1144037463137697850) (lf 6375989319) (lf 6375989319)) (node (lf 958547) (lf 124807187660848) (lf 958547) (lf 958547))) (node (node (lf 11879456909) (lf 15033679877) (lf 7969876242132420296752) (lf 11879456909)) (node (lf 1482805) (lf 112160789921868) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 1144037464479875150) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248887001) (lf 127558583386206) (lf 17248887001) (lf 17248887001))) (node (node (lf 50031738707979) (lf 918836583665713159) (lf 140753059414120) (lf 50031738707979)) (node (lf 16980091067) (lf 8412634130898297126964) (lf 16980091067) (lf 16980091067)) (node (lf 59930430971973) (lf 1080989269927788644) (lf 59930430971973) (lf 59930430971973)) (node (lf 3260675) (lf 7305604285601620901902) (lf 3260675) (lf 3260675))) (node (node (lf 123705863954585) (lf 1035941173053407310) (lf 123705863954585) (lf 123705863954585)) (node (lf 98530627489893313900199942) (lf 123159664312374) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056429) (lf 1022418280549646358) (lf 2056429) (lf 2056429)) (node (lf 3440955) (lf 1044956069761974292) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 140750106050582) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 125353251864660) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028807) (lf 1144039658134208566) (lf 7047028807) (lf 7047028807)) (node (lf 16175177957) (lf 140752723329050) (lf 16175177957) (lf 16175177957))) (node (node (lf 9597722763) (lf 3359091) (lf 990888686051000356) (lf 9597722763)) (node (lf 15906152589) (lf 1135039056419192944) (lf 15906152589) (lf 15906152589)) (node (lf 1513252360850833424) (lf 1035940071327039564) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 2056403) (lf 124807724630084) (lf 2056403) (lf 2056403))) (node (node (lf 46732801155093) (lf 1026919680013271092) (lf 855785090578890808) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 126454441230420) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 104576584825607806998102042) (lf 126458870415444) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1711436586065756268) (lf 6493947545257412608012) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12684894363) (lf 1080966174076698682) (lf 12684894363) (lf 12684894363)) (node (lf 139650796044446) (lf 1135030263480287284) (lf 139650796044446) (lf 139650796044446)) (node (lf 131407277777095) (lf 124807724097604) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211535) (lf 990896381156114446) (lf 3211535) (lf 3211535)))) (node (node (node (lf 303109) (lf 3490133) (lf 140750106083354) (lf 303109)) (node (lf 1035920284480454790) (lf 123159664713814) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107537483) (lf 927843783457488954) (lf 6107537483) (lf 6107537483)) (node (lf 7449927759) (lf 140752723378208) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187981) (lf 3539325) (lf 8560118003799113007142) (lf 1187981)) (node (lf 11142112670088564097038) (lf 1035926880945750068) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 48933972254741) (lf 1135030265090900044) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549861) (lf 972881979761164350) (lf 16980549861) (lf 16980549861))) (node (node (lf 711652314142883974) (lf 112155286749189) (lf 120959433932868) (lf 711652314142883974)) (node (lf 3825655849) (lf 131956429013104) (lf 3825655849) (lf 3825655849)) (node (lf 1135030266232520908) (lf 9371927891819419615318) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2089087) (lf 990888684440387596) (lf 2089087) (lf 2089087))) (node (node (lf 14832607381) (lf 963882479503720524) (lf 14832607381) (lf 14832607381)) (node (lf 97322144410151951708749891) (lf 1135009369000722486) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13282160193960214593576) (lf 124809334849548) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3277083) (lf 1153006176934510612) (lf 3277083) (lf 3277083)))) (node (node (node (lf 598023) (lf 3539291) (lf 6789194540624220913696) (lf 598023)) (node (lf 12416524455) (lf 1135026961925505114) (lf 12416524455) (lf 12416524455)) (node (lf 5167947789) (lf 8855401027962940342330) (lf 5167947789) (lf 5167947789)) (node (lf 13577312605488510992432) (lf 124807187578918) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473615) (lf 139647037456389) (lf 828759094768107568) (lf 3288473615)) (node (lf 3691421747) (lf 918836589168787514) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 8855401038958056620110) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249001705) (lf 1044959921408114758) (lf 17249001705) (lf 17249001705))) (node (node (lf 10268893333) (lf 126452763508790) (lf 1153030369411907652) (lf 10268893333)) (node (lf 105016045559963) (lf 7527109350565335220276) (lf 105016045559963) (lf 105016045559963)) (node (lf 140752589619360) (lf 1080987070501879898) (lf 140752589619360) (lf 140752589619360)) (node (lf 17249067249) (lf 1044956069225103372) (lf 17249067249) (lf 17249067249))) (node (node (lf 105014032031887) (lf 113255335444485) (lf 105014032031887) (lf 105014032031887)) (node (lf 125907571876035) (lf 1026933971449659446) (lf 125907571876035) (lf 125907571876035)) (node (lf 1007725) (lf 1022421578950361108) (lf 1007725) (lf 1007725)) (node (lf 3522863) (lf 1153018271562596372) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1384581) (lf 3178857) (lf 855771896439357472) (lf 1384581)) (node (lf 12550758563) (lf 1035953267547095140) (lf 12550758563) (lf 12550758563)) (node (lf 43435743043599) (lf 9371972912422530613306) (lf 43435743043599) (lf 43435743043599)) (node (lf 974931) (lf 140749300326448) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 131951999639664) (lf 1153029268558086192) (lf 1543675923)) (node (lf 11363716797751741530148) (lf 1035940075085283404) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12691760790363645214744) (lf 9298194954321929224270) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1153056760913527000) (lf 5903597691702104670220) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10671579275) (lf 102260219002885) (lf 10671579275) (lf 10671579275)) (node (lf 16980091061) (lf 9371864822732938641460) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304280612) (lf 1135033564967960678) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3514795) (lf 6789122473134578204686) (lf 3514795) (lf 3514795))) (node (node (lf 1008894837821472912) (lf 1135020364117164037) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 113812943986883) (lf 1135024762163740726) (lf 113812943986883) (lf 113812943986883)) (node (lf 2056431) (lf 1022425977131155478) (lf 2056431) (lf 2056431)) (node (lf 3350935) (lf 6493947550754970746902) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 6789122477532624715798) (lf 90119)) (node (lf 11208532131) (lf 117653516222469) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 1080983764853276726) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056395) (lf 1022405086678351898) (lf 2056395) (lf 2056395))) (node (node (lf 1384601) (lf 3359083) (lf 1153029267484344352) (lf 1384601)) (node (lf 12684976293) (lf 1135032459483644004) (lf 12684976293) (lf 12684976293)) (node (lf 113813011087502) (lf 9372026955618059157562) (lf 113813011087502) (lf 113813011087502)) (node (lf 111830139851395718072385586) (lf 124807187726392) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094675) (lf 98965106638900) (lf 1153040263674527792) (lf 10403094675)) (node (lf 101716973740197) (lf 963883580558852174) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384969) (lf 1026938369496236116) (lf 14564384969) (lf 14564384969)) (node (lf 1153055660596461752) (lf 5903624713299868942348) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12550627467) (lf 963872583899070522) (lf 12550627467) (lf 12550627467)) (node (lf 8523341883) (lf 1026919677798547508) (lf 8523341883) (lf 8523341883)) (node (lf 134705543946405) (lf 8855473108646722584676) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227913) (lf 1153011674090078222) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3457357) (lf 1153049058022850582) (lf 1597575)) (node (lf 125906229436579) (lf 131950321729620) (lf 125906229436579) (lf 125906229436579)) (node (lf 860233) (lf 1144046255204073526) (lf 860233) (lf 860233)) (node (lf 15906676941) (lf 1022418281220735008) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624270987) (lf 3539315) (lf 1153022670682914852) (lf 13624270987)) (node (lf 1062952877965000844) (lf 1144052852273938437) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 5839167571) (lf 8412679180088710447180) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 14765490275) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268876947) (lf 1080962874132037637) (lf 990900782021263416) (lf 10268876947)) (node (lf 9002857885867424645268) (lf 123159664902230) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224362949183415074970) (lf 1135032458745249876) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 208915598835820) (lf 6493974566855176880140) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 12684845197) (lf 1135009369739460666) (lf 12684845197) (lf 12684845197)) (node (lf 4228325409) (lf 9298239976024551850036) (lf 4228325409) (lf 4228325409)) (node (lf 9076870068535266394310) (lf 1022405085738827788) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195157) (lf 990900779202691086) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1613957) (lf 3178841) (lf 140752253567002) (lf 1613957)) (node (lf 3288670247) (lf 1080981567373705302) (lf 3288670247) (lf 3288670247)) (node (lf 13893214411) (lf 9298086856935755857978) (lf 13893214411) (lf 13893214411)) (node (lf 16175194343) (lf 124807187562532) (lf 16175194343) (lf 16175194343))) (node (node (lf 87420906365067) (lf 3473791) (lf 990896382766727206) (lf 87420906365067)) (node (lf 1450033) (lf 112160789856310) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 9298194953222417596492) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523800663) (lf 140754334236734) (lf 8523800663) (lf 8523800663))) (node (node (lf 1253401) (lf 5637586951) (lf 14765490270) (lf 1253401)) (node (lf 12416622761) (lf 1080990365010231398) (lf 12416622761) (lf 12416622761)) (node (lf 1576312102422495310) (lf 8855464093750886432854) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 115457101795695841518534718) (lf 1153022669072302092) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 990895282853200012) (lf 1026932874152804428) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 14161600707) (lf 981896874993221686) (lf 14161600707) (lf 14161600707)) (node (lf 15638257833) (lf 1022405085873045518) (lf 15638257833) (lf 15638257833)) (node (lf 3326241) (lf 8560009907512451268628) (lf 3326241) (lf 3326241)))) (node (node (node (lf 335897) (lf 3342687) (lf 8560081971703559094304) (lf 335897)) (node (lf 12416589993) (lf 126458870415365) (lf 12416589993) (lf 12416589993)) (node (lf 990904631520952460) (lf 8855419042361449857082) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9445818464107210014896) (lf 1022435873809694758) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3288604689) (lf 113260301967438) (lf 103365904941104) (lf 3288604689)) (node (lf 3691405347) (lf 123157785854010) (lf 3691405347) (lf 3691405347)) (node (lf 119311441649815) (lf 8855419053356566134862) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577667257) (lf 1044959922616074328) (lf 16577667257) (lf 16577667257))) (node (node (lf 12416393365) (lf 138547525812278) (lf 120959567380550) (lf 12416393365)) (node (lf 9224227824150619963546) (lf 9297996781644673400884) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 811075) (lf 8855473103149164445786) (lf 811075) (lf 811075)) (node (lf 141304224686305) (lf 7305577264003856629774) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 855771900802154638) (lf 981897977524863054) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1026930679425286276) (lf 15033073718) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909355) (lf 124804502634516) (lf 909355) (lf 909355)) (node (lf 3522869) (lf 1153022669609173012) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 7305658333195195957270) (lf 155659)) (node (lf 12013887651) (lf 119852807913479) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 126458870415414) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 1022421579353014298) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 3539307) (lf 140752253616160) (lf 1138699)) (node (lf 11879620749) (lf 1135033558256893957) (lf 11879620749) (lf 11879620749)) (node (lf 1071970524325265550) (lf 8412643151291691417676) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007251) (lf 124809335210040) (lf 2007251) (lf 2007251))) (node (node (lf 12013723795) (lf 98964972666932) (lf 140749300285488) (lf 12013723795)) (node (lf 99517816152213) (lf 1080977170870698062) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008925627905540248) (lf 1144031961552699476) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007707) (lf 990873291277369356) (lf 1007707) (lf 1007707))) (node (node (lf 120407194820755) (lf 123157785034757) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228341815) (lf 9298122882434240004148) (lf 4228341815) (lf 4228341815)) (node (lf 9003056068993060733092) (lf 9372026978707803340900) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178765) (lf 6789194530728616263694) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3211601) (lf 1153009475872096282) (lf 1335443)) (node (lf 8412526037914533249156) (lf 139646433132549) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 7896125300132025040954) (lf 15638012103) (lf 15638012103)) (node (lf 1941709) (lf 1022421579755667488) (lf 1941709) (lf 1941709))) (node (node (lf 1155085) (lf 3219847) (lf 140752253648932) (lf 1155085)) (node (lf 4228259879) (lf 837768497341087796) (lf 4228259879) (lf 4228259879)) (node (lf 6107586579) (lf 1008926176989364300) (lf 6107586579) (lf 6107586579)) (node (lf 8389566517) (lf 127555966140515) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 1135006070465789959) (lf 1044936275599802424) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 1144031963700510806) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305051) (lf 1144040757645852756) (lf 15101305051) (lf 15101305051)) (node (lf 141304224522429) (lf 6493992581253686394892) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12684894357) (lf 1144016568994218042) (lf 12684894357) (lf 12684894357)) (node (lf 175926021652528) (lf 927843783054671926) (lf 175926021652528) (lf 175926021652528)) (node (lf 1908841) (lf 1022418279878557708) (lf 1908841) (lf 1908841)) (node (lf 3326229) (lf 1044956069359321102) (lf 3326229) (lf 3326229)))) (node (node (node (lf 319495) (lf 3293529) (lf 7231862355198526914592) (lf 319495)) (node (lf 3825541157) (lf 1144031961552699399) (lf 3825541157) (lf 3825541157)) (node (lf 13893198019) (lf 1026922976333430842) (lf 13893198019) (lf 13893198019)) (node (lf 16040911055) (lf 124809335046180) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600770206283894702214) (lf 113258757996549) (lf 140752253665318) (lf 7600770206283894702214)) (node (lf 925745) (lf 119857371365430) (lf 925745) (lf 925745)) (node (lf 52232775721031) (lf 9372081008709192351820) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986667575) (lf 124807723860036) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893719) (lf 119852807667719) (lf 1153029269497610302) (lf 5972893719)) (node (lf 32439015923739) (lf 1144046257351671920) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890961569) (lf 9298194958719975735382) (lf 123709890961569) (lf 123709890961569)) (node (lf 9445881521099734106302) (lf 1153025967607234572) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88521357615247) (lf 1080976069681348684) (lf 88521357615247) (lf 88521357615247)) (node (lf 46734412128323) (lf 1080976068271767606) (lf 46734412128323) (lf 46734412128323)) (node (lf 15638241481) (lf 124809334865934) (lf 15638241481) (lf 15638241481)) (node (lf 3227941) (lf 6789194534027151147028) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1106053) (lf 3424613) (lf 8560118000500578123808) (lf 1106053)) (node (lf 1400875) (lf 138553498574972) (lf 1400875) (lf 1400875)) (node (lf 1062970472097415308) (lf 1035951072080609338) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1153054011597586608) (lf 140752723427366) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10805715087) (lf 117658348077063) (lf 855780692532379696) (lf 10805715087)) (node (lf 12550824099) (lf 1135009371282964538) (lf 12550824099) (lf 12550824099)) (node (lf 1108004270019068102) (lf 1035951073422786638) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16443580633) (lf 127558584336488) (lf 16443580633) (lf 16443580633))) (node (node (lf 14564139161) (lf 139647037456438) (lf 140752254074968) (lf 14564139161)) (node (lf 12685107381) (lf 7896125296833490157620) (lf 12685107381) (lf 12685107381)) (node (lf 1859779) (lf 9372026973210245202010) (lf 1859779) (lf 1859779)) (node (lf 3187075) (lf 6124994650483552600078) (lf 3187075) (lf 3187075))) (node (node (lf 10805829785) (lf 1026933971449659397) (lf 10805829785) (lf 10805829785)) (node (lf 56630151028807) (lf 138546787287094) (lf 56630151028807) (lf 56630151028807)) (node (lf 109412288176133264657432618) (lf 1022405086409916438) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3277113) (lf 1153025968144105492) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548883) (lf 3162439) (lf 1153018271696814102) (lf 548883)) (node (lf 55528894308389) (lf 15033073671) (lf 55528894308389) (lf 55528894308389)) (node (lf 4899528773) (lf 1035953265466703926) (lf 4899528773) (lf 4899528773)) (node (lf 8389501029) (lf 124809334964250) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812062219) (lf 3441009) (lf 7010510435711887654948) (lf 1812062219)) (node (lf 15906250893) (lf 1144040758115811430) (lf 15906250893) (lf 15906250893)) (node (lf 7583948817) (lf 981896874993287244) (lf 7583948817) (lf 7583948817)) (node (lf 2023635) (lf 104466221916222) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 981883683739484212) (lf 1044938479991849016) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 119857371365460) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696389844703002650) (lf 1135026961187029076) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2056411) (lf 6493929530858903093260) (lf 2056411) (lf 2056411))) (node (node (lf 8043618172539877081226) (lf 1026922976333217797) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551866527) (lf 1026943872423198772) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798918) (lf 9372081023002843512934) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293453) (lf 1153022669206519822) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3375445) (lf 990893083426488346) (lf 1089541)) (node (lf 127004935774371) (lf 981902372551442437) (lf 127004935774371) (lf 127004935774371)) (node (lf 1044953874296258756) (lf 8855355991966666555450) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584211023) (lf 124809335013408) (lf 7584211023) (lf 7584211023))) (node (node (lf 1207006482650996740) (lf 3441021) (lf 8560081975002093977638) (lf 1207006482650996740)) (node (lf 2886000655) (lf 963869286907691060) (lf 2886000655) (lf 2886000655)) (node (lf 14698569923) (lf 1026943874033811532) (lf 14698569923) (lf 14698569923)) (node (lf 2072821) (lf 17181409403) (lf 2072821) (lf 2072821))) (node (node (lf 10256777044238889312262) (lf 1144013270459334708) (lf 120959031279678) (lf 10256777044238889312262)) (node (lf 1515577) (lf 1135026963469008986) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 1008926177660452950) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513900345000124) (lf 6789194529629104635916) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832607393) (lf 112159112200268) (lf 14832607393) (lf 14832607393)) (node (lf 175925618933792) (lf 123157785034806) (lf 175925618933792) (lf 175925618933792)) (node (lf 62129454227497) (lf 1022424876948422668) (lf 62129454227497) (lf 62129454227497)) (node (lf 3277079) (lf 5903633724897170210836) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1368199) (lf 3440987) (lf 7305658338692754096160) (lf 1368199)) (node (lf 7046897705) (lf 1135026961187028997) (lf 7046897705) (lf 7046897705)) (node (lf 14698504331) (lf 1144016568389894202) (lf 14698504331) (lf 14698504331)) (node (lf 7584211049) (lf 1022413883576811558) (lf 7584211049) (lf 7584211049))) (node (node (lf 1187857) (lf 126452897726469) (lf 7231952435987167510576) (lf 1187857)) (node (lf 16174686353) (lf 131951999451190) (lf 16174686353) (lf 16174686353)) (node (lf 52232641470487) (lf 1144027563506171982) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114783975) (lf 1022435875957178438) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825475609) (lf 15033491510) (lf 990900782826569796) (lf 3825475609)) (node (lf 11585104749883086422042) (lf 123157382348852) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709823844512) (lf 9372081014206750490710) (lf 123709823844512) (lf 123709823844512)) (node (lf 17249067261) (lf 1153030365653811212) (lf 17249067261) (lf 17249067261))) (node (node (lf 105014166282383) (lf 1144026464464650316) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926090784102505085681668) (lf 963883575726948406) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8855486620552901755048) (lf 1022408384810631188) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408175) (lf 7305703368091958116372) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646727) (lf 3408231) (lf 103364831199264) (lf 1646727)) (node (lf 1400995) (lf 139653010145287) (lf 1400995) (lf 1400995)) (node (lf 5302181903) (lf 8486529196882861523002) (lf 5302181903) (lf 5302181903)) (node (lf 958515) (lf 1022424879364341808) (lf 958515) (lf 958515))) (node (node (lf 11879587985) (lf 15033679879) (lf 990899681972748336) (lf 11879587985)) (node (lf 29140480991253) (lf 963882481047224396) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108004270018969750) (lf 8486529207877977800782) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17248886969) (lf 17181728862) (lf 17248886969) (lf 17248886969))) (node (node (lf 1270046982567772170) (lf 918836587625283642) (lf 140753058463838) (lf 1270046982567772170)) (node (lf 16980091067) (lf 8486421107193269551156) (lf 16980091067) (lf 16980091067)) (node (lf 59930430971941) (lf 1135032465456332900) (lf 59930430971941) (lf 59930430971941)) (node (lf 3326211) (lf 693632414249074702) (lf 3326211) (lf 3326211))) (node (node (lf 123705863954577) (lf 1080977167783411717) (lf 123705863954577) (lf 123705863954577)) (node (lf 98531217785703672605851654) (lf 1026938369496236086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941707) (lf 103364160151574) (lf 1941707) (lf 1941707)) (node (lf 3473723) (lf 140752253517844) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1153025968278323222) (lf 1597573)) (node (lf 10773348927598900822020) (lf 125351037140999) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 598085) (lf 1080990361923141686) (lf 598085) (lf 598085)) (node (lf 16980517101) (lf 140754333941786) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403029131) (lf 3391859) (lf 8560081973902582349860) (lf 10403029131)) (node (lf 15906349197) (lf 1135039055815114759) (lf 15906349197) (lf 15906349197)) (node (lf 12396716463577138528272) (lf 1080976068271833164) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 2056371) (lf 108864268427334) (lf 2056371) (lf 2056371))) (node (node (lf 10182836929063844724740) (lf 1026919677798285319) (lf 8560145035292481929272) (lf 10182836929063844724740)) (node (lf 9002857885867424759972) (lf 131951999451220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733439131) (lf 131956428636244) (lf 121510733439131) (lf 121510733439131)) (node (lf 1711436586065756268) (lf 693631314737446924) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14832378011) (lf 1080966174210916410) (lf 14832378011) (lf 14832378011)) (node (lf 139650796044446) (lf 1144037462735044660) (lf 139650796044446) (lf 139650796044446)) (node (lf 131407277777063) (lf 1022395190134030348) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244303) (lf 1153025967741452302) (lf 3244303) (lf 3244303)))) (node (node (node (lf 565253) (lf 3539285) (lf 1153025968546758682) (lf 565253)) (node (lf 126455112851590) (lf 1026938371845161046) (lf 126455112851590) (lf 126455112851590)) (node (lf 5167996939) (lf 7896134307331279798330) (lf 5167996939) (lf 5167996939)) (node (lf 909415) (lf 140754333990944) (lf 909415) (lf 909415))) (node (node (lf 13758505101) (lf 3359103) (lf 120958896881702) (lf 13758505101)) (node (lf 11142328850567661961254) (lf 1080962877219536948) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 12544308436063486623812) (lf 1144037464345657420) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980549813) (lf 1022435875420307518) (lf 16980549813) (lf 16980549813))) (node (node (lf 7895918115861830975622) (lf 112159112134710) (lf 140750643232836) (lf 7895918115861830975622)) (node (lf 3825655833) (lf 138553498779772) (lf 3825655833) (lf 3825655833)) (node (lf 52232909938767) (lf 1026943874704900182) (lf 52232909938767) (lf 52232909938767)) (node (lf 14093884496544902529118) (lf 1153018271025725452) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14832607373) (lf 981896874993221637) (lf 14832607373) (lf 14832607373)) (node (lf 13356277955) (lf 1144016568389681206) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404901) (lf 124803965763596) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178785) (lf 6493974571253223391252) (lf 3178785) (lf 3178785)))) (node (node (node (lf 204805) (lf 3162463) (lf 7231916398394055458848) (lf 204805)) (node (lf 15637749927) (lf 1144034161180262490) (lf 15637749927) (lf 15637749927)) (node (lf 12249124496039062568972) (lf 9298122885732774887482) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419363505) (lf 1022421580158320678) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 139279) (lf 98966650789940) (lf 8560118009296671146032) (lf 139279)) (node (lf 3959857203) (lf 927843788423544890) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 9298122896727891165262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249001689) (lf 140752723689542) (lf 17249001689) (lf 17249001689))) (node (node (lf 10805780631) (lf 126452897726518) (lf 120959433162820) (lf 10805780631)) (node (lf 103916399648939) (lf 837768492375031860) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214430691488) (lf 1135030266030424154) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 17249067233) (lf 140752253452300) (lf 17249067233) (lf 17249067233))) (node (node (lf 105014031999119) (lf 113258623828046) (lf 105014031999119) (lf 105014031999119)) (node (lf 125907840311491) (lf 1080977167783411766) (lf 125907840311491) (lf 125907840311491)) (node (lf 893003) (lf 1022424877485293588) (lf 893003) (lf 893003)) (node (lf 3375413) (lf 846777894947979284) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646725) (lf 3211625) (lf 8560145022098342395936) (lf 1646725)) (node (lf 12550758539) (lf 1035953267681312868) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 8855473085556978401338) (lf 52232104501263) (lf 52232104501263)) (node (lf 974899) (lf 140752723509296) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 138549069316101) (lf 990900781484392496) (lf 1812111379)) (node (lf 11363716797751741530132) (lf 1080976071359070284) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12691760790363645214744) (lf 9298239990318203011150) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1153056760913526968) (lf 7305550241306580729868) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 12550660251) (lf 102263507550266) (lf 12550660251) (lf 12550660251)) (node (lf 2072765) (lf 1008919578308886580) (lf 2072765) (lf 2072765)) (node (lf 107598382910851810972958756) (lf 1144040764222718054) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3547567) (lf 7010483402019495477262) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 1135020364721520718) (lf 1335331) (lf 1335331)) (node (lf 118211393167559) (lf 1144031961552699446) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958091) (lf 1022435872735952918) (lf 1958091) (lf 1958091)) (node (lf 3375425) (lf 8559982887014198624278) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155655) (lf 3490115) (lf 990879889018322966) (lf 155655)) (node (lf 11476967587) (lf 117656804573268) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 1135026961187029046) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056363) (lf 1022413882771505178) (lf 2056363) (lf 2056363))) (node (node (lf 1646745) (lf 3391851) (lf 8560181050895361425440) (lf 1646745)) (node (lf 11476967565) (lf 1144039658604183652) (lf 11476967565) (lf 11476967565)) (node (lf 1071970524325265550) (lf 9372080998813587701818) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023669) (lf 1022421581366280248) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 837768495663366196) (lf 120958090985520) (lf 12013707411)) (node (lf 101716973740181) (lf 981897979068366926) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384921) (lf 1035945568885194836) (lf 14564384921) (lf 14564384921)) (node (lf 2056315) (lf 6051198665889813790732) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 981886979388424197) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 1080962874132299828) (lf 516151) (lf 516151)) (node (lf 9003074085041039229124) (lf 9298194966416557129828) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260681) (lf 7305658328797149446158) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3490125) (lf 6493974574551758274586) (lf 1204363)) (node (lf 12148088997) (lf 131948912214023) (lf 12148088997) (lf 12148088997)) (node (lf 7047159881) (lf 1144052852273938486) (lf 7047159881) (lf 7047159881)) (node (lf 1941733) (lf 103364831240224) (lf 1941733) (lf 1941733))) (node (node (lf 11476885643) (lf 3252619) (lf 140750106165284) (lf 11476885643)) (node (lf 1062952877562298508) (lf 1144052852743716988) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 6107603027) (lf 8855401037858544992332) (lf 6107603027) (lf 6107603027)) (node (lf 2007157) (lf 15235514556) (lf 2007157) (lf 2007157))) (node (node (lf 12147925139) (lf 1080962875541815348) (lf 120958627856440) (lf 12147925139)) (node (lf 34638441930775) (lf 1026938373388664918) (lf 34638441930775) (lf 34638441930775)) (node (lf 1126020317460381850) (lf 1144039658134208596) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304224719069) (lf 6789122472035066576908) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14832328845) (lf 1144016568389681157) (lf 14832328845) (lf 14832328845)) (node (lf 4228259873) (lf 9372026952319524274228) (lf 4228259873) (lf 4228259873)) (node (lf 9076870068535266394278) (lf 1022407284762116108) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227925) (lf 1153030365788028942) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1105927) (lf 3211609) (lf 140747823890458) (lf 1105927)) (node (lf 3825541159) (lf 1135024762163740677) (lf 3825541159) (lf 3825541159)) (node (lf 13758980291) (lf 963872580610719802) (lf 13758980291) (lf 13758980291)) (node (lf 17114734831) (lf 1022424878559035428) (lf 17114734831) (lf 17114734831))) (node (node (lf 113810124972175) (lf 3506559) (lf 1153025969352065062) (lf 113810124972175)) (node (lf 401449) (lf 113260301500470) (lf 401449) (lf 401449)) (node (lf 12544308436063486509076) (lf 9371981929517390020684) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8523800631) (lf 1022425980218163268) (lf 8523800631) (lf 8523800631))) (node (node (lf 1677910037) (lf 117656670355510) (lf 17181671612) (lf 1677910037)) (node (lf 12416622745) (lf 1135033560538775654) (lf 12416622745) (lf 12416622745)) (node (lf 1576329145188302926) (lf 9298185951520720978006) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 141304358953151) (lf 882808890453426188) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 990895282450497676) (lf 1035940071326973957) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 14161633475) (lf 123158993141814) (lf 14161633475) (lf 14161633475)) (node (lf 16175145189) (lf 103363623280654) (lf 16175145189) (lf 16175145189)) (node (lf 3359011) (lf 1153009475469443092) (lf 3359011) (lf 3359011)))) (node (node (node (lf 598041) (lf 3514795) (lf 1153018272367902752) (lf 598041)) (node (lf 15637815465) (lf 126458870685798) (lf 15637815465) (lf 15637815465)) (node (lf 1062962225558880396) (lf 9298140900131284402234) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1085498367919587504) (lf 124809335062566) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 270353) (lf 10603888645) (lf 1044938479454978096) (lf 270353)) (node (lf 12550840499) (lf 1026922980225876026) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415255) (lf 9298140911126400680014) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248985321) (lf 140752723837016) (lf 17248985321) (lf 17248985321))) (node (node (lf 14563877013) (lf 139646432886789) (lf 140752253927494) (lf 14563877013)) (node (lf 9224218816401005428890) (lf 9371783757939645825076) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 811043) (lf 9298194960918998990938) (lf 811043) (lf 811043)) (node (lf 17248952545) (lf 666610816484802574) (lf 17248952545) (lf 17248952545))) (node (node (lf 855771350710796430) (lf 123159127826510) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026932878448541828) (lf 125351037141046) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811083) (lf 1044959918052671508) (lf 811083) (lf 811083)) (node (lf 3408183) (lf 120958896734228) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286731) (lf 3260741) (lf 6789194535126662774806) (lf 286731)) (node (lf 8338730055520019054755) (lf 119855827861588) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 131956428636214) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584194661) (lf 1022424877887946778) (lf 7584194661) (lf 7584194661))) (node (node (lf 1006739467) (lf 3285391) (lf 1044923081460269088) (lf 1006739467)) (node (lf 15906250917) (lf 1135033558861054054) (lf 15906250917) (lf 15906250917)) (node (lf 7583948877) (lf 8855365009061525962828) (lf 7583948877) (lf 7583948877)) (node (lf 2007219) (lf 1044959920468590648) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 98961684070407) (lf 1153049059767681072) (lf 14161207443)) (node (lf 103916265447589) (lf 1135020366399242318) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 123159932780628) (lf 1794139) (lf 1794139)) (node (lf 1007675) (lf 666609716973174796) (lf 1007675) (lf 1007675))) (node (node (lf 102815008776331) (lf 123157785649210) (lf 102815008776331) (lf 102815008776331)) (node (lf 69823216705591) (lf 1008926175378751540) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074083391570215076) (lf 9372081021903331885156) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195149) (lf 990888684574605326) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3244369) (lf 6789194537325686030362) (lf 1597587)) (node (lf 1368103) (lf 139646903238740) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 1008918479199895610) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 1022424878290599968) (lf 1957999) (lf 1957999))) (node (node (lf 1206973497100812292) (lf 3375485) (lf 6789194543922755797030) (lf 1206973497100812292)) (node (lf 3288653839) (lf 918833290633904180) (lf 3288653839) (lf 3288653839)) (node (lf 14698602707) (lf 8855419052257054507084) (lf 14698602707) (lf 14698602707)) (node (lf 7852564565) (lf 127558584074344) (lf 7852564565) (lf 7852564565))) (node (node (lf 10256632912558071889926) (lf 1144013269854748677) (lf 1153049060304551992) (lf 10256632912558071889926)) (node (lf 93696104730989123407855638) (lf 123159933337690) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832853197) (lf 1135039055815114836) (lf 14832853197) (lf 14832853197)) (node (lf 139104664395965) (lf 738667311011233804) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14832378005) (lf 927853678659469317) (lf 14832378005) (lf 14832378005)) (node (lf 175926021652512) (lf 102260219002934) (lf 175926021652512) (lf 175926021652512)) (node (lf 62129454243941) (lf 103363489062924) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162391) (lf 140752253468686) (lf 3162391) (lf 3162391)))) (node (node (node (lf 581639) (lf 3342681) (lf 738678306127511584) (lf 581639)) (node (lf 7046766629) (lf 1144031962157006934) (lf 7046766629) (lf 7046766629)) (node (lf 14698537163) (lf 1035930175722389562) (lf 14698537163) (lf 14698537163)) (node (lf 17114718415) (lf 1044959919126413348) (lf 17114718415) (lf 17114718415))) (node (node (lf 927820697673220230) (lf 9060384773) (lf 140748629196838) (lf 927820697673220230)) (node (lf 7583703081) (lf 15033679926) (lf 7583703081) (lf 7583703081)) (node (lf 65427317923927) (lf 123159127425102) (lf 65427317923927) (lf 65427317923927)) (node (lf 2089207) (lf 1044959921273897028) (lf 2089207) (lf 2089207))) (node (node (lf 2214797333) (lf 119855827861558) (lf 1153030369009254462) (lf 2214797333)) (node (lf 11585104751532957909034) (lf 1144052854421438588) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 141302345474209) (lf 9371981935014948159574) (lf 141302345474209) (lf 141302345474209)) (node (lf 1153061709118619838) (lf 990899679556829196) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 105014166282395) (lf 1135019264605519877) (lf 105014166282395) (lf 105014166282395)) (node (lf 55530505150531) (lf 1135019264605519926) (lf 55530505150531) (lf 55530505150531)) (node (lf 15638241449) (lf 140752723230734) (lf 15638241449) (lf 15638241449)) (node (lf 3260709) (lf 846773496901402644) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187975) (lf 3457381) (lf 1153022670414479392) (lf 1187975)) (node (lf 483371) (lf 138553498591356) (lf 483371) (lf 483371)) (node (lf 1695823) (lf 1080987068354396218) (lf 1695823) (lf 1695823)) (node (lf 974965) (lf 140754334040102) (lf 974965) (lf 974965))) (node (node (lf 11879456911) (lf 117658348478550) (lf 8560145030894435418160) (lf 11879456911)) (node (lf 12550824083) (lf 1144016570537721914) (lf 12550824083) (lf 12550824083)) (node (lf 972895731106496662) (lf 1080987069696573518) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16443580601) (lf 17181728988) (lf 16443580601) (lf 16443580601))) (node (node (lf 1269787) (lf 918836583665713157) (lf 127558113624158) (lf 1269787)) (node (lf 139100906021045) (lf 8043699249423435006004) (lf 139100906021045) (lf 139100906021045)) (node (lf 1859747) (lf 9372081016405773746266) (lf 1859747) (lf 1859747)) (node (lf 3195139) (lf 7305586271203111387150) (lf 3195139) (lf 3195139))) (node (node (lf 10805829777) (lf 1026933973798649934) (lf 10805829777) (lf 10805829777)) (node (lf 56630687899719) (lf 139646433132598) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958125) (lf 1022407285433204758) (lf 1958125) (lf 1958125)) (node (lf 3359035) (lf 990899680093700116) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 990893083158052886) (lf 77978150488493595035746308)) (node (lf 10773132748219717271556) (lf 15033491540) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 598087) (lf 1080989262411497526) (lf 598087) (lf 598087)) (node (lf 7315693645) (lf 1044959918455324698) (lf 7315693645) (lf 7315693645))) (node (node (lf 2885902347) (lf 3457393) (lf 6789194542823244169252) (lf 2885902347)) (node (lf 12684927117) (lf 1144040758250029158) (lf 12684927117) (lf 12684927117)) (node (lf 7583932489) (lf 123158993207372) (lf 7583932489) (lf 7583932489)) (node (lf 2023603) (lf 124807321976894) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 123157382996020) (lf 140750106329144) (lf 1220629)) (node (lf 134702591025301) (lf 15033679956) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696389844702937114) (lf 1144034160575987796) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2056379) (lf 8559964867118130970636) (lf 2056379) (lf 2056379))) (node (node (lf 10805797013) (lf 1026922978548154426) (lf 10805797013) (lf 10805797013)) (node (lf 12819316894) (lf 1035951071677956148) (lf 12819316894) (lf 12819316894)) (node (lf 108203214782563847118798886) (lf 9372081028500401651824) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326221) (lf 120958896685070) (lf 3326221) (lf 3326221)))) (node (node (node (lf 106501) (lf 3424597) (lf 8560117997202043240474) (lf 106501)) (node (lf 92370185240710) (lf 981902375571374166) (lf 92370185240710) (lf 92370185240710)) (node (lf 1663051) (lf 9298077849736501100602) (lf 1663051) (lf 1663051)) (node (lf 925807) (lf 124805307940896) (lf 925807) (lf 925807))) (node (node (lf 1155211) (lf 3473789) (lf 1153018272770555942) (lf 1155211)) (node (lf 4228177935) (lf 981883685417205812) (lf 4228177935) (lf 4228177935)) (node (lf 14698569875) (lf 1035951073288568908) (lf 14698569875) (lf 14698569875)) (node (lf 2007269) (lf 17181925564) (lf 2007269) (lf 2007269))) (node (node (lf 118208171548823) (lf 102263507337270) (lf 104466221875262) (lf 118208171548823)) (node (lf 3825655861) (lf 1144034162723766362) (lf 3825655861) (lf 3825655861)) (node (lf 16980386013) (lf 8855419057754612645974) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513899808129212) (lf 7231916387398939181068) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12684796045) (lf 963882476215304197) (lf 12684796045) (lf 12684796045)) (node (lf 1597507) (lf 1035930175722176566) (lf 1597507) (lf 1597507)) (node (lf 108807456308923179341512744) (lf 1022425976460066828) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326231) (lf 6789077440436839301140) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1630343) (lf 3473755) (lf 747685505382268960) (lf 1630343)) (node (lf 11342766245) (lf 1135026961791287386) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 1008923976758116410) (lf 1679437) (lf 1679437)) (node (lf 7584210993) (lf 1022418281623388198) (lf 7584210993) (lf 7584210993))) (node (node (lf 1140973581) (lf 131950455947269) (lf 7305739412282139934768) (lf 1140973581)) (node (lf 131953274978448) (lf 138549069316150) (lf 131953274978448) (lf 131953274978448)) (node (lf 52232641372183) (lf 1008923978100293710) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783959) (lf 124809335324742) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972959257) (lf 125353251864630) (lf 891820484667686980) (lf 5972959257)) (node (lf 94905178124557991190806554) (lf 1135006070465806388) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1153045214430691488) (lf 1026943874973335642) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 141304359002353) (lf 1153040261258608652) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 87421577519247) (lf 1144026463994478599) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926681079912863791333380) (lf 981897974504865846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909421) (lf 103364025933844) (lf 909421) (lf 909421)) (node (lf 3440943) (lf 990888684977258516) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1187973) (lf 3424615) (lf 1044938478381236256) (lf 1187973)) (node (lf 1532075) (lf 139653010219134) (lf 1532075) (lf 1532075)) (node (lf 7449862223) (lf 8855464078357723643962) (lf 7449862223) (lf 7449862223)) (node (lf 1007735) (lf 124809335144496) (lf 1007735) (lf 1007735))) (node (node (lf 792721505079378060) (lf 15033680007) (lf 882802290296651824) (lf 792721505079378060)) (node (lf 31339638464533) (lf 981896879556739148) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108003719927611542) (lf 9298185947122674466894) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17248755897) (lf 17181925470) (lf 17248755897) (lf 17248755897))) (node (node (lf 1270064574753816586) (lf 927843786745823290) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1548469) (lf 8855355988668131672116) (lf 1548469) (lf 1548469)) (node (lf 57731139018789) (lf 1144039664711090276) (lf 57731139018789) (lf 57731139018789)) (node (lf 3416479) (lf 1153006176531857422) (lf 3416479) (lf 3416479))) (node (node (lf 15100813465) (lf 1080977169192976462) (lf 15100813465) (lf 15100813465)) (node (lf 98531217821732469624815622) (lf 1035945568885194806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941675) (lf 1022421579084578838) (lf 1941675) (lf 1941675)) (node (lf 3506491) (lf 140747421237268) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 990900779739562006) (lf 1138823)) (node (lf 10773348927599102173188) (lf 126450682986501) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 5973286981) (lf 1135033558256894006) (lf 5973286981) (lf 5973286981)) (node (lf 16175177933) (lf 1022407286104293408) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624254603) (lf 3424627) (lf 1153018272636338212) (lf 13624254603)) (node (lf 846773498378748044) (lf 1135039056553410672) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1513271052682723344) (lf 1135019264605585484) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 1859795) (lf 124807858847814) (lf 1859795) (lf 1859795))) (node (node (lf 10182981044251920580612) (lf 1026919680147488820) (lf 1153025970560024632) (lf 10182981044251920580612)) (node (lf 9002857885867424759956) (lf 138549069316180) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1126020867820241098) (lf 138553498501204) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 208915598884980) (lf 8559982881516640485388) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 10403094669) (lf 1135009369000722437) (lf 10403094669) (lf 10403094669)) (node (lf 17047216286) (lf 9371972909123995729972) (lf 17047216286) (lf 17047216286)) (node (lf 128108608413863) (lf 1022398488668962828) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260687) (lf 7305793436785970806798) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1155205) (lf 3359063) (lf 1153029267081691162) (lf 1155205)) (node (lf 126455045701766) (lf 1035945568885194757) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107553867) (lf 1008919578711539770) (lf 6107553867) (lf 6107553867)) (node (lf 8523735119) (lf 1022408385884373028) (lf 8523735119) (lf 8523735119))) (node (node (lf 1679501) (lf 3383707) (lf 1044938478783889446) (lf 1679501)) (node (lf 11142328850567661961230) (lf 1135006072748081204) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 12544182333624451366932) (lf 8486529206778466173004) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16443547829) (lf 124807321206846) (lf 16443547829) (lf 16443547829))) (node (node (lf 963853893275631750) (lf 113258623778870) (lf 140750777450566) (lf 963853893275631750)) (node (lf 3825639465) (lf 139653010407550) (lf 3825639465) (lf 3825639465)) (node (lf 69825364451415) (lf 1080987070233444438) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544902529086) (lf 7010591487311040937996) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 846764701211852940) (lf 123158993608780) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 13624713411) (lf 927853678659469366) (lf 13624713411) (lf 13624713411)) (node (lf 15638257893) (lf 1044959917515800588) (lf 15638257893) (lf 15638257893)) (node (lf 3211553) (lf 6789122476433113088020) (lf 3211553) (lf 3211553)))) (node (node (node (lf 204817) (lf 3244383) (lf 7305703374689027883040) (lf 204817)) (node (lf 11879653541) (lf 125359358771205) (lf 11879653541) (lf 11879653541)) (node (lf 121509793849541) (lf 9371909862027747311674) (lf 121509793849541) (lf 121509793849541)) (node (lf 141303419347121) (lf 1130507971215212582) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 2214731789) (lf 10604290102) (lf 1153022671488221232) (lf 2214731789)) (node (lf 3557187619) (lf 102265185271866) (lf 3557187619) (lf 3557187619)) (node (lf 103367511405016791359471638) (lf 9371909873022863589454) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17249001657) (lf 140754334302278) (lf 17249001657) (lf 17249001657))) (node (node (lf 12416393367) (lf 131950321729590) (lf 140752253911108) (lf 12416393367)) (node (lf 103916399648923) (lf 7896044232040197341236) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859683) (lf 1144037465285181530) (lf 1859683) (lf 1859683)) (node (lf 141304358904033) (lf 140746884366348) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 720663361889681550) (lf 113258758045774) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 125907840344261) (lf 1135020364117164086) (lf 125907840344261) (lf 125907840344261)) (node (lf 892971) (lf 1022425976996937748) (lf 892971) (lf 892971)) (node (lf 3424565) (lf 7010591491709087449108) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253521) (lf 3260777) (lf 1153025968949411872) (lf 1253521)) (node (lf 11879669925) (lf 1080989262411497477) (lf 11879669925) (lf 11879669925)) (node (lf 113813078204559) (lf 9298194943326812946490) (lf 113813078204559) (lf 113813078204559)) (node (lf 811091) (lf 140749300523056) (lf 811091) (lf 811091))) (node (node (lf 5570207763) (lf 138549069389948) (lf 8560181059691454447664) (lf 5570207763)) (node (lf 93091568007182266614972436) (lf 1135019266887614540) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1549287205854838808) (lf 9372026966613175435342) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1153056760913395896) (lf 990869992742436876) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14698143899) (lf 102263641767994) (lf 14698143899) (lf 14698143899)) (node (lf 1564735) (lf 9298086853637220974644) (lf 1564735) (lf 1564735)) (node (lf 107598678058756990325784612) (lf 1135039062526099568) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3383707) (lf 7305631307199385174030) (lf 3383707) (lf 3383707))) (node (node (lf 2617548835) (lf 1135020364117164039) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 123159932780598) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958059) (lf 124809334931478) (lf 1958059) (lf 1958059)) (node (lf 3408193) (lf 1153006177068728342) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p36756 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x394e11e8e5e91634aec2e092b71162480c740828b1ca6090c8e68e6ea40709141258e6f1ca60c3c19248b18bf622c433447878f0e047c44787a8997f14040359203109522c645881bd1de122c695b92bb257a1be47748423058a17042e88335150a1c1c30286531b8600dc0718cbf07d2115c23492c30d560f9438f83bd11623b7c459804f0ffe0ed40ab92c580d61284661ccc30f094b0e22b92c1036a38f2960c42302ae140425092bf9092330e453882e997f370c38986050e2e119c769845b197e30c4661838522fe495295ec605008a00fc2338ed31b86116c4e252bb8bf6198a3e6c8a70f994ae65438a8901154ade34c85fb0d12171c332828b0b112a165428b40a56b1c4c38b839c950b17ec3488689256a1bfc37e85d30ba219a45428a83256e0b5404552b78a1635d295ac5fb0cc61be495a8d74a2ff45fc1d652b583e2156a959c3851d894ac60b6808aa55f150466e471ba3061aac2ee871aa52b1c5429185210bfa4a52956d28d0a4a182c25b84b504f24aae13a8032a55305f48c5c37123154a9e17782ed24811fe63fc880510b54a9607a81fa908322a442048858c6614fc3628884a54720143fc52a18fd64a7e44c8878a42b1c3c1c79214a53b101c2d2529b917a1fbc94cc70b0e7e19f41a75297a37622ba94ac6950ea54a4e387838124294a461f88edca43b158c90e528f8d8618e439e528d8c021a7c292528b87e21652944c5af0cb54a1e218808aa50b1c5c8bc836722f60bb417792448f7322ac3dc52838f864a06901806aa2f31c5c304827b04fa45e226ec4a909b949fe30f8662a4fb18cc39e4889911217b293dc6470e9549e636b874aa4ef1c243628740a4871c5c35182ed05de490c2935275896a00ca939c7170a5a062429185210c121a8c1b447778eee22c2914c70d0876186491452718d52472a936c62d24d949be13b837124db02fc1524851917e21423a1c70b0e8549ae31f8742a4d3191c3a85267876222c445987fea4cb1b1c3a041438216050a931c717072a1d4a930c0c103bd1f4e90587d289eb030424444ef89ea1a54277525f8c82497638586c707261cfa92dc6490c154966228844d0065495e385871b0ef2495638586c30c721cfa2ccc5630b31494e2b5864d080e1b642d55251888a48b2927c6190e4b1aac392524d84ba095c2c44885a30a1cf23bfc77f110a17b2443c5ed057a221c45987d490b317b445788bf110908e62b5856f04711dee3bd8858a4571c5c915524b8c3249262a0870b248e1c6c457877f10a222f48d052478a8210fc31f870b0cde19cc39e91b70a25214e4598852a48b1154921c453006549062258447006548fe39e91b7a36e214a91ec3730c560a8291dc62d06e2485a91cd221118548de2b6856f006548d636285430e7948ce45b882591322092918c65b116222cc449476d8eda1e640614331867a0cc40a483b2a45f45f4448522d8c5a4792915c3750e7148a6460877710a622f43bf88af0e3619cc28952278c664896385873e8fb715a431391e48ef3482c45e447b8ac61fc43fa87770ef21f5443a88890586166423d85ec8efb1df43ed52238fae48864548876a43f09bc15e521d87e21662421c8791132210a90dc0f305ad48263a29209057948662f688571132222290bc0bf054d4856171834ea42709bc1718356a423129426d473d8e161cf2907c26f059a0af2906c851241722fc45747d991321f62904c7d911322312903c1030255481602a8236a407223c3c35201877a102a2cec0550b3a08e2192c04304ae0814116431b86361a3c19251ff80aa096411b51fd8f4a47ee45687bea3f312bc29041078212041c35251f785ce0d828fac6970d4613b28f9d1f320b6095483251f384a2094c83651f18082059404551df8b3e10b48ef51ef8ad6168430551ed8d720c7a8f5d1e50c161c540ca51e984b2095c15051e7884a107484151e58e2e09dc30551e3888a182a8efc05523bd478602a825b0115477e11d80310819477602b842d0115476e32c9092a3b30d248ebc6b9064547561878348a3a706ac0d883228f9722b43e551cf84ae473a8e8c16903f5473e02a82050475473602a8259047920564558814a3971dfc8e4c8af0e45471e13b82a7034e0d9a8e2c7110c461aec39951c3a3821c8c457877f0fde226c1a785e90d0947062ec85df0d0a0d3c8dfc89f11521fca8dec07f0a19462625787152312149c229840aa37722fc3f751b98e160b8c3638357232e1cfa8dbc777118145de8bb8526a36b100401951b3866e0eba8d8c0c103c546be1738322a35b158430b83d3098e0bdc2c051ab90a2129c1e9877f106a12f2092c1ed024a06fa8d4c7110c560df435a8732a34f15a42c351a58f66229c3ce51a38e2a05fc8c451a18e1618fc21f873d0cf6144a401c77d1005467e21786faa33b1c842ef834ea3371c54257844f0a3d466638a9188a3271c2c8cc518f8e16464c3bf88af231e1fc43bb88c123331d043a1866f0bae1c728c7c3510cea463a8cbc8c1232b22cc3f851938e161fbc45e83510cfa1d028c8c2dd069d463e1a985df0e394636385885110a61dfc3bb88af11821c6c2eb873ca31709dc1b25189889e461e2578526a30b17b446088b3110d460e38684a70a2546061de84290d6e0f928bfc7fd22fb22fc45e517b8a4a1a8c1b351798a4a45de25a84b70065) (ReplayFast.packedGroup 6 0x25a45438a95073226a41c385610c7a1b2c11990c3212a09bc2bb9293259e165a980d3030d9e1d34020804326020e5446e53038082010c49893018d721fc243cc723008a161c036801b00f608dc97d887926024c0a982c64909154c0e39d807905e601ec1a483990d5a0e2c97f8337223d4c0603c82f300f60d24356838b25fe0cdc1b89116a5ff255c4ad861524ad21e6036807b003608dc97d807905e60d243488cc3139225a41cc8a95070e21e297ec26f25251c7e384871ea32309bc8c852fb8b821b444fe52f98502182a978c22f058a0af2976c6490cd14bae2e086450cc94b9e254853f0a294a6e38e920ba4164a6a963c53f0e79472e17b83ac8fdf472c3f752bb9176480e40183aca17312ec9754ed389c21a92542c2f10d4921e61198337217121de95091be8fe30b9c1b683228e471c8c2e08a8f0c7a16b40228587150615843488a8512c61b2c119859710ea21dc43c88b3115222643f887d70fd646fc4958ed3007e010c16282bd04da09bc153836b134146fe16d8337065944be2ff8668a14b1c3c137834f057e3ba63ec87f49dbf46fc3424a8587162a143678aa69da700fc02182a304da09dc4d0929312c53b161218e6a9d274b9c03547238e46258a71ec06b25ce02d266cc3711341330e01f804304ee1c1a542c37f07162a9c3a6c6470e992926387826f117e1fbc1a749d58c8a198a391c723008a161c4ea8a8293fb19142d349d58d7224ac03c8043008a01ec19b8349225e42942bb91228e471a443918aa713931b3c93d4965a3761ff2391c72313fa250632486628e471c8c2a18a6d149222c636985030df51c8e31f870b12c61b1c1c98745118222cc3f886630bfe1c8c4d0826f2429161e2b486b70b8e161a391c03f00861c1e1b882a68d231a44383803f008a1814233894113a11c1e348803f008a4aec2e085ad11621c4c38386050e2e185435484670e4625044e48971070a495a391c6a90c2a15844ea8a2f07a61c8c424857890df226443749419da6116c6e1476d80921db22cac6390b291f16389871707311e16453878500d51e6641981eb0ff61f123c7c49f198601aa348ccd90d121a4454292bb0ba617ec33488b112ca250497985c10ca638f43c786f90f3137ae0359203042d21b635486150ac20c84108857b0e3a212643688a911691e6674987130e2e0e641d28ec48f1f1a2434892f31c7a039c37f8ee90846055c24f882f105620b445388ab115a21243cc878f0a0213fc2648edf081a0ef4769803d07a612ec6f58ef123e206e40778dc31ba2023c0584edf9dbe013c2698e0302be022c07980ef1b86374404780c299b31a243488a852576174c2fd8669116225944a092f30b82194c2378e3d01ce336437f8ee90846055c963840f25da3b7c077804f011647c40af8deb25e2380a963cee9084611bc34d8691099213fc42488a7105e128496392ed09e603bc97bc15f01154b1e9008ed308b6370c77881bd1d6d33669638507011603bc66c52f589ca0792957d2af09fd4bce95e894f0dfd4bc607d84d309fe04c4977c8450f5f22ac3d752b78a16022a737d29f10ad253e0b492b6928317ec30a860500a2015c24389410df2253c9768e6e913b22cc44e8684a5db3b7c23a8dd09cdf1a6c02980570d2213cc4f18ee909a63b7a4a7c0531c05250630280510bf6015c24380530e2a1c4c4a08e03129e0ca4749494f80aa39ba4a0c94f128249244b647878f0e01aa72fc1eb1cbe1eca975d2eb023e211c3d2c8ad0f494bae20f8500a5d301ac05792e7a5861e0a972c0fb02614b8e9718cf30a7a350a971c53f0a82335a970cce10a8634d24b2c5fb12ca19a296fc161027547ee8fd878ea5bb2d1c1f88b0ea5b70e0461352d98d861b2c61352d7865e230c3f4c8a90fd14b5629d81c8a5a71ac444fc8a9113e1a12968c8a710914b363de92b391561e62957c8491cbf229c3e04e539ca64abc69c4e538a7e150c673496592ca4aea548c38507122eea4b2c5d30b824b3438b91cd12ca2a4463f8bbb0716394a548c7130e2e0e6495949658e261c5c1cc8a9112ca0e2c72f52cfa53e1fd2966c7131b2a1c5c64391cd184e0e641c18e5e90871b2426d88430b294b2641692c3915a1e3a95ec16b256f03d40454e5f8466397a671c5c70cc52a162fd8a7d8ba2198a52fc0bb054922c675b86910d1222c437f8a5f14fa05ac71e4a7d94be1a2434888b10dfa17442e992b71c7a18142fd8669257a03d404591dd00a23b7c2438dd108ea27ba52fc6890d2222c437e85c10ba2174c37f92b70bf6194c54292c90cd24af40738a7d0a06297c531808b1de203bc9618cd99ba211e477b4a7da57a18142fd8cd9011647740288a7d147a3b7c24383f113dd336638a86050bf603bc6e88ef7091211e466c8ce2a5971e3c45687b0a5931a2434888b10dfa17042e886ff256e194c03c80710a16141c0b38deb0072039c77892c3258f11bc2078ef708e63b7a961c7150c0a14ec0d48457037a38746e1846701220f9405883bd0f1e3b7c4568417105a1272542c6910d1222c437f84f9256e2a1438a87130e0e1814961850b0a0e352469384a50d563bc438f853b116a06f44548467106e0f2c25e52c38d121a4445886fd256e1c4c74985d10ba64ae41d482d51d01336629f854119b1394e11987130e2e0e64729421980d60864901c7cb0f05)) (q (ReplayFast.packedGroup 6 0x23044299182a68f14d42ae471b90a61ddc38d53458056032a9a1c76f0f354d0607d933f82664cf63d78774a6771aec8d347358a6e1cd299cc6290e614cde05080cca66b17d439853338d9e1d2a998c579265f12f441d8870a64f14c4398530d8c321c7290bc44f242d4b9e906871ca5cb193c93c52c18c5214e439852ad89524a2e21d8512a4cb14a428f52178a5a147a909c2670ba9482621f8512a3ab12f441b8854a38f12bc28f51c387a615e28e0c6cf2373193c3a551ad81de0342242c5fd090946861de840ca30710ec8c1447b8c8611ea71ec0371c7921b6384886ca33b1c5495648858e1622128c8c70b2411462638b91c6a2f71c248e151778e1246724a7c6b1235922fe0289326916715a498648438ac6210a38dc7090e3522b638a91768bb7176c8e048ab81ce4b02454c6c92515229e02b9188914b1c5c8bd48a38a824682450c38f2371226e38791909133012c97245958ac6165244bc265129d223e38592e6911b057c1a4488b8c5a485a444c38d242521fe385926490e709848ea43538e1e0d4a2bcc5610af1047601c811c843b00ec10e421b8076086a10bc03b042d0f5e01e83d687ab00f41ea43d9807a0f62059c037016502be01b80ae816300dc05840b5806e02d2099c04b026504c60258130826b012c09a412f809604ba090c0390241030e02480c2824700e4091421f8076087a08fc039023d0fd602783f487ef013c1fb43f3809e0fca1fcc04f07f11d0638587408b2f158c2cb486b916621aa3e3c8bf0f8d1e2645f878890cf22fc439483f917e20fa3b9c88f0ee5203e447880e8f9f223c3e74793911e1e4a418c88f10fd1e7e447879e9037223c4184819911e206a3b8c8a70ee12036453880c8f67229c3d947a7914e1e9a402c8a710311f9640287e48777219c1dd483b90ce20ea413c867104d220e44c88888407226410148659132225a3efc8a90fbd20de45488368ff71fec43248138ff6204a440c7fb1105213e3fd884e90671fec419481f8ff6207a431c86311011f4643187d08edf22b43b7480b915a202a3b5c8ab0ed52176455885c8d0b2294342480791461a123e4c8a10d091f1e44d86848bdb22342f6478b911617b21ddc8070775080e3e482028f131f1c101406b8f1601aa3c1c78900d51e063c1806a8eeb1e0403540178eea005a3b9c773002d1dc63b880168edf1dbc00b532d87a6185c357845d015a0a9c1088580a4d71c2c935434f8e1e0d3a1abc70f06ad0d46387835086ab1c3c1aa47218e121c823a2c70b0e89145e38685168a371c3428d45138e1a144a28ac70d0a29146638685188af715842bd457f8ac215fa2bec5610af916062b085808e0b188438252df80a64b7a4fec56b13f94cae30f92eca4df18b493746918e221a428c5c71723154aa638b92a8a4d31c4c934527b8e2649ea93cc71324f1167612c859ca653095c902524d8ad24932903c041240d480602b9200a47b09dc91e414380a6050a91ac63f2469461e38a9186a3f31c548fc51f78e2e47da8efc25d23bd08ee02a823a847f015411f440d80ae1032208c0570821102e02b840a8813015c204440f80ae103a3a7c7130e9d1d4638987508e971c4c3a547538e261d4a11ec0550479148e38a85228a431c5429043698e2e0da2293c7150a4d147e38a851e8a4b1c5429247358e221cd2107c56f041d0f262b683c8819f014406740d380a2034a2d5c56b0b5504f6029813c827f014c09f414180a60502068c05101a1032e02880ca819b0144066412b808204aa09dc053027516262b485888b1b15a42c645a98ad616a22d3c56b0b4d16962b585a4845b010c11643e3808a0f8a1f0c04507c10f9e02283e687cb01141f243e9808a0fa21b0c71706c10d8e38b836286cb1c5c1b243678e2e0d9a2c5c5690b15163e2b4858e8e731c4439c47378e221cda399c7110e651cc63888730a62b1c2498a53118e124c427f8c0431fe1161e30d8586a51b1c54946423980aa08e28c0c04523011dae3b58016a64f032c0519325814a182a991c40d0ada0f1435253218d4a045498d531f8c0609f413d86a5263b12c42598032a637180c98d50b982a600f485c531b8c0202ac91b5319a0f2445c1d490e8a62f1a2c34986faa62b1c343878c66a6071adc2b485890dfa098498153138d6e171c37d53118e1a1c2c6b7529d8da619242b585c125394c3e02b84eea61b15bc301822d05451c1616a92ec8e071c0c3438704a6174adc2ae530988a2032405552b78a124ada983c16102be1bfa981c6fb0dfa05b41a453018a16156a97fc64925f71114244529b8a0e13ba7f8c073004608b27b3cf6708ea3fc253ec64914f91fbe38487eea4e345f443451c98ac618f436582330b2d431e384929a950f488c15e4a7b8d5218544e4c7092391255e35486150e3b1c2438e48798ad64bea3a6d0a71fd20bdc88b406d808a161c348806d19861a4c2b589570e9a21e454349578d2649ec1cc487987163b0a39fc43f23051c8e1f88ed8846f00fc02182a680db1c8c02285870d2221e44e48cc30e7601b400d807b071608dc1cc92fb0e7e431a45ec6150d52495a39fc6410e12255c36382330e7e29ec45e861524e14b3e1b580410086430e35c91ae92af255c35492fe93934c04036807b003608dc97d80450b0e272454350958d9a470a543c06d00f6006c11b8043008a) (q (ReplayFast.packedGroup 6 0x19142e08662a7ab18741b793f48cdb4f54956466b8cda17bc33548a98ac622a2a8dd20d0a31546638e920d2411545e3279262aa2b0b6c36687c6aa2700b490252438a4e11549215511895e13b2963c6c5258d543e31382a4aa1b4a8c4649224aa1748942f2834e93ab16f44ea55098c8e49e2a83c8830f9154169c483e1077a13b2a81c86f10ad209e4138870a33f0fa4218919eaa0310c41f4546b870a51aaa7fc965075953f62d682c50cb553ee1029204a9f31a5c18e54f78456189c150486b90d6224aa7ad17d244953ce1758127063d53c615482a5044209e401954ef8b5e15e29dac277276953b60be93b0a73712bc9cd53d18c4e4f429b4c5c526d216aaa75c10d021e53a637686e10d49539e17b8216a9cb057c37886e529c704fca70c10f021a1a92a6fc3f329bb207c3d054db805203b4a6cc1d101955346a688774a7b717bc2fe846688db4f6c2ea446588da17d4232479981ce1e6424d54d785da09ec1b354d58c4e1622a69c7c103d5478e1f283e10c4a478aa68c7af025d533e01b80e30ee953362cd84810815532e06f8037009603ec3c354c98bee182423454c7862604aaa62c6bf0b1d122e40f87b6890b121424554c38c961d4aa60c38b07060e1c5de54bf8112020c32982d6a97b0f544098796a977440423e8f90a9730b5ca5bc089010a1432a07c085281d52d6a54811ea9671e6ca58d2c3015d52be16b826504ce1c0aa56c26505ad4e8e29793a2a5f7193c97d54ab8bde17f423454a990261eb2a53c0fd02ed52960d882a2a94719648ba54a1812a1db2a4fc2d7293b097c153545f8c22517aa4dc41b0f09526604482d6a92f1844a4ac6ad0e39524e2fa860905415246315948f8d7a1ce2a46c24d0076012c0a59280a9170fa41f0850d004a173c95b5489a53e1f22a43c1110d49521607d811ea90708241165481823a0034057547f8d6e16223cac7d10f2951f63e68791015d51ee2c183e4a8f303f408f54778146033aa3ac7a5023d51ce00680b0a8e303ec08f87a30f5e22623d5c7d10f5551be1de91a10b7e0f923dcc08f0f7151b6313860b050e1622a0dc11d283604c23dcc0c30f364b0c0584177812202bc0bb87b90f19033604d80eb01994a668be91bb253151ae387946911061fd44629298a8d319e43409467a44a465e8cb834ea8cb113c29351b5a63a50c427681392369518e13b93b106e20b9c17682a5054e518612f822ca8bf48c438e5419a4b25062a2ec2db066e0beaa2dc0f523a14a1e0229286a8b3108c073878ea8af160c1f45455888a514e29a9384a8a312bc278544f8952129468a544d8a7e355aa25c5d724493b7e76f889aa89321242bc54478cfa0d3aa22c101025d510e04a80c29ef3039c06e8f78a883108c20e90f2a87f00e401e803b1f9150f6320826f218d50ee3248488a8733b5473285931dc94ad607792b5117d50de3e887828b771e0c43185baa86b12a42528d16a86701fc0655431a63a13c2a17c6c324aa48e42ca542d84de0afa8d0c429234150ae0ff8216a853011401f8466a84f09dc1b254258d1e0d9aa11c7790e4150860ae8140a83f03b4068541d823a506e3d287b0a833193430554178fbe0bf2a0ac2db2795504e17b8f26a823093c94053f38c2e4fcaa07c07f05ad503621d845ca81718ac1b98732a81308bc16054078c321c82a02c10b02790cbe19b82db065d500e13b837106c150062ff8368a7ff18ac39951918c8246429fec64d0db2101c2d253fb8bd60d5a9fcc6410e854fde355871ea7eb1af43994515894e14529f9c3d30b014fc61158322a7df0e7c9e453ed845646229f5c36d23ed4f261b693c8a7d3097c16b53e7a4b2182a9f2d31f06cd4e36222864d27194f8e6c6937b8d6e4dea9f0c61919714f7e367874ea7bb026c01953db8da216aa9ecc6ad0d562e1a9ebc2db0d5a4f2a9eac61925cd352e36586cd1a954f4e0ad813aa7a308ac2c453cfa47247229e6c6cb04664724950d2a106594f2e2b186cb113d4f261738362a78f16b42d353c5887e10ec64753c38d5a1c7a9e0c7c7115d4efe3c2879ca77b182415253bb8952129c68453b982c205029dbc25b04794ed6115888aa7670b9c18f53b186e24d4a14cc2990c154ebe0ae813aa75b08ac9d5c6270b1d4ea631283e4a74f1aac986920d23054e960c49284a74711249c253a18c560df439c539f894a12f29cec27706c14e6e224852f0a494e6617386a4a72f1aa438e53958a721ce29c9c27723ed4e4611082a0a71f129c9be5265889249929bdc6d126f54e362038482a71716fc37d538987820f829c3c6d50c961d2a9c2c62d017e11a28c6d18d0a2617742f193838e3a1de439e53818d66227a9bec6ab0e36463428988c126f94dfe8be851326fb178c39e537b8b7e4dd62d285a90bde49349ba9204a6f31de438e5377907622e29bac2050b114dce1de8408a6e31c7494b8350a673209441c45338a664ce29b7c64b0daa10ac21985a4a6db14dc398536b84ba48129b4c20b24094d9e4298512a6cb0f54409806aa6c7188c35d8730a6c310ac21686faa6bf22fc24343df8c4a0f7c8d3535d913a230299dc623267547561e991d4a6b70284065535982164d5e0af813aa5831ad4960535584d217529a9c27706cd4d461b68366a69f09941a4534d89b6210442a534b8142034a8e1c617238547568ea9182a693) (ReplayFast.packedGroup 6 0x120630d894088ff11fc240860aab77134c098479581661e54a1555b981fa0bdc08e55b7806200b41f28087025556d6041808107ca56ce018822cab5f00ec0a6804b084e5042ad1c1490202397c097559f82164b7a8dec0832379565612181ff043551c60a3947080072064940800307e547f60f591fd023d532e01480ce9d830e9474b4e739ce60ea47424cf9814248da2afc6032b650866ad7862b0d160df439987550ec21d8c30182370e721a842b4856d0a7214c41f38cf904320a9cacb855f0346049c9d8825f0c02180ca658a771d8248daa65c1e90c02180c6fb8ec1246e014c02881de9d833aac0554df787363b0474b472380de0b5a2afc1e90d4215ac34581bf063e1bd437b8347239e157c39194cb246e06140bd8df6a99706040bc8df7873637dc9aecec115de0e0456c4ec1870a4d726fbd5a51bb63b046d98eb91d7a39746fb84210976532a9aec3891585157e029810b246e05ec09d42198ad215b41f38cf90d42069c0dc828d276208642af4b5584ca22322afc68b0d420c8c2af85690ad62d545b08b95173a2e5c5c18b8f0e1e0e3c17192550d8e1abc253935c84330a342b5856f1fe2099437a823b04313fc6aca8e8484330a3410c4cf98c0608dc34985f90c021a7c35085690ade1a2c15282a1034e02dc0dc95a32b3e556cab9822d1fe21c040448085246e143408a84e5090633e472d559f8d421a2c18f83350dea567aad7c62b0d160df439c86032b5e06cc15295af01ea18ac1be868b0e721ccc3b095b50c0606cc153822705ad56d630181b32b670a9cacb82a4ab63374c0a98e32ab5f0df471455ad902a0fd2ad5c45b01c602d2ad4c14701f604baad3c803076539162bb8e44ab27109420e8ece9d8b564c7628e4e8433561c7578e451bb23a6c72d9593084a053c2bb804d03fe039c10c55a582ae053c6f055a38c0615ac2b795a1a3d208eaacfd5870ad615bc7578e731d0a382c6ec8e9b04a60394130955b029e03f421082f3023a1ea4940804d0476396aacec0eb0136032a391c72314ed566e06f9599812202baacbc5690ade5182acacdd905ee3912ac9c24f049238faac8c1ff1bd5563e2c98e9eab17562c3c0558d8f0a1e043c894818f4a5202ac5c7a50245562623083e6ab0f00e401e8ddc9d5703bc16b4cf98ad63abc7398eab1d3e196467c55858626556a73cc09b019d395672a8e79048a39aa72ac25304923952ac1c7b5026133e6239859319f1560607e90b89cef196473b557f82624bbc27d557d81be024405791fba3f607aaaadc5690ade556aabdc149026155e6027804b1bf555de0638488aaeb17ac28c55738ad215bc131822ca663185c1e99330aae33b4425d8ee6aadf38bc25d8e32aadb0b54334556b8ad215b41f2556990c61e0a43bc6cb070e47241198876aa9f0104aa755679c9e379c17b8e8eaacb15a42b58d271a6216bc6964351918246541a855638ad215ac03a80730ba9390672085771d11558671a8e8d075239da9b0c6930d164d82aafc543161155760c8818d246d1c8e34985f90c021a7c2b5805300a2015c53384f7091a28ec39189eaaab7098411654cb8492532aaacc6b10aee0bea970c73b25c64b82aabce3b1d220ea473e55559db23b8c2698e00aaa7096411d555184d20d22aa7c105013a48daaa2c5690ad654ee04380850ba91c8e2a18722a7a30dfc3a94f9d86fa1aee35d87389ba3061c0c18032923b1afc9e84111815204440ca490f8a7e315a02dc04b00b63dc22d1c3250b43189c8d3412182c2139409f405b8b46013c7d3805b23023e8a02dcdd11ed2013c7d385a109ca3ea426485a3009a3e2c25d805b121e24742b883251f0a15dc17b8fb30dde3e5202dc4bb0992001c02c805b05e604843d6884f09f537462d186b9240d28761de83e4923b002c02c805b09f60f64407884a8b43168c0268f8b009e3e9c8ef8fb3123a3ea450e8087011204fc01681030b4208ea50ec91d1f52013c7d3804d1f16477c7d98a1d2a8a04fa50ec5a3009e3e9c017802d020610342d0cf69009e3e9c0268f8b0b421a1c35c91810d6e54ec7d18f85097615dc50e491d809e3e9c0268f8b23be3ecc2d18161027e040c35c91810de21adc7b48fa31f2a0c947c282f70aee24722d1c04d1f16013c7d38dd11b9e3e740b084e5085604fc01794e10b461032aa1c44f09113e76aa18f83009a3e2c0278fa72a7e01347c5804f1f4e37446e78f9d005e00b4086823b2a9a02242064f9d82ba01347c5804f1f4e37446e7813f027655340e9820b1f3a08ec12c825b1f220e8c7ca554b8c920b5aaa1c04f1f4e37446e7954b2a9a550c0278fa7009a54fc7c5554d89d213ac352554b809a3e2caa5804f1f4e082ca9f823aaa97096412d95499f220ea47ca55478f7e1e9408e5543809a3e2c0278fa723be550caa2c15f0e05550e09f91df005a1c0caa0c25b047554fe2cf85a30df5481e0ad9206aa7b096413385a8aa7708b419282630b4d54e634b868f234e0ef49ba536b8b564dac2d255378c4a0f742c755358c5a0a9aa99c0f308cd54c636f86eb0d494a160c4852f250954be029805103cd54a60c992432a5154b613e8366aa5711242948522aa53064c13e8368a4871a8c921427d8c1209ec13e88acaa4f05bc254851aa6fb129c2a0937caa4b1b1c91255238892147aa90c02d0459547e35a940aaa3b)))) (q (q (ReplayFast.packedGroup 6 0x4da2a72c56b29c951b62b4946ca8b3055ca2c531f8e2e4c7a991c057264548563639214ad330ddcb4c567b884e59eab3bc4192ced57be06f95eea73f1aac9cf56578c22595aafcc1012bf15a5e0a481eaad2b243c63054698bc251a28eac6af23a922ce2f888b2acc3192cb3055258c665492b41c4192d0556e60a895b8ab9f0374ae7568581c202c2ae8c0dd2ba1575e21495d6ab770534add55c981ba5722b32c1492af91ee606b87b8a9cf0934a7353b586da4ed2a37c43128dd080e2b382028f13159c3c443bb8aca0eea235c62508d559760b09684845b098c116564986f65972b06c44b2c91576613095d8aba710c4ae955dd84ba5832a15c42f2bb93e76121942a8c47188c7ce455f8be2157aa63c165298d533621694cc915318ec45449d58c3627527bcc0e91ef122660a388988b2b1b0c2ca48898e1e2222299c7630a65016e024805a943b10a450e4e7981d639e2a86c42f2ad5530e36a94c2a75b1afc9d6537388524dca348c5f30d214ca61029328a40310a49005215871e543490a56618daa4daa8c2c563230a4952054c113015206529e8c2cd11414aae16692bb292d4a9e175966494274904953818106cd1d5e9bc9524824b18340928d1d0c1e184c3088d19192e347c235c5391f3904960928c4b0bae1834b488d1f0c2a18645098d19192e2e0c235926f1a420b148bf8be488d71d6c3ab4187817e15a4224919d08d6182c0c1818707ba4aaa450c38329fe56fa3abc6cf0d7b171c98141258bae18342ef81252cc22e0c1bb8a131a3e1af439987571a4222845f24a1386ee285c50986150c323464b4c8c96824b5a5c09293d11706598616e85c92d2a3482a9bc37d0e6d4f4650b8a1306ee5244b4c8d1f0c2a3462092d6970706177c29c8d1f024a0ddc5c182dd0d5a0d3c2e5d2a311761c7a2e4c6cf2cc10496b4b85391a3e185468c816f162e177c50b8a132d322e0c16e86ad024a1a1c38f9695115e34848dd864727a20d3a092d699017e18342ef8125042208a415485c903df07bc0f6808a8b930b740df8117240e0c040f087dd06fe0f7e8dd834e855317241ef4125817e163c2c4888b2a6e0aa42e5827904ea00cc16a8125250d5a6635f822b111654dc13c827500660bac0938322ad2f325c30c86171a3e34641be876123894fd6224852f0a450de61bc93f4ad2b0e142eb860d0bbe0d3cb4687f50d861f6468d8879045e0af4b4482c51a3e1d849755693ac061692b48c7612a3d1fe63fc8354ad1f46dc3a2568d8bae177ca3356898c820e2c1379299115e5a24b45c66f0e3d5a261c5864104de4a6445789571a32489446091952b7e0d3c5c186750e3a184468e96878b8e2472958c26525615a16273813e8fcf22743f3832cac730f84b1c83e4ad07133423983f28b531b642d45681809605343c2547781de4c960679477264959fe36885a4acfb140c27754578862515a116c583045959ee12a81590f0959e63108666acef133427f5675807a20343c2800b07a959ce077935aace34b0cb1d566f804a0f82b36c5ef0bfe0a82b35c6d309ed59a60b3816b0391029e05480a70c15599e22b9602accb0ba401956638c92111430f860aacc31d6c93d53998e2e4e62b2fc2e905d64962b2ec539291d596e9d891e52cb306140c09236917f03bc45f5657859a196a299c6b50a6559565968b110a7a2cdab29c637057d19de33c86770bd959462b186310efd1aee31186baac9f23243a1564d8446083a9d4d3a908d1592e45b886f0b0153be30794eea66f03b499b56498172591e13c80aaac8b09bc4505643839e148aaf2c41d077211ccaf35485828e5212af1d5e308e65792b20c3e12c060efc241563f8f5a213c280428785360a1ab1ed2c32bfd55a6ab485b8a90f1024aea840c8227044ca43563b811e035c05856398c4a1622b1bc3b92bf558d623995faac6700f420e9280ac6310ac045562f81ce5852ae7c0952b9d58b601b80e70292012cb15c7812c534b0cacd56278dca1bc4083562588ae57fab11d1fb016158863df81eaac3f4a0442584feac3b207c035561b902a0fe2b0cc4570161585e9df9442ac2b4a04b09c7c303d5584637486dd29c13a4e04880e31d26571ab07c43328e90a7e14f85f705510a1e143860aab87122c1fb547582d6570a27ec4fd28ea211ab06c59f0475551eaa381eaac1710c41f25609885a1032b03c5a10459581604780aeac070ef421483e0ac0310bc28655c781c6571aaffc091016157a60a795e8abfb1b5cae055e5905e20b440292c32bca57ee20b83f2abf3052472f8130abef05acafac0ed03f557ce12d8348abe3035c22d95ef88f21ee2af6c1cb280957ae04780d7018549a63ad9268abd303ec8fe55e789ae0fca8eec26323b91e863d092b310661ef424d806703d5579600880b0a937013ca4d431584120bc2182c315060a1a92af1c41708e6126aa40d2c3290157861df83e2abbf227443a8598abbb11841f055db8da61b4420655d9860a08b218bc12b060e0c5c35255d7877a468420495d58c9a169aa3cc14f28f1574e2c183e2aba311e4061547b886251eaae7c47501851e1e01c8786ab9b00e40a984230f0d572e0ed935aab93023cae3c45b016155b6310956cab8b0584a0255c3807e03c404555c18c9e1d4aadfc383113545fe3638389066e45fc912549186f25242adec3c107cd) (ReplayFast.packedGroup 6 0x17b45a7877b0efa4994a16816f08f2146ab98c535058a5cc2911c56324455aa63b18d9683071d8c0c1859b0eba5ce45d496a919995b162278522950b00bc0188a848fc720ec3f156a9954a2aa41c182cd0c6e4f44adf833f06821fd48dd87d90ffa50b41d880dd2433125cb0a41838eba0b340c1854f0a5a14dc6b7875d199a166c90c973890d71abc309886b238548661bb861308761c3c13786372e7a184c21d84a70ac21abc1e992a124321dfc41c816f10424b66262940d022e02b40df41838ec6060a950c6af0ac210ec309886f110619548e141838eba166cb9c82cd199a5cec6b783770d722aac553838303060cd4a7996a908aa114c953803304420c720c1c637030624742df8d95184e4b643f54183999a363cb62940f0c6e09bc6138a871b2a1b449508d550a0612bc8fc84f102fe060c09d52a184de18dc5438d9505c61abc2b086130e1e129436692a12a0e193421c8d00ad8b0e6487552a18ac218dc38782e325421b346ca87e7113e1b4411788952d8a169ab9dc43b06ee184c387826f0c6e5cecb9ecd8f123a16b42df865b1b2a5944448573b8e1e158435783d32432129c0b78b4f03e207140e180ad022e503499c84c4ae731d8c64357378546111ca3d5735874a4182b99c38304de0d4ab98c377017e53249364827904e5032b97c85d0a91201e25e883b100d5cb60bf8520ae57158c31d8882ae5312bc35257278a3217ac1a9572587ca1192b24c6292c9141de1d49076ae4705fca9547f98ff25bf2870c38321c1488e364889e8b2f0af49118596a78f1f6443282bd0cb608bc9e354ff8a6a02fca55527584de0b34a7f834ea4cb14d4b5e41918b5a24720c6d52b24ca06440c69274ad630ba4b5857218c961b542d3571f820a04aab8ec42f07c15bd6b4c96f4ac3f054cb0f571b887e146290cc43b24315ac613a96b0ae3317d430482a6adeb15a431393ad2dea5c4ab8bc043007e0a7ab8ac489086e220a2c4d4c52e221622b89d3ad123a5c4621883e0ae1f184c3078cc0ae1b1114234570b822606529f8c6bf27e15c261c383b0ae0f10e422e5219a4325bf2b82c19f054d166e3b3859aae070884153459b8eba166ab80c535017e07229c9c36b27255bde21f851a84fb09f49218366ad97148429186a30c120d9a8e5c3690bfe18243a988298d2a149a2cdd6cb0ec6365c1b896f70a96153c29685351ade3334309859b02de068c0d3817d10522ea435c9703235d20a6666816f2dfa215c432861304ee20a410896f91b1e189c35b82a5058a333430996730c6e196c2d6848f234e3404b01848490531accb7e885b1006215441b84a7054e0a7c31382c51b1e0f4cb7c91cb0989166e6b784a7199a4c4413b871706ce1a3c16c86970d421a8c17382ef1752309c35983370b36045c0dc920702560c5c27880850e02355436688290422520c17f85bf0fba36542b187c69053503c14f459b84ee0d9c17794d70876129c5558aa7037e02b405d80b7006609dc1b382e71752309c19b86b305b21a3ca6b8d970c262aac16688291b1e189cb80859b1b2a480e2b186cb04661f9a414c3d308ba480c41457018c4e163ca3f82a10b9e503c94356f78ec65bdcb805703842208ac6c796f98d5e0f4cb7c96fd894e5bf2b80c3710ec609dc38b83670d2e1a8435182e705de2ea461383372e020c5c8885701838607c45a756ff8da613c2996c86f104a4cb2b7ec43b0a3121ae435865aadf71f1c43456f9aa061602b7bc17d169d5bd61df860aade717bc2fe8462ade30efc1f356ef885e0f92b76c6370cb55bae2df96e98da2169a112c22500655b9e1df83e0adcb01ac419849aadc70844b70c6b70b7e4decb6fc5890b1a10a41de862507c155a62129568ad971d743b196caadbb059c09556db80ae101401956d98bfa149ab6bc86711214d7e2ff86030c124d7aa9cc4a70a31166e35186972a72160cb6a859b07861f6ab6ad36b0bfa0f221e3c3c709715b4e1c38ad8ada30e1c56b56cf88ca11a40229240ad9b1c34253889cad970e1c61356c9871254929b3d2c7095214fc9b388c0a5e3188433447eb84de0b8c119832d057a1f643f549fd8c8a199c97889fca9f31a1ca7c539184ea4e4209ec15f02795b1eb63838507022fbab63cc5507122ebab62c5ad0cb55b0e31e82cd150d5b060638484aa5b064ca9640a3a696034c0518366ad7f040c09e56bd817e07c40e256bb8d8e45f48dd92250bca4a4a2bdc6150d5215ea922c6a305d6491429356b98a5a5adab2bc6372cad5adeb5a8dd10a42148c25b845500655ad625a84530a3d48b6224922cad6709dc173888b044209dc937888b0c5a097c16b804300de284cb2d56b18442083ab57c39f07325ab60be96ab85ce4ec2b54d6a90d46147ab54c5230a3e1a3425a831d04423742b53c6212d4b09dc1504a8784662a1cb4d529784de255c94b9292ad471c7445791bb070a1b1c94985e52d3d0f7e45785e507bd4a261669288ad4318f42d79656a74b14b49d25535895e4992a30c62d2a6a5184152569fa6f24892950c6cb04664a84b4d569da92a4a5c44d569b8b5e4722aefc5632bbd522e217948aa83315aca0c53e58e2e4f928c2c70b230902a630280a88eaf18443ab47a181ce1e82af1c0e32bc513f60a984fc8f2b090c3ca431782ca0c5a391c0730e45000e0278002a3fb053c8fe53698d2e)) (q (ReplayFast.packedGroup 6 0x18e48c2579fa6921d02bcec6970ea55a4e3229692910f158c31e8233110d48fe91f9182ad2716f4b4991a6a2db3fd48b684bb22bd5e6e31485390e721a3ca765799a4764ec2bcbc2330b315e562a0873eaf27192433345e98e1617a2b51d68d2d455dd638791952ee94e3e29f938eaf231904912555faabe2c92a85c6330c225a7aa7ad4f5115d51a68db92088bd317a4342889f2546230ca8545e98bd251a2161c0c105855e3eb6688c0af1b0e0c1c58c72af1707940f080a1019d5e262e5889aaf0f2cfc597854116115e168a1913d09763fa2bc1c4312ad55e0627884ef0962102abbfd08d22560ea488553c983124f22bbec4490a5e471abbdc6d70e9d52660419498aeef0db49425179831245e28e5c3950326472abbad77911395dae36b9262aeb3129484a53f582fe4fd2b9dc61f2e195c9e2228466acb70ddc17382772cb6222c1108a12ae270f4c63543dba75a5c4c1ed9504addb03ec0a3973aa67b4cf409856d382d607eab5ec64b0b495ace16696ec8b1f10bc1f44589808a010c2c74225844a16229d2c39505f94c7e1ca92a8a50716b49fe51d5894e475204cc767013135261e98d48a48b1124234523b82fa0e7a17ec17d2791060e0f5804d2505046e071958c813302643ae818305fa321408d8ba70d5646ce38f9131915e22268dd95be8237060c04c875d05fa222408d50958e120e041719094a0e346ecbbc4889990a1aac38f88af2376309435c871515422a8c444838102de151c6a986d3095e149c3d0c2730ee31804352454785c61aacbac42fd82361d7404c8aa115464e9208dc09903061d743558547174e1c7c45791bb05fa060c355875d0132151c5d3871f116a046c66587df184a517410882772475151e04c875d0236060c6b68547190a0e0c355871f115e2d348dd88511996129cb93816f10c1151e3ae80990236332c1b696b28237060c3ae80990d56186438e88af2376151c5d3811b05fb56fc642411b830602643ae8d6d0d56186438e88af10a25bf40b7811b06fe462a08dc18301321d742a38ba71ada1aac30c871d115e2144b7e88bb100622d43ef88b7104a10ec2538709184a46cc16d833728ba4f2c1d682fd0422364c072811b2dc207ac6c687bf07a64b0cacd845c8a8f02643ae81830d5635b430c871d115e2144b7e816f2d5632148dd92fd18490d4e36986b905ce4c7c9a8427385d2491204cd6d303061c2430886ab0e3a22dc45791bb01325ddc296817f0a4610dc1c1826f0a8d0266b69838303061844b6986ab0e3a22dc3ec88bb100609cc3b888af237617ac1a980990bc617ac16682bf0762036423887a10185218629a83772d791dc6b6981830d56184438e88af116e1c2413791bb0a8f5de431b888284e75b4c1c1875d2da6060c35586110e3a22bc8dd913110a241c445a8837116e209438497790a8e5dd44b3896b18122d64253918302e605c416e889f069e09cc247976b18361adc3b885492ef6133c61084bd0b7e0f2c2d0477190be21843b88793079a117424c80aeaed7129c35586110e3a22ec40188b5106e22dc41283d32ed6117425e913307615dd635586110e3a44debba88ae8a8f5b4c0c1875d2eee07c41bb96af0a8d44d695386a4a267055cabe51318bd610ec9498c08a0e32224b7e8c088a8f115c35586110e3a22bc42888b70e1244d4838854b226e44cc0ab8499091e07ac3de87c110ba4b442a485472cee129426796fd226245ec1a6960305c64a849d68c1aaef71aac3849223894a488abbcc5e90d020d3abacc4a52eb15dde0c1875d2da61aac308871d115e2b64bbad1bb25f9514628186d328a15dce2d69772aebf133c44f56d3ada65d7c3ae94c0ada75b4cbaf5773866a1c02b9ad73521b15b4e3ae96d2aee31094b0a576f8a16140c09f56d386fe4aa4b69535185ce4d42bb6c4250f095d7e3ae975f2eda31a40c186ab0c221c7445d88030a5a2ef41cc82cd226a0eb41bb833716cd5db6baf81830d56184438e88bb10061d74ba68c0904ee0b341d6833717265abc9f5576b90de1aac32c91c2aed3109424d576784225172bafc1830d56184438e88b70fb20b3431b976510ca595c21288b5106e129cb9888bb10065d7aa50c0dd093652844155765809a0124160575f875a5d7c1d85763ad5e4e4a96cc3d325b15d8634786970e015d7e12a80e702aa5852baec53d0e7d5d6e32188828efb510c0aa877caeb31b348bd5757866e0bf22d5c05500ae16aabaac60905455d4e0a7957caea305fc575574f916a1c7ab8dc4a72e355d361b89740ae970624b555735ae6a43aa964d2c909354e961b893a4ae93468424157479756123c5d6574586da4e92b59d4ff2d65162e313858aae8714b40c491f8ae8314b40c496caae7f030c966d2cd03d55cf63de81eaac47024406f9622ae775074097573981fa0472aa3c0fd029e551ab98c039007a1312a04c64b0daa530c2d3837f28115aa62a4885d10551e2e16c836883071d9c0c1477d884a4efa2cdc26705ad060e3c5859b0eba5ce43b1877d17525aa40c18aa515525154680863507064f44adf833f06821fd48dd87d90ffa50b41d880d903d61f0424987848f171d7416696a88efb1d74b5481830ec61df46b7844928a51df63ae96a903061d8cb988aab154e166cb9c83772d32363c2b0860f094e5154680843f0c6a1c3c1c1826f0f16) (q (ReplayFast.packedGroup 6 0x61b61c2969eb0d70f4c9279377273d61a6424924eb0cf45f492f4b13962a14fc589586587d6618e3248482a6ff21449bf5861a36e5a3a8c8c3912321617e0b793eeb0bb100424145258a5a06242929350a32309bc8c8585b871221faa23c385288d42f63bc87429f2f438c7cb82af217961661c49857a4aa14caa23c7430e821794a23585584de5d6a93dc75f24f5614e25383d30989507607d8147283954662a0926a904f0f4c41393f28fdb1f3c3f6521fa43e12f29c7c6c5271d50b63198742a77f129ca8c47d384de0b344ab87d3057d487e0f898288b670b3431b87090c1e15841c1826f12ae22dc45788bb0fb2219444191bb1006487ca1696b32e660eb41d8824901ba11c42d9944302aa4efa96cc4a725b14dae201936ab0a361443a956a38d8e5a8ac28c17f2db1613e0c996aab08f18b4c23584d82de4832c25c6110e494836b7e920d249d611ea7f965ab03314d405f98138c5a6062b85c385244a1de49fb568f8c7e150439e488f8a7e5a3c44756f1887e611a9b6c3950e9d4cd645b88652cad338e39d80989903171c3354c7d8c8e310263ac6b526d931b68c1950327e52ba632784828a6714cc5744c6389063166215840c989f1b4c380467b8c3219ec33792e72515310630d8ce294bf188452f4c33814e5c2a5dbc10b01420652299cc4f18fa31b45db853318652ede6368c7d176e316422b8763266a318c21d981318ea0f4cc258c810a7e4d9c8b0862f0c7e4684b7884831881612e63e8c6d0ec61ad45db8c590d9e60d48cf8c410a7a4582c09cc7d18da1d8cc0958478c7e4d9ac1ec63326cd4cd6636933518f94c9e30e87610d6a4c9ac1ac6cf0eaa46e263fc44108861dca63ecc7f18fa31b2c18c17f28c931f6c23983d308e3204c188c7d0d9e4704620848f306a30cac24c4d722cd60c6c189847976e31643628c4f308e4e3c6315847989e5c8c619924f115e45f45db8c590d8a5e82c22c38b24d5610e16d86b311392ede6368bb703e260fac20c2cd07611c6e3a1871b118160fe3b3983ab07305ac045842b09092ede5db85370ec660ce2818552976f31fcc1c8c810716313c3559839190231f4c198757176d60f604c8c4eb077140c2ad583998fa31b4c1c8c330eba1b5c8dc848f188160e636b9834b06f0cdc9555835989e1cec04c94ff0e9560cec19863718f960ce32098318b923202ac8c6cf0ea5552e1219590917f03bc45f954b01a105060a0813b0da65382c17c42f008a014407792b0b05b44147ed84bb21f5447e1d3911eb057470c1e98826b05313e42ad540ba8161a3ca015179914a14c48bc5799825606fa3b9c7730f7605d2a01d79928054826254853d2411609e2bd884912ad609643287f4b04714f433658218876220ac0fc4a921295e6e1be979aae5b14b4b9657f58d8a5fd29f9c6af27e5603630f9726a3871abc8e1570f8c225c3a28fc7590a3d576610495d8914b14c41ba818906ce1a3cc0688a4b03b014424254d1809a5342bf2c14f0f0d5f8e17197e325f9147e295851f0e625f9434385fd0e95147e2f785f50e961a5428f53358a6e05fc99a581b8c5654dab5ec6d52d79606623484652956111cb05927eb02f0e5c3a75815a6525b7ac09c53726c54ce699c845cb023013c02584deb01f129c2528d3aa38f49e42fe8531238d60362fa8738b017538409d58098ebe5422a0dc1472835601e0bf81dea83703eca0d580584de0d3abfdc6d92ff5600e29b8736b00309d490243e3877a0f8a9fdd19510a64feaabfc649090d4f9e32493e6a9fb0534abf4333809a012c19954f7923a53f4a7b53fba7f6146abffc70f0c8209bc4415349a6921d12a34d7f70a8251a2bfec62b06f11fde95188c90fee1dec254853f0e8a178c28d57fb880e13dabfcc45b2c455fde31f85410e894cd629085230d1a4cd2bfac63f0a861d12a1dc44f233259cca1d56a385c60e3cb5146658bea17f4332428f84fe0a3c30557f3820a5b72403c56107a6201abd9c52d2f795916320964485cb159c17287c6aa1f09dca87415b82b604fa35fd7b324f1089635f8224afe35a34b4f57ef894e1762bf4c26f0bc135c66b883d3196d5f96bf28730a8970084bf44829889e20a48dc47ef8c4219922f0c7ef069d1766a2585d90bc25a7abf6c1b9053d0d961b285ff2ed55fae308871cafd301c409553958c524e529e0c5612782255abf3c4010791505ea0b88b4a6eb469cb019374afcb1a3428f57e384661fcc3f4832c9a6b129c2528d34afc34c343bc9234afbf057c09f57dd8c661d5abe8c26f2fa155d6aba8356af530dd4bd457db83224722a25c709113a227c46088b528955f668db92c6afaf18cc96357d585ba0c02a33c3910c8209bca33548f86f6523abe9d7a50bfa471abe8c64308721dfabadc43f2eb55f3e2ff82a4aa4714bca9157cd916a20dc260544ba8961c72be5ce7903c55f2631082a4af8f14fc59257c58c1e220abe1ccbb19e2123c6bf57b1af622dc2be0c18927615efe3258d78af7b05fc8fc57bb81b207aa8c7c385231d5ee68e385fd24f15ede2989490af6b5dec93c835b2f6717f48c357b19732123c5be57af832647e22c4c6d70d4908962c48224af5b0c2435257ab8a3e06a429357a9831214c4b6545258c121492bd3c04300820c8abd2c6d70ea55afe0ad96beaf47101c36c864d26d55e861c59790a30b) (ReplayFast.packedGroup 6 0x15a42b5935508261be42b7823b1ca239f4ac380e91dce39b46f481533101633e6f495811c3562de30186a1316d4a4637a86f9319e1a4c2fc86010d3e15ac029805100ae2a5c24384f314064a4452758cf8dea15ac2b782690476633c73658d19cc2116c6d458cfb19e21dc37a86f931a203d42ad58d18ad6174413491f131a2634e696823317dd634637a86f90ad215b4b059570b19f1bd4c66c5f90be219a29f5c1d523a121de9f585ad07320e7c301856b310621da9f5d8cf0dea180c9f594c11d854bce37a82690d2615a42b5868b26aa4bccc6658cf8ad616b443bcb9d1afa21dc60958cd8bf217c433386f50cd1632e6d8845b1d35632630085f108ce370476898c92ae355c46f458c988b63282c63c6030be20a8ac62c0b7054d630e2f886030541630630185f1294962fe2b5856d09ca1032c5ec0f5315962ee71f85771cc1554e2b5856f2aa562e695d8956b16f59641b358b58bf217c433158b38bf217c433358a5837a6292236c26314d210cc23658a18ade15b4c5058b185ba0beac57c2dd0f8d4c8603e80750d261a7c35086990d1606bc0ce9320b15b074c0fd58ab84321da2c54c6930d3e1a8434c868b03a6073c99058a78ad215ac04180810ba962960d895608fdb0264699434386861fb47ce58a38132349ac50cdd12519627e0ce83669ce7196473e4e299ce638a273bce771dd9627671c86591c45626e04c8d30b13339342bb8ecab09318042b485f10ada11a41f3562b9c5e36d470780df029e58aac0ed4f3016e48da67cc10b19f15ebe21985d4ad971da4ab2c0992ac9590604c8768aa13184492454178d8651a2982c38b059a43c28b2d10b22a20e9c8464fab859a442a4d6c38b255526962189640930b505c38e48e386220d223afc5d10ba6022a28fc75f1326015c02885030ec6261424289792196150c29e89ad0a3e262a3afc9930a06014402b848512f226944c2875f131614f447190ca92ff3eac23a916491c7264c3ae897f271e26b23afc75f13265c8c471499d87e2459a4bad849204124e602b981c8ebf1d7c4ce897500ae014424796ca8ebf264c98289ad0ebe24e2982c05100ae264c98289792a12150c2818984aa13014402b930512f21d9c865d16908ea3ec249cc05100ae4c144bc80550daa5424299898512720fc411990caacd7015c02984af2cd55d4636b84af26855b2e2428978aa5f01d4038850caa57192402b8051088a121a9ecc77712ad1b5632586d50b55477632485f50cc5338e215848295471704b3f4a6980864772414c42b0242139401784088e9f096c902472f9a7e14fc6ad46bf8d8e0e248df452b8d7e1d3c414872f154614ac6a885431afe2d2c67e819330a114ae1ba81892d9614ac5348a6b04f92a8e6cb8aa3154245e2397c4af2e862cec0c997af14d229ac6bf86d30e5d20a63a7882919c65d0c59d534380a6015c27b527393f227dc0194ce390522cec41486bf0e9e06245a698511652150c58648fb8456484a414c74f0d7e20a455181931542626a414c74f032620a4a97952924e629a2414c74f06fe20a4457917d11f65ebc671925f17f1338e362979091f71d3c29688fb11821ddc41448fba4be303a414c193105121d69a180c290531c7cb5593d88e9f31bc29686bf190a1d3c621854315d65ecc62d474faea25b1235fc74f11f60e54637874f11f60e5439d98990e9e23ec1ca851f1906338ca9588290d7e316a414c74f11f60e549c38533177230d430c8829188608cc89a88750eee1c946284ce382fe23ea414c74f11f60e54c4e8c5119c605fc414589d8e9e23ec1ca8c6eb02b1adc2df981491f72bac47d88f90312626e1b8827cb0a314b4b62472f84fa490c39787708e9f1d3cc28927316756146575874f8e9e1b3cc285899813231423a7d1cb0e761a543a78c5130fb026463751cb8326472c34b86a330f95cfe047973eb12f11e43dc5895874e44e29e9c10327a558c602b9630b12708cc89a8875232a4bf2c48c62b0e71623e0c4918a900f1abc40357a5a30e17f4bd24e6f83b2567a2f2ce6f22690b0689d8fe70976450215dc2c10bca0aeaa12c2db0d660cdc3f34ee98c7a3ba2863c641218d4fee315837304ee509439c47f78a7e12a43fb93fb06ae23042f287448bc30b7435685e0a26b1b2431d44558d721c543008455226962360d783228ee31c543b885268f431ae438a84af0dae1e848c357e3894a1b142f444b58d2a1d2a112c4b5096e17d411253818d965f8a246c4a727010b0e161848cb1171144064848caf8b1584be2561f81c6587a838c70f0e3a22dc457907130a9619e2b0861510b2255a340c67f0ce219e4340917ab04b56fcc1296b2a32f619c45750c7a18e622c33a9196b117489433790c6b1130e3ca9253978c2e4e5aa23c61d06f1216e3bd88c710b64a8ca234ee9871a4bf41198ee90579621e35c9329240a096c18e521d85da09ec1b4463b8c764872bf8c3872555027604e8032ae531c54b9443df870a5a34bf883df0e39621635c804300820c82c41c17d26a1089622a84490449605636a864b2d7a60542d35881809a552ac3fc64724fd61f6b6c8752b0f71a0c28d587982fa2c82be8c70f2fa161de2f78482a8931854a248956b0eb118c0de8466b0d361a48e147d38c6e16cc02487d2b0e743ec2bb909eb0e3096416b5337839a4cdac37c0990e95))))) (q (q (q (ReplayFast.packedGroup 6 0x3b22a1cce851cea0e9c71792c59d3606d476551d38cb21bd47674e859da209940af8e61009a00e437a8e851d9e0d2437b82491d92054c3c086a10d16039c0718e2f1b6a0a348e94edd8ea60e2c08d4e8784923a1c7674ec3899215ac2b684d109ae3b2462c8ec69d83013412487809d0f1bd4768400f801e02ba742c5690ad6104c7428b591d9d3a162098edd08363976c5f8ec698431a84345828b063e565a5acc2670cc2175254bc14f023925b60bd923690ef180c2f898c4831f3b04742411b831e0e1c08d418f92d225b408d837f0c061a84a608369031e2b6208dc11b1d66046c761886d86e20e6208dc56b10ee30842b48c1b10da16b410c8c270c2a255c45b886502360b143308a971849046e30185f10ad221dc60d8219184e21b42d68b5912ae22dc437857b04220a8c08d98a496b321b443b8e5d0b5a15ac610856918361aa4c13821131860b143308c25129f18c4a2f486d90da21dc4b4896d316e0e6474b486d90ee15ac6108569183621b42d78c250bf217c44a7828b0ccd253e43b8e8716b215ac6108569183621b42d78c250ec2309c43b856b184215a460d85af184a1a4c08d868b0e0213e44ab88b5106e22dc43785f90c0217c433382c531725434c3a8bd1129e2fba743c87710da1a4c08d868b0e02543408d86a10d160c842b48c1b03766262436c87710da397610c8c2690db21dc2b48c1b1d5e255c45b886f0af6084472e85691836046c350868b2ace21b45ac4e5d83763bb272dc0410ade15b40508105006536260ee811499bf15ac2b7825d04752e8e0dc931a952f18c432d4a958d426214345981c90ef2a541cc8e970ad615bc11f8a9507323974119811b1d0e0cdc5d1887706f6365243bc56b0ade08fc54a83991cba15a41198d89252e21da54ac6a1276215ac2b7823f152a39741ad8e5a952b15ac54b8233152a596243bc2330a65048e365863d071a1faa08dc8770236048c349868b2a1a1bea091c12310ee046c349869f0ad2543450e87672aca3b9476d92c509da3bcc266847319bd4b162fc86010905392604380890691048e091811b1c92021c04483490ad215b4b2483e68247048c6c15291ab1e38c2724d56b0235048e08d950d10ee4c5c08d8569143a048a455c42508463b92091c1230ad635f2091c769145e21dca1c8e49115610640278653145e21dc0918ec5023617e430086a10ad217c42b6868b0cce0994ab5808706920f9c22b84692522474cac7529182ae039c53892c49157552c29d85f90be221dc3b4811b0cce099451786532ad6021c1a4954b0832013c0918ec507961a842b4868b08ae22acac781b5311922ae45580e714e24a42b1fc5690ada14bc1f3558f9c42164c71c554b823615a42b6954b2b0f115c1f3554b8a5e32f2724c7690ca6046c2b4856d07ce3b5c297811b0ada15a41f38ed708c236dc07184570246392401d8a2f1cc6013443b8edb084e3b141e58d2125231aac6bb8d5f0942255c253882f116a1e1441b81530989379e6f38ef88247046ca86954b0236048c2b486010ada514c1f341238432556c108811b07961da41a381231b06393e30a86a91c2f592c4ab41238ad20984aad830f023628bc43b856b15123624b6584291c2e3aba08dc11b02460c3caad41239c9e15a40918d27013235da76ec421084e3b22471c16511c528be2b5856f2a81048e0918e4f0ece393c34f811b145e4a443008e452f5614ecc4c4e458c0217c4c3a411b8236561408d958f145e15a4c6b81b9313235da08dcedd145e046cc6485691a4e391474d411b9dba28bc43b86010be215ac8e7955b05e662d4146959308ce046c6968bef194208ccc68411b8c0217c423398d3023658fc6ee411bab0e58fc7308ec9009a09240a9811aac7f62ac1e9963eb1a736d46dc84bb1b3d62d62fc85f110ee199c09158ab8ad26324693563fb1923282ac7c1230ece393aaa5c877262d3b7637b8e4f824621dcc5a4de79cda164c76e4a2f90ee3be437b88771d9e15ac2b78ee51bce08ec5178e6b010e6354471963e9bcf180c2f8826104ca0a8443b8ee51d9e180c2f8826504c20a8c43b8e4f036e379a727c87704b639ac2b5958e945f21dc7678ee5083e00f42b5856f047639ac02698ab31aa634c1a488e305e60c3c6f38e4f02a612ecaa58a2f01aa022ac69c8770ad60594b1f58ab8ad62a5ab65c5f10c0608dc2fc808b05aa59e2b1fcde72b1f12ecc6952918ec2048a54bc96d04662a5a70bd58f1cb5048e70b955b05e60c4c43b92911d9e379c77c86f71dca107c0a984bb2c7e048a948ce170432556c18796cb1d65385e9488e172aca62aa70bce1731ab21dc7574e17a52221dcc6a872d035206ec3b486f72aca3b3c7728e172b02379ac6ad29110ee08643b495651dd955beab78dd2a6ab3be476885771ca14a46948856b0ade099411d88770ad23be47688e511cda15dc6c4823318354a4643b85691df23b447288e7d0aee0b346c6418f8316063c91b487784d21be437a8877252255141a4935531aa0c4cc6b86a10d1606e48e9855cb1af180c2f882a6b1ab1a2c37a85f126aa1ccc13492912a8a15a4ab198a7250e1be42d686a123b20844ab88d27304e34cac64cea31d3612ec6ec535584d24a44aa283492ac6629c94386f50df20c449aa829131914d569489563314e09a4aa2928706920c4418782f30dea) (ReplayFast.packedGroup 6 0x54347028cf9033a06cc0d78e852ad6021c0448429115603b402880450d2617e434f86030ade15b476581fb006607540e893092af213cc3a98df90472046c7178e691cba3b8c7008ef31d7e3794124832b006e038c0a993409c0b238c7078dcd036a372267cd7830011238e7668e0f001215a42b68dc52c16238a5acc5690ad62d62471ce391d82387c127803b0ad615bc2128cf92a1a38cc4718e231d9203a470287cd2d0237b4aa08e211f3a39ce17992069c0b0ac470287911c6a15a42b6958907ce369422b80912d09238e2b688e301c636942b495891c69238e7608e1f2aa638840778cf92a1a38cc1588e39084a093c01d8051008a180c350856f0ada39cc6d2809b006603e40818ded029a534419583291c5a389413288e305ae0d9c3ad83989ce738840268e051c72109470f824f007615a42b680911ce61e04961961907cd39ce70280911c425434719814d1bda39cc22b920705e61e5267cce39084a374c77c8da501c6474c67c815102a63894c178e3299f33b0470f95531c42013471c824f007601142b4856d0f024b0c67c8e052b0e57fa67cd5531c4203bc028856f0ada028467c80331bda03e4a68832b2b9638b28e9cef91d82631a77cc0510ada15bc022809b006603ac34f86a11cf2032c77c896d02293be62fc86010ad604e4ba44ec98d261a2c27c87009d833b2471c85690ada0984aad958505e6374ca868e3302a639d4ac48039084a369407194811d8208e47104e758c0239d276cc26923e13b4618c95729d9f15bc2b6805101363b3a766c0092a1a3b32767c0330d3e1a840e881cd02293b2e028869f0d4207ec76581d102293b360049783262d3a16b1f928c9c1f00242b58e8508de48047074ecb92da07ea744c46f2f0d3a1600485691d0a3a2450e8e3092db05e44b64e8980123a2405f8e729d13396c73986010bf203042438e889d935434763c6930d161c02761c15d31593a1600484171d0a38d4bc180dd0ad215b4ab583e708ae11846d2808f01621e5c419849d0ca65264c4e4e859d0a002275ccee109a637fa74dc4a509893a1630083eb0bf2030424385690ada3a141f38e89818261240ce8603036a1804055963f008a15bc2b685352ad601d40418087264200cc22b86930bf2180c93692a5315a04e43a987b91cba046a742c601036639d69c28e738ad215b41f34e619ce63be272ed2e11b79396e2b48a1c9c8f3bac76b84d71bfd38be08d86930d3e15ac90084f725c1383e23c84751db137ee35494489bf355546fc84cd09a237ea6fcced509ae37f26f5c15d2bd93776029810b0139372e21598be9b6b04c43db8013909e13fa004cecb002600246ee81af1c5e36d40ab8ec90a963b426dac0091bba06bc71781b91b6a068cabe8e0e9b37037cafc4d898d261a7c029805709e5337e02893dc863f040c91b401380263b2a158c0511cb5004e76682b11c5e039c0098e0f063e37e476195f8863f004c350868b0d261a7c3b880091bba010430085f100a6040c91b831f0136119c5d1c2190a750c7e0048ddd02060104029801317450ac600481af1bb90aae9619598802700240d18ddc801300246c48e89022e09441268e751842391a004cd891d1205440048df901f60aac6da82b1023a476400942b19b123a2417b8e47052e3a6a155c0091bf203ec0258d891d12054408b8d9b0bf215a42f880e30026047417982f71c8e308419295731cea398476795930cce086419486591c7a305c611845905620aacc33401381f6012c6c48e8902a200e42b5856d0f461ea43d792810826564c20b8ec7081a1324099832919be3982004cd891d12054401c8e5d00121ea475c8deb1b9601243c087cb063e391c17b811d0026085a04ec56f0ada00fc04e431f9b123a240a88deb1b9600243d481170d421a2c74282f3063e047407e95671c1d3a166c48117184239d42b48325055e39826f5ceb900121ea472e80531b123a240a880390ad2474c73a8deb1c8e010c67c8e0f01fa047417983252ae63a6c7308ecf052e3b046da92c31d0937ae00487a91d7239746c48e8902a200e417b811d000e004c6f551d39b123a2408b8c211c8e56e470781d72ce53ae606a80dd01c6039c6e58db51c5e3a1e04d94d88013476401c8e5d1b123a240a89281001200143e78793022e3b2ca7380af1c8e36d461081b3037a38a272ec4130846105c72e8ec89d0b0384acc4d89822e1a7c350856f0ada28bc73092c51cea3a1471783a71d720abc6e580511d0e474c01f80eb013600cc6c480caa3a73a1c7428a2f1cc24b1473a8245009a552c01c962a9d0f4b1473a8a2f1cc200e402682451d0a38bc1d38eb9055e372c74381db269611bca2c8ec90dee3b42743d1d31da13a1674291d9258652c47438db4a9635664707819d1d954b169628dcb2aca36d40478e8523b252c254bc0fd152d4b16962956585223a6a962c039145e39848ec95651c8e090caa5804d258a3a6cb15956783523b2aab2c0511d0a4b0c021955b051a0bcc6da94812b32051c7078cf91bf1476607180e71b6a38bc743c1b11d353a165178117007239840268e851bf2051c743954b0f02038c6da86a101d2039c73a8e2f04ca0a340d8816923b150e626488989d0b50e475c815f1cc2013401c8e851cea09141578dcb03ba04ec01380cb01aa03b4717814f0f02552e21195930df2)) (q (ReplayFast.packedGroup 6 0x12ec79c854b1e751fae16e9466846f251c38c893d2e2e1884162806d046e19843f5827713411fae49e86410e32010400d804300f60e444a5892b063648144b1833510f21b1c3f58a8e929709bc1c886410e320b74adf94670fea1b0436187d913fa2a3a49ec61d0d6a24f24a3c6410e320df44a3826f242a258a4a3c71919b124fe17b8fda927b1d84399475786fa5c5a38cc7190ca61d5c49e87570e32184448a897d127e11242228989131e25da49fc7570c5a50a249ec077007e010c03d862d04ee0b5c1514757871625c4967893d132e1ab449f875712e21c64bee974d12a524fe38c86110c66006c9258e0724ae5f7449f89472f46256a3abc7190c661d5c4a5493d8e3226d44c1893c932f1c64481890d13071aacbee49718e32184448a897107161c644be924f115e45f445b88650d56184492b92270a661b144c19657091e16b49fe897692e31c643088971122b0e4474247f18eee5faa38cca250082010c38c86b90fe21c6402293ad0c42282c30c8915132e19041c586a92d3e1b1c49b4915941618641c58377046e09b48634719922a286c50586190e3a22bc661871894371ab44864a0b922a390451289b50716011450586150b0e286a505c90d0d5a282c9bc9790941700fc022980d0d862774510969d249215ac322897d245a282a551c64515453ae6310806c9c83010c0228a250c42531475c89c507161aa430a8e4106d650f44b84eb980860114310803f06ee5c642334e8584de431a512c9151449263e3558541277d245648a8cc327ee22bc38cc38b0e3219044c7826f2531263e310806d0ece263a661c621198539a636197a0922b257c48a86ab00ee01ec16b96a31d16266a48ac915008a497c4608777249e161c7348045007e112473ac61f08cd39a64ab89c49cbb08cc35f49159cd239741c48e751d0a2454320917f058a3a2e1b897169d0b0e2436386ab2fde0b6416d94ed11b939d636386ab120e262416d97ee9cd31b1c35586b91cba0e2496789892fde0b641bb97a69cbb1aacb514de585b6379272dc47d0f71390602080432e2e0c6c1628335317138e63b094469c2718cc32d4da78c3a369a708d0fb08b63cf26dbc043008a36da707c3892fb919b629f866c9c0f10ec9b34dfd80964cfa6f2c56125a5378630887209bbf152c3a54dbf835246626dec6ab2eb136e63558611277d36de35b93aa9b6718b41514dad87e248426d5c6af2661369e3b095369b470b74359861926e1368630892569b3f14dcc0d48ef91de150c4724d9dac7611d49644d05aa4204aa1f1c42907c5337e12c8eaa97e7539c3d5c7ab2b712c9e0e0829d038521de8dc9387081d08e623c847522ad035611c80e701aa06ac0dc8e3481ab08e443b819901ce035459348778472039c34f86a1022a21dc593869f0d42045411c80dd10ee06cc6e64b2781ba371206ac239007e035434f86a100a221dc08a896d26b521de01f856f0ada337a27ec009079615dcc5d8e41065237ba11cc0e301ce369411c80dd1b3a07c443b8db70472039c6d2806309fa15446e044fd80120f2c30085f108ce36f46d086930d3e15ac2b68db909e21344b048dbf09fa368c15898d31a0913f626880090ad20404a7e8b2707a62bd211cc4fd10ee36dc6d080e71b4a1a4c2fc86010d3e15ac2b6823909e210ac205848901ce369434985f903aa3b746d942399b7a1a4c2fc86010d421a642b5856d0d1610449918489011210ac0ea82391b7236cc6d484d106562fca27ec0e71b4a369c6de88771b6e36840738da500c60354349869f09fa5b4c27844fd9b3e03ec00483cb0d261a8434c856b0d164c8c21598d31b72134427e48779b4236ac6de84d71b3e03ec00483b908e621da6d5c0e71b4a369e0d78dba9a0f570c44c4a2f80c6018443185b890ef017c031887691c70774065487782621ed440c83f28943105c94040cd88364a02004c0092a1a0024bc1800911c615a42b6958901990c7e72a828d1d89033618f84a1049221dc76380cd145e0c7c1208238945f01940308dd51b523b14aad82f329025882455c0ef2b951286763831f0942556c1878eae90ef0c7c7639585094328bc762431f9d8e002447188ab019a01142b4856d0942341cac495851b72068c709962d1bfa0c7c0dd88769a0f12846d38ed5019a039c77295a51bc200e4a4d8e5a906758f43c044a1801215a42b69587019a039c471800911563b1c7078da71c7238bc0668157066a39746d68d071b561e0403592c3106657fc2508ddf03463842250cde52ad6068c04180890942194c32c82d71c0d37962398de49b5738bc0668157066a341c03588331b5536b66d680089cbb22ac7638da71c5e03340ab80390f0a396e3e08e5a9b5736dc25084750ca619646ce8dab01de52b272dc1eb019938e671780cd02ae0cd400485690ada0f9c23080e72dca341e01c803b006e341c6cf4e2f945e3802707c0090ad2287406680e702ae22ac76d804f1c1e36fc711c0372c29383e00488e31b5b15a42b695888f0f03f43c34da79cb60022683cda72b0a36b2682c6930ad215ac3458d071a0a340c2d786fb0ece342218fc053063d38160ab81491bf93806027804d1cc533e675c8ed691c739d400444f382aa3a2a066c00911c6381427980cd03566122066c0450bf218042b48a1d30923b3c24180cc89e7238c766854f0012) (q (ReplayFast.packedGroup 6 0xe7a764c019316e295a2c4c7130b111a7600c869d05de0bb413b93e686cb05f41ca83649d8344d475fd2392fe922762b086b105b6227275cc1f326013a2e85e97ea9d13192c11d47d387061f4a250c04f094101ee211807a891b1c342464a9586ee2a523fbc6c50fed3a1601d98809c831cecc37488f8d8a223a708c70d30a936de35593be944b1aa45124a0b8c0e282a4fec60f13f925dea86897699b31ab4c584cc38e763a22591c0ed27d52a9e222957695431abcc294a9b8c2e60aa413c617104d2a3e1c69380950f185cb7c4011828e00421b7c6b906dd01de215807691c703bc47140358d9e00d2541c395239529ce25897e694db1ae49d94a578d724e62515c6b929e50c7635c831c944b1c249e04a218d565fba50dc0312da9282e2fb935e8c6318c454349fd8c624a224fbd56b23c5279e386975a93bb186cb4949d18e1a4a824e6c3872d8527161c496ba8153180405449bf803210cc13392bc80874b34ae8401181f60472002c45b2cea1e4405880050022010a4dac3c12c15128607384a092d3116c4b4479f828e03ec26b879f2b0526a63bb919505ba52542ef834e9343465c98643df8d8a0f7a4cdc6b524551ce635a8738932f0dd435d498f9e52116c8404989a306540c8e146eb8c3e192422284630796002492841ff83fe2fca190c6b906411b7e37586df29c11a1626b95f886af129c3638633071e5b34342950711824a8c3a2851106ad20ce2178a1d2c060ef4aed84e52302173c312924d290d206601b88328f3f1e7c40c80c300220fca3c1c03701c61e0a4c1c26106265484a63497d883a00f407381550f0125de0b3842f0a1a1bc437286f92c4e0c5ca6384b12c7125c62a18b2292d3037caff4963883a10948ac495f807200dc782494b85660abc86242ad9f1e3e241568f9a926f24c483f83a320dd24c61d4911e9257036c0708efe924f006434b86a326865f9c0194923967e2b3c1c78ae49237057c44686b90281245e0ec935891f300eca0843238d720bac19148df829a04c2263c48f187d0dbe1b791ae897f131c33984be8eaf1d9c335458b8032022c95882670df901f630d85c728fd01ee0a984d109fe4bbc44c40798032014c97b407789ca0484017840c80db0c9cad440458d564b9ca9c4043807a116c20e9364808317bc2ff82a6803709b415140198036252c03b807b05ae010c00c401b8082006403c8077008a01ec03e93ad00364ae2021c3772e2d006e00d8917008226a494b8968807f22dc39040358eba4db200dc75700822a9c00c8045275a006c4a58a9a80370b34329807700f60b5c3ab8041154e2a0c329807b00fa006c2ea864b0eae010455386cf145661bc536401b8eae258c03d801b240a01045539721151e16bc11990b4803300d42d680190086011401f806d0b162712036c019007e01b44e689bf059a00d403b807b05ae23e402180450eba61ca01ac06d003200d401f89cc806b006401a8757003a274401fc07700f601b416b803f00860114316890d0545007699a94968033007446f80190082279c04c89dc803b01b403b803f008a01ec00e82d71c21007646f801900da0b344fb401992360dfc491807700fa237c47c8019019e00fc00e80452986102c11c845b1e0211cc77e492386fe23e446f801b003a01ec03e847908ea0adca61823b0816432248dc48f00da1d5c54d8619006a5a744cd891780ee01b403d82d71d152436304846691bf237c47cc04100da2a8401a807700f60b5c47c49098352442a47cc0410eae2a9ca4b88af237656fc74589a891bf23e416688de91ff1b3c93148f991be0b14036803f008623fc14f88f9006a01b43ab8a9b120f1ab4bc448ff80da0e1c4af48f986e2266a46fc03500da1d5c03c807700f60b5c46f8a9b11f20d244b18337070e434c1ca93d1134123e63ab88ff11bf00d436788f90c22525c45d8803120e0eb419b88df0c9e498cb4e8936920f193c1bf959091f31b3c01a806d120e22844cd951711f1241e0368035066e257a481c2f720952376367875d237100d646e804112622424481838700f6006c902864f00da249c1668757125600d43679517120e1f4c4a3891b2dd6248a484c9171212006403b80cf00da249c166807b05ae0104498801d00fa24347c89387221a11f42059100921b010404c890c92a70e0cb4e406d929601043ab862100da1d9c539494b8eae1d6c75c494784de3ba23abc07700f60df4b8b893d05ad08e611c8fa108e63e7a39ac5370ec6606a11bc62b0e61010603b807b046e0b5c3ab80408e331ad43b187348b1b183c1c58641251248bc92a4041808208dc03b803f008601ec38c82d7213e163479647198e3208dc1668a9a80831c6411b8a9b059a251c38c8237153601dc0208043008a01ec16b838b1fb6252c49582f7075a36dc4008a8310ca183cc398e12929701dc03d823705ae1c6454d93050e764b3c1cc4947928e163638c823715361cec03b807b05ae1da4166858d008a01047e9894b1fad163638c823715360b3439d876900ee01ec16b8719008a28ac2c689530976054c87a854f0a6a14b482e89d114ae43dc06f84970a7e256e95781ea92a701148799103129714d422d89d08b1b00fc02180450de6152c374858d08ca2a0c4e883d321e9251e38c823715361cec03b8041007e011403d82d70ed20b347848f371456) (ReplayFast.packedGroup 6 0x7ce29b8da6831b07cc0c68a990ece11ac46c84c30afa3bcc169866a8afb0b5433544c391b2142c17f89fb0ece28a42818a47094a13e42d6875f147e55b43238aa485ff18843b387050ebe25020c6ca290a06291c252850b09f22364235803d006e00ec01c818d118a230c437883714a6130c54086b31252247411593ad0de6173c94380bb1e610636235818d0fc227ea0c6c46b0a06291c3648a2909f2236401e83f1091e273c31682ff0fc620e441a886f253e20fc52988a924222a042d6853d28fe23f452a822303190bfe51488d90d5e1acc5409081125107ce235857d1452237455288d910ce291c17f8a810d5e163454c87670afe1c14310855b10e22504976883b1c9e1d7c52a81f328750bfe4b086a7118a230c94f87df05fe5f6c4944867807a1f8446288c110de4a7c2bf8a9914a62a0443385ad1525219e25288dd154a1b0c38589610ac6219a529c6af29dd15fe01d803d0ece12043248a810d5e4fcc2bf89cf0b5a49fa3f0c9610d4f2374552863b871249522bec46b13f629e42be86a7148e25845298a810b5e2a643b38a290c761f8446282ff14ca24a455286b9151518ee364863a94a728a435b8a5314ca2a9404c8a8b8d9e1bea532c3892fe9294e36488c50c774a7c119863a85ff00ec01c833705b61acc17f46a794f211ac4fd86d314a62a643b3980926261c0c4588aa5150228a419a86a70d721b0c4948961007600e41c482db05fe1f843ee886f22fa4fccbfb89cf2a6a2952529ca7908d627ec2b185af15021adc458875d154a1c2c3618ebf1182123c4e7953514522954253896110cf610c48e89288afb29e44fd846b007600f45458a9914a62a0430788670af9294e23589fb14f22a2c54c86b7151a1d745528a65148e1b4c380891d12c239245294ebfad922582546ca8b153222c437d8a470d9e22a455289612442230cb644a8b8ece2a2c54086b718fa22c45528a4712c222a41c48ebe9517219c5454a7994f22a042d6846b151a219e4348867152747244b04a8d8b5a2a2e01d803d0afe1abc51441f583e607d40454a798b5a17342e38a9914a62582532c8a9247248d2529c6b708d623f45298aa50eba1b3c01a86ff133e0cd4171838d2799294e23589fb0d962364b648389285e230c46083eb07e21fa44298a470da6235452a97810a8204b4514832f230624a484089ce947f18e41f885431085287e08396dc938f160c82844818b8e12024acc3350e0524861c98ec091ab1b4ca884885806e00f4a0647e3807a00e427c85030986129452346bb807600e4bea446b8d7611ac5298959151a14c431587388d7725641be8a8c88d711ac29986bb12420b7401d8039143e129c35997310fc60c02411c037007a00e47a781b71fdd1aee4ac8a8d06f6208c53c86bb0a6e2992411c959151a59244e380370076478a235c959151a0dd43158a1f08d65924a488823138e476430b8a7888d72564546827706ea00dc01e8039124222144e380bf0a7211ac7868f4f2b6e5182442c959151a287c25386b32e6220e44128037007a10ec22e86132d222a2a411c959151a0dd48e28037007a59244e3843b08ba20844288823106e235472796fd0ce205bc9a8893d0eaa0d4c1368a8b1526221451f51c592b22a34b2489c7006e00ec8e28a7923c7209c50f51d985ce4fb2727c4a72e61256646a803b007a00e44ac89c7143e1aac7278a79210224849fb88b513e320dc3ef97310d060c024acc95913e218648ec8825116e478a916c6190e3a22dc41291d8909318544ab884923c1476601b803d2e0d256601b803d245a271c30c895923b2294a01fc825007d256650f844f245a271c30c89591516192401d803d00721aac38e88b7116a21bc41b87df0b02131453c8683060224842419603275948b69168a1f0d56129cb9888372e9d48ce35584a72e6220e4412922b806e00f430c940ca3c300ec01e86a90b0125664ac89c7143e493c45a883712b2271c9158a53007a00e435584c50946485c5324959a3c2287c4ac922da746294a4acc4a72e624ddc01e803b1c9e29e491589c70ca6256429997eb0d5a4ed4490522b8ca625642998611006e00f421d845d1042209442888b7261a19cc3568519124205bcb554959951618444ac92a31176478e38e91e18d56287a8ecc43b0e4248cc22e4959a5fa25628e9c3292dd925b611e823f011200c42054019803225b28e5c019315146d600c98b6a35f0064979519d803262823afc0190ebd1e8600c87a088ab006422a41ef803207ba8cbc0192c6145e600c9744a2b30064c235157803260e289ac01922f1447e00c93e684fb006413e435380320d4a881c0192eed43de00c965aa1eb0064b6d418d80320632879c0192a51434e00c96f4a1930064b5b4273803209ca863c0192d71431600c952c9427006450950bd8032597a840c0192d3141fe00c92a6a0bb006495841878032061a825c0192509374600c8dd09fa70064aae4fa1803253c27cfc01924853e7600c948a9f370064a0c4f89803246d279cc01927c93cb600c94309e03006498e48b3803222ca77fc01926353be600c930a9de7006495b4ee980324af244bc019112d3b9600c919c9dc7006492c4edd8032490276ac019246d22b600c88ac9d9f00648f04033803200ca045c0190115223e320888e9d9b3cec22d90f49d8308cc7604ecb8c8e)))) (q (q (ReplayFast.packedGroup 6 0xe947e84fb782aa05247db4fd580a203ac0454f0d9fee408c8a98f0d2dd93d8e7ec8f091ec6396c7ea524983ee07e40455243a1be419c1d290f0a48317cc3028468a4730b1498c523780ae10a40454f579eae473c8eb522d8e2604fc3a394e0a34f03dc0454f6f80923dba099c0fb0265033602780cc92fb042c09f480f8f4a25f23c3c62707ab1adc8d3400b829e51e43c387a90016203c1ea5217809600e43ba91e38f5e50e428651e18ca61da28ecc16b2c0147160d582a4a3571c4c2fd85f30e221da43798666a25b0e441c98bb29d27107474950bb8be2180423350b588ea573ca6e9636a15f1ae418686a4a0ab013c02690549e4f3c9c8578253048a42ea857cf27215e092486e4f27848e095412890b49e4705848cb4f1384aa5db2782d0db0cb244b21a1cf231e0a3c4c7938f21028e0ca412382f7068524ee5ec893b066e2df249dcced187e2a3c5ec401583aa507a006d0b90976003400a893aa34b105c3cfc4730f3d45de7ae845b22bd08de3aa86b5046e1d5435a81b527fd432e865847908e63e9a002c41d0009278613789e0a23312a49a6920898fb1d6c63e49958ad2189c305421f8d725eb210ed3cf24bd018621786e50de257644ca86a4801f00443d487930f9e087c10e8061001d43ce20b95e6a153095401c8151293540a6a2182b3205141c6140829308fd412623a95cf29ba0fd27f7c0392b191e5e20a83b908ea57241fa859d903e1e5a147c2050b3a01542188583051e3b74af0413d821604f27f5c0fb2af53f2e0b5850c87bf0b7435683de88e30e0c2384fc9a152446417b8fea9bf700a46fd4f57841608ea7aad323148610327a7c5f10e613c36811832b219d3b2636386c30d8a2fda760c0ef01153afe5468b3e9d37038c0738f049bf7009c1784db58b5e32da63ac05504ba022a1abc2e306ad2e7e35791ab2df92a9631986c526912a4e35786b3173d2a36be38b2e951731bc263c4c7185d2a068198a7f8cb2412253cd0851e5657c47c14a6583ae06fa196c6c70659294eaaf8b3e948f0954b164a35a5c628d2521c02f00620bc251ad2e11abd28a62bb84210b7528161ba871893f71ab4b51445585ba0d3a229c45308a927d6117925293e301fc1a4418b85de062c1b149ed8c7a5e5a12dc25b2409278631b877e84b7096c12e86fc93b70f4c99793f2924f0f8c49349cb87121b1c17189c52d1a22bc39049c38d660b74bf149b388b63c420f6c1e303ce07b409f49af8c7214924cec53f1ab9266613a964c932b0f041f2498784ca098414f4981806e0384940497b829a36d24b2c0e32bfd25861b394d70d420bbc88f49418a624e8249dd5c708b652f2492c5690d6e1a92489c62728fd24460b3960092170e640f048fd87221d02473c6d10b7e1adc37e48db86ea14ea1f1c3e32b7a163c27648d9870641c246bd2ff2b3a5cea46ac43b2a364c32469c26f0c6e0b3430893c70fea22dcc0288d18cea5faa467c3830579232e1be893c913706bc0ef48858c3a1d84a8e483dabd6023ca59477da34a57aa375c279016e05ec98446bb8c425472238c3b112ca226a235c36b2d5609dc17393f10c4e08acb8242bd8d0209bc38486110c6e0b3439088b7115e22ec3ec8865110646ec4019653057a5accb9983b1075a037423882490ef9104630d85c70ccd0aa63869820831b1b7450f40bd806e00ec01e80391f963c1c2308fc8807f0634208846b110a02f401f803b055216b435d883d0d861bacb4788c5119621bc2bd89c28dd720f431c86c3007e1bac4d988cb8ece6062375c03d1bf65c2c4e189ed132a14d4375483d8ece00fcc0c87e313a51aee44280bd0d750aa644280bd05521aee53f86150d524784438883b1c9e288a154c885017a1d9c154857fa9fe49fa154c03f1386185435491e110e220ec72789b2817b00fc35b857f0a6a02f446586bb0552171c46746bb806e288c3558e4f107a420405f87e5124a3d2435d83711331233e3b393470eae225c38148cb80e601c446b87670b8e1c0c48e8348817b13e428188cb0ece01f42e380bd30fe233c46d938f11a1232e01e80391446290c25f883528aa2144bae89f4817b142428585350ece1d5c93f825f295602f4045457f9366272c46584a70ece01f42e3857f0afa08a4779488590ce00fc01d88850d5a525c45a87df28ba250a442c867121626cc467908110922862433c6ab1c9e4ddcbf5483f9e323d5c2698f54904709841a44525870a489446091950eee1c7c33a91768823063423585251412233c2968411145a1b0c31c88230ece288c308883f0d5a242c8bc897b0e420e14a7a483f8c2218e436188cf1b4261b41bf897b21e6239a411c52d006e00e47ae8ff5036e451a208c46b0eba2374bdc89db2d6a2814208899c8a4b063443386ab007a00e429293f7116a22bc41b91bb097e5cc474d84f9094620fc41192fd1291208e29692172a461cd490088d5136e48b44f045258d5600f401c85251d3620dc41145258d564fdc45a88372e62128c29288d3146a244c369836d1d911496ba185251221219e3558823007600e44f8483f930e2604296850311aa54d4b018734904722d49fb47e38d9e49ea3f0c38324e91cd601e8823227500fe30c803f1109063639a818c8e0b00dc01e843b0c264ce472746a78ec631d22bfd313090231f436089af13a624ec261c38928d1) (q (ReplayFast.packedGroup 6 0x5dc1bb9300853b46f432994b705ae1c4c00381a103361ba436e86f70de65644a6185ef0bfe0a64151829d06be0da60b0897c86bf194c16b95910bfe17bc151806d1e4e3c2c207978b06ee06a41b8933f262d0a76089842f0b1e4e2448e86a506be0c520bbd36f2d7a5c8420480312409047698583c72671001e0038177036204743a4864b0c9e39e40f181b7277239e4a5b823d0362078c37986f705223c9c14b829d051206f46e2411d8e2604741b44dc5881e50fc7b58299267e41821b4d591237a001c1448713053a182c0d886f3296e1d5437b836912070dc41cb4369853a0a2414b82910e2637140ef8445089e11fc29d96bd036e418411e836901ca0ea47829125202e1a1481a43699fae426c81890d903fe42ca1a1c53b223a41820bbc6f3000e0a5c48980bf0b1d001e3898007023b0584b08813e80db08147444007800e1d242ff87130de61b7437494b700da17bc32991bd05ae0a8c3c393390d460da432793db0eaa04740f08377212d04760b581fb06ee079ca65960680db17bc2ff8653296e46f416b82a30c9e192c14c87490dd21b7437b86f30e264764488842f212614340a2816103c24ca40688f27201a01b408e845702ee0d0c1d383a91e7d0d0e9a08e3c82ef3d8c01c93412c290476217858f07c24e2448e918b150901b68068f272126257c7e2906d210e41ec3c287750f3a1ebc036847920524a82003c6e90dba1bcc1a18787296e46f43898653000e18b4233844906ee4bca003c6e90dba1d4c91686f3068652dc3aa91bd0e26194c1bb818d21ba0b5c3aa86dd268e070429d850f0dee103c78583770de61ba48079093023a240c32c8f212c2a012c0038f1702ee3ff2790c41d0752422a481d0f92c2a012c0038f1502ee3fea08ed0931f8a479c2078f0b20da402402580fb209a1e143d48791023a240c79095ab21054d1e1b88377237a07a47e5816b03f64c2498250dd9e160dc41bb8787296e1c4c142832521ba5c842279300a5f35c8485552f3a1ba0b5c98550dda672581c01683c6a1470a4c97c50978ca64bcc1c18a8aa01f403c8519097049e437299fc8f525a54ce610f92bc868752dc37486dd0dee1bcc8de87130ca64764488842f266a143422b862d028a058499c89132c72287401884472d7a0b5c11d8f27201a1d4c84984831b8a0d0c99f934189262c2299fcf072c290d0e849900d1e4e0d0c8438e3ca6731c4c142845f03814cd6217858f07c2244c1df8284a663020495e5301ae1e4bdc99084c7304a1f4c9804fdd9fba1a842fc8771265f0d6cac84fdd8e261a943a3835f2db256427e7cfcf07523f72992c2671d814c8e12f8ec09297252c156532199d6123c65a50e7a1ce445298ec5f10c060a9295bc5f5277943b62f797ce9ed74dbc876440f9f6e3daa14cc42b081d0a161428298a45b05849164dc58e921c4c99281de8f2f00249488dc51c621e5c6d250ed8e265c84b5e92b723dd434631684689e3f196478f507ba1a20e8c1d4907aa1a343b41d29062890f3b8c2435099a132434417b8fcea6373b749c25317ab2252ac982530b8bea5d52984c08900ea455c0ea95c0a60b194c97b8a8b08e30b3423850e1859a43827f1c14f1fc54c062d78d7a9fc705547f1511da23a5cd283ec3a320f9447632c911ca0b7082c11f4fdf83820a440e14fd19fbe3f42481cfbd1206416a97fcff125ed3e1e027804d00923e1a785c039007a00dc78552bdac0e520c95e4fbf82f2088c0194fb58706131a7b7c04f1edd3dae7b58fb502963efa97bc6532f614046808911d874e0ea488e509d848208f4793500fa14642727a8c14902aa403c32c90189e6f3d4479b5001809a012c800509381d2424a783c039007600dc78352e784160bc2855c48508564b9a83ec65920f9003e17b800e92c7105c4b150a1a142093412a90aaa5e72be455c8ae5167a4bbe309969ca0a709441229052950b15b4542512181ce012c0a496332c25422e89090d4a013400c32c9008a0c3418432c908aa09b052cb19948d20993db60258f6ca0ef196483b906ca5cf193c971c489090a113420652d381ce07ac3e087c30f0a12844b1500d809640327efc3a9074e3f7a967d5fd0dae530c9674fb7829e3eda967d20109ed1d1e389874706b21a92964c0bb0115428e129824b04a2168c85152c5ac0e00c410294869ea319647a851218cb24482841c659210542762d1909ca57b15bc35245a38b463c9a87cc41d084a43e284ec24d04aa42727e2cfbd0cb23f127f1cfcd0cb23f8a836d05b0cb241b2873d07721cd4ade1e18408a563061401952af8836485a806c04f009a40327b6c04d00923db26dacdb519694286850824f22514a9e02a825901153c86a098f20a10f479c21284172bae421a950d5eb28863c6a946c0392b15401605081db03293df607180e71e553dee04795d09ed705440a78147200901b67be8f6b00da3dea944cf612b56458a760c0511d814a16819927f9e7a25a487d527580aa022a92cd06f210a415481681511d2549463b486cf2b813cce212841722d53c267848f3d1e2a3ccc37b91d31e6949367c887b91e79125624c84951915424e07380e31e493bee07380e301ba3bea7e8cfd11f99422601c805b21123e0c849906f0f3a03740a88f12a11340b47c195cf211143be789879ca02343741d290ee9fb3403c1d290109fa3) (ReplayFast.packedGroup 6 0x30a4b4e8b68a073432c81c4903800e41f42a68f6a90e7001c9ef8653245a06fc950887323de240a81ccaf115622b749778b0e90e748b495080070a1606fc81c93330bfe17bc43982a2a073001c36786fd245a4a849c3803f0a164ccc2fc85ff0bde470414c871329c60a8ca2b826300da40342079038a54348b492cc007238238f48e081bf27be0df4839522d800e1b3c329922d0a9a07e4814925925231be47b55263a606163a92cc653000e1b3c9ef922d03f240a42a693330a12470400a816b0bfe17bc9c382990dfa3e748bb90cb054626c41319248a45b05ac36794b71f9610cc1a486fca3df142c36791ef01de40a28f7d3330bf21b3c38994e303bd40a628585092051479e18682632905476e83f91d6a3a72494b7751cf82da14328adc0d901be3c0a891c0071ed5447683b86b50e6606a43985059a0de402c1949058a1ff1adc312947f020e531c37e50f9a07e456cae78fa2a1d72a0478b95471ff14386232862926c611a422383e4952f0cdc3d38a96a133426488750dd83665bca85fc3a521bd40e68298f35059e0ea47a291231d2640e279acf35216d414e8428f2b20ce40b48298e92a16712e449250aba4b23caa84dc62d0549409681286592029426685b85932201425e05f81c0a117091c85f508782925852841c6b527fd41f60038fcb046e10cc83bc53b1ed541ce1bf8395209b4bdc263890718220b34450c337114140d68bb8faf0f723d72814c58b00e60b5a813c0f30b15407e79e86591ec13fe67ed86591ff13ff6a4c850c9fdf059cb8e83e9271200bc492830b02553f3e35c83110df93efe35a8f6f86f6287a7b5d10b0cb245ca7b1cb03091e2bca7aac6cf302d3d46c39910e9e7f0b34b294f37a37a5b4a79ac04d1e163cf487d90df2066091c7494f2586fa14ea790c0ef0b15252e7e383a91fc910262e2808a855b252c156840921d53c5e8ed90669e274d6c2424f09aa8602a42444775809600e43c087750f4a1ebc00895a9066e3cd4b16902e9e0b41f483290271e4a3c4c3c895fe9d8714bc25c4e8988ca5324222842f13ee0ef42414e3783b25712486c5f712193716a8688d295171194015844b27512736025901e91a717c4300846288130adc8594007881202fc003429584ea22b20bbd07f23d9056e081815a813f0a744ca40078812001c38986530de61d7437b86e9237a52dca978177033e06ac14a87491d12059c8cb86e90dba120c2fa8601013e113416b818d020e4e4401942958eba1d540dc819f0ca64a5490d834282ef1d74a978653237a52dc3aa86e90dba1bdc3798409000e1c4c14a87491b8a1e1c54588d302ee0b5c3898e290226572c24490ab0bea524c771972127220c920bbc00708121d7437b86dd0eaa194c37986e9052a1c4c3a48dc5151652dc4698e37081e39e40d3921b02ee41cc14c823d01ce3f3c4b18f871e4e00e4b0a48d3800e10243ae86f70dba1d5437986e9052a3b0c469875d0de652dc1cb94d72b3a481497c48d39d86001c204875d0dee1b743aa86530de61ba414a87130e922a2c1bf94b72a2e486c71481c30a76113c4e68ce315d20a1c7aa90e70cb242645b088d317353b0e00384090eba1bdc36e87550ca61bcc3748295151652dc744ce791c7a077c916921b1c512a2ea5b91bd0ca607a47e596d31d864dbc0d99309263e486c11e930505e60b348098fd721b2474c8594295a96e194cae0921b052a0d0c744818915153a263299427151743845454295ab22570473c85f9237a1c4c0b596d30332538c0f3428385060a548f74e3782c204fc916802d1456581c97f4dc58b1e0a74a3649cda3da0c6c350828688131d7400387130dba1ba46e281671222143403a84090c5a119c30097190896111c0c68107044200ca204c653237a52dc16b8653000e46f4a5b8e312b2237140b391970a1a102420986f32d7a24443c387550dd21bdc389931d053e029c916818d239e3c9c8068e37212627340d190611ea258524e6d6ab139938f657c848f161127363298a8b264209bc3e98c11139a35ea71bc0a70ca6065c0d796ab26422a2c16687d31d9a32ea6e2c653237a52dc16b80070ca646f4a5b8e312b2238f46e281bf0c5a1ba436e86f70de61c4c936931d256e424c937827904ea48b40898467240a103c21795d71e4e4034286807100660f0454282f31c6e3f3c87380392ee138f637980070dee1b743aa8e3d037e072429d817f031246f4a5b86531c620e5cac84e3d8ca646f4a5b8e312b2247647e5816b03f61e1c785936f039e4c2493181c705ae14ec95b85270d4647b49804e379e4e424c2078fc520ee421c7f78f08881310245744e3185ae43b26e2c62d296e46f48ec846708130b5c95b4007800e1bcc2048291037a39da204c75d081122ce2b58e371c4a38c46f68e212522135c1948bf6881352dc8de80070ca60ddc16b88b2878f012c7b7429d885e5b9a003c75d000d029e01e80371e6d001e00381a5014d047621783c12c71029e08e80070dd21b7414e80a703521192053d1bd0ea60d6c3168713014e194ca5b82d7022610bc286807103524e8c98d9385015200c49858fbf07c90d7e20b842521fd0a760d494aa823b194ca5b91bd05ae1ba436e8713000e044c379829d0c9e570499a95cb0f0e1224aa1811c853b001c0d087550de60a743a48713266a3c2c3c3835b296e))) (q (ReplayFast.packedGroup 6 0xfe2289646802b08a44894007800e47040038653002a059c01f823f0532067c7188ffc8533001c01f823f002a194c14c93330bf21c4c0dd85ff0bde0a9c28e9627298d147699994990bf21b3c38981bb034617fc9c38529143e23ec37e42998ca6001c00a803f047e422499985ff0bde059c07a81ad21f21684952423f802a08fc0dc8015000e08fc01f81ab1cf24e1c14c8736847f001c99985ff0bde005411f81bb054908fe00a851d000e08fc9994737800e1d4228ec007266617f42f784690a390f967e790ff2dba00bc1f2451d8a3a001c00a873702ce10cc7dc47378a3a001c99985fd0a4617bca9b855920ed147600a8197000e4ccc00a803f0bf217f42ff86cf0e26148c7be89030dda287c9a89816807f001c99985ff0bde00540b3865302b600fca4c851d034606ec0dc81af054e4c8c0ef451d8a3a06ac844451da66617bc2ff9089035a03d4a4f42bda5864a1201fc015007e001c99981bb037243b201fc01502b600fc73c81ab033e077a11fc1a121d900fe01f8007266600540b38559047e10cc286423f8ab252ac2f7953718521564a5585fd0a4641da01fc01502ce448c21981f10a19005600391c1000e00fc00a88770e6e1b3c99985f9057a1bc40b0813f1c6e00b428e9387047e3d8c0de828d1ec13d8e0038015007e39e49c3829902c221dc09f802d047e3e1c36793330bf20af4378871329d61474017942b1ff23c5c7938039029e4b4a43bc03f0366147239bd3b906d25f2a28ec877007e147400a8161000e4e1c38986cf27be47049998e7906fe04fc71b8291053217bc2ff85f9021a538439b83670d723f7c0e990389ec3429c86091171fd207fc81d4877802a058400387130d9e4ccc09f802f021e043449296ef2de5147600a8161000e1c4c999813f0bf253ac7b54015800e147443b8653007e00540d38e310ca600fc43b80f3297138c607982910b4100560038877002a194c8444877802a001c8e0803f1cf24e1c14c851d10ee069c3a84877802a001c8e0803f1cf23de499985ef270e0a649ef837f0a3a1d440de887721962c3c98c83350df24aac87548778d6a1cca3a8d1c10ab216ce8658b08802b00fc05f803f01e2194c00a94ad000e00fc0d99291002916863679333205217fc294c68f06ce605a00ac51d000e4f7c1cb803f01e205ac28e8199000e4ccc2fe85ff23824f7c00a96d30a121b3c43b81b106ce535c34786a305de1bf47ce83c92196239405b80328a3b00fc05f8007007e16cc2d085290a391686003803f0b4216ce8e08e788b43001c01f852903be06940bf981b03ca001c32990890ab2001c999966d270e470432994b720ee10cca2b85d5275a41ca294c03f036600fc00380f10ca64f7c99981cf0bfa148c0f894b705ae41f228ec03f034e077a1e0c6f92631027e04f85a0855706a498c40d18b1e0a7414294d481470e549b687510d2e500201fc0070e261b3c99985ff0bf2034435c82ab007e605c52b82e706ce044c05193db0782062425c40a38a521be400393330bde1c4c36785f901a216cc1ea82ab007e605c2ff82e706ce05bc8e080a32186084452b93870532194c15290f9211214747184ec39e56116c8424e31a1963d8c5788b07150e2c2a01fc52902da001c999803f27b610bc2868535295530a60bf911c8b671be421793890b1e0c14a3f403f800e4f7c1ca86cf266617e406886b9057a4e1c8e08299055614a49db900d068a1be40b685ef0e6617fc32982a5054e38c411594991d8246f407a858f007e16cc2478c29191b458c22d8f60985329e443992d30b6216d467a45b3a196323464885b3185137eeb2885328a53001c9c380d105561b3c35c86fd063610cc32982630456175215ec71302c2538a155c37701a1034e23990f281a30aac329800726664f6c21780d1281e53fc28640d1800e4ccc2ff85ef054a001c99982ab27b60af4a5580d10a6a46f2068d3df238203443678713019e00ac0138dfb2dde3b0c49240d18d9e1c4c1ac839501a2034c8de802b004e14a485996ee857b001c8ec82ab266652ac0d482bca3b31b3c3898161027e00bc087810d23a50af6003938723820a641e382ab266652ac7be93df06fe077c960853506e223cc57282bd16793df62fe85ef1efa47642334f7d8a9a52aa155c653000e4f7c1558f7d245a503c8f7938723820a64a4c850d0a5a14dc455816f21963d8c5788b07241a2c3a916c653000e47bc9ef82ab1efa22ac71b93330bfe17bc36781cf281e3bec9a7840f03520a9c9168a7903d61efc9618f4b2b5644f253cca79212148b6a2b9262a3df001c1558f7d266617fc2f78653211243e607a82d703365272844d499281e3ee62ac850c9efb3ee400382ab266617fc2f78f7c9f73001c7d54f7d83520a92439c14f02923ee2155c007270e470414c93df10e61adc37886ed0b1e47bc91692590a12142c0df837105160e5c9c391cd1e163df44b182ab03ba3e1c84490cb21f23f960a781551fc943e64b181eb0f321ef43df87c325664b0c87c928908b623e47985089a1123f1a155c40f03be403476082412c2a1e0481682ab1e5549668f79258a45b001c43986ed23de1bc478b901f15023f8cabe51ef800e4ccc2fe938723820a64439868d0d6e163c35a970f0a4e1bb49ef837f0ca6005448180f505ae52dc12f854d00820dc48bb90cb1922) (q (ReplayFast.packedGroup 6 0x95c0364729889a29ca314c61725b114a631b93c6830f189c0c3449581be206218cc0e31b390c2e35689848513037cb9f40db8c5a43da068c609142502a6679848f1979029e14480a9014e06b4bbf40a78ca6036c05481ad01a21da48d586e90de606dc24a80a71cee41840c683190616102c85087510b11034605491ab0da608647df40a98a5246ac32986e90de6036c05486d306fa1da40688e3d0c521a8cace835a8c5357f473b8747072e57f2294c0a903625dfa068c0bf0153036c05480d1233638f2068c0d11f550656242835b0912015c85e40d186e206548d586530dd21bcc05486d301b60df43b48e772bfa193c06883770a52044c8028f088a53141c379878723561b4c5b981c1091212140fd930b09c24cc20cac0a901b638f2054c0a90c5a4912054c50701b602a40fd84652992065435c86b72b6a36ca0cac6d3032a1bf423294c921a218b4b9b41958dd2036c05495f71b8a490414c8e5a815349042828a8b2956371406d86530152070429481950dda3daa0cac0db1b8a1414545924103821b4c0898371032914a636986e90ed2044c997819481531b4c06d86b50c5211a41ba80a90381147684f8a43127e437a205c7130533141c0a040db81b60a2637b9290846f11bc79440db846e06c4bbf8237036e08dc14c80eb00a206c406d86530a0a141c36986e90de6022c120840b05122c9c7dc801520c239dc8d58e7907c6570423f873503ba1ca214cc2370362036c0ef8f7909ca1bcc83082991fc60b347b2440b817e08da1f2cfc5242e402211bc237035a0f9406d91f90a521df4846909320ee08dc3698433081614747ce81eb0f7e4b0c7ae904522ee57fa3bec237035a08dc37983e50a52418473b865323561da437485050da606347f7831906161cd4850858909c61d4627087298e521cae02789cc8e53147496945298da61ca411b872b0a511ca639482370da608643888f6e8e571a2c7a745298e223efa1f2c2370ca61194920842f2ad61b4c24a83e50dda0ddc50f4495885e55ac37986e9031a0c641858f7d023a1622205c377240d0efe39086ab2f990bc624284e503bd08de11b8faa855b1b4c7c986fd0b9e26d479d42378ca608dc156837d24a10ab67c782370de611bc32980db099207540e982ad0ed21cec14c83bf0efa1d4449595992e5e1e32156c6e9274108de7c7816b0de608dc02881d503a203b47fe86d729861d4c06794ab00565c7428281ef081609044b18529092a0b34809826b828e485a11bcf8f0ca646ac37986e901b608dc7e7805309ce138c09c8eff0d4a09aca61905b055909ae3b48f7d0e56266c282831505e207bc105826a9f9f08dc06d81e6846f3e3c379865303a608dc3b484c9077e0ddc83984571fc21d44c4b8fce9faf5bbc50e84b109ed0c269c28015061108de7c782371ff93e769c4960309ed3e3e06d81c0877f441c32c916e86130efcb7741cd84ea3c0206dc0db039a0c240ed91649f033ca47d7847922e1036e0bf80da9e77287427b477d9e76404c7eb877d1f1d3ca67ae8ff51f5e1df48104f1f9f3a3e1a53ccf811f82401c794877d8efa226206dc5070a0a0c2406d8053039613940d280f70116405c78f8a7922ee403a80bd08d201e115c8bb90770b9e5402807d0cb1f3a3b4a06dc19b034a06841848e5b211a036c7d791711eba580c8bb95ee9cb7132422b8e5a9f271b4c346918109ed3b4e88694bb2499396e1668fe0950b076449bc9372485290e80a941b1fb525b619282a2868742fc87843098612076c0e68ffd0dae57043a997d31cf217bc2fe84690de61d541a1430983360c221adc485078e3b4a184c1a10da61ba4184848509c21004283835a878f18042fc848886b746ac374848500ae10ac37981a52052469a184c1a50de603dc54285070a0a0c248d581d9081e0d6c4b684e12712418405383c707325af484e92d28b47168c807496d83b20d6c9a184f70032022c3529029080a290c10f896d04d52a160d285070de6141418491ab03b203dc2328a8509c21bcc22b81d91ef241847c983a91cb52a169a184f701160ef481443098612139c0f243098dd2141c3798505034a03dc0f2805309c6006404590170e26530c2c48a8520b60c241354a8582fa2a14814c07302f205ec00c80330d4a082c104826aa00709ac18483149f7b103c8f9906520063ef4957905e9ffb194c7fe4fe19e76404c7c78fd71fc2226280bc6531f713ff63748fb89fc359c43d84e5b9e76441c7c78e5b21f93f0e49b90669f27405c7c98fe1225244947e191269ecb3e3c87e84751ec93fce32c90109d135c34a5585f31d113f3e32c8fac9f87106c3cf4fb9a7421da27ced54907521ee47a24f879f061ee47954f7d86f61da21afc35f0f313d9686c8f8f1fae44240249443007243ba7b1c47322010e8e895910b074645427b0d4a3221923ee47d930b30ed3d667d887b91ebd3c7e9b1842f21c2163a06dcff51f5e459c885902122e2036c8d24f1b88e611e47b24e379eb2116c8ae4e31a0f6436c88d83a720d5318e69e944d1aed30a6815906b1f86413c0ff905696e707040b585512be9240e913922f1c2523ee98582a30bfe120a43bc56d0ad618042fc8c628ea319647ad4737a11e196483145a19e3e3c6a294cfd70cb23fca28ec1550292405a14cd0310cb2410a11fc14f1fc108a65b985af16e9) (ReplayFast.packedGroup 6 0xa2c02984e309ca0ddc85185892d7a3b7497381fd0be630a428e85cf24ce37822f9c93b0bf61cdc7b385f32ea63dd239bcf1b08e6053c77e96231ee517ee23c84751ece17cc820814f2c4517ce7a08f0f1e3a2fcc79745cf97be2dfc4508c448b4706d40d481e303be1394865886d06ee0dc49c3893a8a3b11e42398f7e88db16848cd89b525ca12142728af9167e2cf458b8b2f15ca126484690210d565a8cad1920c881712bcbd543a18c2248c46f0435f895e1124bd541ffa1965e1c7ac40a79f5a1ee47ad400f814e003c2f8869f0c0254340ff835d8e5a5eac1a1d8750a7507fe00781ff1cc10af6722853a83ff029c0d48653014e003caa28433314e31d42b485f908da1be40dd8e911cda394470d81ff1bd1003e05381b5001d087e09c821e850b105c68340f7882e412205ec5f30c0a119a007c0a7037a003a036c0950085003e05381a9001e02f403686f90de60af407b81dd1f8503de05380bd03760af44af828509ca014c03686f90de6141c21980f718ea022c12085cf2a0242ac7e342bd801e02f403686f90de60af40ee8931057a01b437c86f3001e02f40ee8342857b0a1405e80a70376014c03686f90de6141c21980f718ea022c2e79501059a168c79a4285850a02f4272806d0de60af218ac3b9082a0fda15ec457059a3b4a142c00f017a01b437c86f303ba3f0c036800f017a077405381bb0de61be47f2845712620a1210fc21f06290a16819813bac463cf205ec0a70352029c007806d0df21bcc219813b099206f484981bb081e1b4c7ce80bd1e16123c24b828513d23b0c0f596150f7e0b3c15e428583c24b948cc88db0731095e3de87bf0f5e4b0c12b963b07ca3dc212bcf1111323c6209dc45700da029c0de81bb0df21bcc26480bd881e424c09d81eb0f7a1efc3d792c3017a252c7ed40bd91323ffc4b28f18801f029c0d480a7001e0a1471e400f801e115c03686ed0de610cc0538653037606f40d4852f017a175412b84e508164e341ae425780da02f400786530866175405381bd212614bc0d481bb08ae1be437986d30992095c09dcfc71e5640b409d900a85930ddc19242579fae4f6c785938d04ad02f6036800f014e06f404080bd09ca0b2437986ed081614bc0d481bb08ae0d72164c2c909090d761ae978721210b26222848327b64d14b0542999f8e41bc805905120b20bdcb7640bd80da1bcc05381bd04ba06a437c81bb081e098c05e800f0da63f5c14c900120a50a6603686f3014e06f4369800f1fae4f6c0dd86f904c602f42978257088a18b4c3a400f814e14bc0d481bd037601b437686f3001e0b2420582992f0e3bda1aed78726823fdc8868f5f22d2411c027835e8593115c37c86f30592103c4af90671f8e41bc795902d20162594128804b0f223a4c3d390852b72271a164c2c927b63c2c37c86f304af424c93c82572f0e4432164c6f90de6160c05e90930992147412bd341081e23d41649614801f029c0de862500da15c422b86ed088a119c2c183dd001e139424185fb0531003e23780a7037a06ec03686f90de6095c1ae8fc720de3cac828800f20150d761ae80a7037a23ea1aec0a7037a424c0d481bb00da1bb437c86f30866132427094cd06ba3874afc8e0286bb132428e92e50da61a944fb835d074224c212bcf1f249901b605381b500da095c78b45a3829e05547e645a19b7e14ea1afc14f059e125212bc06d04ae3d8427280a70376141426485a1037a3ccc7fc814f0072424c1af85a30cb23d8c880804f03d658543de85b12c35168e8b58c8d07c207ac1db87bd102a58d22d0cf6108ae06f41afcff9029e407c2d086591ec60d7a2d0d5e322d5095e05381a904ad117e230960284af01b412b43e58f7a1efc3d792c328e604c212bc0a704ae06f480f4285a3323c9212bcf1709922a046cd9024816b04c4b1487b080db029c0da86e90dee029c39685070a0a06ec0de81a92126266c03680b50272138c27285892d7a416c84e82572f4a14ec22b828512be41b47e2905502a23c12142d0931fc638c48088fd11fe6109401c835f2c2a11cc4e6425780a60e540ee80f72006022a05ac99b0e76029c0de909303761bdc28385050992103c05a91f31f8a1cdc8048899242e1edc24987fb0a9102d626486f7014e06ec0de81a913361cb428282570a76115c2079093050a0f9405a95f90b4102d68fd80b487cb3c54abe8ffa850b19641d49019206e59947a142578da612bc12b84f6827704ec44c4257a30e229c12b85f50c1260544b6972082774b2caff411d820255ea036c99b0e26141c0369611027501b64cd8713014e06f484981a903761ba437b872d0a0e1b4c282806d0e921dd427b84af0a76284c9a0828506ee0472142c40f12e20f9208ec5a308be0a1408e497191e625c2509c44515d11dd64cd80a70e5a1bdc37481bb037a06a403684e10e8e0e5a036c40f2126141c36985052f4a57f4a6187530a764f6c16692cf023a48047de934100da3f647e88f270ee9273602690b0936b4bd4242499b814e1cb48f04985859a251a4b8c8f52c291a76350869c800b038c002404381ce010a4b1c6331d150c6620b8318927f07548e54289829e0a22495c0e10169206632495768f4315044b8477d8dae39023a8c1d7176d04ce0a3813289031d9c240473582ba62f212bd7510f4100562e7801480db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9bc97e823305c61b2c2ed847a832b1b4c25797b50dd23f72084c6470eb64bc204fc09f02122c5a04fc29d032a4c9c184810905922cf4355838b02122be430c829d013e2c2431f969f06b31b1c56742c9853a065430f84490a5e4e6c0d28468853b042458b82c906ea06540848b3f053a2cd49fb88af22fa0d64583929d1cd22cc21acccc330890a760ca8109167e129c27c8b3d06b22c2435593f7053a22d457c8837097a0f2c1e9858716710bc61e585868593042458b8309032a04241be8b2f0e1613e41ac82c905e10d6610f8b3c869b14e46d3430982122cfa12bc6ad1705083636384c282130dc41be8109041a312cb448d1e841b0ddc6998c5517161ab48d94109832a0834988819509f2042412b82c905e232b46ae8ce118c21864355929d070a495c6ac42f1894e0bc435593f7116a22bc41b917d097a0f2c2c38309070a49541a6929d1ae10d3664583d319d50c26b898c2e85e332ec6388cf10c924a746bd85630c721b0c17884111ae90bc625386af07a6185c5cf8807097a0d3415488388593187c14e8cf1187e4fdc1c288af22fa495467686450b82199a14ed32b0de60b2212bc1090c7e095c6ae8c610d560e14292871f0cfa292445742578a825e5410f885b18e104260ca84f902121bcc12b8d8319e6357c35582c9094e0a72164c61f2f25095e0ca84f91b0631cc6af86ab094e4fdc45a8837097a0f2c2c38d770ac2095a156c8af23760a661c19804821306542838505053233cc9958649055a04243f742ad903217d4976410982122aac3af4299832a13e46c18c731abe1aac2538299053b32f430c871d116a20dc25e83cb07a6161c6bb42998c3e4bac6be85630cd6171c6bb825792ae185470888b6846f0d14045421fa48e1c7c457885122fa228a106c6d30a0a1c54257977d2f7a05fcbd581bd053a161c98582c910f2229c27b821f2e5253a4374866483ff16fc3c3419586e2003c1be81951afd07f662889cb17d506560ca8c6f1396303a0cacc85070632141bb8907174d044630c969c8213171c2e985ad0ebe4ae4c3489d8813f16848cd400f813e0864007809f051618042f88009079661d408885690ad6194c282921302121bdc0ca8e8d1dda62649908ae92aa60a442728e671b7637fc22d8329179106560d491870a7504463298769021300241e586930ad215ac34586530a0a141c0529213078e4d54990409f86fa027a053c5a308d102960288f20813f003c04f81092ce6042405280a72bfa194c3b4809f032a466400780ef00a2111c32994992b3a0b5c065905d05260ddc0138451055a5b740884195814a46640848653001e027c07784472b3a0b5c065829306ee00540158451240e5bbc088c3430381042605280a72bfa194c3b4846f099212142728109034a06a40d08f28821302948cc80a5014e57f4007809f088e194c3b4848509ca11bc264829106e23bec236845703fe3e1c0dd887304ae07aa053c09f014a003c32981090ed21d2405382932569029e32980a5013e04243b486d70e261d24374800f088e029c97d954309120d6c1488a1f0a760d6408881c082134b940fe40a78d721da43a487130329027e052800f0ca6027c07782d70516090412c826504ce0a441b880a7035206840cd817f11561d44783840f24a23bc414c907101ce40347999614814f029405395fd0ca649448cc800f013e0dc41bb829101de5264a07805109921b4c2c586890d1a41c427b81d1240e3f7c29d84572f1a3d348a995e3229d029e0078653014a027c07782d704ce0a2c0ee81d523320ddc14082930da6244c7eb80a70a763f7cb6e810909ee1f1423f40a7888a61d204fc0a5090a139404f89b50336079a04fc0a5090a100402b8237034a06a40d0819b02f605e40198efb014a121420384e109ca11bc32984c91d12580c7858a791f021ba43b486f70de61d242c487131f6e082c10682091eda027c85092191b6a029a11bc0a505e206d40d8800f014a0bc407a81ad090a015c8ab825f09ca26fc0f4837f080e13841628653099208dc37487690e8e1624b6f82d9076220043ff929f232a1ddc6f0830883fb0dc41ce40a583fa029471e41fda74607f405281fe888f05ac95241ff801e194ca0792a505264e14148837706e21b4c30285fd088e1194b7786b71866287c7ef41fd83fa06f41b88653001e0a2c3798913014a141c3b486d70e261ba40ff875327b6602c7eb41ff814a0e5a0fec52f037a06a40da80a508ae003c8d681fd270e49e49ed92010b6507f626481ff2f0e139484890472046366c7af40a583fa112c00780ef00a2194c1459499019e4174149837706e200ac013817b014a5c74b6e918706863f7c0ea92f71f6a3f22225c1fd001e194c145837706e2147422586e90ed21bdc389818d098e4bdc83983831f91112e1b8844b1f6a4542225c37106ee112a28ec37106ee06d40d481e308970dfc8264309b00a14cc5dd969b18f107f6007865303fa03bc06782d705260054015844b2dde61d20fec00f0ca607f42e7851d03621194217872303de26fc18445cf801e1bcc282828b270a0a4448985a3888e5c9228ec00f058a147497a977b21960ddc6798bd916fa18cc8bf451d83fa1474148800e8a3b52ac93c886c83fb115c00782c50ca606d40d481bb037a078c1bf85a30dd21da437b86f30e261d24bb581df2c22) (ReplayFast.packedGroup 6 0x98cbd742c981aa00242b5856d1dc238547268e8d1bfe107c126948d02021ed416495bb0992582476b4ded82b2055c712414d9c6605346f64e3f809a012c6f8424bb14e0b5a122c24b048a38fa72dc22104fe447a6f9cdf31c4a052c6f64df3829205546f94e4587160e0c61c438d95aa0e345754e41870e2b3a71ec029003e009c13c911e9c630974c004e1d9c7a2cea708cc350722332a701c249019937361c38bee9b9743d4a9e4dc58bee44ba6dfd0d7205e3e3485a90d49b6b0954845423f9b6a055411f4db5a0d205447e0468789e21a1c3518f389b6713bc02b8f2c8d0f1a1c34684f097e721145f94dad88f2510a6d3c0091bc63854ac08ee09b3b04dc1a44d7188e611e47d24d65ad8e02641c283892e8e2ee2683c4092dd1330e211849b257e2fca646cc0d181e16346054c798a0e14140454c7587ba4f6a626c3890d8e4b5c92e44098b861022614c09917152ede10c8bb697e7108c27f4bb784ee18ac87692b70c1527c604089f0973f0574a7144cb89965d7a5c2c2cd2e112dce3648dac88d30e442349804933331a497e8c08847b08f44cc45a189521682598cb310a8214fc66d4b3199ca150c69b4b2790ca384a574c0991a2d2a2e2b1863d05511f9e2b182db04660cdc1c387e695031b346f24a799a76497c5f8451b8a3646dc9354a7383263e7c8624a63813232822d1c6c50a7e168a524c63313d125b669b8d65312630123b2c96d1a111cc630e87650e610d462a0835094870e144e14a298eca626a1a8c43f06a1284e137946a93d31b1429f9348939b61c41339720938f2a4496d43ff8c9a0ffc2e1967e83cb07944be81e28b8b1b442e282352ba926d616686130a5126be13783831e7d216e0af94e28d034b4427f45eda5461a042f6435190b661ec1a8499b8e1e0b743598ede92e31fd414c43d58b5a0f522f2c2330bc925b65f598931a5121ce2df887326f525968dd83832ef25f424afc5ad0f0d255611596e092971aac3548c4c912b2254b59493b866e5fc2498c9851a3523ee21294a091b71934b7448ab8d2e1bfa453d143203613448a448a3894a162a43cc4a52911095e355825690e74dcc3c3458b8d66162a436c33705b60e1c90148198d9a0b8c44f480786e6509a1a8c38506a21d0a3fdc53d19dd1fbe44681de8e7b1cf483a47c58d3e1a4c3e2420b8416096a3e2c6a11fa61dc23dcc5f50bfa198a3d3ca3522891dd634b86fc8ea31a3434a86fc8e8f34fc6778c6f181e624c6bc4741a3ba55fa39ed1130752439239bc5c9295d1c8e8ad80d71f051bbe00483cb21751b9e128825322291b8e39c87688d131bbc37186a48ccf43b4b3c4665b12a43a214ac715089e0a5420843e787d20f9c04495b28bf700b409545f38dce1b6c35245db9d921cf22e7cec90e8116ce35586a90d5a2e122d1c633247d168631997d90a35162e16e97748a3f02a46c04237868e08da28ed761063913de34686950df5130e3af86fa88f7093c514446d84ea00ca229c25325011146a07934e889703649669442888f1b143f544118c42496a205c5f50bfa19a21cecbd90a822ffa1afcc6f070a36021add16922ea164c86743098866199a15ec417083a4552149c4330cd50a0621784648273002421084151db5027e50b8a6307a62702007c00f0432027a007c505013e55ac00486010ad217c40078a1714c60f4cc3a89c0801f0a04282809f2ad617e42f8800f052604e415e86f30dee199c004803d0ad20a2c22395931dda3a348508e35313205540738a610b750af604f82931ddd04e604f8293233a0a0400485050a0e132400c82bd0de61bdc3ad8e151dda3a34210825505920dc409c42c9801200f406a8dff00960b2209cc56b027262cc2258450857b027c149919d05790a4e04f860108160a4a164c14b02024cf209cc5f91b9604e4c458ed4857b1b4c04f869f2686002434585070a0a0a4c15e80a5204e37346dd95f11dd50af604f98cd05010a4e282809f2ad60af2140c37106b506561648c6e813f0df40ca809f0a0e1414007839d2cd612bc38a82c50da634746bf837118de0a4c140838306120d7c2298c0f0c16251cbdf435f98de35fc5cc835f27c25a72184c26f07063604320920b27ed06561848375032a23dc2364195832a0c2404f82c508220db423d8d21024a347c5c18be50d5a0e2419b92bb0e3911ee184819506da10442368a6f14ee29444aa829d123111b62828507013e0dac0ca429d8d8e0e2416d8a20832b0c240ca800f0612303c68e8d7f0d56356c2538d810d8e0e242ec82db053911a6951964e86130df41844451942e0daa225c44b08a20e1423686ab2d464fdc457917d24aa3032184c09f0612172423d929d08d229bc53b851f14ce11fe36189ae88f70c242e4847b14de29dc528821f13d511ee1848469013d11b66ae84a71af6505c67844698a0e14141b544518a3e0daa225ca7706d50c260078d1d06fa0c22208c6472ed5103e62883c79a464a5c5f5439dacd60dae16982d50115042642d9794813f027c2e48109013e06560078d1d032a356c253870d16760e54a618c0f1af20e1c36582330ac6509414ec36b1731042604f8109013e003c6378d1d06b61d5414e91c71ab50a76253829d0d660dec5cc435b801e3474184cc6f1afe0b26355871f115e46ec97e8c0e853b4b94677870f2ef64e1c607837f1af2)) (q (ReplayFast.packedGroup 6 0x46c43b91b5029a063c14681c5003237da158c38b1d2d063e8da856b0ada3164350831d240e554c4598399031d05368da80090796234c0e18019072e0c7a082c00d0dee3bbc0a6808d02090536046835d0d4213cc8eb828d03920d7404686a109e6475c14686ef056202342f8868b001a1bdc399835d0d4213cc8eb828d029a0d0c8e7414d811a01d40a642b1801a1bdc1ae808d0d4213cc8eb828d0d1605b43498509056113ce1ae808d2b2e635c00686f90dee17e42f886631c660d7224ac6930bf215a42f8856b0d1619a46ff86fc86bb00340b2808d0dee38a21a1c53b011a59ac0a64165811a3aca0a6c56f0ada14ec6e881be811b15ac2b6800d001e31640a686f302720d0c37b835d036e0594145808d0342002471a8e8d214236ec70a815508b612521aec343029a003437986f7011a15ac2b6800f18b205941458009007a0f2c71a823f21424b4a1a1c00d029a1bdc0469560829b3bbc046c1bb0119003e281800e811b0234006800907961a4c300869f0be21a2c0a686fd0a960d720a6c08d001a1bcc1a181a902990ac605282b0868717e42b485f10ad6308413186692f5d0536046800d0de605342b5856d0686003c62c8165001238ec7288de91c363a44126880f2b710d0e0a6800d0de610cc349868b0a1602940de82b180123bd46e795f11b810536046800d0de6555a046c1a90119027600791ce811b003437c82c90dee15ac2b6808d001e316471781bd318e554c7628009007a38ec6f48e1b1b82053c749408d801a1be437b85f90be2198c164816d00120f2c34986010d3e15a42b5856d0d16140c2848ddf18b221dc293811b1dea2cc47309553014a379c865935519e900360468ea7001a068c0a6408d801a06840a6400d829a0234763800d0d4202748f695731fe2246400c8ab8813b053400681a900120f2c70688d3013905360a68ea7011a0ac40a684f3052226ea158c08d1c52023476386030be23954151814d036e369a0b2d5531c0105360468165029a0ac40dc8ec70d161a4c37f86612ac6099c2af81271d563bfa158c14d011a38a20b2c14d011a38a43458693011a1bfc7638661058a1a848f695731fe216b400682190ad215ac5ca8b9717062e645cd86af129d05363458693011a1bfc396800d00120f2c300869f0d4217c43b88342820b06e46f8408d856256140b2800d00120f2c2b4856b0ade15b40a681052e3e0bccaa0869911a6067c04f8033011a39346dd8e6708b61e520a6c2b10b361a640e28311240e05344ddc0091c6a3854bfc8dba8d33166c34c8df105611a660dd82b08b37166c34c8e348b3738341589585001a002401e856901ce166c37a86991dc239347768157049e15dc53096148d3306e4158459b856206e477742c980120f2c349869f0d3215a43458261061e4af2158c00d00120f2c70682b111a60b2404ece89001215a404f809d01f2381477042c99b4e0ac6158800d00120f2c30085690be215bc2b681a708ce027c6e88ba28563166c15886f50592383473e8009007a0a2c0de8e771b4a554c6d48ec503050c6614681be85930ac400686010d3e180c35082c906ce149c6ed875524da14ea164c2b1001a00241e586010d3e17c41ae42b18bf2180c3508e6906ce4ccc6ed424b801215a44dd8a0707a628f2121c3112895003634986a10d160b2400686ff1d8e1d9caa298a72ac6090c12582b12a9e5c7c18e8a6900120f2cc658db11b920c6474f424b84861a2c349800d0dfe1d9c76382c90d4247b4ab998d71d8e558c04e80f91ba9090e3458693001a1bfc76387672ac60b2430186a10be2090c18e8263152a092c152431f831e35947164243801a3b1c164957331ae003476395731bda180c164868b0d261bfc3b3954509e638342f8856b0ade06e4903812b01aa03e47148b592b4210b47008cbf063e376474f81eb0f7a1ebc6f795bb0486392a006c2c9001a56146e998d69be35614c6b4def9cc656ec7324dd99bde090c6f84dd3801a06e42aa431f9c3e090c710400d85920c7c70680091d4636c40068dd8863f39f4706856b0ade374c6f68ddd01aa550418f8e3f034e32fa719c2652435381685c8de29bdb0b242cd4dd38dea15740d38dd29bab002475190b91bb1374e37a8009319e3b9a2cdc0091d463764ac08e0a8593166c0d0859b1ba63b1c76881bb06ee481c1644dd38b3639b4706856b0ade1bd4ac283110376481caa0814d01aa3b1471f8cbe829b38140a64cbf801200f4b0a8e3489e737b42798e328b37375465f8e6d0ece166a6d2ce0d001238cc6d28dd28b373b1cc53859b1d8e631c72ac3772ae5383620e80089bb7376c08d4dd5834a06f46d34cbf9cda1bd465f8dd500120f2cac98e889bb70e641c58dda9bab32fc0d28da6997f00241e58e6d0dea564c73e803d037a39541458e772aa63b146d4804d1baa38cc7068cbe9cfb5694ad84e778012039c74d8e331b4b00346d24e55837a00241e59593007a15ac2b790932a8239546d4804d1baa38cc6e98e0d1cf937562b5856f2a8236a40268009007a39da6d4c0091b5239940068dd49d1300247708de3001a36ea73ec153197d39dead296149cdb15740dd855d1cd306f4712c0091dce107c0048ee71bd200346e04e0d80120f2cab7424580120f2c77395711cfa37a40a980e9048a4a326edc0091d7a376cac08e0c9bff) (q (ReplayFast.packedGroup 6 0x2644ddcbef02fa3734c1b96ab171525a60fe8469179a2ee421d8619059111a635589cb08d125865f58c9d0c82381c4d08d090d5a0d4c5c3495b9782272c615495998aa28b451888ce929f283450488cf18910d761ae89058eba156a470c36d14d90f6e29e8db6865b0cec124832c86bb14dc296835d166a0d742968b3307b60d742968535162a2bdc92788af22fa5b2456645f78cde1aac2928c4887b70d742968b3686bb14dc29a895b06ba238457f8b1f08762d2c576863326ce2cac369838508764d9c59584a70bee2b5c46288c311821b1c1718825106e214c8ca858b2aea2afc0b78377030e0f6c5a048e1920a25644708aeb13962b52470d24f115e45f491996c915862384467435d8a6a14dc1ae8aff0a6e14b44ad835d163e4c445a586330b462cac25385f715ae230c460820d0fd2214c58796fd02de0d4c55f86b3282a1afc4fa8b4686bb256c2968537262214d44b0894f271e48340b7835d16520d4c55e829d15a90d7692788af116a48340b7924b0c3210ec9c786ab094e1e2c92788af22fa22dc437835d12d25b2456993fd0b5a16fc8e18ad08f1745f42b186c324aa594444f837f04da1e2a4b4d6c9159525865798b1d08762b24b64838911825f7442986730d5a1464c2f8ab292b70c842ad493f927e460a4accac913962b7a482cafd15e62414562838f15b5253e5798afd0d564e3c319950907160b346d08af515e2517c9418afa927f1dec463942c923f1ab4559491bb09a4fba48cc6d31e021a82482c6ab2fba2b1247dc6330e35234e1c99348917f366c79e48b389de47d424281d706cd22ae1668d6a90ef0b3467e47538f422c1a181c6d30d721bfc181875290b715045874009801238f241ec0091cb5203e0048b9e8f8b002442d429580120a52344c0090d111e5e00490ae8be700242f94411801210423cac0092a611de600494e2850f0024143406180120182147c009051d1dc60048a1e831b00240c647598012246a36fc0090dbd162600485888ea70024b9441418012050239fc009117d1cb60048c328e47002488f46ef801251da352c0092cc51a860048a5682270024089430580120c1218bc009062d1a7e00496268d3b0024aa6469980125382349c00929d5041e00481068d1700248f2467b801247aa305c0090c1518a600486a48c070b3432084a70e86231446087d910ca214cb2985150a26177447d96b28c031504c30873e8bf316b44ac83ac8bef497456b45f187160b34b2b83ad0b5a0cd462745a18ef250b22cdc633074115be1dc83f68adb5faca4b86ab170115ae06089ae8ad35aa424f455f8bee17fc33144f3a2fa13ca293c91d04561bd418d44fd8c7e4972279c9cb30b11256595853f166911a62348c8488f75aac22844699772268461a435dad922b1a1a1c68f11550c8604c8b20863f3b24912431181022732187c53f0b410b263208a128563190423441058e2a0412151d3692cfd092e3ac8a28848b02b4391423f81ae20f200cc63700310866310869c831f48a433d927c830f1abc314416582ae256a0a6c0391d2504e601d847a82371c5c4b041058a5e061a06ac1e921cd023629e911880330e0c907400d8d5e276a004c009011a006403a80d50019002608280090796234c00c808d00ae014c2818e4704950416006808d0032153403a80d58d261a7c9a18fca811b023400c805700a600346c481b30dde37e4125408d80120f2c469801900a6015c6c48cf90495006604680191d4d023600c800d01aa1a840d781b30dde023408d800d0a9a00642f8868b0dee516c39987c50a75035600c86930d16041437f8ec701aa17c4763800d0c061a8409c91ed2ae60a8209cc6030be2471208dd1ed0abd041600c8ea7001a05a4345811b0a9e06cc3778105254a1f145d1411b801a06bc0d98e24820b0064046c5f1001a180c0d982a480330064007800d02d61a4c2fc868b011a041437e8551036206d40d6919d237a07ec49f88770ea628d4775410580321bdc0828eee811b006400686f90de626fc24a98c0803300340d68019011a00340da80090796234c145856903623b847768dbb1bc6626422d84bb1931023600c868b0d26023437f80d596b21984a4c408d8032003444b868b0dea03d434981690986526200cc6030be20064349868b0e020b240464019801a06b406a80190d4239541904105836a003206ad5730c0617c4046c2a30362003200cce0d001a15ac2b791af0dea4d84717801905e60c4418795410489006600686030be2556ca52400d86ba0414350808d031e0c74146800d02ca1bcc00c80550432015c09c804700a6046c028879701aa068c75340d5801200f406a8df30f024b0c0a6418f811a0d74082800d02ca1bcc00c944b0237015402986a10ad230841908ff1120a247c27e8eae803302347538019020a0d7404686a1034606e40c7831d1456097c08d8efe8433086412a82491cad086674782471cd5046e1ae8603011a1a841b38eab02ca02343ad83990562046a0c7c019011a06e42af414d801236c44b48e0a803304141ae8c21011a3fc400681650de600241e586030be215ac2b795930032070c0e48ddd2b42393411f8e6701aa3a1200cc019020a0d740468c210c06222a00cc219003214ec350868b0d3e1a4c2b7856d1ba21dc200cc00d02ca1bcc082835d011a140c2a587670eba) (ReplayFast.packedGroup 6 0x100c346868f263200cc0dd81148ecb1f9cb568ba68bef4e3c2fb466d984a4e3c60245118a06152c27c8ad50a2223749c389cc8a232c74599899f1699137e29f8b3283fb0e641ae85030a9613e429a852d03fa23749ef9387000e0dfc26f8d4b0cda1444355876519a119b662d8c6518860fc4299451189be352c1718511277645ea288c96d19c9137e5f58bf9179a30145ee86ab304507f64d1852d0a6a0e641ae850303fa144433689590a0619b447d861109f21c24355980f12b626ac61c8c5f134e10ec36697eb241a61ac45a88af02de31ec485883710820b94096976f097a137c07c83cd07d61dcc9bd80971bf5256e1c082e30d5618446de8cab0e4245ec45a86c10d9620dc6a784bd0b7e3522336c6330cf225144ad8e071396311a288c511177a25ac4b388ce8a23140c31984690d565fac457917d0cda14445f8466d8d8a4e3c896922688d32f045f18e0717c107f6281866d03fa32146988dbd1aa507f6336846903f919b66128beb17f22f3460286ab0cd9268e296839906ba140c2a584f9134623749c3800715aa27366a58b3316522c341f88b4493470e641ae85030a5a14d44d189cd16421aacc078ad915de425459649cd831e1aac4b4935d2fb9268e5a681fd1666267e9c78b2892d32b349c78aca831f2c4c579818f16291dc635586a91a451aee3b386ba8dc3192497143999292142c284836b0732252428585090a061d9c348866b1b8a174c37686e10ef225a40be988303be1dc47ea8371037d25a64a487670cd61be42e4839f126d0fc61f8808c87332524285850906d60e623a9c7532ca90e664a485c90ece19ac37c8399126d1d4e3a987a1acaa1e8429f8b0492c31884331494d9dc6617401948d38d8e1904469423b806208ea4a4c35d11671d9c2ad456d87122b3210cc21928050d76482832c8667233c02489ae865b0d7429685370ada0cb41998d6b0a5a14dc6038d6f2d9223143ec8c67073259144d7816f23610cce29b856d06660cb46cb8c23190622ae320826f242921ae110831c8ad716b443543338a6e0cb42b6853506ba17c41cc8333179e30dcc449645118a05bc3ec856b03c50cce29b85350ada0cb42f888ab094e2a441cc88b3129224fc2a0833317bd2526622820d177522ce29b856d065a14d42f888ab0c2610ec16488b286672924309843b0d8e0b8cc449645118a230c0b881732ffe1fa433885650ace3aec71583330e0a1dac0ab8bf2916711bc45986131522268c4cf8bbb059a497c3638903118a230c46088c90b5a1f643f4885310064ff4b7e8533092e12644b048b395222924309843b05923172455cc9f18a610ec197c61305910cb62b6852d0a6e0d7429a88b31ade32c46038d6b2d92232440188c30fd2231443287d907121b1c3098a5914aa22acb59848f19ce109424c84f531062e4416d8337065e0cb484383b289eb09b42ff860909ea594a459c35d0ada14dc29a88b3199234bc2538d9702fa308c3638389041a33f432089e91aa2497446187e92d562e948df8e5d045e494c6c84603ade2180a459c5370a6a0d742b6852d262217c44a484a702fa22cc5e78389041a180c6548bcf2d92230c3f486c706a61b4c5bc8e5d1bca33142df8cc08c0718cc29f93670bd6180a459c5370a6a0d742b6852d262217c44a4894d0a6e05f41c5893f0a820d4c4b48bdf16ae22cc60f97a3080e48744dac4ef03ba1212459c5630d86495446188b3091925a61c5893f0a820b3426486130c661b1cb648903118a230c46088c90b5a1f643f4885310065d94b7e8425093225a45bf892927fa25845d04969866e0cbcafc83b292c30b3411985b10662585c15d494d8c2610ec25385a317f61b1cb648389041a0b3446288c319ba240c3f485ad129a3534368864d2baa26d4117826d0d7e620c5c6494d871239744438b8d04da620a4a4c63302fa327c5f6843b26ce342cb6488c30fd223144328613091e5acc66985ad27fa34ac1a98e5d171117c63f6855a8adb14b42f8856d1ada17de2968d130d5614d465789a1180915b62f8835d0a5a15b447d86330bee5fac457917d12c262244a4894d119d2586b648bb2928b2f8c4e58c4891f731a468b8c0915d20e042a3983b1a7515b6296853502fa23ec2b686ab128a383c5e249458d56493c45b88af10ca45f44a1838b2fba3684601848f2cae4a0c5eb49438c660e2c53c86c5244915b65f196c911821ddcb55856c91f72ba42ad467d829e58522f8c35d0a6a156c2f8867d12d2626a33ec53506ba156c2f889610a22250a2dfc6b70b7e189c9ba46798d56383a288c6ab2fd622bc8dd917d10a222dc432938f094e5424308838b11f65f749138da10cf219f44a295750a225ffa4a2cbb1175a14cc94196b292870e2c4e68943128a233c5d749cd8c22508ca9249618a6a0d742ad85f1013225622f8c5f131361d3c151d38f0d560e2c4b08bcd17f21864925925717ba3074a01864d080e0a8a4b0c38b0d8e2884459c2d928051d3e0be89608be3273445986330d565fac457917d24ba22ec40188b710ca4e3ca84817d0be20e2c3a745f18be22f523a7c6330c225acc2d6874f0be3500c34785f08e9f0c7c1b8940311b6535c3a7976093eb0bb4a0148b3aa1218cc308817d13b62f045e98e0707162f841a9827706e22d4c45986ad080e495c5f449dbad9223043bb8de0939b)))) (q (q (ReplayFast.packedGroup 6 0x2d0c9f982f515411d3e3a285d3274e493c3d088b5090220dc355870916862cb42b083d309964e7a3a2c7e30d561c242e985070ece34ecc078cb31726186438e88b50e8a35a4a0a8c088e8b1aac65986190e3a22d45c987090c8a31046b18a811811174e3b385d30cd6140c3b385d311621ae4381869104ca1d146ce87588e8b1d9c2e988b10d1a140cb7f45d38ba618242e89249307d1cce30c85b38b661c720fac1f50ab5182628185e68aff27645198a5d13122a22283c0bf0a0e171c3b385353025141e3b3857e89c305a49a742bd81ce5dc2052c4e309c212c425984af0d3614143698507014a003c28184c908de120c2fa8609088a1ccc4fb853b2216459c8af90210e560af40749637007a205c40f92c30e8a0904035814702963fd489583452db91d1628385051faa56ac7ae406380c607aa002c4bb00091afe02480df1c45165e31e82330b2d1a667c583291ee119fe34c92de8cef140c003466d9292155a301c9490aa917de23c82888bcf014c98745c58876274428bc26d26590e4eb018f9d0a0a13ba1a9c8b5106e22dc412886f094e186435583d327e6470c550940d097a093c212961e85770e0c85242718eaa46a2118c2bb18960494690931f162d049615d8c4b142e08c46879135024908c611881259a3e171412b83530c8204945f286c7270508c615d8c4b162e17145c183530c8204945088a1517ca1b1c1c98745118a230c46087e910a65e6c64b843b0d7e4a2c28b82310cfe12ac25682a904e21dca2e2cb1705765ab462543538bce343c29f85411a06333c58b82bb18962f940be925f11861fa41a98d1f06ea535cbd18d1b1cba5aac5c14353962e0aec6258be524be23043bb817d142e0d4c09285c48bcf2c5c32082bb1896049450b913514e6347c5f2838b06da1b1c12b969e8b8b095c38e44df873e462a260c6e330350aee5f282ad11563482156c2ad17060aec2608d1e855b0ab426f91a91a3d137e0928952855b04941568d2109be245468f44df8ec20ab46908d1d0c6609bc90a8be4855b137c16e81251a3e0ab4a4a44df85ba1c3c09286cf0eaa46e49608ccf192e0a64321826f08721fd4b9588831a3615844428d1909be3472288c26f11b219c433a89e712e1137e5f29815126113065088a150b92233c68e446da54619da223c38f05c61584357889f1186489a00cc01906ea1c645e384030d8a111c1c592271182214c4618633003209dc452846d2d5a5244b55853702de32b464b8a8d0a2911b61ba86c50e1611b425284c11bca610c28885e7132e14dc26f45118e3232d2236c6c50e16325c64a8b6b0a6e12a46f289971931111e00c8375127a281465c401988da0064223837b127a111ca4885371971006623684470716100c3629227118a1f6428885ad0b8a5edc48e8c9519325bc42d78c891936236c11780188b8b111c1c584032f6e524429b860319591446201838b08da111ca4897b70a6e1b1491388c510ca18ccb5985dd09bf4d9c6564447888e0df4260c71916e1111e223840288db1ad461785372741100e1e68ca919461d8c1e68ca91b3e328a1e6caf50806328c1e68cab2d5a11b45b6432d865a1552236c3710d5a4aa41bf8bc3306e190492f8ca722fe230c31082c50fbe5d9cb524469a32a1ddc4688298880730b413789b9136e2f0c17192930fea4a8c8dd87d910ca23243fe8403194a497c6558c7d194e1f844c28b85135e595c19d8155081b0364ab4440397864a5c61643cd83e21724653800712090c3e3ae93de85cb1d54a8f42bb8eaa5ff2152c17f30a10a8e110891884b7158c3648879115107fe174886a8273052409c41fd86d6188413b83712d4e0a9413192c8811b02345a6418f82de0c3a08ad4c32bfa1032064c27908d9025e29f8ab4811b137c594403587320d7428184f903fa00d4003852d011a14d40c789bb07320d7427c850303fa00d4003852d011a152c284850b0a6a063c0ff825b0d56603c0648cab249e22d441b84bd09820454655924f116e1f64526817d03c2077c1bf80c1091e0b3415d8231012d03261cc835d0a0600d400384f90a1607f4296808d0a96142429a818f301e1aac0ff825b0e121b34bf588b5115e20dc420885105ca12f426098112eba045404bc6ab2fd622dc3ec817d069607840ef837f0182025c64980c9059a0aec1198cc6812f03041bf86ab2fd622dc3ec8867241a0f3407e8773012e3cfa12dc61117de2ff45e886ab301e493cc3588b7116a306c4328837097a0f2c4af96b283ff001c6598c091a2e1aac95497eb116e1f641bf848f059a60dc67484f531062e4a0c7c9db0c6605f4308870908d21aacbf588b5115e20dc8be89432fae129c5e184bd08760f2c1e9878b17ea07fc5fb408d8a5a0e641ae8503006a001c0fe84f90e12023429a818f166e2c045968b21241a61ac92784a70d5605bc5a188b527de1f7c560833705b6505417d96e31691063e33c818e811b14d456c863312d211a201ac1fd07320d742968511006a14d40468d130e9e34c2046c1fd07320d7429685110a0600d429a808d1a6e0a8c6a9408d8d560e641ae852d03fa144401a85350a1614242a584f90e1219b42fb8d6d1996023408ad76f05de500a046c6cd094a05f40ef87651b26032467f853d011a47541f593e281931b4406380c90116193420485c51a0e1694c38825b1d9e) (ReplayFast.packedGroup 6 0x9ac7c8874520ce027481981db0ec902760b3874520ce04ec80a81490142027479e8d9b2c46132422d891121f5027609d901504d63e443a29067013a03ac7ea9197085e440487d84d72bca122c08e413b84d63e443a281dd02763f6c88587e720cd1676266816482771d1483380e702761d14833814f03d504ee3a29067029e045c1358f91221a075c81987bf0f821e9496894790b3a4414c16910b2cee4404b01845708c204ea2cec26b1f22075c3a29067258602840b0859d001e143421792850ec306f4885459d8e8a419c13588791f2109ae3a2906704d640cc3b081d9202a0524886910b034e167479e4765834219923b0c26b20661d1483389090cc91afe44c8fda8a930e2c2a4426b8e8a09ac35f874520ce3a04081876102ae055488290df2cba1364bef4761812a1d14833804322191d3e007850c8d7f1d143b2906686573924286426b82de49820c1c329026b0524a22409d8d7e0cac1358fdb013a04d48828159030640cc0e781d903b6419c80a910d1f22134406c84219cbe3faa135c1832066068c8854135830640cc04e81351e7a06640d28335263104d609a809d04d6139480a86bf0296108235fc1830e9d108688681832066419c21081db1f221676047804284d70284a5b418383060284a5b800f21d1060e0c18457013a090488281590e8a419c1358f3d0016442a135c7452c46419a005c45708c206e487d982d1fb6039ca20800a830704d404e874520ce05540c18f3d2c46116c3b04183813a1d14833859d221504d609a826b2066440404e8335048207a43d08f3d0d7e3e4420b962d0306405235fc155082e1afa2cec1e90b391e8688581e9013a167619a81bd263109ae885826b2202069c09a8f3d221a405426b842103b63e4423e95eb0f3a1ecc7f581a31fb510860f4832b813a0cd449b426b813a0cd43a28a848307077449b41358e8a419a04ec09d10d6442a090c19f2065027686f874520ce3cf406f8261213e00ec0408089010a3b3c85b804d04d2443c1208135220a0274210841b21f644041de826904c202243789638813b090486f8269221e020404480851d9e42dc0268261213e00ec3a290671e7a037c09a9105013a048405087812586442c442903303b2068c80a826b1fb5048683380670292055c0a79015220a3f6c48b81dd02064434819815b02423e4426491012132221423e859d07f102763a290671e7a037c130909f0076020404480851d9e42dc0268269221e09040508e8121e21e847c8809d202a075c8198135220a10940c1814f1fb625dc7a888850f221f3473995948307037c0c190b6826b055c2139614813b020404480851d9e09a4130909f216e1d148338f3d21e2037c88781490656027488295af0f6a04d4452c4d12219027604480a1013a1992442d59b1e791e8615b90b68e9f1d3c8194745a1d206d488544d989c60c5a050d10b014202c63d090668143136410488852066069c79e80df03d61efc961874509b2221481981e901624054050943330765012442c4d9041255f479e886b837a43a226cc0b1202a13640eb903310d63f6c0a78885037a55f479e48858162405426c887983ba1992435c0b1202a13640ee87e78376199226ccf9109b206e479e910d08f208fa26ccf9109b240cc3b2c0d91fb6053c0f587bd2566510c23c910c89b302c480a81a903b21992036c14f00d913560d181b9117e40ca058c4d5221606e479e84d50fce419c0738149221607ac3df92c30eca571c05890fb08ae580c880910d0d0a13623b2d10b012213660d1903289ab1f9c83380e72216052473f8e7b1fb603ec26a8f3d03d647f43de87bf0f5e4b0c3d2957b2b52004425286cd05b61acc3e388352c0a3e44028894909f256ac25e44d59fb603ec3f3906701ce39fc73d886b220a443443c96972a8e1ef4afc86852b4647f495984d509b2440416d86b308561f1c41a84bd2242090419c90df02da3f543b248798ffa442a435c7e730511ff60d390328fcf1d3c819810122161534886910509a2237c3d892c30fc606cc79e47e381c656623d0c1b521d11d966d68f908ec3580c87d474f833a442a3a2d6051f211c0e8f187bc8cf7093c124909f265242da104c149029e40549e98fda81a3069c8854087a632245c332404586e2034413b94d702fa18b42be87031116088c93780bf008a0724053808725490116316837101a2535c0be802904ee222c825820907ba19ec2be843702de088c29c8231167a2cbc59c861500891c0e1b894d704ee222c11180bf03461c0a2bec0d104ee0dc44458223017e14d42be97010e0756dc232457d8a0e07e41b8827711164fa4937420986e2034493782771116088c104825f017e4f6cada94030c8e0b5a068c0d107bb0bbc0c093b081a302fc1b8827728c203443ed888b24de097c316857d27621a5c1ee865d0d7915f605f837104ee518406887db0302061463a803287bb0344a0782d7025603d4a9981bf07ba4ac20fac57d03ea1724560457d83ea1d9c2e489350ec907d63a285070e9e1d842c381f500ea59ba0fac7450e9e1d842e38767002a15f477987031c9207d23c5c61b0ece1af23b0c5c90a0e1d9c3b089d90ec91d862e486ab0ece493c45a876115121d960f883990ab11d8641b84a707a6487a3a7c5c90a0e2c043a285d30e9e4e9c92787a1116e22d4240886f106e)) (q (ReplayFast.packedGroup 6 0x9ee46e827a846b1ae483f8628826f5e8c929840707fe08d493a8137253509ee327927904f657f4148823b27fa1bcc4da429184f6101c11dcc111af608ec6ba427b91ba091413d81a9130a35ea13dc64f18221df45f64279888a2a9c4ca801504f209d463c8f88848b101c9bd41cd8c5a182c13c81cc84871b2c16691c90b2e48842ef889484775a6cb6b89fc841314a43e441a98306193c0d4820911ba56445da837f04621aac11d800718ae1b3416686372b220dfc4c689910d9e184435c97eb28be22dc45a88bb0b5a1f6494f87e910061c0419a84250766039c48e8c6b2d3616d429996150a52502415a8330847708c435582cd0c6e264c32787132fd6517c45b85ad0fb24ff429985af09ea434c6354209830608220d4c1830352082646e8c708353060c46e81a1976a24ec5b041838c9e23fa0c0c6b32445059e29185210bfa12d2004c6210e2a002414a413d889e05fc456413ba90617ca09ac61b0d7904ce1ba9802814705f4051412f86ba1552090c25104aa196a070c00f0605036e33f84e7277102d606d80b511962cea05ac0db016a09c459f40b581c2036c35a80b515ca0e143199225118a2304315837d128208c49ca93ff165e2be4253893f2f8e17142c58b3915721b4c072d3ad123a10c4379950481c303841ac8b3e81c309c406dc0b515ca036c59e88f511e617244678b3a81b72cfc59e82310d5602d457296a3159d033619f83412c5d02d606682e5016a172459d40cd84622cfc0708b3b01b60dd435a939515f2137c066877b118e5b2456740e189be2cfc1b8893d167a08c40c48b2f02de483457c938f164a06140c0871711ee087c58486a50c9209ec4a640b5967a194c56780e106fe60dc05a8ab881c32b3c720983727262ae206dc73b159e2cfc59e8679046103360b781892dfa2cba05ac27706e22cec1bf8b3d11ee1ae49a8974b08d605bc0c28231165e483457c926f01b6222c1518b25111e2cfc3a486cf0c96001ca4c92130df502c608593ae8143040c09f965d09b101c60388f99036a3eba038cf9901423e547c180b100e2090c7b440b1a2b60394148800a80e3014c7b88149007202847ca80571f4e01547c580531ee201c4039834905e60044a0d87a909a6380c7d486f91f65028602a80531ee21a6409080cd014202c47b440a181c23c0c01b812100ae3e9c0128075025e0914050841b082a3ecc7d183e128f6582c22b8f850ae201f405a40a1824201540298f8b1ee2052c05081011eee06847cc412f835e3eba070c1b71f3103360978f85019a0a5c7cc40cd85e6008c0978f850242015402986991f16091c7b8814b00ae3e9c02d8f03006e04d47b481330f6a3e64145800b01c2260406684151f6608b47d1413585e6512a097c2f71ed23e640dd8fae8243015c7d380531ee2135c7d840b580aa3e2c0298f7100de01cc34c80b51ed2512c17995950f9a1e4449580d185ae002a05ac2f70163507409940a1848e0ca46fe409d8f72618a005d10b016204d409781211e7a037c05a9033013a0824050910b03463f6c068901501f6002c0f5866523fa062429785310f7e0dfc5728af9167a1e946d18010801704bc88580d1202a002c88280b52066068c7ed816d02423cf406f809d0412028488681eb0e060a4c2828b3b000e3afa09ac0b5121240ca097d10b03d24c6405a81a92065048688587fd016b43a43b080b481a3002c882809d1d02060a05ac00b220a02740508f3d01a2059c9e990150242437c09780b50a1904be0059105082610cc523910e82430274005910501a24f4c80a8f3d026a02242098433221e58b41278249213e53ec85b40d182763cf40b7800b220a02741048fdb01fa04f480a8121026a104c942962d0f221ecc068812e826b002c88280a1016a473a090d0df1fb604f480a813b24fe1e4409087b3026904f67ed813b02de002c88281e9013a028474081610306437c09e80e702de002c88284330856443c880928521521e420c1c1610de2050209dcf3d02de002c88281e9013a0284217813b202a05849e9813d8a1a003c0df413b8202002c882842f01ce027410480a1016a52dc8e7891121be3f6c72f812f030642dc09095ff08ae163c1f088e70475048654b8790816b040404e8209099202d2068c33b21be19ec37c910e810f537ca21400b813a002c264910d09a24054b5f84cd220213e40f480871e7a1084819813d0556442a043d10d013a082400584c9099a440407381eb0f7e1e9426890152d7e3f6c27c80d1206651e4c16845f2215002e00591010832039c0b2400b813a442c10481e900c6048480a800b206606a4043400b81ce13e409d84211e7a3f6c07e816523fa01a4c16800b2c0510867ed80fd013a082406f962323fa115cb01982c827706ec874412189aa1afa031c7b70f5e213c3de806309fd027604e910508461d1483381211e7a037c09d9015221a13440b2412188421d14833813b202a052409087af09171ef41354121827640543a29067113204740908fda884304ec80a809d114a4412135c0e703d502763a29067027640540a480e7013a3f6c210813b202a02747ed874520ce039c1358f910916076c87883a521be05b488681490142135c88081eb08561c0a245d10d0276405404e8fdb0e8a419c07380a12066551cad186852bf24404264842b239e0cdc86f409da21a) (q (ReplayFast.packedGroup 6 0x15f2261c01f0c05011600f8044865b007c19644b5803e19b2064c01f019107f600f81fc86bb007c1ae449d803e25221ccc01f07310a8e00f82a28433007c10c4035803e00d2243c01f090d117e00f883c8813007c204444f803e31e2222c01f0d0d108600f8a7287ff007c2614237803e08da1b5c01f06d50fbe00f96ce82ef007c0bb43e1803e409a1e6c01f23b50f1e00f92488237007c08d42ff803e0bfa1bac01f28e90d9600f89be86b7007c76c4359803e1d7a0f7c01f03dd089600f82248677007c8bc4331803e4562188c01f22ad0c0e00f872284fb007c13e42e5803e440a161c01f219109ce00f8272856b007c86342ad803e42f2155c01f21010a5e00f907e84f7007c82e4105803e0412122c01f2c1d08e600f8fa083db007c7cf418f803e4a1a0b3c01f1f35049600f8f8881a3007c780409f803e3be2045c01f1de501d600f8ee880e7007c44b4071803e3b92037c01f1dc5015e00f8edc80ab007c8f84033803e00ca029c01f0115014646e80b4808f1bdc39e4025a1820ca488b40218a5a059a00fc01f004201bc023893913f1008e00382908043008402a802324d2014402b84850716280a011c0550042194c00f8057004a014403a8071229e105c0298fed00e6115c01183e12299014e010801f00ae453c029901d082e014403880dd0f3e454a039c0dd093a20ac41692b32586510cb1d903d033e3d32011c45b22a206e47a64021803e015c0288021090a432c4f585c91406174c4f188ef0a7e09ec4f240218b92008c0108a0300ab007c023c05100ae432a011c01f0042014402b957f089e1d042d685c72a5647042bf402186fe007c02b805500a22a8c24290cb22d2433c01089f30b262314460835b10de1ddc2e389ef0046255c5004023a58226c48e189de80434a3c93589f2803f01cc3ae805100ae121406888e500a2015c24280d1013e28040398125031e25e446680470042007c0118025119e1d6c939418f804201441ca817d03d9049646680470bce17244fc800f06ca233c4bc40d180e6027c0688a51016a1b54533856314de4fd454182311382264c3558619261a5f4445740d180e6027c068853d14de02d451d85e70b9229ac007861106ca14444c940d180e6027c53785c9046236e45354073813e08e40c7807301a229dc9c7812481a301cc53b809f0472063c068824500ae54245228a0715464df43618a40848b08e404f80d1031e150402b80550bce491c37986d30b524d0c251918d0d8e1b0c4ae4073813e08e40c780d100ae014c039967d00ae0144527924b079a14d41224073813e08e40c780d100e614f421f805100a64e3c91a88c111d2214c0f8952703bd063e068843f00a2014c5558a6f0c12292c3b38901153e07c40c781de8473027c11c8a5b14de09ec4804239847208c4507827b11d108e604f80d1047229dc528966b147648d44608777249e27049fa88f68473027c068805700a2014c11c8a5d11e207c40ef816f02fa262c14b967d146d0a5e2a1918e84f7014402981f1300d08e602b80510a5a0912068c05100ae1214010801f004600945018a0113d603444f282390ece49ca11cc05100ae12144ef805100ae121411c89e30d8a1aac319861130da5d344bc4239af662392068c05100ae1214501805301a259f44f140d1a71e277a04fc763013e1d5453b409f8ec6014402b848513d6015c012805100ea1ad406885e70de6003c9ca83e104724cec04f40d1846228ec4a086c50c022942039c099146501be329806f00e60b34068425d8d9627b2122cd7112fd08ce0e297f30391029636c864d0b564ff4219925304ba0294bfd816101161bb424196c10c0a0502052d3fd0c9a1bcc34680a5090908263298182835317240c1d8350c9e1cec0d4827b24f2060c5f58099181d060e155827b234606a40c18233041215c42078183035209ec327927923460aac11982090e764a5cc3e423398ca0a5c68942098556060c13d91a3262a06a4119864f24f21b5c1048c5118ee30d435584a7302a493c29988b5282a03945b14209852e08241228d2284f344dc38f42338c9e2a9c22282ab030609ec8d193152bfa0dfc36b81a90e2604dc49c82790ee231dc6918d8505c609bc25382328557193c13d927903521cec69780991afd08ce31e86cb0466577c9e583eb0fae0b0a13dc1a9030609ecc0a82ab1906308c6a88d2f1b161c3c17186cd094a1584357889f0fe64bf2155c8dd0352060c637827b302a06a41e382ab17f24a5c6a242ab91ba09ecc0a81a9181e12943b8909484f706a40c1827b19062a7454c8c231aa236446978d4b094a08cc31e856305c61c3c97e8a8f128e1fd43f9833b067a0b2c94f889f2392166435783ef0b7509ee46e81a9030631bc104827b17f20a5e89b93f684f71aac2529095181d08265f58d29252e4bf45478d230fea0cdc94f97db170d06a632781a904120b3413d4295826e101cb60427b8c221c3c31b826f070609ec38e86710cea0aec14c80c12e2a1fd213dc26f0c6e1c3c45b88af0fb246ecb29977901825c5211dc7e1075a19d43f887fe82470b3412197730245082613d8209000e06a41488383059a30444509815173635ec0c88242841309ec0d4870f0c9e2374367959106fe30446ba8d4104760ab4171826f059a158430786cd094a1abc104429386220b5a148c1f11209) (ReplayFast.packedGroup 6 0x523c29b97b72c921ae4072966d053e0a84a4985a7015a02ec06482370212184ca6081330c66088c18f83fb118a0f2441283cb281a31845ff81231ab104ce6398c13024635f2084d4c10032331c609812318710206060837d044e02041a2831a8103020406096490c56523c29b80e50ca60224113837d010a09c435c81b9035e049c1539719053e261c0648267063a53e4b57891d0e021a8c1f4850d07921ca4414978b1c3903061be857d06fa18ac39c8133016e0424060804507ba0394329837d0a6e069c9d894d70d2e00cc0a09499243611ec00a826707d25d84a5b87291b96088c990858d196d05060608133034e201c1bf80e50a6e0f7405b837d29ae4ec434b868f09be02ec05681090c660114bd4862b247a050400c8613039200542df831f118a230c41288650fd208a41e596070b5a0b3470942298c26117421d823c8393520caec8263296e5d820a0d4d700661a8c34b8653099205041f395d90e52033c0e490f51435072632986510d160f0c0e48223891e4c842c68cec83930b346df932125ee163419b8bca828300542df844f0afe19443ed83c309d904ce08480c1008a09dc1ee97a901ca194c1be862b0e222edc15382c52932503c12f812b00a603d40e481bf0a6e05f40c286b5210604cc1118141280611441b9869705620064309822885631ad412f8db30de60e4cb03423d97fe356472e8b8e845318cc75f91bd0bb65d8446285ad164d04ce1be80c10e222edc13b862b054e097ca41940282130304a0580c1280604240608045047a0f9c07286530266130439383dd06fa1c4434b82ed2906576412f8263176e1c0405b94b7045200ca11ec0e50ca604cc06084c10e4e0424022827707ba0df431596a523120a9c34b82ed016e00cca4c845124360fa41338701296e08a6394851e82670304315853702664fec04c9878826f08c46bb8a8719790426060804502121c34311853704622e7460984a70d660b6c19b8c1328061a5c1c385bf240635f2084c0c10c4614dcbd48d5e81830df42be810901820df409b853730366244574868d2e5a0c8209bc1090182039432984c10a62357a089c107022606fa084c0c106fa04242be837d0c56135438c8cbc82130304084837d0c5615f462a8c730132600a084c0c101ca0df484187630afa184c21d870d173a29c453a82dd2b7e4f4423898250c6e0b3413782bb0fea0cfc1a08a8b2f8a1032060c0e506fa14e435a90830ec64e54084823d01820cbc5b882cd11422f1a060c38506fa18ac84186b5272a1d8c07285eb0bba10ec21f8019018249546458af9026e32da060c385118a23043ec929f10ca465422a8b69155e26bcb598137018208a45ba83d5090908f61be90830d6a4e543b180e50c6608f43098b8f05ba0b349e8847105620aec1648341087a010a11ec26f242a2f12084c37d21061d8c29c8c6106fa420c3b182310b2604241af837d0c56420c35a93950ec60394319823d0a6604dc263435f86fa420c35a93950ec60394319801908764d9c62b42e18716546211ec4a70ac61b0c947923f118623044b7897316b6123442982df05c2145463f851282130df431590830d6a4e543b180e50c66150448780b5187e1b4c37581370a661b0c2c68c6b002a042494f83d52d82113c09291f50479042639d88c52f1a4892072c37d0e3218ac2c988cb06fa347413886b5210636042a593950e16356c65c84a701ca5ab41c59403181e2e6416c833711a6083435992030e5e33bc09b8d7881cb356c65c843b1b023474637835f02122e642ca872f0a821b4c0728cef1ae604dc30b8d7924aa461428b88c48b2b5e7c8c186c30d8a1dec6bc8d3f118e546409b8cee8213129c35982dd138617a469f86c31af204dc67785410211164e1be87190169046e0be8277023508762d6821c8b1756fc5d3457f889e049209bd25327fa04dc9948e3101760a9a2a5c53109830df431584c08a731ad44a043738da216fa196c0230a96327a011c3730a722daca4b88bb100622bc8be80231942194c166838b2f420ec436281e9080608c4281832c8a732bcc0118ca10a725ab4615402395e608c41b9802304622bcc1bdc50305210dce1b985c919390dce2bf8ca106e60dea0fec5d103f90dee64d863d0d860e2c64f922511821ddc1bd8b6b0a7230ac235895719310dee9e18c9e86e73274650857f19361b0c49e837306f62daa1b9c93d0fd60dcc615457f993a1aec118454b8c561a9c1184539922a184430a8c99193a1adc29c8c9b0da2277229cc38524aa23042a58c9f135214e22a5c8c1232a38e4adf8b6a8a735a1c5b543d587d6580c1ea859489eb15fc29c84f51a2d14e62c58d130afe14e42a58b811a2a31249348c7d06fe344430a969c8b1715fc29c894f1a29152e1bb854a8aff0df42a5c54b1a2e08c42bf87191a2915fe29c89448a9715f42a58d148afb1d54841454b8a7231245048a0d0b92233c68945398a962c5226ac5390e710cc619884d48a9709dc5f1931f310605f495480451a2e2e049d8837f192a1b1c34786410a4234549d085370461148635686192d3d13d627a88af22fa497c5f144f59a2a13d44ab8d1105564f0c5c044f59a2a501c64a40a5880e029226fc39f100d13662a7854b025d08d6166800a803f007c11a41cd803e0732004c01f001104f600f813c825f007c09744d5803e))))) (q (q (q (ReplayFast.packedGroup 6 0x20e05c80831996143c05d81f5199902ee4658cca8173020c65e409780323332041c4a701021ac42b0870d153626248e18dab10d221c4211885110765bf455080ab01220464041884b0f7613fc26798af02e9020e0718082810315c45bd8b8b1526020454d91c301c621a4438885110765bf455080ab01225ce43d480838f2602ba040cb7b173a2e2c04188b71582493c0408ba881072e2c30b83d310de20949f9940d049e038c2128097012651f4041409797160f4c30b8825281a10ec07180970ae22a4c49789330ac20aa44e88477093e1e3c41692c3015620d442895992a7102ae25383d31542054c25e40978c2e2e2c1e9892f126615848c1898923aa31b442b88550ef616b41278427104a20dc45c940d1542038c0a987810f96020c15489d10c5e2e9c04b89571751025e125861d0cc5020e1008216810314dc61481f10ab1010604b8ab6807f174c281812e805702e411c40198c560df4060948f003206e403781a32d56049c09480810a6e59240728653008208441158083019200cc11c803f021202ec369949900563b0405584372642158430784c72ffe2314c448bc681770304020822b042200fc0848019024e0df4315948f0372020c11c82c500de00ccb2481a32d5614dcbdb80e50da600ac9908633046215ac111403f81820064093837d0c56523c0dc8083047201bc0199649034604a404082710a6e039432994991d8200fc28f408380320304020830d0456084435c8711021212c436986288083030400c871106fa18ac1bc948f03720a7c04181af2c9214dc072865300de00ac02086ef034609c4b5781e31c39020e34b86950f2a53e2037c2752e0500ae060862b291e006409381b90252020429b964901ca194c1be8711017601bc01580d10bfe04dc04181090422048c1e283fb062e1754286851c82470a7c0919499053d020e015872908020fa42c78083024a282a09bc91d04564eb42e6829f2c06048e760848681a30304315948f003206e41be8711054e0844115879701a2042600c815b0c560304a4781af034609c429b97b72c92039409196af03c23afa037c7110c56030400c812700de523c0d181b901020df401982390dd61cfcb2340bb839203240b3401984e218ac060948f0a6e5edcb2480e506fa02ec470831b23da084411582210d2e042409b8633003205041188123044e4fcc9708ebf070a21a4375917d052e0c7c0e4c64d26d505066318122826f0df406080bb063608ac315948f0a6e09c46bb80c12c9218aca4797b704e20df429b80bb06360844084813711c2072209bc537028104260609649021209c409b862b291e14dc65e413781825924084832d06fa02ec8f682d9063608ac072862b291e14dcbdb8633196a15843578bc7195a1b1cbc7925c82130304b2497b70c56523c29b837d017628ac8f6831b0456088408481370d2e08c46058d570d8e180405a8ceb0dd60ab4493413781ca042431980c106fa02ec18d822104560844470862b291e14dcbdb8231044e4fcc1c2886922fa49543a19889073a5e8c606410981ca03041be80bb063608ac10891ed11c218aca47853704e20204bdb9649021104ce0f785052ec210b48fa410985b208c46398d5f182604dc6bb870f094e1714413816f0ac21abc00687c9015a06fc05a84f90d9607bcbb085c31af902ee1be80e5018218ac1bc948f0a6e09c4bdb96490e220cd405d821104560884aec810903ca04cc114879501a202dc11e82c5046231cc6af8c13026e35dc1c085c502de20040df81e9076508f60158027016e08e2114c0e50c560304a47853706f25edc1be87110dea1e5406882238462089c11186c70d862ffc6058c0d18da4ff41ce42278c6631ac6308bb50b8a231492e4223870a489c462886f27e6123c67586eb016904ce07280c10c560de4a478537017604240f2822b2bb25924388832d02661c2c3ca84a3178e30bc65a86c7088d079613b9351030b061415141338e220304b24862b06f209c4072948f0a6e02ec110822b2bb204243ca80d11602194c375851e821309c431580c1291e14dcb24814101825edc13880bb045618aca4785370266318c75f96ad042204240e4c561046231cc6098d431a6a4fcc357870f0d9a0b8cb7d410981825edc138862b291e14dc0998ebf2d5a02ec1158c6302125764110821106fa03941bc86332d2a08c41c293f30dea21a40e4917d063d0726c4388da826718ac07280c12c925edca47853704e202ec108822b024708c40a081330c26072421d8c6d024507266af8d5717fe1abc2c0927130b504ce118814107a604cc6ab4141803232f2099c3d30876048e6bb983d1a79042631580c1291e14dc05d822b042209c4bdb964901ca28d4329851f26420064247823118da338205dc0c10c560de437b837d0a4e475c174869705b20dbc19a80bb0102481413894c10c560304a4785372f6e592435c80e50462048c3858109195a32d45e38c2f0ac2183c357826f06ad048e329851f24a604ca084c48f093204242638c6b24a6163429941098992194c0848bd924a63232084c2cd0c665b246269645119257e4ad340bb84e203041b7837d23ae0204b5783470c561a5cbdb86b901ca194c38880bb2932486c0398ec1008206fc0f2872c817703041be91d7064609c41b782e90102481431583790dea1bdc29386a30d2e) (ReplayFast.packedGroup 6 0x371c0798daf01de1a4c09f40ef8aca13242728ea91d3a3deca6e9634810f058407380590ace159412a8425010e390c12f80531d8203cc6e38daf009200dca67808f01621dac07c813e810f095401d80b106d2056c7048dd70f5603fa03cc0431d0601e4750842f06ca01d40608ead1b6a097c72c8e43010e4ee40e981d102323a52043c03b0ac6158404380b1145e207203cc0f502ba010c7418059084601e495380531cb20904133825f009a3ab472180e500762204431806b0f0603746d78e871b8d01e62b2843108523ab474e80e510f62054b418ea8808736642b2856302be09940218079246e10bc74e80ef1c4e017c704875901ee07446e340ef84ca01e420980ee82470a3472140ef9d42039c2ce8ea8808703d407780f31c4e371c6d7808f00b2010c7544119856e371a084c41f019503fe2b3856105ee086a072c5630ac2095421385b8819715942b084bb07b1032637c8eac8183096403a40b189ca3a740278059010e106cb0e4093874a3a0a043c5650ac613242728e9d08360fda033c42f06ca08b41318031040e0dd484d95d280cb0e9474a405980b2389c0a48df5029e375c0aa8e8302ae3a840a28d990141016602c805f1bea051c0cb8dd680bf072c058405980be019c2b28e0900b23a0c0ac815102963a846eb8df527a6056c75481d1099213946e38e9d00bb11f404340599c1202ac6eb81471bea054c75080fd00ba01642b38565018236bc078806510f61dac04a8dc703a2024a032c6f91d5a019c03285630ac216e2060ce090156375c0a98ea10df23ab407e805d00b2019c03285670aca158c2b080910ede21f42dc40b9812202ce0d58dae815f065c70440ab835e3a92049c0cb004e4b7a041c0831a4d0206b0a81570292137200ed4370435000e073847300050036006801d0a0e0034022800d003a0d345ce8d83010231ca00ec093001a006400e8045190900760228c87003a024c006804512762ef200ec093003a2d9a049c57101062a4c04986150e3a212445791bb0fa6162a049c0191b2e183c5d4800d010615846c182dd0032129ca2a8d01087e18d41c1826f053211b44cd408381a2007462a8b8b01031ac430a82dd07065fa200ec045001b020c196800d18aa00740408bef05b600646998617087628c4358833706164e5c45b88b5115e22ec41287df10a2200c17d95590182084410a845d084a038c0498d310cb25f941da4093815a09dc31087068107020c04086b10126129c1e9801d015e12f427c80ab00322d3c6c181f10be102ae04180930102129c05596fd02de4ec434b82d90d1e460c35883d3003a02bc25e84f91c9e0dc42d685712ec21bec4ab8a251c92133c1f480b906a644ec2a78a74815f0dc413b801907a6185c21d84a70b5a1ac42b0870d107220d441b886f104a4cb442888b527e650342f786212dfa0844056816f053e4ec4a6b82d90d2e1f1c8ff85a7015e16bc3658c24815f493c6ca40838126020400c800d190e00744d389ab010502ae2b8877b11721cca049c01d0102024c2bb857300323334358871d116a1f7ca2e8bd08127003461c801d01021ac40498837116a02ac30a809681271ac400c8ccd0c2a385c00c8ccd0c2a0dc425386b1098a046425e82770e2e274c4eb85ad0ac2143c10982f50e3a22d424686c1015e10dc21f84430126324c3c684110166332c2d78cc70c9a1694b01913b1e8e14ec0d98034815f006466686150e3a22bc42888b507ba0dc427c84a70ae21584386850f2a72144c0b784cb2762462c655976107c611149ab913b03a600d429d40938882110c3b5400d803a0204358800d0aea032445780930157006438e8ccc812703244578835104200740068577010208542ba803b05ba1ac42b8873301a2129ca0680ab097a038c21380e50f024b0cacc80af01261fe2072c019155103264448080801b09bc00640c181fe03f428c400d8ae20034253832d018222bc06440c1801a129c1968617087628b451884ad0956020416e86b10ac21c348dd877f01a2178438e8355116a05cc3ef8cd90602054408f87a30ed60ae43c4400d81020b7435885610e1a030400687c6818315c443488af01824fcc064c73301a1030653d8096801b020416e91bb001a03041a7400d8d8200742b0870d0876185c3bf8591019203444138c6d001a109c26780e30caa11dc2b440d1803234ca064c6170e1a158421d877f0c5e020442882dd003a16b435885710e66146442488b7116a05c40b9886f0fbe4fcc2c0830105f628c469683cf02a2047c2d387a3045e080c3b540c18696391205cc6170e3a483445b88b502de209441b818681070f4c30b843b0d621c7490688b7116a21bc412883727e6117405582150122109407192e8803b02e404080830032007466640b98106020435885610e1a10ec05c84a70e0a0f4c54d8989238636ac434887110a220ecb7e8aa101220464c3480c1099a133c1dd87c705ba0b7c3b98a75155228144d540c18172020404184a7131236ac3588423238621c441d80ab091e13fcb9788448173020c0408019003a34ca041c0810d62020c1968617003234cc38e88b710de15ec2bc8211042a0f44196871d1176200c45791bb1a622c8405c80bb2b7e315205dc3712d4d02e63108a2d14620b14adf8c5506e205f408d93b117de373466a82d9066e0c2c1d584910cf9)) (q (ReplayFast.packedGroup 6 0x2443b7876b0f1a01b46e380ed00a609043c084172bfe599c74e406d802e37d4080806c80f706cc7524079803a3a640098ea1085e005c6fa807909923f2c2a68ea909ae3a7450e960326e618940cc970c80f3005c6fa801d1d32065c6eb80fb0072012c2b3856511321ec43b7819d00923a7450e96030c4a06646d7970d011e4cdc6e340498aca158c14240138026389c0248dd7002e37d403c8101015d01e60098e270092375c03d8079032e02e4704407b802e37d42688ea880f3005c6fa804b0ace159446f87b10ede00dc059406d81ba007474c80171bea012c02c85670aca1dbc03687b108de11d40988e9d09924dca024c0491d5101b62b3856510e9012600b807b1be9004e21180171bea01246eb8ea909a2005c6fa88990f6e0164009404981ce108c00e8e99002e37d402c81eb0f7a20540368e9d2c06115c3cc846f26e61324afc83e500923822036c5650ac6134c1fb401d8aca158400e80791d42107c08483d700da375a043ce8301fe390a03cc01d007a005c6fa804b00b215942b18561083a0f5c22d8ea51b5e01e474181b31c4e039c75886f31d5a0954ab440798aca158400e841d07ae116c6d78ea500f206cc71340798192039c2b28561003a10741eb845b1b5e00f400b8df5009601642b1956904a6093c0918e7080db116c026cdaf03723a9200ec01d1c4e202c3df804d003a039c713404d802e5a5c6fa4049833e36ba021c1a31d490076404803d0086012475084bb003a375a024c80d0f22012407680f11b8e57246d7404982d610744048815007a005c6fa80491d3a579475440499026204400b8df5009601642b185610856465c120806b01ba03a46e38e71264a28bc756404390261eb400b8df5008652146eb4043901200f400ec0171bea012c2b385650356065c6d78e09012204043b54017802e375c055801c802f007402f8e0900863a6401e85670aca03f402681d11b8e012404a876b0ede20243cd81091d423a942a680171f9610acae78e9c802f010c74c8565007a007402f8e0901fa01340e88dc70092159c04a876b101204247508017103e158c26484e5062a3a72026c01d00be382407e80431d3201642b194210992013440b83151d3a139475084bb296a0422026c01d00be382407e80431d3200f42b385651016042475084e51d3a013c752876f012206cc6d7401d809a007470481d91d2a3aa403c8dd702b6024c264806d1d3901e6026801d1c12075c6e380431d3201e4750841f1c4e0164065880b0f7e5eea00ec0431d3201e4750841f1c4e00746eb84bb019652a4a3c401d80863a6403c8ea1083e013402c856302b6132400e8dc703ba3a54043809382b6389c6cc92070d721a741838092803b056c2648ea900863a6403c8ea1083e389c01e80591b32159c2b285610092036490382f30d72017474e84eb09d21a743cb83071c863a0c126801c810f13fc74e8845102a15ba03ccea902c201e44be8e091c4e04fc017804d00863a6402c80871d3a20a4215846f0896371c0ee8e9503160454a60408780b215942b1841504d611ccad687bc80f3389c0218e990ac613242728e9d082a15bc40a87bd00c901b60218e99082a158c2b7880510be01340eb81d91b8e3a5423e854880cb0164135404d9c4e010c74c80590ac6013475093b909ca132474e84150ade2054245404da7a6375c0218e9900b2107c25d80cb1016204c42387ad09f651e426481431c11010e03693d3008639c42b1856100ca50849d7810d009a20c43e780791d5a094c21286590b6d01e6013802d005e375c6cc80871d0605dc12880ff045a390a026c06d00ca4ebc0868027005a00bca10804d1c124f4c6eb8d990f5201e475680871d0605dc11695b91c85021e259868880f3212c0368065284213249e98dd70072010c73880e900b2094c21280b109fe3a82032c06d008639c46cc8e2707523a0c75886df26ad013603693d31bae00e40218e7101d2016402f93592b3e050c7138e831d421324128842300ca213442587d110c6128494080ff01ca3a740268e431d5a396410295dc80db010c738806d00be076403c406d80da3aa203cc0791c4d01b670480871d42108c04d8e9d00da07446e384792cce5282036ce09010e3a8421180431ce203a402c8e27015a07746e3806d08f202546eb80c302b61e742648680815b01e4738409b810e3a8421180590aca5a0c2668815108a13fa043c0431ce236640b080ef1c4e02b470480871bae028404d40ad808639c473781d70159021e0778e27008639c407b8095010d03de07e80ef1c4e00e4217816100b2159c2b280f71b8e09ac3de876b009e013474e8e59105220cc063927481ef01b475440ef808639c40e981d1015b3a541598dc681370ea474140879b8e077403cc3a71d29019602c84fe808701e404380430992389c750842301ce3a840b28e26808701e471380e700b2159c2b2815b1bae00e40328dc70092010c07c810b1c120254077404380ca371c024815b1bae00e403c8e27010e3a8421180e700863a0c02c94d300b23664b3d87851d5a09341238e43051e3962032c0ad1b5e01e471380431d06026c4718064815b056c03c80ad01ee371c08c8143037d04660ad8a6481ef389c0ad8dd7051211bc23a93731d3903be3b5973c810f01e471380431d0636640b0842f010e3ab41339325031e) (q (ReplayFast.packedGroup 6 0x7e374818c803b363c0068d6e8027187c231401186861a3c34b83650df9000e00180270006451c0d9806c800700448a1801f227e106400e8fe90026000c80d80fb12f5007e0089143003a3fa4009801f228e5e14001901b2c06115c2308f4b084600bc021903b00921e44417963b09363e642379336809300448a18003203600747f481470d01010e07d95ff2596237a017c011228601e483c401f8006406c00e94711fd1004e00891430006406c00e8fe901f6012c00995cd0006406c00e8fe901f6051c009811f0f5a213c008914300d21402009c0112286000c80d84d3227e132400e806b2f090046001901b003a3fa407d81471d6a004c017907901ce007c8fe81eb0f7a1efc3d787a5113256a400884a50d660b6c19c9515222e1f7437c82fb049e452a00fc02f20f2039c001901b003a3fa40a3803900965854017907901ce000c80d801d1fd2051c20b8425227e452c0f587bd0f5e2264ad484c9003d00be02e80258006406c00e8fe9028e012c0128089085e10ac219913d2296451c017819d207606cc7a5814d049e092485394fb218100be83c914b0006406c00e8fe9028e00e4025802f218253ec853824f25a500be0a380390096092496940258006406c00e8fe901f6051c0128fcb099204c43da8043005e506a021c003203600747f481470072012c03986f90016452c074842508a500be1798003203600747f481470072012c88b874d002e002c0748251250258cc212913d00ce452a012d147005e40ec83c81a71e96000c80d801d1fd2051c8a4826b016a17dc3de8f990f5e076c44c95a9227213241938024805f00740b781bf20f2039c001901b005e1324afc402f803a3fa4001901b237a473c01796ed26320a343a6402f8006406c88b8eb70652430498c91cd30e22a8c141859f0f7100968e79116803b012483c9149003a451c001901b0292012c0d1903b03723d2c01b80df1b3607ac34295a309921f043e1913f004a1e14001901b00963adc00f914b04aa23e488b90a70d3e531a012c01f084a452a00fc00320361be48ef8024803b000c453914320f2000c80d814900c6047481d81a3228d000e00e8003003e156c118402781ce41e200fc003009a007483c816102b604fc7f480f901ce47f2001c0032286007483c80e700860584026801d20f23adc0ad8369027e20a403b8fe9207600bc013810d021e1a4c36888db2a8e2494a72801f064a1d32021c01d20f2039c001914302c20134021913f009e105c0ad8369027e01947f4903b005e07ac3cc803908961ef43e184572c2a3e6440a881b2e3a090424f913d0772116c1fa8f4b0b623f54219914a8007007483c815709f20134021914902b65e14035913f08321334b3b88451096205440d83f907e60edc001406ba6e646848c0946f2a7e236a026ceb700ea01ec89f84eb09d201ac0269785240e040c35c83170dfd0136026823080d7007483c807522861324021806b08ae055c0738cc280d701ac03dc4c9008601d48a18419003a41e40ab914909fe211440a83f907e60edcb1b913d1096206c001c0e70006127c24d85b108ae5c448a5407580ca01d2026c01d20f201347f4814f0ab601d6272913f0992105c021801d20f209ac3cc87bd08ae2054b1b95fb227a0edcb8e404d803a156c272913f082e013c27184e720f2039c2ac8eb702060c5c90381b9222e1e5c7a58065214e00dc026406582c2007483c8eb702aa053c88b80a11fd1010e00e804308de4524032855a808701d47f4846f003a41e48a4804300f640ec0df80fd01ce11cc23c91fd227e3e649b980eb2f0a52dc791407b816a45240eb84791f31010e03a9149046201ec272804280f71b4c237978500f628749009181271501ee021914880f3039c211816480eb040c8a48eb7240e1ae403a815b0da61bfc18b84e9008501d6237914900cb20a4021c473227d0076024801d00ca010c8a18fe902a6132421184ff108e4b0c8a381b30fc63d2a032d421229207447cc8065228d01aeb01913e80cb11e40d9823f1e95007600e805d8a9a451a00ec05f20760074272913f0992452420b806503a23e6406e95cf216a01743cd913d076e4b0c8a381b31e965894b8e4065a2920074272913f08e6105c02f804f09c6139c2648eb725be036c9e9802f021a3fa40328735001603a48e9913d2c6e207c01c8eb70d261bc4373911702a201aa032d1392ef60d8c491401d82ba007409f405ba96e0c4200ed3b91bd640ec0328f4b02063fa40ae8eb703a2016c7cc80d700ea510c3ce801d222e1bc4372880e80eb4524237847d105244fa00ec039066a054400e87850826143200ed117048e094412690c121d20074853406d81c63d2a032c1b3228d01661ae8556809b0934b0a4049835e451a021d03b033a451a00ec25f2a25005e12f80748027004c01c8037009a375a009c06d1c4e039c0098ea1003a3a6400b8df500b2159475480431bae03ec0f587bd0f7e1f0c40a87af0f96206c069957b1d3a1324032404380860122032c3bd26e6580c23784570f325da40348ead28f61be404340499c1201940488daf002e37d400e8e991d4a11840dc96031bae3a7402484d71d51019600b8df50202012c2b385650ede1efc03680651c4d01b600e8e9900263a8421780171bea012c02c85670aca05ac03c8e09020201ec6d7803701c6) (ReplayFast.packedGroup 6 0x7e416687370015020e33b829080f32f9c00c8c1900f222bcc254079a2fa2b441c5863324aa489460a86c517ea01e46009519052a2f6a03cd7b3181501d63558be680db140c03a406b880e0294bd1848509de536c261406180c219ac1e0806100d619a430f82e71b8a0d9c9ea855b02fa062429d806c80d701841738dc506ce47dc0be8eca80c30b9c9a9806b025207f403c817d0abe0182035c06b00f3191c999406b85ce475c18c82e723ae48ec13f91f680c30e7c8fb403b86b219aa01bc037007200ec7888061037a3fa2030c0391fea00ee035803700f200ec79880610516000a035c06b00f306dc001406b806e00ec01e8f531e62370c4bb83131306531c0358585020e1b4c51c406b8992481c035883e80d3223478c4061806e002c0308f4500ca0ea47954065835a000a030c00b036e06ac91c40478a6a235a020cd6d001a3632017c62d014d009e0028027005e07540d9804126523e5a020c06104ee0d9c00281b3005e07c400c8027072a075405d876900161a5c0328faf055e4332017c27700c20d9c34780052d561a5c17786a304fa009c1bf80f1275e006493781b3008e5a9405d966d0c4e00bc0b491d12be655442d3806909e21bec3ae8041228901a6b3685510a061d2c0348f6b011901a62a89170805f011cb5286270c1a524c05d806129ae09dc1b382ef000a02dc019926f00324ebc34796ab0d2e1a8c13e802706fe03c4001806909e21c042d6950107920fac01781f70eba102402080790b9e50bc46087770b662d1a020c09d011a025403c86331d921484020407995d25904041402f81e207eca9d802f1c3901a62a896d2808f09dc03083672d56001404d804700d20184b55827706ce026c00294d705de02dc019926f0d1e1a5c3518079010a05ac0fb94830e02171c2c183c9089a387203cc27700c20d9cb55809b000a1a3c34b86a301e207ec2a88701015e098c0c7807880d30184b55827706ce026c002829b29ae0bbc05b803303661a5c347802701e21c5c1e182871d9601a43a486e303ee15445348700813705a4411406984ee01841b38005008f0d0c023806880c306640024027804e0012023c2630489009e0cc9426800b00140c4827c800b001402380270a16018404d855102fa071204dc277000a011c013850b00c2543c14f809b0161009e00280ab2cd2011c05082772f92009c055950f053e026c3b480b182fa0d9c0e391e700d102ae13b909b004e14ea04dd6ad104501862a683dd02fa5ab4bcc4047800a02c402385510005011e002809b008e02c42ac950f04ee426c00280b10b1e140c04d92b721da0a7c01397c90142018467184830156261caec86e50df21bc496296af06c102c604d8277004e5f2405087692291026e13b829f2a1e009c84d97c90142001403092b721da026c75f853b016207140c28232816357dc244409b8a06027404a808d0b1e026c058855122ed02c604d807b0dee1bcc766898f0cb2035204dc54d0069018603097870a061d4a030c0610136000a055c54d0e79026e26c876880c3018400187690aa21cf2030c7172bb21bdc37286f90de201841b083670c520dfc0b784a31ec238dc6578c8f278a146c6654005814209dcbe48027256e43b4a87829f000a57641b083670136073c0ce818901562c8c3b484892f0e45c2055c0050e2e543c14f95d9013609dc1b3819d0aa61e5425186f5130e0f1c0cb818907ba0d840e7816f0142426c01395bd015610d41e284b907fa0b0419684f51c6e150458140abb1462ba404c8d3314c61aa446a409b84ee543c14f80052bb20d9cbe4909b004e04bc0c4898325a9001613b97c9000a04bc05080270ed24c62002c0052d56065c536400584ee543c84d97c90162026c26c83dd03ee02ac26c8197053e0f9c8888f49000a438a058c09b04ee0d0cc4f85528137028413b97c92136009ca87829f0ed20d0c1b38197033a23841f3809a815f098c38b86a10275025604a8b0081431b3c050400584a23f9c0029140814343b43a5875d014202b61ca80b4815704ac0e340a1af3a4e7204ec495169d026e8b6917706590256201853f15ed024e4598767012606d400140938ece154a048d351269d023e31082a6811314241b540178a121d9c00b8365018201cc00882b50abe083a043c1f30a9a00d42e484f90ece141c2e980890a5a021c6b78d33199a3554253928b23aa21546c78841090227546808b731b29021e2e985070ece13e428585090a9a00d4044852d011e021c048836b1901021e27c944f0d8a021c27a832d2516215442084db07d62a8c69583f119a65b041ac809c810f513c27c836b190219ac2d685c10126021c51f8c9119ee475467340938b5a17043708087264a18e4421840b30c9024669c84031a1647546a3408f8112153401a84f90ece141c2e98b2b15fe2c7c59a86c52306475442a8b41108212044ea92dd24210226044854d006a142c2e9852d05fe394a044c54d006a172428585d31aaa14b46b7853d05fe3402043cd671b0e4754662407b806a156203cc0150f0e17341e340778d8a12a49bf88af0e42175c2ee936680eb07c402c406d8aba02d2002c005227501a6347877480cf0dc408d40658d1e082a031c70f1031017638789e0809f0e1c121404d859a08ea002c153000901261a589c680871a6c0e6402f80620722013c717176d)))) (q (q (ReplayFast.packedGroup 6 0x24c27c986b097a0bc45854047816a017c023806300d6087c581406b816a017c02380630e764fdc10f88af158e21448be89c507120a74363922515ba2ac42f1985f2a71018e2b68acd09ea2c1c36386ab0c7e5a8cb4f821d15c5011e05a805f0e76011c2b68acd09ea1aacb5197dd15c60864599404780d602d4023847f00c62b7c564863b0ba623043bb873b163a525cbb18ab280c71b0c031406b80d602d2023c0b50e762b4c58d8389053a1b1c3558abb2a165a8c5a28533008e246c57d406380c64fda10ec61906622bda0f3c1ed03c30dc400140238e861c6c91480228137026cb9641d5917623248c941d185aa297a0e7c5a1309506be0f880a4808712cc02b8042835b07c401f4063819222ba019c56100c500ae3169391005600ca03bc53f00ed06ae1cb830e822b190408a8525115e5a2a074c50301d2016203ec6b70a0e1a442c3807d0b8e4c4c21786fd0f164e24182411584de0e44320929881472b540728b1d16520e342a340658eba4e1c08a875d0146001c032419780b207e4a5740a38eba028c5a286cf0eba46e40518b0d00422ccc08a8b290a7a0cc457e92ad0bca2b5208ac5030229058e33b811482b71a3c1a186fb13e23924aa8835b03ee12740e141158eba03a425a406186da0182083cbab02b630c40838c39022a497c9ec88c082b7041c61c811502c62d6c35683892fba30d403e821128ba1f743ef917d116a056a0b1c955020e30e4299821d1239056e38e85d724b904ae355832c820f172461a81070eba30ba083c653185e19dc032c059059a002c07a94ae80a71c54b96817f0d1a1a540f080d50aa900ee27a814327ee22bc8dd899900765d8c5c9403b80760dc4032805300050196032814305e600ec0228cb30c321ab438e88b511761f7c4018c09011f0cdca2e83ad04220b1405d406580760dfc9548b3680a72ba40f6403b98d256fc0a186ad0b9500b616d9756800b00140fc91bc800b00142a88064803f17ec15a4005800a3f2c016801f24d2526200fc1972da6001400f815b03cd007e0168fcb085606bc48881ab035a5b4c0e8803b03da197432f801f0f4e1c54377401f8cbe1ba436e98630c0a5c6400f810708bd00ee7e5842b08ca45dc201897522e100b67e58163035e24440d58465035a0014016805b00a61bdc01d91771971016e32981ed0005014e02981ed0745014e2198666805b49a400386cf2b8206bc0cb929500a500160d6805b2d5e00b4002836502c606ac48882d30256023c2c38d048257181c00f855e80b71724002402d800a1724b6981d500b65b4c0d780050f4e590c2fa85fd06123f2a002c163035606bcb6980052c860b0c2fa802d00de04aa002c1af2da600140f680070306014e8a28d5b0ff634fa002c1ab000a5b4c0ea94b900a6001c0c193870e8d014e0b181ab035e2444a5b8053232e0c442198281219628d48bb8f61191d0016b6981cf072a07b4002847b00224ec2114c71702fa03540ef4227828e0b8c0a9422586ee5fb48eb4223881e03ea10dc02904420f32060c70927ad006600c80c0813b006404e401d8032007210bc0192c81085600c8876842700643f6404980320122107c0192f85082e00c899c840f0064b6842058032513a101c0192629080600c931083fb006472941fb803227fa0fac019125107ce00c892c83db00643b441e5803235d20f1c0191b1d077600c8bba83b7006460341d980322fea0ebc0191655074e00c8c44839b006466e41cb80322c3a0e4c01916fd071e00c8ad6837300646bf41b7803235720d9c01918b906a600c8b648347006459a419f8032319a0cec0191a71066600c8ba4831f006458f418d803230420c5c0191735062600c8d7a830b00646c1417780322f7a0bac019184d05ce00c8c7082e300646a0416980322bb20b3c0191975059600c8cf082c3006467d415f803235520aec019190d056600c8d9482af00646a841538032308a0a8c0191b15053600c8cfc8297006468041498032365a0a3c0191905051600c8ce6828700646b74141803235aa09fc0191b2104ee00c8b56826f00645d4413180322afa097c019171904a600c8b90824f006429d412580323242091c0191991047e00c8afe823b0064658411b80322f3a08cc01916f1045600c8c36821f00644e7410d80323582085c0191681042600c8cf68207006466041018032351a07fc01917d903f600c8d2481f7006469740f9803234aa07bc0191a1503c600c8b8881df006462940ed8032334a075c6c728cd03a63ae850324f260240fc94af01d206d40d990ec81d31d74c1940e580322d2a071c6d70eba605a052c0a5098500863ae81890041037e3ae817f0041036e00c8b4e81b345f4c2b40d78352334206ac1610ef1018e25286af00c5034ebe0818903d9032e1768124819345f4bd040c382aa048415e40c1966a216c5a740b98d920fc205bc377000502ce384843910b2493a02fd4512f6614b48fc805f2b3e1552058c63f06a102ae3ae989a814f0ddc31680bf00de0fba050c0990659026e112852280f3194c097407580ea2fd403c8c170ba6302a046d6ad008901d66058075180201e460b808d0b92306a046c079182e02340f98c18811b4e3c5f3407598162b4403c8c170a5a0a949fa972d17b62f2434686950e6249ec60c8c1b00ea5f8203ccc0b00f2306c3ae8677096a) (q (ReplayFast.packedGroup 6 0x60e329821682f7194c14940098012008a0b5c5070045055e2e9802282a7086401141518ca608520a6c3ff00450526329820e826b04d40114147ad0e008a0a0c36b004504fe17f802282471ee401140fb86b2008a07acc7d004503a6181802281cb172401140e18ca6503a06fd29d0045036e348802281af16f401140c98b8e008a062c65303d902e63b38022815f198401140ad8cba008a055c6450045029e310802281470b4c011409f8cd6008a010c30f00420e5a032c0650eba4c7c05a406580ca02b49ef409baec60112044c535014d01b636d80ae80d71d74c5140678ba601b2029c62100cd01361c1804c80831d7410940318eba49e2011c02300a6026c04481f10a0600d42aa4023804600c46988d09011201dc020402380a6008c01880d68047008c029402d85c6072a011c023013600c4001837706e22e1c628802d00da3422016c0890d5a0104018981f17d5008e011809b0eba136403580311a6202240208541249602240be81f106624aa41b896ad179a0dfc0e18b7703aa045c35687e5005901ae04d875d0082143c0354023813600c458e803118a202ac0208023070a5462011c041011218fc2a0803111820e148c789a902de008c4308b86813700c4118409982f60314b064041814600c46848089013e01041a5852b013200c40298a83032634c4c2d88c10eee255c691809b043a519204dc03119a2028c04c892110e634a2020c0530172027c04c8031011205fc628804101be14b4698809b0ee25a8a020c2e300620e0404487090082060c9fa8cd1065a10e413782990c8618642f640b9813200c40448c51170e0e0448340a3806213d404c805f017207b40018371006234c40448c5113f6028a05cc053011200c45118a2703062a0c668822318a24a5c97e87f5253e6054694894704ba472454782c705960fb419e85ba814703845c3409f806213d204cc03117d5014e0188b1c808307b405b4031813e028c01881f1008214b415297bd2e5a014c251837f017202642ac40b981121aac9fb88af22fa02e466d84fd17f102e604486c5246a49dc2ec8bdd05c614aa020c089017207c402080c901b602646428dbd00da354a06dc0890d56087c9c796a327ee310c62d88af014a13ca064c089177204546124041811202e40f88041184a087c9c793f717ba2fe445780a522fa0e2c92a8c1c808305f405c81f1070e0224b55837127620b6434b80c9013201045d3815b002a0cdc01a850b06924442064c6c7144102e604486ab1ada3014b518c650662268465740318146019406f875d052213e49c3818301121aac1bd80c9006236f46328c43017214ca018cbdd00623072064c08917f209e462d40a381921d7405180e91651028e064806515d6132405140c981122d3402393f7165202f645786c50191027e04f81950111027e044809f1972493c45a81e7181e02d45418395274a356c5cc84a70179027e044809f1ab6036c6c081ed00060db45cc829d181d036e044809f1ab64fdc45a80ad181e129c04480b505fa2e6405ec0c1298635e204fc2e5008902260dc8089035a0392044c1530112039404f931f0291027e0dc8157013e050429f80890662048c46980fa813f0224072809586e21082044c1b9013e048c044815701ca052405e8147071e1b3404a819901b60504bcf80fa81b70e3c296817f054a026c07d814d02a25fd401988c2817b14fc2a18141054a053204ac38f10fe1b341c780951181027e044814702920e3c11380e502ae1b340dc972302821fdc29f816f11fa23044308199012b228c07d408981ca060c0a6814702ae06e43ae9387312604fa039c13701e204a45528118806302e4602402f8b5e0792012c0310435003e7898a52800b00142a8800306e200142a8850900e6140c37286f1001e15340f883c70362066c9ae839b04c20054985802f0a46467c8bb809522a5003e37c8005001e03d4132808a801f00142a8866b03e201947aa4005800a3cdc37b800e800b1bdc002800f801e0092002c005017a036c04486f70df2027c8de94b7255200940da82d722a23dac70840bd8dee3f2c217816b0049022637b86f90cd603d413d80bd0bde02220b5c1b1036a45da05ec6f90dee19ac07a827b14fa001406d80bd146a049c8b840bd8df21bdc3dc817f000606d42914005a74605aca5b83491f9610bca5b822d01b61b9437880050dee027c17980bf0c5a0ddc05e97271eae035451a8f0c845b1b9437c816b237a52dc7e59197085e08bc2d240db8dee4f7c04fc6f7004a003c8de86f7004a003c0d88b2302d606d419586f7068a08dc8cb842f219640d2044c9612931021611580da802f174c3b3850700060224042809f03ee07e41ac80930cd6172411c80170129027e3b3807a811306d401a40858ece0224042807f03ee027a044c22d04760224049423b8ece44ac00583a9211a07dc0fc83590ead08b63b38507012608b4378816d0a121b9403e858f0cd60f848bb42398ece45c2119c61912ca2722117d0dd27b508b637c8092845702d418785c900ca0e5a10ec6a32f81072e36687c883575ffc46288fc80d70394599821f1699018e05a81cb158e018c56e81ab162201acb5141ab8356018e5818ac70396018c58686ab2fd622bc8be96c900ca2c42035c6ab1605018e58185d3160a141c57881cb0d56493c25288b5106e) (ReplayFast.packedGroup 6 0x525c0418b8e800f123c00a80830072001c0328611127614445da40078c2200c426483db000e0a44118403180ca18442888b6116be514c2fe803080730ddc001875d0412019403f82ab0c221c8445b886506ee000c367875d00ca00e4b2b85ad007a14ccb508c6a807b0ddc05f862d00de0aac35c87130c961694b908a1d121a119c84d91e900ae52fc0f7811280730aac3088721115e46ec45a8837116e1f641998299007200f442486830cea131450c401b803e013c00d801f00930ddc02d401b803e006c032804880374e8c00f809500b6012c0da801a80970054247801f02fe5b14bde84c701524bdc1ef8cd68037007c04a80c52746005401b805b02fe143c30881bd03761c8411888b71176200c025801b001618dca5f80e12f1a0e843a785f880973eec78889b31f8e44cc031401b859e0b1400a849709321844384801b203e3cac1d4814f1e8a5854134804b00d1006e32b82c5002a126422d8459294e29fc81f8e192a02515c44186270035012606281e0808302140c28017010a05740248175002a007c0a1843b0e1e184c13782cd110e0564020815f095203441b981e30ac21abc4e8802c808301040334085810a022c00380d68117058c042c0bd002d005600b8015010a025c072808b002a021404b80bd84120522045c085002a025c0678016810b022c00a8085017a0dc4083408b8116005465e40bd8116005419693f7115e46ec97e8bd0811703940458095803e013a045c065020e04acbf588b70fb20cb405e8332802b005c00a80d3018d005606396ad011623043bb8095002a1c7c00a86730d5a2d445b7820d16d1025639d80c7012a054a05ac697016a056a045c0d506fe02549fc925f0116100c0ab8bc681ab4aa4063409587160cb406a8017002a1aac06380e9012a038a074c0150d5614fc2a084032fba36845e38bcb035e2efa071c0152fba2f1206ac1cf0029031e08381150029022e29f8bc7003e2f1200ac01502cd017e166917e802b046c00a8403035a005a00ac389002e007c08e801502fa03a41718106802b005400b801f023a07c41c486c7024a038cbfb4015802e007c08e853f30b6017c319801501aa046200ac33705b60e24362870b2d923134460812d002e007c0f8811d0952038c44e8103002a03a40ef80c7011601e2074c16f02fa1fdc08340e3807e100c46088532412049206ac32d1182465446288651186046c1c486c706ee5aac08382e300664a4cb46810304da53da067c08301c9030e35c87150f8a242a038c4490c5a01c2027d3a301ca013c072814900ca01fe26382310d5611a43ea827912a20cca02fc0b91d7204fa014c1f703f2024c04580fb0146027a00fc0c300be0ad4014852d01aa038c00b817f03be39e406781c5038201fc1bb801e81ab005cb9686950e2a14b42aa868d01a9038e1528016805f00bc0c440d78522005a066c535212d01560df898700a9030e0f88016817b043c43389bc816b0f74b6e40a1a63e005a04ec37f2552081a042c0a10005018e39288b5106e12fa028c17f024d013e1048016808f060c62a40218c665a341d883ad0186240a00cc0d71239005e00b801900420194590818300060dc40104019808e021400c804f0c225fac45b88652d65013e02380510716018c02786c51569018e00c86ad292e542c45d86c5100623b447589ad30821094066404f8c660064308804707165a7c3558ab2804302d400c804700422ab4356804f0cee140c5778ae10d8a018a027c019008e008455694971176200c0278aef071661040f48078809f1d740cb8234808f006401080e9009e2b9c4ab88b710ca011c30896b3004203a40278ae7013a2bbc02386b90b5a16bc299864b2cfe5ba405a875d0cee54fa027c02101d22b0c0c8802101d2013c4aa8532809f013c023409d804203a40288ae10d8a1cec023801915be1aac031d35d2a15011e01080e901ca2bbc00c8063008e2b82031c0bd003200849fb8ade802f006400b80b480a3011c00c4045a262525a010c04500320274075871f115e21440108acd01c62b2c904805100c5038e075834b01c602d2010c0b5004203ae04e8ad9022a006204ec019008a09e2042c0190d56247a022c019010a011433a866f06964d74b468914810b006435586ad0d522b2458c8ab301ea25544c28b1a808b00643558b20803302140e386c704560e240b4818f0396074408f801903460274bcf4019816a0064085818f038e03ac0e581d7094a011419d813083a305ac05a41cb82d2055c05a4045810a1b1c385889d118201120b4c18f038e006408580850d8e0e2491388c10e1605a4098889d05b6230c2b080eb091a12940d181d72e8602d20b4c0eb01d308ac1cf9392808b497c0424019839605a4075846b0c4e09dc38b822b038e02141c486c7008a0f744fa811f01d202d4ba081a300325e7c0c741cb810a071c3638389244e232440188c30fbe03ac235813105b60cdc3198c4d02d2189c8bf83af058a0b44b52821105f60be435995e882d30dc4075c1c702d20b8c075808480cb194c03241978ca6065a011c23b0045005e00b802283730e6401140138026008a030c061004506c60e8802280fb01f4011408f811e008a0cdc65319bd01663298058833339d401141959166008a049c0930045021e04380228327157c01140bb8176008a029c0530045))) (q (ReplayFast.packedGroup 6 0x1d2006c17104161b1447e826f11824654949818c801308c400881851a86002c6398dbd182500160bf800880071bdc0078003000a05b4000800d0df2064c04f800f010e0244091801d0dca0664093801104ca0d240618016800706f4001400f80021be404f82650246007406d86f10dca05b40028013002a45dc079828d232e1f148b9915f211a42b4810872b01ce04e2006c01d000205b437c809f02460994008801b034e021c0cc91bd00a200548cb800f00190076372800102da10bc286816b00fa163a00dc0010df2048c009801522ee0694001401180020392006d16108b63d7a005c00106e2002c07280b9005206e4030801702fa500c05a81c280170284000809b002e500c006801100a65ab40be827706e206c40058e4900aa39e40ef87ef16aa098405d400b8d46006c05d800b2ec20324036401b8d2e1a3c029827706e206c40538717015e02b405186ef2ec2113c114401186e2014cb568027014613840998a35024e4512006c01728065ab41b8800d004e1384008400d8002005c029817d014e500c34b96ad026a518c73c868f0136077c13b837103624c1c0a6800b824e00da003c5090125000600b800d0002006c0c280072d5a0ddc020803924c9001e003800d003600040c2801f0076129c10082cd0306002c09b801d0d6600840ae804105ba5154001814b0516007c100806712265b840af85ad04b60562010c137011a0dcc0ba886d02b1006e0038001005e006cb56808d0316005409d801f0252129c2d1812f041a00c40e4401b805e0b340068001006a00840c581f303ea06a4097801f070a1b1409492270a7e231446188c900e62194420880328aa006c24983b1075a039c04082472321008601a82cd000e00040108385004a05c43629227118600ac2d1801505560794019818c805700040b886c5059a0034062800b036e4e8c00a8613091e240c01585ad30621d4427b94bf239d00961c2801f004a067401e86c5244e230c30989030b5a2474016803303b500960f8801f070a00fca2a80150b4600943098377118a230c460882510ca20dc4298e132dfa16b40b7891d030e040201fc01f03fa24fc01ec01510c200e60bc8088804318cc0b981b3003e12940cf80210a7e168c460801510a62184a2a816f2dee074a01ac1ad000200bc0068049031500be01780070002063400f81db006a02741988015127e168c2a081d9006205da01ac18d03e20774521803f03b100be319805e805b079400f810c8057059400f8144804b18ccb6481db258e0762010c19f258e06ca006c00100ca00340418172801b00040328085019e0b3401082ab001a062a010c00100ca02149fa80cf04de00840db843f0c6a1b3c10181e50ac2183cbe2805d0fea2244adf96b3031616b401e802e8043001c0008065010a4fd41048145094e02fc31686cf04060544137838300421ae4155837700de05dc08486310ac2183c35781610c9614a4b30802d039a010c2c4840505d60a5c015809902f5008610481c9114205da00dc1c903f6074c1c282dd004100360b988a10319001e0038001003603c4076800d008e03ba00dc001000e03c4118802501ee006c018c6eb02fa4ec4369850301950096000820901a208c400f84f50c664b1c4608853040a14fca2a928b0029006e077800d859a228407f40078002001c07686eb06ee003427a817f2d8a60c409e919904e612dc11096b103fe0094112819b2fbe226a006c0012d5a03bc00380ed041203441c2823128aa005421d861303e2082406896ad01de1c3c00d9185001a03e446280a52fae03da00dd6ad04de03ba006c0150c2618cc8c297c501f203f432693ad134a2472003c0012d5a001c00680cf0461003627a843f01de03fc06885410d8e011415580fd0ac2183c0d54007800211bc00f93a30291000600d800100625fac457917d000e00d417084f4800f00340038039030602da01cc01b000e00ec00696ad000218442888c54806b006c0038035007600c4bf588af10a200040c1971b02de00e430884a703e2016427c83bf022e0334022400d800e00d400d8001001a060c02581f100f5012e01c803a801b08c401897eb116a1f7c01a800717162fbca2e8211003600ec0068d2703e25b8469680c1286a00fc686403980b60dc4308851118e500d601897eb115e45f4000846f00365b2491a838b12c654641ce8bf10a0600e2018c031000200d4355804b06ee08c400180450d522184155816f00d602c44a5404b8c221ab4355851116b9011e0468045891e005201ac6ab003613d2000c01b000e000401d803507165fac45d88030c661844b4f89630d8a151442e82cd30821ef41d6815504d500d635584f480030004018c031006a00e60f88078806b07c401a803782fa0dc41ee96ad2dba070a000c031006e00040f8803500721562000c2cd0c6e18441378469070601343ea87ff11260484bb282bf0762196c06e8155084a07acb0a87bd00021db201cc007008d00de018803728aa07c43088915007e30f49c78c3a806f0e2c3198611002a1c8445b88bb104a1f64432880324560b342cd83ad0762109424c812102aa5d94b0a40318062001c02d837706e20682018c007018a00dc3088721116e1f64199400780ca082401c800701062df40228c3e800f00e4032801b000e00c445791bb019e2e3cadf8c608063) (q (ReplayFast.packedGroup 4 0x26002850b000200140fb8194800b0024069801100020024005800d002e004c055817f2f1a0064639800f003635dc00a86a9000a08cc67940198c8202ac0bf81150036005430c801d0a425a7c5b086a9003231aa00ec6c71769006e2978070802700446be8013022a14ca009c0111afa0e2c3208013244a230c46487df1006613c5cb8c0d04ae023a009c0111afa1b1c606400f802200040558019020a2e740888014801b00440058009001a12bc00b977d30620054118800f06fe623cbc6400f81a6004430c85630d56493c92b88af18e65f44679400d801a00240008005002d003600b801100161c240048001001a5e34007801318e6350c5ce82dd2b7e1fcc0c0823080271b0c31e922511821ddc9fb8230801f003400988bd04621aac00d96a3001d006e0a38c6a802700440068c731a8633ccc498c12801b004431e8563001a4f24172988306fe005413682310c321aac059925719e50036008817f0e125f048c5808d05b20dfc00a86190462095c38e9257116a350c0c08b9c8017002400580d302e5002e008800c80130044004800b001b0614455818c8017045400882310d5609e4609400980220024000800b18e65e34630817304624fdc10f8c3f115e037c06c4009801200340058c5718c201dc0b9400d80120454006400f828e) (ReplayFast.packedGroup 0 0x40028157000a000400480070016000c04381410045002e00280010125)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36756 : (runProg 6 (evenMask 217) (s36756,get4 s36756 0) p36756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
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
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h30 h32 h40 h46 h48 h64 h78 h86 h87 h91 h96 h104 h106 h111 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36756 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,Z7189,(R u1 Z4 1)⟩,⟨(R u1 Z817 1),Z4548,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1802,(R Z5482 u91 91),Z1802,Z1802⟩,⟨(R u117 Z2747 117),(R Z6222 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3799,(R Z7464 u46 46),(R u68 Z169 68)⟩,⟨(R u86 Z1104 86),Z4685,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2022,Z5580,Z2022,Z2022⟩,⟨(R u57 Z2927 57),(R Z6492 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4116 u15 15),(R Z7672 u64 64),(R u1 Z398 1)⟩,⟨(R Z1313 u30 30),(R Z5001 u15 15),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R Z2268 u48 48) u60 60),Z5752,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R u124 Z3102 124),(R Z6728 u111 111),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u78 Z631 78),Z4385,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1554 32),(R Z5374 u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2585,(R Z5849 u48 48),Z2585,Z2585⟩,⟨Z3351,(R Z6942 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3671,(R (R Z7289 u46 46) u64 64),(R u65 Z25 65)⟩,⟨(R u86 Z895 86),(R Z4570 u106 106),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1834 4),(R Z5502 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6298,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3839,(R Z7518 u46 46),(R u65 Z212 65)⟩,⟨(R u86 Z1124 86),Z4718,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R (R u40 Z2056 40) u48 48),(R Z5671 u106 106),(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨(R u121 Z2943 121),(R Z6549 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z464,Z4293,Z7710,Z464⟩,⟨Z1338,(R (R Z5020 u15 15) u106 106),Z1338,Z1338⟩,⟨(R Z2344 u111 111),(R (R Z5773 u48 48) u106 106),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z6779,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z684 78),Z4414,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1605 u87 87) u91 91),Z5410,(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨Z2658,Z5962,Z2658,Z2658⟩,⟨Z3390,(R Z7013 u111 111),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3719,(R Z7380 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨Z970,Z4604,Z970,Z970⟩,⟨(R u53 Z1888 53),Z5537,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 (R u23 Z2821 23) 53),Z6358,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨Z281,Z3882,(R (R Z7596 u30 30) u64 64),Z281⟩,⟨(R u23 Z1154 23),(R Z4951 u15 15),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z2159 u46 46),Z5696,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2999,Z6594,Z2999,Z2999⟩⟩,⟨⟨(R Z544 u91 91),(R Z4328 u91 91),(R (R Z7759 u30 30) u46 46),(R Z544 u91 91)⟩,⟨(R u32 Z1406 32),(R Z5045 u15 15),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2415,(R Z5800 u48 48),Z2415,Z2415⟩,⟨(R Z3234 u64 64),(R Z6836 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4488 u48 48),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u65 Z1694 65),(R (R Z5444 u91 91) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2697 124),(R Z6026 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3471,(R Z7078 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3754,(R Z7430 u46 46),(R u4 Z153 4)⟩,⟨(R u68 Z1010 68),(R Z4651 u48 48),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1968,(R Z5559 u48 48),Z1968,Z1968⟩,⟨Z2903,Z6418,Z2903,Z2903⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4063 u15 15) u91 91),(R Z7643 u30 30),(R u4 Z346 4)⟩,⟨(R u57 Z1245 57),(R Z4970 u15 15),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2217,(R Z5725 u48 48),Z2217,Z2217⟩,⟨(R u124 Z3086 124),(R Z6674 u46 46),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4361 u91 91),(R (R Z7816 u64 64) u111 111),(R u68 Z581 68)⟩,⟨Z1495,(R Z5333 u48 48),Z1495,Z1495⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5826,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u124 Z3301 124),(R Z6883 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R Z754 u111 111),Z4517,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1760 u106 106),(R (R Z5464 u91 91) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2726 53),Z6150,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3568,(R Z7124 u46 46),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3632,Z7200,(R u1 Z10 1)⟩,⟨(R u65 Z845 65),(R Z4557 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,(R Z5487 u91 91),Z1813,Z1813⟩,⟨(R u117 Z2751 117),(R Z6253 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3806,(R Z7473 u64 64),(R u68 Z173 68)⟩,⟨(R u86 Z1110 86),Z4692,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5653 u106 106),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u121 Z2931 121),Z6502,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4270,(R Z7683 u46 46),(R u65 Z422 65)⟩,⟨Z1319,(R (R Z5005 u15 15) u48 48),Z1319,Z1319⟩,⟨(R u124 Z2285 124),(R Z5757 u106 106),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6736,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4390,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1560 32),(R Z5380 u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2608,Z5856,Z2608,Z2608⟩,⟨Z3357,(R Z6967 u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3679,Z7298,(R u65 Z29 65)⟩,⟨(R u86 Z903 86),(R Z4581 u106 106),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1848 68),Z5521,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2787 117),(R Z6310 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3861,(R Z7535 u46 46),(R u65 Z219 65)⟩,⟨(R u86 Z1128 86),Z4731,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u57 Z2095 57),Z5678,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2951 57),(R (R Z6557 u30 30) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4305,(R Z7728 u46 46),(R u78 Z478 78)⟩,⟨Z1349,(R Z5025 u15 15),Z1349,Z1349⟩,⟨Z2376,(R Z5779 u106 106),Z2376,Z2376⟩,⟨Z3197,(R Z6789 u46 46),Z3197,Z3197⟩⟩,⟨⟨(R u78 Z688 78),Z4418,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1623 32),Z5417,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2663,Z5978,Z2663,Z2663⟩,⟨Z3417,(R Z7030 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3727,(R Z7397 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z980 4),Z4614,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1905 117),(R Z5543 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2835 117),Z6374,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z322,Z3886,(R Z7615 u111 111),Z322⟩,⟨(R u23 Z1189 23),(R (R (R Z4956 u15 15) u91 91) u106 106),(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨Z2189,Z5703,Z2189,Z2189⟩,⟨(R u57 Z3013 57),Z6610,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4337 u91 91),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u4 Z551 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5050 u15 15),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2426 u15 15) u48 48),Z5806,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3246,(R (R Z6844 u30 30) u46 46),Z3246,Z3246⟩⟩,⟨⟨(R u78 Z704 78),Z4494,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1706,(R Z5448 u91 91),Z1706,Z1706⟩,⟨Z2704,(R Z6062 u30 30),Z2704,Z2704⟩,⟨Z3483,Z7087,Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3775,(R Z7440 u46 46),(R u4 Z157 4)⟩,⟨(R u68 Z1016 68),(R Z4658 u48 48),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1974 u104 104),Z5565,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2909 u104 104),(R Z6438 u111 111),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),(R (R Z4084 u15 15) u106 106),(R (R Z7651 u30 30) u64 64),(R u40 (R u4 Z353 4) 40)⟩,⟨(R u121 Z1270 121),(R Z4974 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,Z5731,Z2230,Z2230⟩,⟨(R u124 Z3090 124),(R Z6688 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4366 u91 91),(R (R Z7831 u64 64) u111 111),(R u68 Z589 68)⟩,⟨Z1499,Z5352,Z1499,Z1499⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5831,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3314 u96 96),(R Z6900 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z758,(R Z4527 u48 48),Z758,Z758⟩,⟨(R Z1764 u106 106),(R (R Z5468 u91 91) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2732 53),(R Z6166 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3575,(R (R Z7136 u30 30) u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3639,Z7229,(R u1 Z14 1)⟩,⟨Z864,(R (R Z4561 u48 48) u106 106),Z864,Z864⟩,⟨Z1817,(R (R Z5492 u48 48) u91 91),Z1817,Z1817⟩,⟨(R u53 Z2755 53),Z6266,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3826,(R (R Z7487 u64 64) u111 111),(R u1 Z180 1)⟩,⟨(R u86 Z1116 86),Z4704,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u40 Z2034 40),Z5661,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u121 Z2935 121),(R Z6530 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4277,(R (R Z7693 u30 30) u46 46),(R u65 Z430 65)⟩,⟨Z1326,(R Z5011 u15 15),Z1326,Z1326⟩,⟨Z2310,(R Z5762 u106 106),Z2310,Z2310⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6747 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z640,(R Z4395 u48 48),Z640,Z640⟩,⟨(R u23 Z1568 23),Z5395,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2618,Z5864,Z2618,Z2618⟩,⟨Z3375,(R Z6981 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3692,(R Z7339 u46 46),(R u65 Z33 65)⟩,⟨(R u23 Z928 23),(R Z4587 u106 106),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨(R u68 Z1860 68),Z5526,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2807 53),Z6322,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3874,Z7571,(R Z250 u14 14)⟩,⟨(R u23 Z1136 23),(R Z4941 u15 15),(R u23 Z1136 23),(R u23 Z1136 23)⟩,⟨(R u121 Z2123 121),Z5685,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2955 57),(R (R Z6565 u30 30) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4310,(R Z7734 u30 30),(R Z515 u15 15)⟩,⟨Z1366,(R Z5031 u15 15),Z1366,Z1366⟩,⟨(R u78 Z2384 78),(R Z5785 u106 106),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3205,(R Z6805 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u78 Z692 78),Z4472,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5422 u91 91),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2673,(R Z5990 u30 30),Z2673,Z2673⟩,⟨Z3424,(R (R Z7035 u64 64) u111 111),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3733,(R Z7410 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z987 4),(R Z4624 u48 48),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1913 117),(R Z5547 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2857 u87 87),(R Z6398 u64 64),(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R Z332 u87 87),Z3938,(R Z7633 u30 30),(R Z332 u87 87)⟩,⟨(R u32 Z1202 32),(R (R Z4960 u15 15) u91 91),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2196,(R Z5713 u106 106),Z2196,Z2196⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6626 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4341 u48 48) u91 91),(R (R Z7793 u46 46) u64 64),(R u4 Z560 4)⟩,⟨(R Z1470 u30 30),(R Z5315 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2499,Z5812,Z2499,Z2499⟩,⟨(R Z3261 u111 111),Z6861,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z736,Z4506,Z736,Z736⟩,⟨Z1724,(R Z5453 u91 91),Z1724,Z1724⟩,⟨(R u124 Z2709 124),(R Z6100 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3495,Z7109,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3782,(R Z7444 u30 30),(R u68 Z161 68)⟩,⟨(R u53 (R u23 Z1039 23) 53),(R Z4669 u48 48),(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨(R u40 Z1981 40),(R Z5570 u48 48),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u57 Z2916 57),(R Z6453 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4092 u15 15),(R Z7659 u64 64),(R u68 Z371 68)⟩,⟨(R Z1282 u91 91),(R Z4991 u15 15),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2238 u111 111),(R Z5736 u48 48),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u124 Z3094 124),(R (R Z6700 u46 46) u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z618,Z4374,(R (R (R Z7850 u46 46) u64 64) u111 111),Z618⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5356 u48 48),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2560,(R Z5838 u48 48),Z2560,Z2560⟩,⟨Z3321,(R Z6916 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z788 78),Z4533,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1782,(R Z5473 u91 91),Z1782,Z1782⟩,⟨(R u117 Z2738 117),Z6182,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3591,(R Z7155 u111 111),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,Z7246,(R u65 Z20 65)⟩,⟨(R Z887 u22 22),(R Z4565 u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1827 4),(R Z5497 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2761 53),(R Z6289 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3830,(R Z7502 u30 30),(R u1 Z193 1)⟩,⟨(R u86 Z1120 86),Z4713,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u40 Z2046 40),(R Z5666 u106 106),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u121 Z2939 121),(R Z6537 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z450,(R Z4288 u48 48),(R Z7701 u46 46),Z450⟩,⟨Z1331,(R (R Z5015 u15 15) u106 106),Z1331,Z1331⟩,⟨(R Z2320 u46 46),(R (R Z5768 u48 48) u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3158,(R Z6763 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z680 78),Z4405,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),(R Z5399 u48 48),(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨Z2639,(R Z5914 u30 30),Z2639,Z2639⟩,⟨Z3382,(R (R Z7000 u30 30) u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3712,(R Z7352 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z966 u87 87),(R Z4593 u48 48),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u53 Z1874 53),Z5531,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2817 53),Z6342,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u86 Z264 86),Z3878,Z7579,(R u86 Z264 86)⟩,⟨(R u23 Z1147 23),(R (R Z4945 u15 15) u48 48),(R u23 Z1147 23),(R u23 Z1147 23)⟩,⟨(R Z2131 u106 106),(R Z5689 u48 48),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6570,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z532,(R Z4316 u91 91),(R (R Z7740 u30 30) u64 64),Z532⟩,⟨Z1396,(R (R Z5036 u15 15) u48 48),Z1396,Z1396⟩,⟨(R u78 Z2394 78),Z5794,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3209,Z6824,Z3209,Z3209⟩⟩,⟨⟨(R u78 Z696 78),Z4479,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u1 Z1663 1),(R Z5427 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2690 u60 60),Z6010,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3441,(R Z7052 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3739,(R Z7422 u64 64),(R u4 Z145 4)⟩,⟨(R u68 Z1002 68),Z4643,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u40 Z1928 40),Z5554,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u40 Z2878 40),(R Z6409 u30 30),(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨(R u4 Z339 4),Z3966,(R Z7639 u46 46),(R u4 Z339 4)⟩,⟨Z1235,(R (R Z4965 u15 15) u91 91),Z1235,Z1235⟩,⟨Z2208,Z5719,Z2208,Z2208⟩,⟨(R u121 Z3039 121),(R Z6642 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4349 u91 91),Z7801,(R u4 Z566 4)⟩,⟨Z1474,(R Z5326 u91 91),Z1474,Z1474⟩,⟨(R (R Z2504 u104 104) u111 111),(R Z5818 u48 48),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨Z3293,(R (R Z6878 u46 46) u111 111),Z3293,Z3293⟩⟩,⟨⟨Z743,Z4512,Z743,Z743⟩,⟨Z1736,(R (R Z5457 u48 48) u91 91),Z1736,Z1736⟩,⟨(R u53 Z2722 53),(R Z6130 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3540,(R Z7115 u111 111),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3789,(R (R Z7452 u30 30) u64 64),(R u68 Z165 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4673,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u40 Z1986 40),Z5575,(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R u57 Z2920 57),Z6486,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z387,(R Z4106 u15 15),Z7665,Z387⟩,⟨(R Z1309 u30 30),(R (R Z4995 u15 15) u48 48),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2242,Z5743,Z2242,Z2242⟩,⟨(R u124 Z3098 124),(R Z6710 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z626 78),Z4380,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u86 Z1544 86),Z5361,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2581,(R Z5843 u48 48),Z2581,Z2581⟩,⟨Z3335,Z6934,Z3335,Z3335⟩⟩,⟨⟨(R u78 Z799 78),Z4540,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1790,(R Z5477 u91 91),Z1790,Z1790⟩,⟨(R u117 Z2742 117),Z6202,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3596,(R Z7172 u64 64),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,Z7190,(R u1 Z7 1)⟩,⟨Z833,Z4552,Z833,Z833⟩,⟨Z1803,(R Z5483 u91 91),Z1803,Z1803⟩,⟨(R u117 Z2748 117),(R Z6232 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3800,Z7466,(R u68 Z170 68)⟩,⟨(R u86 Z1105 86),Z4686,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5582,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u57 Z2928 57),(R Z6493 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4254 u91 91),(R Z7678 u46 46),(R u65 Z415 65)⟩,⟨Z1315,(R (R Z5002 u15 15) u106 106),Z1315,Z1315⟩,⟨(R u124 Z2274 124),(R (R Z5754 u48 48) u106 106),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3103 124),(R Z6730 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u78 Z632 78),Z4386,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 (R u23 Z1555 23) 32),(R (R Z5375 u48 48) u106 106),(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨Z2602,(R Z5852 u48 48),Z2602,Z2602⟩,⟨Z3352,(R Z6945 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3674,(R (R Z7291 u64 64) u111 111),(R u65 Z26 65)⟩,⟨(R u86 Z897 86),(R Z4573 u106 106),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u40 (R u4 Z1836 4) 40),(R Z5504 u91 91),(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R u117 Z2784 117),Z6302,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3840,Z7520,(R u65 Z213 65)⟩,⟨(R u86 Z1125 86),Z4720,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2083,(R Z5673 u48 48),Z2083,Z2083⟩,⟨(R u121 Z2944 121),(R Z6550 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4294,(R Z7711 u64 64),(R Z466 u14 14)⟩,⟨Z1339,(R Z5021 u15 15),Z1339,Z1339⟩,⟨(R Z2345 u111 111),(R Z5775 u106 106),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R (R Z3183 u30 30) u46 46),Z6780,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u78 Z685 78),Z4415,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1611 32),Z5411,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2659,Z5966,Z2659,Z2659⟩,⟨Z3412,(R Z7015 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3721,(R Z7393 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z973 4),Z4605,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1891 53),Z5538,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z6361 u30 30),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3883,Z7597,(R Z303 u15 15)⟩,⟨(R u23 Z1155 23),(R (R Z4952 u15 15) u91 91),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2160,Z5697,Z2160,Z2160⟩,⟨(R u57 Z3010 57),(R Z6598 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4329 u91 91) u106 106),(R (R Z7762 u30 30) u64 64),(R Z545 u91 91)⟩,⟨(R Z1418 u60 60),(R Z5046 u15 15),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2418,(R Z5801 u48 48),Z2418,Z2418⟩,⟨(R Z3235 u64 64),Z6837,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z701 78),Z4489,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u65 Z1698 65),(R Z5445 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2700 124),(R Z6028 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3472,(R Z7079 u111 111),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3756,(R Z7431 u111 111),(R u4 Z154 4)⟩,⟨(R u68 Z1012 68),(R Z4652 u48 48),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1971 u104 104),Z5561,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2906 u104 104),Z6422,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),(R Z4068 u15 15),(R (R Z7648 u30 30) u46 46),(R u40 (R u4 Z347 4) 40)⟩,⟨(R u57 Z1248 57),(R Z4971 u15 15),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,Z5726,Z2219,Z2219⟩,⟨(R u124 Z3087 124),(R Z6678 u111 111),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4362 u91 91),(R Z7817 u64 64),(R u68 Z583 68)⟩,⟨Z1496,Z5336,Z1496,Z1496⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5827,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u124 Z3302 124),Z6889,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R Z755 u111 111),Z4520,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1761,(R (R Z5465 u91 91) u106 106),Z1761,Z1761⟩,⟨(R u53 Z2728 53),(R Z6154 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3569,Z7126,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R Z7201 u64 64),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R Z4558 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R (R Z5488 u48 48) u91 91),Z1814,Z1814⟩,⟨(R u117 Z2752 117),(R Z6254 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3808,(R Z7484 u46 46),(R u68 Z174 68)⟩,⟨(R u86 Z1113 86),Z4693,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5656 u48 48),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u121 Z2932 121),Z6514,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4273 u106 106),(R (R Z7684 u46 46) u64 64),(R u65 Z424 65)⟩,⟨Z1320,(R Z5006 u15 15),Z1320,Z1320⟩,⟨(R u124 Z2287 124),(R Z5759 u106 106),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6740,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z637,Z4392,Z637,Z637⟩,⟨(R u32 (R u23 Z1562 23) 32),(R Z5381 u106 106),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨Z2609,Z5858,Z2609,Z2609⟩,⟨Z3359,(R Z6970 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,(R Z7304 u111 111),(R u65 Z30 65)⟩,⟨(R u86 Z908 86),(R Z4582 u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1853 68),(R Z5522 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6313,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z225,Z3866,(R Z7562 u46 46),Z225⟩,⟨(R u23 Z1130 23),Z4732,(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨(R u57 Z2100 57),Z5679,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2952 57),(R (R Z6558 u30 30) u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4306,(R (R Z7729 u46 46) u64 64),(R Z490 u106 106)⟩,⟨Z1358,(R Z5027 u15 15),Z1358,Z1358⟩,⟨Z2377,(R Z5781 u106 106),Z2377,Z2377⟩,⟨Z3199,(R Z6792 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z689 78),Z4419,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 (R Z1627 u30 30) 32),(R Z5419 u91 91),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2665,Z5982,Z2665,Z2665⟩,⟨Z3418,(R (R Z7031 u46 46) u111 111),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3729,Z7399,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z982 4),Z4616,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1907 117),(R (R Z5544 u48 48) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2843 117),Z6382,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z328 u87 87),Z3926,(R Z7617 u64 64),(R Z328 u87 87)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R (R Z4957 u15 15) u91 91),(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨Z2190,Z5704,Z2190,Z2190⟩,⟨(R u57 Z3014 57),(R Z6614 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4338 u91 91),(R (R Z7768 u30 30) u64 64),(R u4 Z554 4)⟩,⟨Z1447,(R Z5052 u15 15),Z1447,Z1447⟩,⟨Z2492,Z5807,Z2492,Z2492⟩,⟨(R Z3258 u111 111),(R (R Z6847 u30 30) u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z732,Z4497,Z732,Z732⟩,⟨Z1712,(R Z5449 u91 91),Z1712,Z1712⟩,⟨Z2705,Z6070,Z2705,Z2705⟩,⟨Z3489,(R Z7091 u46 46),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3776,(R Z7441 u111 111),(R u4 Z158 4)⟩,⟨Z1018,(R Z4660 u48 48),Z1018,Z1018⟩,⟨Z1975,(R Z5566 u48 48),Z1975,Z1975⟩,⟨(R Z2910 u104 104),Z6442,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4085 u15 15),(R Z7656 u46 46),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),(R Z4975 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,(R Z5732 u48 48),Z2235,Z2235⟩,⟨(R u124 Z3091 124),(R (R Z6690 u46 46) u111 111),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4367 u91 91),(R Z7832 u64 64),(R u68 Z590 68)⟩,⟨(R u86 Z1531 86),(R Z5353 u106 106),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5833,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3317,Z6902,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4528 u48 48),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1765,(R (R Z5469 u91 91) u106 106),Z1765,Z1765⟩,⟨(R u53 Z2735 53),(R Z6168 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3577,(R Z7141 u46 46),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R Z7234 u46 46),(R u1 Z15 1)⟩,⟨Z873,(R (R Z4562 u48 48) u106 106),Z873,Z873⟩,⟨Z1818,(R (R Z5493 u48 48) u91 91),Z1818,Z1818⟩,⟨(R u53 Z2756 53),Z6274,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3827,(R Z7488 u64 64),(R u1 Z181 1)⟩,⟨(R u86 Z1117 86),Z4705,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u40 Z2036 40),Z5662,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u121 Z2936 121),(R Z6532 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4281,(R (R Z7694 u30 30) u111 111),(R u65 Z431 65)⟩,⟨Z1328,(R (R Z5012 u15 15) u106 106),Z1328,Z1328⟩,⟨(R Z2316 u46 46),(R Z5764 u106 106),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6749,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z641,(R Z4396 u48 48),Z641,Z641⟩,⟨(R u23 Z1571 23),Z5396,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2623,Z5865,Z2623,Z2623⟩,⟨Z3376,(R Z6988 u46 46),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R Z7342 u64 64),(R u65 Z34 65)⟩,⟨(R u23 Z935 23),(R Z4588 u106 106),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u68 Z1864 68),Z5527,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2808 53),Z6330,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3875,(R Z7574 u46 46),(R (R Z253 u14 14) u22 22)⟩,⟨(R u23 Z1137 23),(R (R Z4942 u15 15) u106 106),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨(R u121 Z2125 121),Z5686,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2956 57),(R (R Z6566 u30 30) u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z517,Z4311,(R Z7736 u30 30),Z517⟩,⟨Z1367,(R Z5032 u15 15),Z1367,Z1367⟩,⟨Z2388,(R Z5788 u106 106),Z2388,Z2388⟩,⟨Z3206,Z6806,Z3206,Z3206⟩⟩,⟨⟨(R u78 Z693 78),(R Z4473 u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5423 u91 91),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2678,Z5994,Z2678,Z2678⟩,⟨Z3425,(R Z7036 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3735,Z7412,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z989 4),Z4629,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1914 117),(R Z5549 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2859,(R Z6400 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R Z333 u87 87),Z3942,Z7634,(R Z333 u87 87)⟩,⟨(R u86 Z1221 86),(R (R Z4961 u15 15) u91 91),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2198,(R Z5715 u106 106),Z2198,Z2198⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6628 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4342 u48 48) u91 91),(R (R Z7795 u64 64) u111 111),(R u4 Z561 4)⟩,⟨(R Z1471 u30 30),(R (R Z5317 u91 91) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2501 u104 104) u111 111),Z5813,(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,⟨(R Z3263 u111 111),(R Z6862 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z737,Z4509,Z737,Z737⟩,⟨Z1729,(R (R Z5454 u91 91) u106 106),Z1729,Z1729⟩,⟨(R u124 Z2710 124),Z6110,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3536,Z7110,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3784,(R (R Z7449 u30 30) u46 46),(R u68 Z162 68)⟩,⟨(R u53 Z1041 53),(R Z4670 u48 48),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u40 Z1982 40),(R Z5571 u48 48),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u57 Z2917 57),(R Z6454 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4093 u15 15) u48 48),Z7662,(R u68 Z372 68)⟩,⟨Z1288,(R (R Z4992 u15 15) u106 106),Z1288,Z1288⟩,⟨Z2239,(R Z5737 u48 48),Z2239,Z2239⟩,⟨(R u124 Z3095 124),(R Z6702 u111 111),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z619,Z4375,(R (R Z7851 u46 46) u64 64),Z619⟩,⟨(R u86 Z1535 86),Z5357,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2572,(R Z5839 u48 48),Z2572,Z2572⟩,⟨Z3323,Z6925,Z3323,Z3323⟩⟩,⟨⟨Z791,Z4536,Z791,Z791⟩,⟨Z1787,(R (R Z5474 u48 48) u91 91),Z1787,Z1787⟩,⟨(R u117 Z2739 117),Z6190,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3593,(R Z7168 u46 46),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R (R Z7256 u30 30) u64 64),(R u65 Z22 65)⟩,⟨Z888,(R Z4566 u106 106),Z888,Z888⟩,⟨(R u4 Z1828 4),(R Z5498 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2780 117),(R Z6290 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3833,(R Z7508 u46 46),(R u65 Z202 65)⟩,⟨(R u86 Z1121 86),Z4714,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R (R u40 Z2052 40) u48 48),(R Z5667 u106 106),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨(R u121 Z2940 121),(R Z6538 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z456,Z4290,(R Z7702 u111 111),Z456⟩,⟨Z1335,(R (R Z5016 u15 15) u106 106),Z1335,Z1335⟩,⟨Z2321,(R (R Z5769 u48 48) u106 106),Z2321,Z2321⟩,⟨(R (R Z3179 u46 46) u64 64),Z6767,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z681 78),Z4406,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5401 u48 48),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2645,Z5923,Z2645,Z2645⟩,⟨Z3384,(R Z7005 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3713,(R (R Z7361 u30 30) u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z967 u91 91),(R Z4596 u48 48),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1879 53),(R Z5532 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2818 53),(R Z6346 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3879,Z7586,(R u86 (R u78 Z268 78) 86)⟩,⟨(R u23 Z1150 23),(R Z4947 u15 15),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2151,(R Z5691 u48 48),Z2151,Z2151⟩,⟨(R u121 Z2977 121),Z6581,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4321 u91 91),(R (R Z7744 u30 30) u46 46),(R Z540 u91 91)⟩,⟨(R u32 Z1399 32),(R (R Z5038 u15 15) u48 48),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2395 u106 106),Z5795,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3211,(R Z6825 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z697 78),Z4480,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1680,(R Z5429 u91 91),Z1680,Z1680⟩,⟨(R Z2692 u60 60),(R Z6014 u46 46),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3446,(R Z7067 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3741,Z7423,(R u4 Z147 4)⟩,⟨(R u68 Z1004 68),Z4644,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u40 Z1937 40),Z5555,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2881 u64 64),(R Z6410 u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z3970,(R Z7640 u111 111),(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),(R Z4967 u15 15),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,Z5721,Z2210,Z2210⟩,⟨(R u124 Z3083 124),Z6646,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4350 u91 91),(R Z7802 u64 64),(R u68 Z574 68)⟩,⟨Z1476,Z5328,Z1476,Z1476⟩,⟨(R (R Z2505 u104 104) u111 111),(R Z5819 u48 48),(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,⟨(R u124 Z3295 124),(R Z6879 u46 46),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z745,(R Z4513 u106 106),Z745,Z745⟩,⟨Z1741,(R Z5458 u91 91),Z1741,Z1741⟩,⟨(R u53 Z2723 53),Z6134,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3543,(R Z7117 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3793,(R Z7458 u111 111),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),Z4674,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1990,Z5576,Z1990,Z1990⟩,⟨(R u57 Z2921 57),(R Z6489 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4108 u15 15),(R Z7666 u64 64),(R u1 Z389 1)⟩,⟨(R Z1310 u30 30),(R Z4997 u15 15),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2264 u48 48),Z5745,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u124 Z3099 124),Z6716,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4381 u106 106),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u78 Z1545 78),Z5362,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2582,(R Z5845 u48 48),Z2582,Z2582⟩,⟨Z3337,Z6935,Z3337,Z3337⟩⟩,⟨⟨(R Z809 u96 96),Z4545,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1792,(R Z5479 u91 91),Z1792,Z1792⟩,⟨(R u117 Z2743 117),Z6206,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3613,Z7176,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,Z7191,(R u1 Z8 1)⟩,⟨(R u65 Z840 65),(R Z4553 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,(R Z5484 u91 91),Z1805,Z1805⟩,⟨(R u117 Z2749 117),Z6234,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3801,(R Z7467 u64 64),(R u68 Z171 68)⟩,⟨(R u86 Z1107 86),Z4688,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5583,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u57 Z2929 57),(R Z6494 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4256 u91 91),(R Z7681 u64 64),(R u65 Z418 65)⟩,⟨Z1316,(R Z5003 u15 15),Z1316,Z1316⟩,⟨(R u124 Z2276 124),(R Z5755 u106 106),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3104 124),Z6733,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4388,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1557 32),(R Z5376 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2606,Z5853,Z2606,Z2606⟩,⟨Z3353,(R Z6958 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3675,(R Z7292 u64 64),(R u65 Z27 65)⟩,⟨Z899,(R Z4574 u106 106),Z899,Z899⟩,⟨(R u40 (R u4 Z1837 4) 40),(R Z5505 u91 91),(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R u117 Z2785 117),Z6306,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3841,(R Z7521 u64 64),(R u65 Z214 65)⟩,⟨(R u86 Z1126 86),Z4729,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u57 Z2086 57),Z5674,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2945 121),(R (R Z6553 u30 30) u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4297,(R Z7714 u46 46),(R u78 Z467 78)⟩,⟨Z1340,(R (R Z5022 u15 15) u48 48),Z1340,Z1340⟩,⟨Z2346,(R Z5777 u106 106),Z2346,Z2346⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z6781,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4416,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1612 32),Z5413,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2660,Z5970,Z2660,Z2660⟩,⟨Z3413,(R Z7018 u46 46),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3725,(R (R Z7394 u46 46) u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z976 4),Z4608,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1900 117),Z5540,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2833 117),(R Z6362 u30 30),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z309,Z3884,(R Z7601 u46 46),Z309⟩,⟨Z1182,(R (R Z4954 u15 15) u91 91),Z1182,Z1182⟩,⟨(R Z2161 u46 46),Z5700,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3011 57),(R Z6600 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z546,(R (R Z4331 u91 91) u106 106),(R (R (R Z7763 u30 30) u46 46) u111 111),Z546⟩,⟨(R u124 Z1435 124),(R Z5047 u15 15),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2423 u15 15) u48 48),Z5803,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3237,(R Z6838 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z702 78),Z4490,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u65 Z1700 65),(R Z5446 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2701 124),Z6042,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3475,Z7080,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3757,Z7432,(R u4 Z155 4)⟩,⟨(R u68 Z1013 68),(R Z4653 u48 48),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1972 u104 104),Z5562,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2907,Z6430,Z2907,Z2907⟩⟩,⟨⟨(R u4 Z351 4),(R Z4080 u15 15),(R (R Z7649 u30 30) u111 111),(R u4 Z351 4)⟩,⟨(R u57 Z1250 57),(R (R Z4972 u15 15) u48 48),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2224,Z5728,Z2224,Z2224⟩,⟨(R u124 Z3088 124),Z6682,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4364 u91 91),(R (R Z7827 u46 46) u111 111),(R u68 Z586 68)⟩,⟨Z1497,Z5338,Z1497,Z1497⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5828,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3304,Z6894,Z3304,Z3304⟩⟩,⟨⟨(R Z756 u111 111),Z4524,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1762 u106 106),(R (R (R Z5466 u48 48) u91 91) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2729 53),(R Z6158 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3570,(R Z7127 u64 64),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,Z7220,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z4559 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,(R (R Z5489 u48 48) u91 91),Z1815,Z1815⟩,⟨Z2753,Z6258,Z2753,Z2753⟩⟩,⟨⟨Z175,Z3809,(R (R Z7485 u46 46) u64 64),Z175⟩,⟨(R u86 Z1114 86),Z4701,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2029 u111 111),Z5657,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2933 121),(R Z6518 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4274 u106 106),(R (R Z7686 u64 64) u111 111),(R u65 Z427 65)⟩,⟨Z1322,(R Z5008 u15 15),Z1322,Z1322⟩,⟨(R Z2290 u106 106),(R Z5760 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6744 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z638,(R Z4393 u48 48),Z638,Z638⟩,⟨(R u23 Z1564 23),Z5388,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2610,Z5859,Z2610,Z2610⟩,⟨Z3372,Z6971,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R Z7306 u64 64),(R u65 Z31 65)⟩,⟨Z914,(R Z4585 u106 106),Z914,Z914⟩,⟨(R u68 Z1854 68),Z5523,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6314,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z228,Z3868,(R (R Z7563 u46 46) u64 64),Z228⟩,⟨(R u23 Z1134 23),(R Z4938 u15 15),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨(R u57 Z2102 57),(R Z5680 u48 48),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2953 57),(R Z6561 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z493,Z4307,(R Z7730 u111 111),Z493⟩,⟨Z1363,(R Z5028 u15 15),Z1363,Z1363⟩,⟨(R u78 Z2378 78),(R Z5782 u106 106),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3200,Z6794,Z3200,Z3200⟩⟩,⟨⟨(R u78 Z690 78),Z4420,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5420 u91 91),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2666,Z5986,Z2666,Z2666⟩,⟨Z3420,(R Z7032 u46 46),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3730,Z7403,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),Z4619,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1909 117),(R Z5545 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2844 117),(R Z6386 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z329,Z3930,(R (R Z7629 u46 46) u64 64),Z329⟩,⟨(R u32 (R u23 Z1191 23) 32),(R (R Z4958 u15 15) u91 91),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z2194,Z5707,Z2194,Z2194⟩,⟨(R u57 Z3015 57),(R Z6618 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4339 u91 91),(R Z7775 u64 64),(R u4 Z555 4)⟩,⟨Z1464,(R Z5053 u15 15),Z1464,Z1464⟩,⟨Z2493,Z5809,Z2493,Z2493⟩,⟨Z3259,(R Z6855 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z733,Z4498,Z733,Z733⟩,⟨Z1717,(R Z5450 u91 91),Z1717,Z1717⟩,⟨(R u124 Z2706 124),(R Z6086 u46 46),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3491,Z7107,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3778,Z7442,(R u68 Z159 68)⟩,⟨Z1023,(R Z4666 u48 48),Z1023,Z1023⟩,⟨(R Z1976 u104 104),(R Z5567 u48 48),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2911 u104 104),(R Z6446 u64 64),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4087 u15 15),(R Z7657 u111 111),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),(R Z4977 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2236 u111 111),(R Z5733 u48 48),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u124 Z3092 124),(R Z6694 u46 46),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4368 u91 91),(R (R Z7845 u46 46) u64 64),(R u68 Z592 68)⟩,⟨(R u78 Z1532 78),Z5354,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5834,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3318,Z6904,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z785 78),Z4529,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1771,(R (R Z5471 u91 91) u106 106),Z1771,Z1771⟩,⟨(R u53 Z2736 53),Z6174,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3585,(R Z7144 u64 64),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R Z7237 u64 64),(R u1 Z16 1)⟩,⟨Z879,(R (R Z4563 u48 48) u106 106),Z879,Z879⟩,⟨(R u4 Z1822 4),(R Z5494 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2758 53),(R Z6278 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3828,Z7492,(R u1 Z186 1)⟩,⟨(R u86 Z1118 86),Z4706,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u40 Z2040 40),(R Z5664 u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u121 Z2937 121),(R Z6533 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z436,Z4282,(R Z7695 u30 30),Z436⟩,⟨Z1329,(R (R Z5013 u15 15) u106 106),Z1329,Z1329⟩,⟨(R Z2318 u46 46),(R Z5766 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6752,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z651,Z4397,Z651,Z651⟩,⟨Z1595,(R Z5397 u48 48),Z1595,Z1595⟩,⟨Z2634,Z5868,Z2634,Z2634⟩,⟨Z3378,(R Z6991 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3707,(R Z7349 u46 46),Z35⟩,⟨Z947,Z4589,Z947,Z947⟩,⟨(R Z1865 u104 104),Z5528,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2809 53),(R Z6334 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3876,Z7576,(R (R Z254 u14 14) u22 22)⟩,⟨(R u23 Z1141 23),(R Z4943 u15 15),(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨(R u121 Z2126 121),(R Z5687 u48 48),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z6567 u30 30) u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R Z518 u15 15),Z4312,(R (R Z7737 u30 30) u46 46),(R Z518 u15 15)⟩,⟨Z1394,(R Z5034 u15 15),Z1394,Z1394⟩,⟨(R u78 Z2389 78),(R Z5789 u48 48),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3207,Z6818,Z3207,Z3207⟩⟩,⟨⟨(R u78 Z694 78),(R Z4474 u106 106),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5424 u48 48) u91 91),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2679,Z5998,Z2679,Z2679⟩,⟨Z3427,Z7038,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3737,Z7416,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z990 4),Z4641,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1917 117),(R Z5550 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u40 Z2865 40),Z6402,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z334,Z3954,Z7635,Z334⟩,⟨(R u86 Z1224 86),(R (R Z4962 u15 15) u91 91),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2202,(R Z5716 u106 106),Z2202,Z2202⟩,⟨(R u121 Z3036 121),Z6634,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4344 u48 48) u91 91),(R Z7799 u46 46),(R u4 Z563 4)⟩,⟨(R Z1472 u30 30),(R (R Z5320 u48 48) u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2502 u104 104) u111 111),Z5816,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨(R u124 Z3291 124),(R Z6868 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z739,Z4510,Z739,Z739⟩,⟨Z1734,(R Z5455 u91 91),Z1734,Z1734⟩,⟨Z2715,Z6118,Z2715,Z2715⟩,⟨Z3538,Z7111,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3786,(R (R Z7450 u30 30) u111 111),(R u68 Z163 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4671 u48 48),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u40 Z1984 40),Z5572,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u57 Z2918 57),Z6462,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4095 u15 15) u48 48),(R Z7663 u46 46),(R u68 Z377 68)⟩,⟨Z1296,(R Z4993 u15 15),Z1296,Z1296⟩,⟨(R Z2240 u111 111),Z5738,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 Z3096 124),(R (R Z6706 u64 64) u111 111),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4376,(R (R Z7852 u64 64) u111 111),(R (R Z620 u14 14) u15 15)⟩,⟨(R u78 Z1536 78),Z5358,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2573,(R Z5841 u48 48),Z2573,Z2573⟩,⟨Z3327,(R Z6929 u111 111),Z3327,Z3327⟩⟩,⟨⟨Z793,Z4537,Z793,Z793⟩,⟨Z1788,(R Z5475 u91 91),Z1788,Z1788⟩,⟨(R u117 Z2740 117),(R Z6193 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3594,(R (R Z7169 u46 46) u64 64),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R Z7264 u64 64),(R u65 Z23 65)⟩,⟨(R Z889 u22 22),(R Z4567 u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u40 (R u4 Z1831 4) 40),(R Z5499 u91 91),(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u117 Z2781 117),(R Z6292 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3835,Z7510,(R u65 Z206 65)⟩,⟨(R u86 Z1122 86),Z4715,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u40 Z2053 40),(R Z5668 u106 106),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u121 Z2941 121),(R Z6541 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4291,Z7703,(R Z461 u14 14)⟩,⟨Z1336,(R (R Z5017 u15 15) u106 106),Z1336,Z1336⟩,⟨Z2328,(R (R Z5770 u48 48) u106 106),Z2328,Z2328⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6776 u111 111),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z682 78),Z4408,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5402 u48 48),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2646,Z5954,Z2646,Z2646⟩,⟨Z3385,(R Z7008 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3715,(R Z7369 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z968 u87 87) u91 91),Z4600,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u53 Z1881 53),Z5533,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z6348 u64 64),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3880,(R (R Z7593 u30 30) u46 46),(R u78 Z269 78)⟩,⟨(R u23 Z1151 23),(R Z4948 u15 15),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z2157 u46 46),(R Z5692 u48 48),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2979 121),Z6582,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z541,(R Z4322 u91 91),(R (R Z7747 u30 30) u64 64),Z541⟩,⟨(R u32 Z1400 32),(R (R Z5040 u15 15) u48 48),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2412,(R Z5796 u48 48),Z2412,Z2412⟩,⟨(R Z3232 u64 64),(R Z6828 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z698 78),Z4481,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u65 Z1689 65),(R Z5430 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2693,(R Z6018 u111 111),Z2693,Z2693⟩,⟨Z3469,Z7070,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3750,Z7426,(R u4 Z149 4)⟩,⟨(R u68 Z1006 68),Z4648,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1949 u46 46),Z5557,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2894,Z6414,Z2894,Z2894⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),(R Z4058 u15 15),Z7641,(R u40 (R u4 Z341 4) 40)⟩,⟨(R u57 Z1242 57),(R Z4968 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,Z5723,Z2212,Z2212⟩,⟨(R u124 Z3084 124),(R Z6650 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4352 u91 91),(R (R Z7812 u46 46) u111 111),(R u68 Z577 68)⟩,⟨Z1478,(R Z5330 u106 106),Z1478,Z1478⟩,⟨(R Z2506 u104 104),(R Z5821 u48 48),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨(R u124 Z3296 124),(R (R Z6880 u46 46) u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z748,(R Z4514 u106 106),Z748,Z748⟩,⟨Z1744,(R Z5460 u91 91),Z1744,Z1744⟩,⟨(R u53 Z2724 53),Z6138,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3563,(R Z7118 u30 30),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3794,Z7459,(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),Z4676,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,Z5577,Z1995,Z1995⟩,⟨(R u57 Z2922 57),(R Z6490 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4113 u15 15),(R Z7669 u46 46),(R u1 Z392 1)⟩,⟨(R Z1311 u30 30),(R Z4998 u15 15),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2266 u60 60),Z5748,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3100 124),Z6724,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4382 u106 106),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5366 u48 48),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2583,(R Z5846 u48 48),Z2583,Z2583⟩,⟨Z3339,Z6937,Z3339,Z3339⟩⟩,⟨⟨Z811,Z4546,Z811,Z811⟩,⟨Z1796,(R Z5480 u91 91),Z1796,Z1796⟩,⟨(R u117 Z2744 117),Z6214,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3614,Z7186,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3629,(R Z7198 u46 46),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),(R Z4556 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,(R Z5486 u91 91),Z1808,Z1808⟩,⟨(R u117 Z2750 117),Z6246,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3803,Z7472,(R u68 Z172 68)⟩,⟨(R u86 Z1108 86),Z4690,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2026 u104 104),Z5586,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2930 121),Z6498,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4258,(R (R Z7682 u46 46) u111 111),(R u65 Z421 65)⟩,⟨Z1317,(R Z5004 u15 15),Z1317,Z1317⟩,⟨(R u124 Z2278 124),(R Z5756 u106 106),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3105,Z6734,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z634 78),Z4389,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 (R u23 Z1558 23) 32),(R Z5378 u106 106),(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨Z2607,Z5855,Z2607,Z2607⟩,⟨Z3355,Z6964,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3677,Z7295,(R u65 Z28 65)⟩,⟨(R u86 Z901 86),(R Z4575 u106 106),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1838 4),(R Z5508 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6309 u30 30),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3854,(R (R Z7530 u30 30) u64 64),(R u65 Z218 65)⟩,⟨(R u86 Z1127 86),Z4730,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u57 Z2089 57),Z5676,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2946,(R (R Z6554 u30 30) u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z472 78),Z4298,(R (R Z7727 u46 46) u111 111),(R u78 Z472 78)⟩,⟨Z1347,(R Z5023 u15 15),Z1347,Z1347⟩,⟨(R Z2347 u111 111),(R Z5778 u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3196,Z6782,Z3196,Z3196⟩⟩,⟨⟨(R u78 Z687 78),Z4417,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1614 32),Z5414,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2661,Z5974,Z2661,Z2661⟩,⟨Z3415,(R Z7021 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z88,Z3726,(R (R Z7396 u64 64) u111 111),Z88⟩,⟨(R u4 Z978 4),Z4613,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1903 117),(R Z5542 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2834 117),Z6370,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z316,Z3885,(R Z7604 u64 64),Z316⟩,⟨(R u32 (R u23 Z1187 23) 32),(R (R Z4955 u15 15) u91 91),(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨(R Z2162 u46 46),Z5701,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3012 57),Z6602,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4334 u91 91),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u4 Z548 4)⟩,⟨(R u124 Z1436 124),(R Z5049 u15 15),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2425 u15 15) u48 48),Z5805,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3244,(R Z6840 u30 30),Z3244,Z3244⟩⟩,⟨⟨(R u78 Z703 78),Z4493,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u65 Z1703 65),(R (R Z5447 u48 48) u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u124 Z2703 124),(R Z6061 u30 30),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3477,(R Z7081 u64 64),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3763,(R Z7433 u64 64),(R u4 Z156 4)⟩,⟨(R u68 Z1015 68),(R Z4656 u48 48),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1973 u104 104),Z5564,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2908 u104 104),(R Z6434 u46 46),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),(R (R Z4081 u15 15) u106 106),(R Z7650 u30 30),(R u40 (R u4 Z352 4) 40)⟩,⟨(R u121 Z1268 121),(R Z4973 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2225,Z5730,Z2225,Z2225⟩,⟨(R u124 Z3089 124),(R Z6686 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4365 u91 91),(R (R Z7829 u46 46) u64 64),(R u68 Z587 68)⟩,⟨Z1498,Z5339,Z1498,Z1498⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5830,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R u124 Z3307 124),(R Z6898 u111 111),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R Z757 u111 111),(R Z4526 u48 48),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1763 u106 106),(R (R Z5467 u91 91) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2731 53),Z6162,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3574,(R (R Z7133 u30 30) u46 46),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3637,Z7227,(R u1 Z13 1)⟩,⟨Z859,(R Z4560 u106 106),Z859,Z859⟩,⟨Z1816,(R (R Z5490 u48 48) u91 91),Z1816,Z1816⟩,⟨(R u53 Z2754 53),Z6262,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3823,(R Z7486 u111 111),(R u1 Z176 1)⟩,⟨(R u86 Z1115 86),Z4702,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u40 Z2033 40),Z5659,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u121 Z2934 121),Z6526,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4275 u106 106),(R Z7687 u64 64),(R u65 Z428 65)⟩,⟨Z1325,(R Z5010 u15 15),Z1325,Z1325⟩,⟨Z2295,(R (R Z5761 u48 48) u106 106),Z2295,Z2295⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6745 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z639,(R Z4394 u48 48),Z639,Z639⟩,⟨Z1566,(R Z5390 u48 48),Z1566,Z1566⟩,⟨Z2611,Z5862,Z2611,Z2611⟩,⟨Z3373,(R Z6978 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,Z7332,(R u65 Z32 65)⟩,⟨Z917,(R Z4586 u106 106),Z917,Z917⟩,⟨(R u68 Z1859 68),(R Z5525 u48 48),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,Z6318,Z2806,Z2806⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3873,Z7567,(R (R Z249 u14 14) u22 22)⟩,⟨(R u23 Z1135 23),(R Z4940 u15 15),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R u121 Z2121 121),Z5683,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2954 57),(R Z6562 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4309,(R Z7732 u64 64),(R Z514 u15 15)⟩,⟨Z1364,(R (R Z5029 u15 15) u48 48),Z1364,Z1364⟩,⟨(R u78 Z2383 78),(R Z5784 u106 106),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3203,(R Z6803 u111 111),Z3203,Z3203⟩⟩,⟨⟨(R u78 Z691 78),Z4469,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z5421 u91 91) u106 106),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2667,(R Z5989 u30 30),Z2667,Z2667⟩,⟨Z3422,(R (R Z7033 u46 46) u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3732,(R Z7408 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z986 4),Z4620,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1911 117),(R Z5546 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2846 117),Z6394,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z330 u87 87),(R Z3934 u106 106),(R (R Z7631 u64 64) u111 111),(R Z330 u87 87)⟩,⟨(R u32 Z1200 32),(R (R (R Z4959 u15 15) u48 48) u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2195,(R (R Z5710 u48 48) u106 106),Z2195,Z2195⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6622,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4340 u91 91),(R Z7781 u64 64),(R u4 Z557 4)⟩,⟨(R Z1469 u30 30),(R Z5056 u15 15),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2496,Z5810,Z2496,Z2496⟩,⟨(R Z3260 u111 111),(R Z6859 u46 46),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z734,Z4505,Z734,Z734⟩,⟨Z1718,(R Z5452 u91 91),Z1718,Z1718⟩,⟨(R u124 Z2707 124),(R Z6098 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3493,(R Z7108 u30 30),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3780,(R Z7443 u64 64),(R u68 Z160 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R Z4668 u48 48),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1977,(R Z5568 u48 48),Z1977,Z1977⟩,⟨(R u57 Z2914 57),(R Z6448 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4088 u15 15),Z7658,(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),(R Z4978 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2237 u111 111),(R Z5734 u48 48),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u124 Z3093 124),(R (R Z6698 u46 46) u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z599,Z4373,(R (R Z7849 u46 46) u111 111),Z599⟩,⟨Z1533,Z5355,Z1533,Z1533⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5837,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3319,Z6910,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z786 78),Z4532,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1773,(R (R Z5472 u91 91) u106 106),Z1773,Z1773⟩,⟨(R u117 Z2737 117),Z6178,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3589,(R Z7148 u46 46),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R Z7244 u46 46),(R u1 Z18 1)⟩,⟨(R Z885 u22 22),(R (R Z4564 u48 48) u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u40 (R u4 Z1825 4) 40),(R Z5495 u91 91),(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u53 Z2759 53),Z6286,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3829,Z7501,(R u1 Z192 1)⟩,⟨(R u86 Z1119 86),Z4708,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u40 Z2042 40),(R (R Z5665 u48 48) u106 106),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u121 Z2938 121),(R Z6534 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z440,(R Z4286 u48 48),(R (R Z7696 u30 30) u64 64),Z440⟩,⟨Z1330,(R (R (R Z5014 u15 15) u48 48) u106 106),Z1330,Z1330⟩,⟨(R Z2319 u46 46),(R Z5767 u106 106),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6762,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4398,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R Z5398 u48 48),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨Z2635,Z5871,Z2635,Z2635⟩,⟨Z3380,(R (R Z6997 u30 30) u46 46),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3710,Z7351,(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z964 u87 87) u91 91),Z4592,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1871,Z5530,Z1871,Z1871⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z6338 u111 111),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3877,(R Z7577 u64 64),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u23 Z1146 23),(R Z4944 u15 15),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R u121 Z2128 121),(R Z5688 u48 48),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z6568 u30 30) u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z526,(R Z4314 u91 91),(R (R Z7738 u30 30) u111 111),Z526⟩,⟨(R u32 Z1395 32),(R Z5035 u15 15),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u78 Z2390 78),Z5792,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3208,Z6821,Z3208,Z3208⟩⟩,⟨⟨(R u78 Z695 78),Z4477,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1659,(R Z5426 u91 91),Z1659,Z1659⟩,⟨Z2689,Z6002,Z2689,Z2689⟩,⟨Z3430,Z7042,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3738,(R Z7420 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z999 68),Z4642,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,(R Z5552 u48 48),Z1924,Z1924⟩,⟨(R u40 Z2869 40),Z6406,(R u40 Z2869 40),(R u40 Z2869 40)⟩⟩,⟨⟨(R u4 Z335 4),Z3958,Z7636,(R u4 Z335 4)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z4964 u15 15) u91 91),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2207,(R Z5718 u48 48),Z2207,Z2207⟩,⟨(R u121 Z3037 121),(R Z6638 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4346 u91 91),(R Z7800 u111 111),(R u4 Z564 4)⟩,⟨Z1473,(R Z5325 u91 91),Z1473,Z1473⟩,⟨(R Z2503 u111 111),(R Z5817 u48 48),(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3292,(R Z6877 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z742,Z4511,Z742,Z742⟩,⟨Z1735,(R Z5456 u91 91),Z1735,Z1735⟩,⟨(R u53 Z2721 53),(R Z6129 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3539,(R Z7114 u46 46),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3787,(R Z7451 u30 30),(R u68 Z164 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4672 u48 48),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u40 Z1985 40),Z5573,(R u40 Z1985 40),(R u40 Z1985 40)⟩,⟨(R u57 Z2919 57),(R Z6478 u46 46),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4096 u15 15) u48 48),(R Z7664 u111 111),(R Z384 u104 104)⟩,⟨Z1302,(R Z4994 u15 15),Z1302,Z1302⟩,⟨(R Z2241 u111 111),Z5741,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3097 124),(R (R Z6708 u64 64) u111 111),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4378,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5359,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2576,(R Z5842 u48 48),Z2576,Z2576⟩,⟨Z3331,(R Z6931 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z797 78),Z4538,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1789,(R Z5476 u91 91),Z1789,Z1789⟩,⟨(R u117 Z2741 117),Z6198,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3595,(R (R Z7171 u64 64) u111 111),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R Z7274 u46 46),(R u65 Z24 65)⟩,⟨(R Z890 u22 22),(R Z4569 u106 106),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u4 Z1833 4),(R Z5501 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2782 117),Z6294,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3837,(R Z7511 u64 64),(R u65 Z208 65)⟩,⟨(R u86 Z1123 86),Z4716,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R (R u40 Z2055 40) u48 48),(R Z5670 u106 106),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨(R u121 Z2942 121),(R Z6542 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4292,(R Z7704 u64 64),(R Z462 u14 14)⟩,⟨Z1337,(R (R Z5019 u15 15) u106 106),Z1337,Z1337⟩,⟨(R Z2342 u111 111),(R (R Z5772 u48 48) u106 106),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z6777,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4413,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),Z5407,(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨Z2649,Z5958,Z2649,Z2649⟩,⟨Z3386,Z7009,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3716,(R Z7376 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z969 u87 87) u91 91),Z4601,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u53 Z1885 53),(R Z5535 u48 48),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2820 53),Z6350,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3881,(R Z7595 u30 30),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u23 Z1153 23),(R Z4950 u15 15),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z2158 u46 46),Z5693,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2981 121),(R Z6590 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4326 u91 91),(R (R Z7753 u30 30) u64 64),(R Z543 u91 91)⟩,⟨(R u32 Z1405 32),(R (R Z5041 u15 15) u48 48),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2413,(R Z5798 u48 48),Z2413,Z2413⟩,⟨(R Z3233 u64 64),Z6830,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4486 u48 48),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1692 65),(R Z5443 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2694 124),Z6022,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3470,Z7071,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3753,Z7427,(R u4 Z152 4)⟩,⟨(R u68 Z1008 68),(R Z4649 u48 48),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1955,Z5558,Z1955,Z1955⟩,⟨Z2900,Z6416,Z2900,Z2900⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4062 u15 15) u91 91),(R Z7642 u64 64),(R u4 Z345 4)⟩,⟨(R u57 Z1244 57),(R (R Z4969 u15 15) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2213,Z5724,Z2213,Z2213⟩,⟨(R u124 Z3085 124),(R Z6652 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4354 u91 91),(R (R Z7814 u46 46) u64 64),(R u68 Z580 68)⟩,⟨Z1479,Z5331,Z1479,Z1479⟩,⟨Z2507,(R Z5822 u48 48),Z2507,Z2507⟩,⟨Z3298,(R (R Z6882 u64 64) u111 111),Z3298,Z3298⟩⟩,⟨⟨(R Z753 u111 111),(R Z4516 u106 106),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1750,(R Z5462 u91 91),Z1750,Z1750⟩,⟨(R u53 Z2725 53),Z6142,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3566,Z7119,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3797,(R Z7460 u64 64),(R u68 Z168 68)⟩,⟨(R u86 Z1103 86),Z4677,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2016,Z5579,Z2016,Z2016⟩,⟨(R u57 Z2926 57),(R Z6491 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4114 u15 15),Z7671,(R u1 Z396 1)⟩,⟨Z1312,(R Z5000 u15 15),Z1312,Z1312⟩,⟨(R (R Z2267 u48 48) u60 60),Z5749,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R u124 Z3101 124),(R Z6727 u46 46),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4384 u106 106),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1553,Z5371,Z1553,Z1553⟩,⟨Z2584,(R Z5848 u48 48),Z2584,Z2584⟩,⟨Z3341,Z6939,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z814 1),Z4547,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,(R (R Z5481 u48 48) u91 91),Z1797,Z1797⟩,⟨(R u117 Z2745 117),(R Z6218 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3615,(R Z7187 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36756 ok36756)
