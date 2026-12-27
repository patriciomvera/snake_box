import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s27892 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138549069316101) (lf 155653) (lf 155653)) (node (lf 12416524453) (lf 1117024657037197356) (lf 12416524453) (lf 12416524453)) (node (lf 6241853523) (lf 10067140630) (lf 6241853523) (lf 6241853523)) (node (lf 974947) (lf 107762877497376) (lf 974947) (lf 974947))) (node (node (lf 13624254603) (lf 963872583899070522) (lf 13624254603) (lf 13624254603)) (node (lf 3825524759) (lf 15301640268) (lf 3825524759) (lf 3825524759)) (node (lf 14094516378) (lf 6789068428839538032652) (lf 14094516378) (lf 14094516378)) (node (lf 1007675) (lf 120958627840056) (lf 1007675) (lf 1007675))) (node (node (lf 10000416900) (lf 1144050653250650119) (lf 10000416900) (lf 10000416900)) (node (lf 1597507) (lf 9298167921729048674362) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 7010456380421731205134) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506477)) (node (node (lf 105014032031895) (lf 1135024764445753430) (lf 105014032031895) (lf 105014032031895)) (node (lf 51132727140421) (lf 9372062999808240975958) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958059) (lf 118757188632596) (lf 1958059) (lf 1958059)) (lf 3391851))) (node (node (node (lf 7158066364012550996100) (lf 11677319173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 7896044228741662457902) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775720983) (lf 15235022880) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 8560118002699601379364) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723237347941498886) (lf 131948912148485) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11585104751532957909018) (lf 126458199326806) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701903) (lf 6493974566855176880140) (lf 69825498701903) (lf 69825498701903)) (node (lf 69826438225983) (lf 15570796648) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5972893719) (lf 927837191353778222) (lf 5972893719) (lf 5972893719)) (node (lf 56630687899719) (lf 1080981565829988428) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 882783598598979598) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522875)) (node (node (lf 15100813471) (lf 1144046257351671920) (lf 15100813471) (lf 15100813471)) (node (lf 100949364644900102929465414) (lf 9372063007504822370404) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177957) (lf 96767089967126) (lf 16175177957) (lf 16175177957)) (lf 3252619))) (node (node (node (lf 1630343) (lf 1089612) (lf 1630343) (lf 1630343)) (node (lf 131403519221903) (lf 8855401021365870575662) (lf 131403519221903) (lf 131403519221903)) (node (lf 972895731106496662) (lf 1859772) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 991351) (lf 101166210285606) (lf 991351) (lf 991351))) (node (node (lf 3288473613) (lf 1026938369496236039) (lf 3288473613) (lf 3288473613)) (node (lf 16912982202) (lf 136354877866086) (lf 16912982202) (lf 16912982202)) (node (lf 12986944727638820388896) (lf 7969822179145682452492) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3514795) (lf 118760409858116) (lf 3514795) (lf 3514795))) (node (node (lf 14564139161) (lf 16644292728) (lf 14564139161) (lf 14564139161)) (node (lf 8486466157489772093574) (lf 1144052852273938508) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835915977) (lf 693635712783958036) (lf 136904835915977) (lf 136904835915977)) (lf 3260753)) (node (node (lf 1026913085091496068) (lf 15301640236) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 53331750412365) (lf 1022405085738827788) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114734831) (lf 720660609083113498) (lf 17114734831) (lf 17114734831)) (lf 3359103))) (node (node (node (lf 1187973) (lf 16107217008) (lf 1187973) (lf 1187973)) (node (lf 16174686383) (lf 9372026949020989390894) (lf 16174686383) (lf 16174686383)) (node (lf 136903762043081) (lf 1044959922616074328) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872496543863466164280) (lf 8560118009296671146032) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1204243) (lf 1135032459349426276) (lf 1204243) (lf 1204243)) (node (lf 1144019321196232862) (lf 7896134307331279798330) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1892579) (lf 108861046964236) (lf 1892579) (lf 1892579)) (node (lf 3293463) (lf 120960775323736) (lf 3293463) (lf 3293463))) (node (node (lf 6241345557) (lf 126454441230412) (lf 6241345557) (lf 6241345557)) (node (lf 15638012103) (lf 9372062995410194464846) (lf 15638012103) (lf 15638012103)) (node (lf 893027) (lf 101165002326036) (lf 893027) (lf 893027)) (lf 3408225)) (node (node (lf 1384489) (lf 139646433067052) (lf 1384489) (lf 1384489)) (node (lf 1080987069898670280) (lf 1022435872199081998) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192074449) (lf 6494001599448057430048) (lf 132507192074449) (lf 132507192074449)) (lf 1294469)))) (node (node (node (node (lf 1204357) (lf 360453) (lf 1204357) (lf 1204357)) (node (lf 15637881001) (lf 102266258800686) (lf 15637881001) (lf 15637881001)) (node (lf 6241853509) (lf 1022408385615937568) (lf 6241853509) (lf 6241853509)) (node (lf 811059) (lf 936836689732173856) (lf 811059) (lf 811059))) (node (node (lf 11476885643) (lf 1026922978548154426) (lf 11476885643) (lf 11476885643)) (node (lf 11437512784544570687526) (lf 16912449612) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 794717) (lf 7969660049559096819724) (lf 794717) (lf 794717)) (node (lf 1711436586065756252) (lf 1044939579771912254) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 118207768879251) (lf 1294380) (lf 118207768879251) (lf 118207768879251)) (node (lf 14161584323) (lf 9150666026733141884986) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 87970459942926) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178801)) (node (node (lf 720663361889681550) (lf 1135030262003892320) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 100344827939109294114947140) (lf 9298185957018279116896) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1071986468854513834) (lf 127553281785876) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3375473))) (node (node (node (lf 565253) (lf 963865983540641799) (lf 565253) (lf 565253)) (node (lf 1433647) (lf 9371783754641110941742) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 1022418281623388198) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 991349) (lf 8560145024297365651492) (lf 991349) (lf 991349))) (node (node (lf 96217938911371) (lf 963883575726948357) (lf 96217938911371) (lf 96217938911371)) (node (lf 105016045559987) (lf 139652339056726) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332690051161) (lf 7674566187574735667212) (lf 53332690051161) (lf 53332690051161)) (node (lf 14093884496544365527102) (lf 118760007204926) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3825475609) (lf 1080959578684653614) (lf 3825475609) (lf 3825475609)) (node (lf 98531217821732469624815622) (lf 1035953265466703948) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 118756785979406) (lf 66528037642343) (lf 66528037642343)) (lf 3227975)) (node (node (lf 2617548835) (lf 11677319212) (lf 2617548835) (lf 2617548835)) (node (lf 114912858300559) (lf 9372026979807314968678) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 936852086653059094) (lf 1957999) (lf 1957999)) (lf 3449251))) (node (node (node (lf 598023) (lf 13825064967) (lf 598023) (lf 598023)) (node (lf 8781442908838841073806) (lf 8855446057362144362542) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1108003719927611542) (lf 13154148420) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986798679) (lf 7231979452087373643814) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436219409) (lf 1117010363385823237) (lf 5436219409) (lf 5436219409)) (node (lf 69823216705583) (lf 138554572243056) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622460577) (lf 990895281510514700) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260681) (lf 114362497499206) (lf 3260681) (lf 3260681))) (node (node (lf 102815008776339) (lf 927843788423544890) (lf 102815008776339) (lf 102815008776339)) (node (lf 5436416071) (lf 9371909873022863589454) (lf 5436416071) (lf 5436416071)) (node (lf 132506789388457) (lf 7010483405318030360596) (lf 132506789388457) (lf 132506789388457)) (lf 3490133)) (node (node (lf 6912548903) (lf 16912449580) (lf 6912548903) (lf 6912548903)) (node (lf 62128917192781) (lf 1022421578413490188) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911055) (lf 96767358402586) (lf 16040911055) (lf 16040911055)) (lf 3473791))) (node (node (node (lf 1253521) (lf 16643981319) (lf 1253521) (lf 1253521)) (node (lf 1080961229026295952) (lf 12482871354) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1117015867454570696) (lf 15235514460) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775325369) (lf 104465416306736) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403094675) (lf 1117019159478976517) (lf 10403094675) (lf 10403094675)) (node (lf 12819308721) (lf 9150512904345811009594) (lf 12819308721) (lf 12819308721)) (node (lf 57731139018789) (lf 118756651761676) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178785) (lf 14764720220) (lf 3178785) (lf 3178785))) (node (node (lf 6241394701) (lf 963883580558852174) (lf 6241394701) (lf 6241394701)) (node (lf 14564335817) (lf 9371954913417183887446) (lf 14564335817) (lf 14564335817)) (node (lf 909387) (lf 103364025892884) (lf 909387) (lf 909387)) (lf 3391845)) (node (node (lf 7046766631) (lf 1080981565829988396) (lf 7046766631) (lf 7046766631)) (node (lf 8855446076609906933904) (lf 1022413882368851988) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057856689) (lf 96767761055776) (lf 132507057856689) (lf 132507057856689)) (lf 10604306508)))) (node (node (node (node (lf 1335431) (lf 117656670355500) (lf 1335431) (lf 1335431)) (node (lf 3959791659) (lf 123156980039726) (lf 3959791659) (lf 3959791659)) (node (lf 12544200349672228290580) (lf 1022424878290599968) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 2007267) (lf 120957017227296) (lf 2007267) (lf 2007267))) (node (node (lf 5167751181) (lf 1116994970222804999) (lf 5167751181) (lf 5167751181)) (node (lf 8120639513) (lf 125358150811726) (lf 8120639513) (lf 8120639513)) (node (lf 8389369933) (lf 7010438364923710062604) (lf 8389369933) (lf 8389369933)) (node (lf 139104664395965) (lf 13154877508) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 7895918115861830975622) (lf 117658348077100) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1613893) (lf 9372080998813587701818) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 91268994875406) (lf 135805324288167) (lf 135805324288167)) (lf 3424567)) (node (node (lf 855771350710796430) (lf 1135032461027147876) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 100344827939109294114897932) (lf 9371981940512506298464) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194637) (lf 6125039690877872898070) (lf 7584194637) (lf 7584194637)) (lf 3482023))) (node (node (node (lf 1613957) (lf 1135002772535476270) (lf 1613957) (lf 1613957)) (node (lf 34637770711055) (lf 1035923578652557358) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311441748167) (lf 15235072038) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980582645) (lf 11006623780) (lf 16980582645) (lf 16980582645))) (node (node (lf 7600842263877932630150) (lf 1117005965339246599) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015911276699) (lf 136354475212896) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690018337) (lf 7231862344203410636812) (lf 53332690018337) (lf 53332690018337)) (node (lf 17114775742) (lf 891820484667686980) (lf 17114775742) (lf 17114775742))) (node (node (lf 10805780631) (lf 12483543098) (lf 10805780631) (lf 10805780631)) (node (lf 127008023060679) (lf 1080990361923141708) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751456828358694338600) (lf 5903633724897170210836) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440973)) (node (node (lf 12013854883) (lf 1080959575597105196) (lf 12013854883) (lf 12013854883)) (node (lf 131405532684431) (lf 9298276037806919712880) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584210991) (lf 114359276273686) (lf 7584210991) (lf 7584210991)) (lf 3219847))) (node (node (node (lf 598021) (lf 15033475168) (lf 598021) (lf 598021)) (node (lf 1450033) (lf 9150611976940543574062) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 13288366150) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 8117459196424061763622) (lf 16712130791) (lf 16712130791))) (node (node (lf 14026940559) (lf 1035951066443415557) (lf 14026940559) (lf 14026940559)) (node (lf 17114325179) (lf 139654889193596) (lf 17114325179) (lf 17114325179)) (node (lf 123709823778976) (lf 8117423153333391573004) (lf 123709823778976) (lf 123709823778976)) (node (lf 3162383) (lf 127556637229126) (lf 3162383) (lf 3162383))) (node (node (lf 12550660251) (lf 1080966175754420282) (lf 12550660251) (lf 12550660251)) (node (lf 5973286981) (lf 9371972923417646891086) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803241) (lf 7010501419716539875348) (lf 136905372803241) (lf 136905372803241)) (lf 3178841)) (node (node (lf 96218610196643) (lf 963872580610506796) (lf 96218610196643) (lf 96218610196643)) (node (lf 101553901350691461298454544) (lf 124803965763596) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040714415) (lf 104463939911706) (lf 16040714415) (lf 16040714415)) (lf 9060319237))) (node (node (node (lf 1646745) (lf 17046741118) (lf 1646745) (lf 1646745)) (node (lf 12550824099) (lf 125356808634426) (lf 12550824099) (lf 12550824099)) (node (lf 9150593986187843141784) (lf 15571116136) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136904835801273) (lf 118759067680816) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013723795) (lf 1144040758250029158) (lf 12013723795) (lf 12013723795)) (node (lf 12685090977) (lf 8412679170193105797178) (lf 12685090977) (lf 12685090977)) (node (lf 134706081112293) (lf 127552744914956) (lf 134706081112293) (lf 134706081112293)) (lf 3178789)) (node (node (lf 1279072873855746060) (lf 1117005967889727566) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 5302231115) (lf 8855473100950141190230) (lf 5302231115) (lf 5302231115)) (node (lf 614443) (lf 855765299369590804) (lf 614443) (lf 614443)) (lf 3359079)) (node (node (lf 3825606697) (lf 1135030259721961516) (lf 3825606697) (lf 3825606697)) (node (lf 680003) (lf 1022405086409916438) (lf 680003) (lf 680003)) (node (lf 1085498367919587504) (lf 990895282852692000) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 117658348478550)))) (node (node (node (node (lf 1597579) (lf 126450682658821) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 138550143057966) (lf 12550758563) (lf 12550758563)) (node (lf 12544308438262711091220) (lf 1022438072430329888) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 2023635) (lf 7010510435711887654948) (lf 2023635) (lf 2023635))) (node (node (lf 9664831620) (lf 1144016568994218042) (lf 9664831620) (lf 9664831620)) (node (lf 136351858360472) (lf 138552290541646) (lf 136351858360472) (lf 136351858360472)) (node (lf 16980386013) (lf 7010456379322219577356) (lf 16980386013) (lf 16980386013)) (node (lf 139104597278908) (lf 13960183888) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 1253401) (lf 139648580960300) (lf 1253401) (lf 1253401)) (node (lf 1026930679425286276) (lf 1135020364117164108) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394310) (lf 12617629710) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391803)) (node (node (lf 10805829785) (lf 1135033560538775654) (lf 10805829785) (lf 10805829785)) (node (lf 44535523106831) (lf 9298194966416557129828) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693613) (lf 87970996813846) (lf 7315693613) (lf 7315693613)) (lf 3424627))) (node (node (node (lf 581639) (lf 12482723845) (lf 581639) (lf 581639)) (node (lf 97318524510351) (lf 9298086850338686091310) (lf 97318524510351) (lf 97318524510351)) (node (lf 135804250415255) (lf 15235153968) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 846777896155938854) (lf 2023543) (lf 2023543))) (node (node (lf 2214731791) (lf 1144027564110495822) (lf 2214731791) (lf 2214731791)) (node (lf 855787295844155546) (lf 131956697071716) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332555735073) (lf 7010555458514021908492) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293443) (lf 936856480941473860) (lf 3293443) (lf 3293443))) (node (node (lf 12416393365) (lf 15033679968) (lf 12416393365) (lf 12416393365)) (node (lf 127008023109831) (lf 1117024657037197388) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608659625) (lf 6789095454835348815892) (lf 128108608659625) (lf 128108608659625)) (lf 3408207)) (node (node (lf 10773348921001831055364) (lf 622636) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1071971074416656526) (lf 1022395190134030348) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8523735119) (lf 6789122479731647971354) (lf 8523735119) (lf 8523735119)) (lf 3441021))) (node (node (node (lf 1187975) (lf 15301640199) (lf 1187975) (lf 1187975)) (node (lf 11216124826914660876304) (lf 9298194936729743179822) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103972048137830297584074776) (lf 13959454800) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16577781975) (lf 120957419880486) (lf 16577781975) (lf 16577781975))) (node (node (lf 11879587985) (lf 1035953267547095140) (lf 11879587985) (lf 11879587985)) (node (lf 105015911243935) (lf 1026922976333365306) (lf 105015911243935) (lf 105015911243935)) (node (lf 843875) (lf 7674728317161321299980) (lf 843875) (lf 843875)) (node (lf 3162391) (lf 990906273539784784) (lf 3162391) (lf 3162391))) (node (node (lf 2214813717) (lf 113260301500492) (lf 2214813717) (lf 2214813717)) (node (lf 7047159881) (lf 9150666037728258162766) (lf 7047159881) (lf 7047159881)) (node (lf 9150634525732254580904) (lf 91269397528596) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244383)) (node (node (lf 8486285992611741450374) (lf 117653516156972) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 123709085573265) (lf 1022405085873045518) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992464) (lf 10335535130) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 136348368306183))) (node (node (node (lf 1812062219) (lf 102263641702458) (lf 1812062219) (lf 1812062219)) (node (lf 3825623079) (lf 139650460008506) (lf 3825623079) (lf 3825623079)) (node (lf 14765670602) (lf 7010402336126691033100) (lf 14765670602) (lf 14765670602)) (node (lf 1121531562716496056) (lf 855787295641944120) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1220629) (lf 1135043453861691397) (lf 1220629) (lf 1220629)) (node (lf 104466222612640) (lf 9371909862027747311674) (lf 104466222612640) (lf 104466222612640)) (node (lf 9003074085041039229124) (lf 81373390077966) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375405)) (node (node (lf 88521357582479) (lf 1026938373388664918) (lf 88521357582479) (lf 88521357582479)) (node (lf 1695947) (lf 9150666042126304673878) (lf 1695947) (lf 1695947)) (node (lf 1941707) (lf 891794096388620308) (lf 1941707) (lf 1941707)) (lf 3178857)) (node (node (lf 11879653543) (lf 1080990361923141676) (lf 11879653543) (lf 11879653543)) (node (lf 14430134467) (lf 1022431474689376278) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 8117423164328507850784) (lf 974965) (lf 974965)) (lf 126454441500774))))) (node (node (node (node (node (lf 548869) (lf 138549069406332) (lf 548869) (lf 548869)) (node (lf 15637749925) (lf 1135039055815114796) (lf 15637749925) (lf 15637749925)) (node (lf 5973368901) (lf 15234940950) (lf 5973368901) (lf 5973368901)) (node (lf 974931) (lf 7674737335355692335136) (lf 974931) (lf 974931))) (node (node (lf 10403045515) (lf 1008908580038639674) (lf 10403045515) (lf 10403045515)) (node (lf 4228276247) (lf 15435874380) (lf 4228276247) (lf 4228276247)) (node (lf 1810525) (lf 846758103201513484) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 12348801080) (lf 2072701) (lf 2072701))) (node (node (lf 10201768068) (lf 1144050653854679160) (lf 10201768068) (lf 10201768068)) (node (lf 4765294659) (lf 9371954898024021098554) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 6493974567954688507918) (lf 1892455) (lf 1892455)) (lf 3408175)) (node (node (lf 105014032031887) (lf 1144031963700510806) (lf 105014032031887) (lf 105014032031887)) (node (lf 44535388872717) (lf 9372081014206750490710) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859787) (lf 990873288190951444) (lf 1859787) (lf 1859787)) (lf 3457387))) (node (node (node (lf 106501) (lf 11678031918) (lf 106501) (lf 106501)) (node (lf 26941055082509) (lf 8264979110216524578862) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106488855) (lf 1022408385884373028) (lf 48934106488855) (lf 48934106488855)) (node (lf 1108019663920054450) (lf 855787294299766820) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 96217938927759) (lf 136347495530501) (lf 96217938927759) (lf 96217938927759)) (node (lf 11585104751532957843482) (lf 131955757547606) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364418639) (lf 6789122472035066576908) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544902529118) (lf 7969876249829001691198) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214797333) (lf 963865988372807726) (lf 2214797333) (lf 2214797333)) (node (lf 56630687948871) (lf 1135024762163740748) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 107761669537806) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 15100813465) (lf 1135043456143425656) (lf 15100813465) (lf 15100813465)) (node (lf 100949364581849158054887438) (lf 9372081021903331885156) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980517101) (lf 846777895082197014) (lf 16980517101) (lf 16980517101)) (lf 3375481))) (node (node (node (lf 139271) (lf 1105996) (lf 139271) (lf 139271)) (node (lf 105015105904807) (lf 9298122879135705120814) (lf 105015105904807) (lf 105015105904807)) (node (lf 1108004270019068054) (lf 972881979761164350) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8523800679) (lf 855787294433984550) (lf 8523800679) (lf 8523800679))) (node (node (lf 5435957261) (lf 1026938371845161046) (lf 5435957261) (lf 5435957261)) (node (lf 1564735) (lf 138553901154406) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 101164465455116) (lf 123709890961617) (lf 123709890961617)) (node (lf 3383707) (lf 120959433146436) (lf 3383707) (lf 3383707))) (node (node (lf 7969822190145161576596) (lf 16912728188) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8486466157489704943750) (lf 8855401038958056620110) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915945) (lf 84672327663636) (lf 136904835915945) (lf 136904835915945)) (lf 3375445)) (node (node (lf 125355399856260) (lf 15435874348) (lf 125355399856260) (lf 125355399856260)) (node (lf 62127843434573) (lf 1022407284762116108) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194319) (lf 87971265249306) (lf 16175194319) (lf 16175194319)) (lf 3383707))) (node (node (node (lf 1253509) (lf 16107233392) (lf 1253509) (lf 1253509)) (node (lf 132503030849681) (lf 9298276001523035996206) (lf 132503030849681) (lf 132503030849681)) (node (lf 136903762043033) (lf 14496325720) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496543863466033208) (lf 101166881374256) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1543675923) (lf 1080990361923141637) (lf 1543675923) (lf 1543675923)) (node (lf 12819341497) (lf 8265069188806141919290) (lf 12819341497) (lf 12819341497)) (node (lf 1859779) (lf 936825694615896076) (lf 1859779) (lf 1859779)) (node (lf 3326231) (lf 1044953867785846872) (lf 3326231) (lf 3326231))) (node (node (lf 6241345549) (lf 136350046027852) (lf 6241345549) (lf 6241345549)) (node (lf 14027399365) (lf 9372081009808703979598) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 855787293226024980) (lf 893003) (lf 893003)) (lf 3490145)) (node (node (lf 2751782949) (lf 1135020364117164076) (lf 2751782949) (lf 2751782949)) (node (lf 1008921229322158224) (lf 15234875406) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 132507192074417) (lf 7010510433512864399392) (lf 132507192074417) (lf 132507192074417)) (lf 1294471)))) (node (node (node (node (lf 1335429) (lf 1089580) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034123428) (lf 11677564974) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6241853461) (lf 1022413883174158368) (lf 6241853461) (lf 6241853461)) (node (lf 679987) (lf 114359947362336) (lf 679987) (lf 679987))) (node (node (lf 13624369291) (lf 1026922976333217799) (lf 13624369291) (lf 13624369291)) (node (lf 11437512784544570687510) (lf 17046683724) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 68725987057741) (lf 666609716973174796) (lf 68725987057741) (lf 68725987057741)) (node (lf 1711436586065690716) (lf 12752224318) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 118208171548823) (lf 102265185058860) (lf 118208171548823) (lf 118208171548823)) (node (lf 13624729795) (lf 9298239979323086733370) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 7010501416418004992014) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3244337)) (node (node (lf 855771900802187414) (lf 1144037461258649696) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 100344237589254090412032012) (lf 9371972933313251541088) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 6125012669280108625942) (lf 1941613) (lf 1941613)) (lf 3408241))) (node (node (node (lf 1155205) (lf 1035923578652311557) (lf 1155205) (lf 1155205)) (node (lf 34637904994343) (lf 927837185985052718) (lf 34637904994343) (lf 34637904994343)) (node (lf 103367511405016791359471638) (lf 1022425978204897318) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566565) (lf 104464611000356) (lf 8389566565) (lf 8389566565))) (node (node (lf 113811198828687) (lf 963883579015348302) (lf 113811198828687) (lf 113811198828687)) (node (lf 105016045559963) (lf 125359358771296) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690051153) (lf 7969714092754625363980) (lf 53332690051153) (lf 53332690051153)) (node (lf 115457101795695841518534718) (lf 120959030493246) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5972959257) (lf 1116988375703683118) (lf 5972959257) (lf 5972959257)) (node (lf 98531217821735768226848774) (lf 1117018059967332428) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243881) (lf 120955809267726) (lf 62129454243881) (lf 62129454243881)) (lf 3260743)) (node (node (lf 11208532131) (lf 837765192095219756) (lf 11208532131) (lf 11208532131)) (node (lf 131405666967751) (lf 9298276032309361573990) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211047) (lf 12617695254) (lf 7584211047) (lf 7584211047)) (lf 3473785))) (node (node (node (lf 139269) (lf 14362001413) (lf 139269) (lf 139269)) (node (lf 8781505959783715651726) (lf 9298167915131978907694) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1777753) (lf 15235317828) (lf 1777753) (lf 1777753)) (node (lf 974951) (lf 7969849215037097885734) (lf 974951) (lf 974951))) (node (node (lf 9731956877) (lf 1117010363385823239) (lf 9731956877) (lf 9731956877)) (node (lf 8523341871) (lf 139654083887216) (lf 8523341871) (lf 8523341871)) (node (lf 123709823844560) (lf 103363489021964) (lf 123709823844560) (lf 123709823844560)) (node (lf 3293449) (lf 972886377472131142) (lf 3293449) (lf 3293449))) (node (node (lf 10671579283) (lf 963872585442574394) (lf 10671579283) (lf 10671579283)) (node (lf 5973286983) (lf 8486511193479468286030) (lf 5973286983) (lf 5973286983)) (node (lf 136904835899593) (lf 7969714097152671875092) (lf 136904835899593) (lf 136904835899593)) (lf 3359063)) (node (node (lf 6912532515) (lf 17046683692) (lf 6912532515) (lf 6912532515)) (node (lf 53331750395921) (lf 882782501033508876) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911023) (lf 101165404979226) (lf 16040911023) (lf 16040911023)) (lf 3506559))) (node (node (node (lf 1384593) (lf 16912449541) (lf 1384593) (lf 1384593)) (node (lf 1466419) (lf 113262180548666) (lf 1466419) (lf 1466419)) (node (lf 1008925627905540248) (lf 127558583386206) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905641238745) (lf 107763951239216) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013707411) (lf 1135033558256893957) (lf 12013707411) (lf 12013707411)) (node (lf 12819308705) (lf 9298086856935755857978) (lf 12819308705) (lf 12819308705)) (node (lf 107598678076773038304280644) (lf 990868890144440332) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244321) (lf 127558113624156) (lf 3244321) (lf 3244321))) (node (node (lf 6241296397) (lf 1008919576832639054) (lf 6241296397) (lf 6241296397)) (node (lf 15638077641) (lf 8486529212276024311894) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 12617678868) (lf 909355) (lf 909355)) (lf 3424613)) (node (node (lf 3288670245) (lf 1117010363385823276) (lf 3288670245) (lf 3288670245)) (node (lf 1080987069898621072) (lf 124807187431444) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507057660081) (lf 7969822190140798730272) (lf 132507057660081) (lf 132507057660081)) (lf 113260301500421)))) (node (node (node (node (lf 1597575) (lf 123151745122309) (lf 1597575) (lf 1597575)) (node (lf 3959808043) (lf 125356003328046) (lf 3959808043) (lf 3959808043)) (node (lf 12544308438262711205908) (lf 1022425977802244128) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2007251) (lf 10738188320) (lf 2007251) (lf 2007251))) (node (node (lf 81000834017446539126980612) (lf 1116994971229945914) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1405189058262794264) (lf 126457662455886) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 761933) (lf 82472767504396) (lf 761933) (lf 761933)) (node (lf 139104127525053) (lf 936857586761334854) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 963853893275631750) (lf 126454441230380) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 6778626117) (lf 963883575726948428) (lf 6778626117) (lf 6778626117)) (node (lf 128108608413863) (lf 96766553096206) (lf 128108608413863) (lf 128108608413863)) (lf 3211577)) (node (node (lf 1318945) (lf 1144039660281905252) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 9298240000213807661152) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 6789122477532624715798) (lf 7584194605) (lf 7584194605)) (lf 3506545))) (node (node (node (lf 122887) (lf 1135002771930857479) (lf 122887) (lf 122887)) (node (lf 91277957943850287122169894) (lf 1135002771931103278) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311441748119) (lf 1022424879364341808) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114405) (lf 6789194543922755797030) (lf 16712114405) (lf 16712114405))) (node (node (lf 7600842271574514024582) (lf 1117005966346223694) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015911211163) (lf 138553498501216) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 90169349013516) (lf 53332689952801) (lf 53332689952801)) (node (lf 17114710206) (lf 108864805060676) (lf 17114710206) (lf 17114710206))) (node (node (lf 12416393367) (lf 1294412) (lf 12416393367) (lf 12416393367)) (node (lf 118211393151171) (lf 1117019159478976588) (lf 118211393151171) (lf 118211393151171)) (node (lf 108807751488355205353373736) (lf 6789077440436839301140) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3457357)) (node (node (lf 12013887651) (lf 1135002771930857516) (lf 12013887651) (lf 12013887651)) (node (lf 1071971074416656582) (lf 9372063014101892137072) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8523735143) (lf 120956346138646) (lf 8523735143) (lf 8523735143)) (lf 3375485))) (node (node (node (lf 598033) (lf 15033491552) (lf 598033) (lf 598033)) (node (lf 62125695688749) (lf 9298185929530488422446) (lf 62125695688749) (lf 62125695688749)) (node (lf 8120967257) (lf 15235334214) (lf 8120967257) (lf 8120967257)) (node (lf 16712130775) (lf 108862791794726) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715085) (lf 1117015860944044039) (lf 10805715085) (lf 10805715085)) (node (lf 12819226783) (lf 927843783054819386) (lf 12819226783) (lf 12819226783)) (node (lf 123709555343520) (lf 855760901323079692) (lf 123709555343520) (lf 123709555343520)) (node (lf 3244303) (lf 972891875030270032) (lf 3244303) (lf 3244303))) (node (node (lf 12550627475) (lf 1116994972773449786) (lf 12550627475) (lf 12550627475)) (node (lf 7047028805) (lf 8855473096552094679118) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579048063176) (lf 90169885884436) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227993)) (node (node (lf 127004935774371) (lf 1008908577555300396) (lf 127004935774371) (lf 127004935774371)) (node (lf 123709085573321) (lf 1044959917515800588) (lf 123709085573321) (lf 123709085573321)) (node (lf 1974385) (lf 114359544709146) (lf 1974385) (lf 1974385)) (lf 113258757996549))) (node (node (node (lf 1646761) (lf 17046683655) (lf 1646761) (lf 1646761)) (node (lf 12550824083) (lf 126456320278586) (lf 12550824083) (lf 12550824083)) (node (lf 1117015867454455960) (lf 5903597691702104670220) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121531563521933528) (lf 120958090969136) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14161207443) (lf 1117024657909678192) (lf 14161207443) (lf 14161207443)) (node (lf 12685025441) (lf 8855401027962940342330) (lf 12685025441) (lf 12685025441)) (node (lf 130307766132933) (lf 6124985643284297842702) (lf 130307766132933) (lf 130307766132933)) (lf 3195173)) (node (node (lf 88521357615255) (lf 1135020366399242318) (lf 88521357615255) (lf 88521357615255)) (node (lf 5167996995) (lf 9150621006130030886998) (lf 5167996995) (lf 5167996995)) (node (lf 109412288176133264657432618) (lf 8560145015501272629268) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408231)) (node (node (lf 7046832169) (lf 1144037459110920236) (lf 7046832169) (lf 7046832169)) (node (lf 679955) (lf 1022408384944848918) (lf 679955) (lf 679955)) (node (lf 1085498367919390896) (lf 103364831199264) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 125354929586181)))) (node (node (node (node (lf 1335443) (lf 131948911886341) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 139649654702126) (lf 12550758539) (lf 12550758539)) (node (lf 1761367) (lf 124805307940896) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 6789194542823244169252) (lf 2023603) (lf 2023603))) (node (node (lf 1171471) (lf 113254932774917) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 139651802185806) (lf 1531963) (lf 1531963)) (node (lf 16913268957) (lf 7969687071156861091852) (lf 16913268957) (lf 16913268957)) (node (lf 139104060407996) (lf 14497054808) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 1677910037) (lf 11678236718) (lf 1677910037) (lf 1677910037)) (node (lf 125357547602052) (lf 1144027563506122828) (lf 125357547602052) (lf 125357547602052)) (node (lf 9076870068535266394278) (lf 104463134605326) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440955)) (node (node (lf 123705863954585) (lf 1144040759793533030) (lf 123705863954585) (lf 123705863954585)) (node (lf 52232238784527) (lf 9371981942711529554020) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501005) (lf 846767999477399574) (lf 8389501005) (lf 8389501005)) (lf 3473779))) (node (node (node (lf 1171591) (lf 12483338298) (lf 1171591) (lf 1171591)) (node (lf 105015240155303) (lf 9371873826633658515502) (lf 105015240155303) (lf 105015240155303)) (node (lf 118211661586583) (lf 1022421581366280248) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523817079) (lf 7010591501604692099110) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473615) (lf 1008923970718318599) (lf 3288473615) (lf 3288473615)) (node (lf 846779546229620890) (lf 136354743648356) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332287299617) (lf 7231916387398939181068) (lf 53332287299617) (lf 53332287299617)) (node (lf 3416479) (lf 8560226106682844512324) (lf 3416479) (lf 3416479))) (node (node (lf 14563877013) (lf 15302115428) (lf 14563877013) (lf 14563877013)) (node (lf 7896134315035445444742) (lf 1135039055815114828) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803303) (lf 846761402273316884) (lf 136905372803303) (lf 136905372803303)) (lf 3457359)) (node (node (lf 125905424130211) (lf 13825065004) (lf 125905424130211) (lf 125905424130211)) (node (lf 1071971074416623758) (lf 1022398488668962828) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8523735087) (lf 846764701210902554) (lf 8523735087) (lf 8523735087)) (lf 3473789))) (node (node (node (lf 1253511) (lf 15301927012) (lf 1253511) (lf 1253511)) (node (lf 11879702697) (lf 9371981913024715604014) (lf 11879702697) (lf 11879702697)) (node (lf 123709622509769) (lf 15235416144) (lf 123709622509769) (lf 123709622509769)) (node (lf 2039929) (lf 11140841510) (lf 2039929) (lf 2039929))) (node (node (lf 14027071633) (lf 1080989262411497477) (lf 14027071633) (lf 14027071633)) (node (lf 140200551866543) (lf 1080966172667117626) (lf 140200551866543) (lf 140200551866543)) (node (lf 811075) (lf 8117450174931155845132) (lf 811075) (lf 811075)) (node (lf 3211543) (lf 120960238452816) (lf 3211543) (lf 3211543))) (node (node (lf 2214813709) (lf 117658348077132) (lf 2214813709) (lf 2214813709)) (node (lf 13490512069) (lf 9298239990318203011150) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579047833768) (lf 7010555462912068419604) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3277151)) (node (node (lf 1035920284480454790) (lf 131948912148524) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 132505178595473) (lf 1022413881966198798) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510992432) (lf 127553684439066) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 10604306476))) (node (node (node (lf 9597722763) (lf 927843783054671877) (lf 9597722763) (lf 9597722763)) (node (lf 3825623063) (lf 13825065036) (lf 3825623063) (lf 3825623063)) (node (lf 14765670554) (lf 7674485122781442850828) (lf 14765670554) (lf 14765670554)) (node (lf 1121530463204868280) (lf 12617973816) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 172051) (lf 1135043454599921784) (lf 172051) (lf 172051)) (node (lf 104466222547104) (lf 8412724206189379584058) (lf 104466222547104) (lf 104466222547104)) (node (lf 9003074085041039229092) (lf 7305586271203111387150) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391789)) (node (node (lf 105014166282391) (lf 1035945572643422294) (lf 105014166282391) (lf 105014166282391)) (node (lf 13893197963) (lf 9298239994716249522262) (lf 13893197963) (lf 13893197963)) (node (lf 1941675) (lf 108861583835156) (lf 1941675) (lf 1941675)) (lf 3228009)) (node (node (lf 12416524455) (lf 1117019159478976556) (lf 12416524455) (lf 12416524455)) (node (lf 14430134419) (lf 1022435872735952918) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 855771896439357472) (lf 958563) (lf 958563)) (lf 131951999639664))))) (node (node (node (node (node (lf 548875) (lf 139648581017726) (lf 548875) (lf 548875)) (node (lf 12416589993) (lf 1144046255204073516) (lf 12416589993) (lf 12416589993)) (node (lf 5973368853) (lf 1022405086678351898) (lf 5973368853) (lf 5973368853)) (node (lf 974899) (lf 891800693458386976) (lf 974899) (lf 974899))) (node (node (lf 11476787339) (lf 1008908580172857402) (lf 11476787339) (lf 11476787339)) (node (lf 3422871575) (lf 16107044940) (lf 3422871575) (lf 3422871575)) (node (lf 6510321741) (lf 7010429357724455305228) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675347548) (lf 936853188714823742) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1237015) (lf 1144052852877934716) (lf 1237015) (lf 1237015)) (node (lf 13356277955) (lf 9371972912422530613306) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 7674566188674247294990) (lf 57731273252903) (lf 57731273252903)) (lf 3440943)) (node (node (lf 105014031999119) (lf 1035951070201561184) (lf 105014031999119) (lf 105014031999119)) (node (lf 51132727140365) (lf 8486529217773582450784) (lf 51132727140365) (lf 51132727140365)) (node (lf 1859755) (lf 120956211920916) (lf 1859755) (lf 1859755)) (lf 3506539))) (node (node (node (lf 172037) (lf 837765197262700590) (lf 172037) (lf 172037)) (node (lf 11068532859376786292748) (lf 8412553062806469427246) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232641372183) (lf 1044959919126413348) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389599349) (lf 12617809956) (lf 8389599349) (lf 8389599349))) (node (node (lf 113810124972175) (lf 136348502523980) (lf 113810124972175) (lf 113810124972175)) (node (lf 11585104749883086422042) (lf 136353804124246) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1576312652513853518) (lf 846764700271378444) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 14093884496544902529086) (lf 107764890763326) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3825410069) (lf 1008901984646594606) (lf 3825410069) (lf 3825410069)) (node (lf 98530627489893313900199942) (lf 1144031961552699468) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 108861181181966) (lf 62129454243941) (lf 62129454243941)) (lf 3547567)) (node (node (lf 15100813457) (lf 1144050655398183032) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929465358) (lf 9150666050922397696102) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 101165136543766) (lf 16980484325) (lf 16980484325)) (lf 3408249))) (node (node (node (lf 204807) (lf 13825064965) (lf 204807) (lf 204807)) (node (lf 7010555477762724118670) (lf 9371909855430677545006) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076770979996205891734) (lf 990896378270679102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 891816091453014054) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288604689) (lf 1035945571099918422) (lf 3288604689) (lf 3288604689)) (node (lf 4228341807) (lf 139653412798566) (lf 4228341807) (lf 4228341807)) (node (lf 123709890961569) (lf 855787292689154060) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178761) (lf 13154107460) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 17046945918) (lf 1269787) (lf 1269787)) (node (lf 1646665) (lf 9150548944137946316878) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 6789122476433113088020) (lf 136905372803301) (lf 136905372803301)) (lf 3424597)) (node (node (lf 125355601207428) (lf 16107044908) (lf 125355601207428) (lf 125355601207428)) (node (lf 62128917192783) (lf 1022408384273760268) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194287) (lf 7010510430214329516058) (lf 16175194287) (lf 16175194287)) (lf 3408255))) (node (node (node (lf 1384581) (lf 16643981317) (lf 1384581) (lf 1384581)) (node (lf 16174686377) (lf 9372062977818008420398) (lf 16174686377) (lf 16174686377)) (node (lf 136904298930377) (lf 15235481688) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775456473) (lf 12617908272) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1812127763) (lf 1080990363332509798) (lf 1812127763) (lf 1812127763)) (node (lf 12819341489) (lf 8412643141396086767674) (lf 12819341489) (lf 12819341489)) (node (lf 1859747) (lf 114358605185036) (lf 1859747) (lf 1859747)) (node (lf 3473693) (lf 14496284760) (lf 3473693) (lf 3473693))) (node (node (lf 2214764557) (lf 138549069316172) (lf 2214764557) (lf 2214764557)) (node (lf 14564270277) (lf 8412724221582542372950) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 936852086518841364) (lf 892971) (lf 892971)) (lf 3514795)) (node (node (lf 3288670247) (lf 1144027563506122796) (lf 3288670247) (lf 3288670247)) (node (lf 1080978823360086160) (lf 1022401787740766228) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507191877809) (lf 91270202834976) (lf 132507191877809) (lf 132507191877809)) (lf 102265185689658)))) (node (node (node (node (lf 1138823) (lf 1105964) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 113261375242286) (lf 1400875) (lf 1400875)) (node (lf 5973254165) (lf 1022418281220735008) (lf 5973254165) (lf 5973254165)) (node (lf 111830139851395718072385586) (lf 118757993938976) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5167489035) (lf 1026922978682372154) (lf 5167489035) (lf 5167489035)) (node (lf 1515577) (lf 117661569302606) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 81373255860236) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675347548) (lf 936856487249707076) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 118208171532435) (lf 10603823148) (lf 118208171532435) (lf 118208171532435)) (node (lf 14161600707) (lf 9372026955618059157562) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 90169483231246) (lf 131407277777095) (lf 131407277777095)) (lf 3260721)) (node (node (lf 855771900802187406) (lf 1035953269224816740) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 100344827939109294114947084) (lf 8855473106447699329120) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194661) (lf 7010456384819777716246) (lf 7584194661) (lf 7584194661)) (lf 3441009))) (node (node (node (lf 1220741) (lf 1116988373152940039) (lf 1220741) (lf 1220741)) (node (lf 26941189316623) (lf 963865983540887598) (lf 26941189316623) (lf 26941189316623)) (node (lf 103367511432038939215052822) (lf 1022435873809694758) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1024117) (lf 114360215797796) (lf 1024117) (lf 1024117))) (node (node (lf 6420178585566483398790) (lf 1026933971449659397) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103916399648923) (lf 126458870415456) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690051105) (lf 720652912501719052) (lf 53332690051105) (lf 53332690051105)) (node (lf 17114775790) (lf 12751454270) (lf 17114775790) (lf 17114775790))) (node (node (lf 5973155865) (lf 1135002774213197870) (lf 5973155865) (lf 5973155865)) (node (lf 118211393167559) (lf 1135032458745249868) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642341) (lf 9530228750) (lf 66528037642341) (lf 66528037642341)) (lf 3342663)) (node (node (lf 12013838499) (lf 95662612267052) (lf 12013838499) (lf 12013838499)) (node (lf 114912858267791) (lf 9372063008604333998182) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751535) (lf 104463671476246) (lf 8523751535) (lf 8523751535)) (lf 3506553))) (node (node (node (lf 204805) (lf 14362386518) (lf 204805) (lf 204805)) (node (lf 8781505959783715618958) (lf 9371954891426951331886) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510288983) (lf 1022435875957178438) (lf 6510288983) (lf 6510288983)) (node (lf 974935) (lf 8560145025396877279270) (lf 974935) (lf 974935))) (node (node (lf 10805715087) (lf 1117010364392734806) (lf 10805715087) (lf 10805715087)) (node (lf 12819325103) (lf 138555109113976) (lf 12819325103) (lf 12819325103)) (node (lf 1013430876934635680) (lf 12617613324) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3326217) (lf 120959567364166) (lf 3326217) (lf 3326217))) (node (node (lf 102815008776331) (lf 1008908581716361274) (lf 102815008776331) (lf 102815008776331)) (node (lf 7047028807) (lf 9298167932724164952142) (lf 7047028807) (lf 7047028807)) (node (lf 136904835899561) (lf 720657310548230164) (lf 136904835899561) (lf 136904835899561)) (lf 3424599)) (node (node (lf 6912598055) (lf 102259682132012) (lf 6912598055) (lf 6912598055)) (node (lf 62127843418129) (lf 1022425976460066828) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718415) (lf 936852086921494554) (lf 17114718415) (lf 17114718415)) (lf 3539327))) (node (node (node (lf 1646737) (lf 16912523388) (lf 1646737) (lf 1646737)) (node (lf 483379) (lf 117660227125306) (lf 483379) (lf 483379)) (node (lf 1117015867454570648) (lf 811102) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905641238713) (lf 108863462883376) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161191059) (lf 1135033558995271782) (lf 14161191059) (lf 14161191059)) (node (lf 12819243169) (lf 9371873833230728282170) (lf 12819243169) (lf 12819243169)) (node (lf 107598382910851810972958756) (lf 120955675049996) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3277089) (lf 15570108510) (lf 3277089) (lf 3277089))) (node (node (lf 1279072873855795212) (lf 1026933975342153806) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 15638143177) (lf 9298185951520720978006) (lf 15638143177) (lf 15638143177)) (node (lf 811083) (lf 7231979442191768993812) (lf 811083) (lf 811083)) (lf 3457381)) (node (node (lf 3825541157) (lf 1135024762163740716) (lf 3825541157) (lf 3825541157)) (node (lf 1728595) (lf 124804502634516) (lf 1728595) (lf 1728595)) (node (lf 132506789224625) (lf 101165807632416) (lf 132506789224625) (lf 132506789224625)) (lf 113260301967438)))) (node (node (node (node (lf 1204363) (lf 123154228576300) (lf 1204363) (lf 1204363)) (node (lf 11745452195) (lf 126455514972206) (lf 11745452195) (lf 11745452195)) (node (lf 12544308436063285182484) (lf 1022431475360464928) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 2007219) (lf 127554087092256) (lf 2007219) (lf 2007219))) (node (node (lf 79174300680324) (lf 1135009369739460666) (lf 79174300680324) (lf 79174300680324)) (node (lf 16711622825) (lf 131955220676686) (lf 16711622825) (lf 16711622825)) (node (lf 1024093) (lf 6789095450437302304780) (lf 1024093) (lf 1024093)) (node (lf 139104597410012) (lf 13289095238) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 963857191877664902) (lf 136350046027820) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 109964384813188) (lf 1026933971449659468) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407143297191) (lf 101164599672846) (lf 131407143297191) (lf 131407143297191)) (lf 3309881)) (node (node (lf 6509830169) (lf 1080990365010231398) (lf 6509830169) (lf 6509830169)) (node (lf 52232238784583) (lf 9372026976508780085344) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389501029) (lf 7010483406417541988374) (lf 8389501029) (lf 8389501029)) (lf 3359091))) (node (node (node (lf 188423) (lf 1135002772669693998) (lf 188423) (lf 188423)) (node (lf 91277957943849737030778894) (lf 1144009971320061998) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804250415303) (lf 1022431476434206768) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549861) (lf 8560081975002093977638) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187857) (lf 1135020364721520718) (lf 1187857) (lf 1187857)) (node (lf 855787295844221098) (lf 139653010145376) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332555800657) (lf 7010510422517748121612) (lf 53332555800657) (lf 53332555800657)) (node (lf 140204243271870) (lf 7969930296323065118788) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14563877015) (lf 13825720398) (lf 14563877015) (lf 14563877015)) (node (lf 127007486173379) (lf 1135033558256894028) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789404901) (lf 7305586274501646270484) (lf 132506789404901) (lf 132506789404901)) (lf 3490125)) (node (node (lf 8338730055520019054755) (lf 1144009971319816236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 936862535504150670) (lf 9372081028500401651824) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7449927759) (lf 10067099670) (lf 7449927759) (lf 7449927759)) (lf 3391869))) (node (node (node (lf 79791760605869320014184452) (lf 15301640197) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11215841098488869093392) (lf 9371972905825460846638) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510288921) (lf 1022435876628267088) (lf 6510288921) (lf 6510288921)) (node (lf 17114783975) (lf 114360350015526) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456909) (lf 1144037459715145824) (lf 11879456909) (lf 11879456909)) (node (lf 17114325167) (lf 963872580610654266) (lf 17114325167) (lf 17114325167)) (node (lf 1013430876934635680) (lf 8560145011103226118156) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3260687) (lf 8560262142076933308496) (lf 3260687) (lf 3260687))) (node (node (lf 12550627467) (lf 1135009371282964538) (lf 12550627467) (lf 12550627467)) (node (lf 5973352521) (lf 9298194954321929224270) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052579048063144) (lf 6494001592850987663380) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3277145)) (node (node (lf 127005338427555) (lf 1080966172666970156) (lf 127005338427555) (lf 127005338427555)) (node (lf 132505178595529) (lf 9396051980) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913489) (lf 118757591285786) (lf 62129856913489) (lf 62129856913489)) (lf 117656804573189))) (node (node (node (lf 7379454317793767374980) (lf 17046757502) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 102266595197074) (lf 131953878499386) (lf 102266595197074) (lf 102266595197074)) (node (lf 14832787611) (lf 6124958620587021942796) (lf 14832787611) (lf 14832787611)) (node (lf 1121531563521933496) (lf 11811930160) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013756563) (lf 1117024658043895920) (lf 12013756563) (lf 12013756563)) (node (lf 12416589985) (lf 9150548933142830039098) (lf 12416589985) (lf 12416589985)) (node (lf 134705812644037) (lf 7010429358823966933006) (lf 134705812644037) (lf 134705812644037)) (lf 3309861)) (node (node (lf 88521357615247) (lf 1144027565653999694) (lf 88521357615247) (lf 88521357615247)) (node (lf 5167996939) (lf 9298194958719975735382) (lf 5167996939) (lf 5167996939)) (node (lf 1958125) (lf 104463537258516) (lf 1958125) (lf 1958125)) (lf 3424615)) (node (node (lf 7046897705) (lf 1080989262411497516) (lf 7046897705) (lf 7046897705)) (node (lf 5839151171) (lf 1022418280549646358) (lf 5839151171) (lf 5839151171)) (node (lf 1085498367650955440) (lf 12617777184) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 125354929872996)))) (node (node (node (node (lf 1597587) (lf 131950321729580) (lf 1597587) (lf 1597587)) (node (lf 837765199679471754) (lf 837765193303277614) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48934106587207) (lf 1044959918857977888) (lf 48934106587207) (lf 48934106587207)) (node (lf 1859795) (lf 7010555471708161441828) (lf 1859795) (lf 1859795))) (node (node (lf 9961448974183116652550) (lf 117653516156933) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34638576115755) (lf 123159664394326) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690001999) (lf 693631314737446924) (lf 53332690001999) (lf 53332690001999)) (node (lf 2089087) (lf 14765490268) (lf 2089087) (lf 2089087))) (node (node (lf 2214797335) (lf 837765198806204462) (lf 2214797335) (lf 2214797335)) (node (lf 125357748953220) (lf 1008923970718318668) (lf 125357748953220) (lf 125357748953220)) (node (lf 8781695141208057757862) (lf 7305793436785970806798) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473723)) (node (node (lf 10805829777) (lf 1117024659587399792) (lf 10805829777) (lf 10805829777)) (node (lf 43435743043599) (lf 9372026978707803340900) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389500973) (lf 8560036930209727168534) (lf 8389500973) (lf 8389500973)) (lf 3506547))) (node (node (node (lf 1237127) (lf 12483354682) (lf 1237127) (lf 1237127)) (node (lf 97318524477583) (lf 8265105211006091182126) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804116066455) (lf 1022435875017654328) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147495) (lf 7231952430489609371686) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957263) (lf 1008923973335646294) (lf 5435957263) (lf 5435957263)) (node (lf 855786745484361882) (lf 139653278580836) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12986944728738600517712) (lf 7674638245168773726220) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3449251) (lf 114362363281476) (lf 3449251) (lf 3449251))) (node (node (lf 12416458905) (lf 15436333158) (lf 12416458905) (lf 12416458905)) (node (lf 8486430125394151096454) (lf 1144046255204073548) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404873) (lf 7010456383720266088468) (lf 132506789404873) (lf 132506789404873)) (lf 3490127)) (node (node (lf 92370051022980) (lf 14362001452) (lf 92370051022980) (lf 92370051022980)) (node (lf 1071970524325265550) (lf 1022399588180606988) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449731119) (lf 7010483408616565243930) (lf 7449731119) (lf 7449731119)) (lf 3506557))) (node (node (node (lf 1384583) (lf 15436128358) (lf 1384583) (lf 1384583)) (node (lf 132503030849705) (lf 9150666020136072118318) (lf 132503030849705) (lf 132503030849705)) (node (lf 136904298930391) (lf 1022438076188426328) (lf 136904298930391) (lf 136904298930391)) (node (lf 66527500640313) (lf 127554489745446) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14027202705) (lf 1080989263820882020) (lf 14027202705) (lf 14027202705)) (node (lf 140200551866527) (lf 1116994970222952506) (lf 140200551866527) (lf 140200551866527)) (node (lf 811043) (lf 107761535320076) (lf 811043) (lf 811043)) (node (lf 3227927) (lf 13959413840) (lf 3227927) (lf 3227927))) (node (node (lf 6241394715) (lf 123155906297932) (lf 6241394715) (lf 6241394715)) (node (lf 14027399367) (lf 9372026966613175435342) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052578913616040) (lf 96766955749396) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3318163)) (node (node (lf 1035923583082487942) (lf 136347495530540) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 132506252353737) (lf 1022425976594284558) (lf 132506252353737) (lf 132506252353737)) (node (lf 111225344864161882050265136) (lf 7010501426313609642016) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 95668115922990))) (node (node (node (lf 10403029131) (lf 927843786880041018) (lf 10403029131) (lf 10403029131)) (node (lf 4228325415) (lf 14362001484) (lf 4228325415) (lf 4228325415)) (node (lf 14765605018) (lf 639588119208902668) (lf 14765605018) (lf 14765605018)) (node (lf 1024123) (lf 104465953177656) (lf 1024123) (lf 1024123))) (node (node (lf 83572884127876) (lf 1144050653250650117) (lf 83572884127876) (lf 83572884127876)) (node (lf 104465954111648) (lf 8486511182484352008250) (lf 104465954111648) (lf 104465954111648)) (node (lf 8707908163813707907236) (lf 82472901722126) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440941)) (node (node (lf 105014166282383) (lf 1080981568917209174) (lf 105014166282383) (lf 105014166282383)) (node (lf 1663171) (lf 9372026971011221946454) (lf 1663171) (lf 1663171)) (node (lf 1958115) (lf 936830092662407188) (lf 1958115) (lf 1958115)) (lf 3309929)) (node (node (lf 15637749927) (lf 1135033558256893996) (lf 15637749927) (lf 15637749927)) (node (lf 1728707) (lf 1022438071759241238) (lf 1728707) (lf 1728707)) (node (lf 958547) (lf 8560145022098342395936) (lf 958547) (lf 958547)) (lf 136350046027781))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139648581034110) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 1144052852273938476) (lf 15637815465) (lf 15637815465)) (node (lf 5570600981) (lf 1022407286104293408) (lf 5570600981) (lf 5570600981)) (node (lf 811091) (lf 108862389141536) (lf 811091) (lf 811091))) (node (node (lf 13624270987) (lf 1026922976333217797) (lf 13624270987) (lf 13624270987)) (node (lf 4228177943) (lf 16643981388) (lf 4228177943) (lf 4228177943)) (node (lf 8389402717) (lf 7231790286609372577804) (lf 8389402717) (lf 8389402717)) (node (lf 1711436586065756268) (lf 972881985733853246) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10256777027746147745798) (lf 95668115193900) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 13624713411) (lf 8855473085556978401338) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 720654012013346830) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457327)) (node (node (lf 7010483411371519295630) (lf 1080987066475348064) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 51132458639373) (lf 8855464099248444571744) (lf 51132458639373) (lf 51132458639373)) (node (lf 1663147) (lf 9932881940) (lf 1663147) (lf 1663147)) (lf 3285391))) (node (node (node (lf 303109) (lf 963865983540641797) (lf 303109) (lf 303109)) (node (lf 11068532857727317475340) (lf 9150422825756193669166) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 103367511432038939215151174) (lf 15235055652) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121131109) (lf 7231979450987862016036) (lf 8121131109) (lf 8121131109))) (node (node (lf 113811198713999) (lf 139647037456460) (lf 113811198713999) (lf 113811198713999)) (node (lf 94905178124557991190806554) (lf 138552827412566) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843297) (lf 7010483400919983849484) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902398014) (lf 114361960628286) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5972893717) (lf 1035923582410866734) (lf 5972893717) (lf 5972893717)) (node (lf 98531217785703672605851654) (lf 1135030259721961548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 114358739402766) (lf 66527500755045) (lf 66527500755045)) (lf 3162439)) (node (node (lf 1008894837821472912) (lf 1144052854421438588) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114912858300615) (lf 9298240003512342544486) (lf 114912858300615) (lf 114912858300615)) (node (lf 138554573168868) (lf 855787293360242710) (lf 138554573168868) (lf 138554573168868)) (lf 3424633))) (node (node (node (lf 335879) (lf 13825515598) (lf 335879) (lf 335879)) (node (lf 8781505959783715651750) (lf 8486511175887282241582) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108004270018969750) (lf 15235268670) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1040503) (lf 12617826342) (lf 1040503) (lf 1040503))) (node (node (lf 5436088337) (lf 1080981565829988357) (lf 5436088337) (lf 5436088337)) (node (lf 8523341883) (lf 136355548954736) (lf 8523341883) (lf 8523341883)) (node (lf 123709890896033) (lf 936852085981970444) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227913) (lf 127556503011396) (lf 3227913) (lf 3227913))) (node (node (lf 3959644171) (lf 102265185206330) (lf 3959644171) (lf 3959644171)) (node (lf 4899528773) (lf 9298122896727891165262) (lf 4899528773) (lf 4899528773)) (node (lf 132506789388489) (lf 846764700808249364) (lf 132506789388489) (lf 132506789388489)) (lf 3473749)) (node (node (lf 1368103) (lf 16643981356) (lf 1368103) (lf 1368103)) (node (lf 53331750395977) (lf 124807187365900) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718439) (lf 7010555466210603302938) (lf 17114718439) (lf 17114718439)) (lf 3441023))) (node (node (node (lf 1646725) (lf 16644087928) (lf 1646725) (lf 1646725)) (node (lf 16174686353) (lf 9372080992216517935150) (lf 16174686353) (lf 16174686353)) (node (lf 136904298930329) (lf 14764761180) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905775456441) (lf 7674701315354766327856) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10134659219) (lf 1080990363466727526) (lf 10134659219) (lf 10134659219)) (node (lf 12819341473) (lf 8855364999165921312826) (lf 12819341473) (lf 12819341473)) (node (lf 1876069) (lf 972854491634925580) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 127557845188696) (lf 3490077) (lf 3490077))) (node (node (lf 6241394709) (lf 139648580960332) (lf 6241394709) (lf 6241394709)) (node (lf 15638012101) (lf 9298167937122211463254) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 990895282047385620) (lf 909411) (lf 909411)) (lf 3375461)) (node (node (lf 3825541159) (lf 1008923970718318636) (lf 3825541159) (lf 3825541159)) (node (lf 1080987069898670224) (lf 1022405086275698708) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507057856721) (lf 7674638256163890004000) (lf 132507057856721) (lf 132507057856721)) (lf 10603823109)))) (node (node (node (node (lf 1204359) (lf 8926101548) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 117659421818926) (lf 3154485291) (lf 3154485291)) (node (lf 12544308438262711205956) (lf 124807187529760) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 2023669) (lf 990879885260718112) (lf 2023669) (lf 2023669))) (node (node (lf 5167521805) (lf 1080966174210916410) (lf 5167521805) (lf 5167521805)) (node (lf 8120639529) (lf 123159127523406) (lf 8120639529) (lf 8120639529)) (node (lf 8389402717) (lf 6124994649384040972300) (lf 8389402717) (lf 8389402717)) (node (lf 1711436585663037532) (lf 1044942878306795588) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 711652314142883974) (lf 113260301500460) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8338874188302428700867) (lf 9372062984415078187066) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288199) (lf 7010510423617259749390) (lf 135805324288199) (lf 135805324288199)) (lf 3309873)) (node (node (lf 855771900802154638) (lf 1117018062517633124) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 100344827939107644646129676) (lf 9298194964217533874272) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389533805) (lf 7305604289999667413014) (lf 8389533805) (lf 8389533805)) (lf 3457393))) (node (node (node (lf 1351813) (lf 1116988374160179246) (lf 1351813) (lf 1351813)) (node (lf 34637904994319) (lf 1008901980485681198) (lf 34637904994319) (lf 34637904994319)) (node (lf 103367511432038389123694614) (lf 1044959919260631078) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 958565) (lf 118758262374436) (lf 958565) (lf 958565))) (node (node (lf 7600770206283894702214) (lf 1035941170838618117) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103916399583387) (lf 131956428636256) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690018385) (lf 87970325725196) (lf 53332690018385) (lf 53332690018385)) (node (lf 140204243271870) (lf 7674737355146901635140) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10268893333) (lf 1144009973467955246) (lf 10268893333) (lf 10268893333)) (node (lf 127007486189767) (lf 1144039658134208588) (lf 127007486189767) (lf 127007486189767)) (node (lf 108807456308923179341512744) (lf 127552879132686) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375437)) (node (node (lf 11476983971) (lf 963865983540641836) (lf 11476983971) (lf 11476983971)) (node (lf 113813078204559) (lf 9372081023002843512934) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 107762206408726) (lf 7584211023) (lf 7584211023)) (lf 3187075))) (node (node (node (lf 335877) (lf 15033171973) (lf 335877) (lf 335877)) (node (lf 8781505959233624260750) (lf 8486529190285791756334) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8120901719) (lf 124807858077766) (lf 8120901719) (lf 8120901719)) (node (lf 17114800375) (lf 104464745218086) (lf 17114800375) (lf 17114800375))) (node (node (lf 11879456911) (lf 1144031962157006934) (lf 11879456911) (lf 11879456911)) (node (lf 12819325087) (lf 139654620758136) (lf 12819325087) (lf 12819325087)) (node (lf 123709823844512) (lf 7231979437793722482700) (lf 123709823844512) (lf 123709823844512)) (node (lf 3195149) (lf 13288325190) (lf 3195149) (lf 3195149))) (node (node (lf 10671579275) (lf 1026922980225876026) (lf 10671579275) (lf 10671579275)) (node (lf 5436416069) (lf 9298185947122674466894) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803273) (lf 87970862596116) (lf 136905372803273) (lf 136905372803273)) (lf 3473751)) (node (node (lf 88859811084653856798556166) (lf 927843783054671916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 101553310987325458780586000) (lf 1022431474018287628) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718383) (lf 12617728026) (lf 17114718383) (lf 17114718383)) (lf 1105925))) (node (node (node (lf 1384601) (lf 17046683653) (lf 1384601) (lf 1384601)) (node (lf 417827) (lf 123157785346106) (lf 417827) (lf 417827)) (node (lf 1117012018962432152) (lf 1859678) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905641107641) (lf 114361021104176) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10403111059) (lf 1144040757645852677) (lf 10403111059) (lf 10403111059)) (node (lf 12685090993) (lf 8265105217603160948794) (lf 12685090993) (lf 12685090993)) (node (lf 107598678076771388835266596) (lf 9396011020) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293473)) (node (node (lf 1279072873453092876) (lf 1080977170870698062) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1663051) (lf 9371972927815693402198) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 8117423157731438084116) (lf 811051) (lf 811051)) (lf 3506533)) (node (node (lf 7046766629) (lf 1144031961552699436) (lf 7046766629) (lf 7046766629)) (node (lf 712787) (lf 15234924564) (lf 712787) (lf 712787)) (node (lf 1085498367919587536) (lf 855787294031331360) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 117658348077061)))) (node (node (node (node (lf 1335435) (lf 125353251864620) (lf 1335435) (lf 1335435)) (node (lf 12550791339) (lf 131953073193006) (lf 12550791339) (lf 12550791339)) (node (lf 12544308438262308438036) (lf 1022435873407041568) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 2023651) (lf 6789149506826970382372) (lf 2023651) (lf 2023651))) (node (node (lf 9463480452) (lf 1144016568860000314) (lf 9463480452) (lf 9463480452)) (node (lf 16711622809) (lf 136353267253326) (lf 16711622809) (lf 16711622809)) (node (lf 8389369933) (lf 846761401736445964) (lf 8389369933) (lf 8389369933)) (node (lf 139104597409980) (lf 114361826525264) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 963857191810515078) (lf 138549069316140) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1026930679425286276) (lf 1117005965339246668) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805189808295) (lf 936852086116188174) (lf 135805189808295) (lf 135805189808295)) (lf 3359035)) (node (node (lf 1297089471455625232) (lf 1117019162029260902) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 61028331806791) (lf 9372081019704308629600) (lf 61028331806791) (lf 61028331806791)) (node (lf 7315693645) (lf 7305631311597431685142) (lf 7315693645) (lf 7315693645)) (lf 3391859))) (node (node (node (lf 319495) (lf 1144009971924451374) (lf 319495) (lf 319495)) (node (lf 97318524510375) (lf 8265069182209072152622) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311441649815) (lf 1022435874480783408) (lf 119311441649815) (lf 119311441649815)) (node (lf 138555110105316) (lf 96768163708966) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1140973581) (lf 1135020364855738446) (lf 1140973581) (lf 1140973581)) (node (lf 855787295844221082) (lf 126459138850916) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332555800609) (lf 91268860657676) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162371) (lf 8117504248913009967172) (lf 3162371) (lf 3162371))) (node (node (lf 10805780629) (lf 14362591318) (lf 10805780629) (lf 10805780629)) (node (lf 127008023044291) (lf 1144040757645852748) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835916005) (lf 82473304375316) (lf 136904835916005) (lf 136904835916005)) (lf 3359055)) (node (node (lf 1351717) (lf 12482723884) (lf 1351717) (lf 1351717)) (node (lf 8781587041621250719886) (lf 9372081032898448162936) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927727) (lf 127553416003606) (lf 7449927727) (lf 7449927727)) (lf 3416479))) (node (node (node (lf 1106053) (lf 15301910628) (lf 1106053) (lf 1106053)) (node (lf 11216124826914795094032) (lf 8855473078959908634670) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8120901705) (lf 124808529166416) (lf 8120901705) (lf 8120901705)) (node (lf 17114783959) (lf 118758396592166) (lf 17114783959) (lf 17114783959))) (node (node (lf 14026940557) (lf 1035953265466703877) (lf 14026940557) (lf 14026940557)) (node (lf 17114325151) (lf 1008908577555447866) (lf 17114325151) (lf 17114325151)) (node (lf 827491) (lf 104463000387596) (lf 827491) (lf 827491)) (node (lf 3326223) (lf 118761215164496) (lf 3326223) (lf 3326223))) (node (node (lf 837756402512576650) (lf 1144016570537721914) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7047094345) (lf 9371981930616901648462) (lf 7047094345) (lf 7047094345)) (node (lf 8855486620552901755048) (lf 7010510426915794632724) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162463)) (node (node (lf 783718705347707014) (lf 1144016568389681196) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 132506252353743) (lf 15234859020) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129454063665) (lf 120956614574106) (lf 62129454063665) (lf 62129454063665)) (lf 125353386082309))) (node (node (node (lf 1006739467) (lf 102259682131973) (lf 1006739467) (lf 1006739467)) (node (lf 4228325427) (lf 138550948364346) (lf 4228325427) (lf 4228325427)) (node (lf 14832722075) (lf 6493893502061884063756) (lf 14832722075) (lf 14832722075)) (node (lf 1121531563521802424) (lf 127555160834096) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161240211) (lf 1135039056419192944) (lf 14161240211) (lf 14161240211)) (node (lf 104466222612656) (lf 9298122885732774887482) (lf 104466222612656) (lf 104466222612656)) (node (lf 128108474179749) (lf 666610816484802574) (lf 128108474179749) (lf 128108474179749)) (lf 3162407)) (node (node (lf 105014166282395) (lf 1008923974879150166) (lf 105014166282395) (lf 105014166282395)) (node (lf 13893198019) (lf 9371981935014948159574) (lf 13893198019) (lf 13893198019)) (node (lf 1941731) (lf 107762072190996) (lf 1941731) (lf 1941731)) (lf 3457383)) (node (node (lf 11342766245) (lf 1135032458745249836) (lf 11342766245) (lf 11342766245)) (node (lf 1761491) (lf 1022425977131155478) (lf 1761491) (lf 1761491)) (node (lf 1085497268139327664) (lf 7231979448788838760480) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 126454441230341)))) (node (node (node (node (lf 1597603) (lf 138547391594540) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 7600896323561772761134) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775721031) (lf 10738229280) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 8560081973902582349860) (lf 1859763) (lf 1859763))) (node (node (lf 9961593089371192508422) (lf 126450682920965) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11585104751532957909034) (lf 125358687682646) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701911) (lf 84671790792716) (lf 69825498701911) (lf 69825498701911)) (node (lf 69826975096895) (lf 1540190) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 3825410071) (lf 95668115439662) (lf 3825410071) (lf 3825410071)) (node (lf 1630279) (lf 1035945568885194828) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 7674728318260832927758) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506491)) (node (node (lf 123705863954577) (lf 1135039058096914544) (lf 123705863954577) (lf 123705863954577)) (node (lf 52232104501263) (lf 9298276031209849946212) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315497005) (lf 91269531746326) (lf 7315497005) (lf 7315497005)) (lf 3539315))) (node (node (node (lf 1368199) (lf 622597) (lf 1368199) (lf 1368199)) (node (lf 105015240155279) (lf 8486466139891008454702) (lf 105015240155279) (lf 105015240155279)) (node (lf 1108004270019068102) (lf 15235219512) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121147479) (lf 8560118003799113007142) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731789) (lf 1026938369496236037) (lf 2214731789) (lf 2214731789)) (node (lf 16980091067) (lf 131956831289446) (lf 16980091067) (lf 16980091067)) (node (lf 12986944728738600517664) (lf 96766418878476) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3482023) (lf 8560262135479863541828) (lf 3482023) (lf 3482023))) (node (node (lf 14563942553) (lf 16107421808) (lf 14563942553) (lf 14563942553)) (node (lf 8486466154191170060422) (lf 1144050653250650188) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404841) (lf 7969687075554907602964) (lf 132506789404841) (lf 132506789404841)) (lf 3244369)) (node (node (lf 1026913085091496068) (lf 15033172012) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1712209) (lf 1022401787203895308) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 7969714100451206758426) (lf 16175194343) (lf 16175194343)) (lf 3539325))) (node (node (node (lf 1646727) (lf 16107044869) (lf 1646727) (lf 1646727)) (node (lf 11879702673) (lf 9298239972726016966702) (lf 11879702673) (lf 11879702673)) (node (lf 123709622509721) (lf 124809066037336) (lf 123709622509721) (lf 123709622509721)) (node (lf 13872496543863466164312) (lf 7674674293757002055728) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7674638256168252850316) (lf 1117018059967332359) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 140200551768223) (lf 1144016568389828666) (lf 140200551768223) (lf 140200551768223)) (node (lf 1876195) (lf 891789698342109196) (lf 1876195) (lf 1876195)) (node (lf 3277079) (lf 127557308317776) (lf 3277079) (lf 3277079))) (node (node (lf 1812111373) (lf 125354929586252) (lf 1812111373) (lf 1812111373)) (node (lf 14564270279) (lf 9298276019115222040654) (lf 14564270279) (lf 14564270279)) (node (lf 909421) (lf 7969822183543728963604) (lf 909421) (lf 909421)) (lf 3375457)) (node (node (lf 1035923583015338118) (lf 138546787221548) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 132506252353681) (lf 1022431474152505358) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510795824) (lf 90170691190816) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1294341))) (node (node (node (lf 11476770955) (lf 963872580610506757) (lf 11476770955) (lf 11476770955)) (node (lf 4228325399) (lf 15033172044) (lf 4228325399) (lf 4228325399)) (node (lf 120960373571738) (lf 5903624713299868942348) (lf 120960373571738) (lf 120960373571738)) (node (lf 1040507) (lf 114361557975096) (lf 1040507) (lf 1040507))) (node (node (lf 83572884127876) (lf 1144050653720461432) (lf 83572884127876) (lf 83572884127876)) (node (lf 103366442483872) (lf 8855446063959214129210) (lf 103366442483872) (lf 103366442483872)) (node (lf 9003056068993060733092) (lf 6125012664882062114830) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457325)) (node (node (lf 87421577519247) (lf 1117010365936238678) (lf 87421577519247) (lf 87421577519247)) (node (lf 1663115) (lf 9298276023513268551766) (lf 1663115) (lf 1663115)) (node (lf 1958091) (lf 114359142055956) (lf 1958091) (lf 1958091)) (lf 3359083)) (node (node (lf 11879653541) (lf 1144040757645852716) (lf 11879653541) (lf 11879653541)) (node (lf 1728659) (lf 124804636852246) (lf 1728659) (lf 1728659)) (node (lf 958515) (lf 104464342564896) (lf 958515) (lf 958515)) (lf 136350046150776))))))
set_option maxRecDepth 524288 in
private def p27892 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x119c03a4ff3827a3fca3cbc7b70f2e18327fbcff70db9400e0718106a00304d40874fff88ce3ff61ef80749ff71ea438847998f521e6430647538f421d4a368c7af0da13fe63a98ff78f421baa3d8cfd30e391d3e32484270e9e141a367c7b10d9d3fd609f8ff381b201d27f8c0db00e93fbe17785f09fdb034403a4feb828201d27f4c45d08853f9e133826500e93f962e2824a9fc717341bc86b51fc3186423c4fdf8caa171c3574fdd8d020b1c3b14fb79f6e1aba3a6c7a90e993f6e2d783c30ae61ce41d04fd9828208147ebc0dd00e93f5639287209fa71e443bb4f638d020b1c7b146a58f821c5c302c67f0d4a181414f4fd18e961eca7e7c4810c321ad27e6cf7f0b113f2e15f87809f931edc3b04fc78646314a39bc7c30e6d3d9626c8f649f8b190c2d986a29f87033c0574fc18b06187423f4fbf8646141a7dec5a30d2d3c0e246859f01223c0a7ddc36700e93c8629185ee8f031a6434d86151e411b2636480548e731e043db87388e2b1d7438a42db85b61aca7dcc5130ab11b0e36186f89f6f186c15a4fb58b5a1a8a7d9c5c50be51e0e3c185729f6317043564faf89323ebc2bc869a9f5f126434c8fad8c2611e27d5c6570d593e0e310827104e63e0c24046bb8d761ed27d4c3c30bbd3e9e36187b30d0d3e9610b82cd05713e8e10b85889f4302ac1dc4f9f82aa0dfc7958f9e8d5319fc3544f9f8436055415d4f9d80da01c40d34f9b8b821aca3b1c6470d4d1b0636087629f3303bc08b468b9cb60a046da446d8b3a1a2c351446988d201c42364f978cae3e5616886b09f27054477f444784a2177a220c4470c3211027c8c5bb0cfe191c16586a486f70dec1bb80208d0b19fc34287031f1f19fc32185b30d49142e26c850a9f1b166c347c62d0d1d1a2e381868a9f1707f40fb84fa9f13138427281d88eff1b0c3bf85729f0f1a342b987b30f861dfa7c2c08b02a63e0e1be80209f031dd43e34f7f89c613940104f7d8c8a128c3514f7b9eea3de63dd87338f221cca7bbc15105713dd62c983c31ee70dc4048838c9ee31ed43db878a9edf16b47b6c67f0d493dae26f86350b4a13ea7b4cdff1aea059466b4f678156085c16c824a8e33085c12547039eb21f0235fc4d90ae61e0435d87030ee61f1411a850b073e1aaa1cec4d90e321c7435d86bf0e061dcc3c182350a160e742b947058e0a1dd63d487749ecb0c8c285474f8eee1e443a74f6384da0a7a7b0c21304da0a9a7afc3ef084d3d761fb84788d4719fc3514f5b8f821f0c3974f598f861eca7abc7910e0d1b263c386c89eab0c1419e41bf805e07dc0df40ed87ee11ea075c0ed01d6188a081c02d02053d4e30d8621087d3d46016813900e93d2628983611e9106fe0d581be862f137c27183168487090c15981af04393d2601f8f489e9f00fc0fd807481fb03a407e4f4d81d204e407e4f4b80da01ac02c8f4983b6007c19f4f4780820d8403a4f459c2a175c7054f438556055a04ac02b01291bce3d886f29e7f00fc79f4f4183ee00fc0d581da847708ec79e4f3f83b6002c03a4f3d807e07e40ee47278f5e1c9a79dc64f1e73173c16a86ae9e6f169431a86969e6b0a5414b80749e670dac03a4f318c5a19fc32283ef1e473c8c34687b30d861c5c3ca829f0ade1832791c5610aca3c7e306829f16e31e643d4871a9663039c08046bd89260c4c317809109ae13bc3b586bd160f1bf43988f070ae20e3a52bc06908d5265639a85730d821e121f3c995175219fc1f382c30c8e2cc45b8849f0d4e1f1435d8719059e2c1c13682d314ae084c14f4b319752265459883e696a717441de4b318586129c16782d3160e295c2dd82131e4a05147808b3116a53bce0a5814f0041239e1fb8f01090223961be833c8e971f0c38b43e7932a129c5d488e711ca1d2c0a2814b029e054458383e71de63c7c24f8b711e46295c797c2c90b76084c792c67f04da191c1538f0b0d493c8e05585d107720ef41ae833300420854125825f07d53c7e3a58151160e051433f826d0c8e0b1c35387c50d761c641504ef396a6129c598c3e116620f0476cc4a11db927e678984bc87cf129c1bc847716622d4c24684a107823b641f0c3e100da0f9a3a5c67f091227e4361874b0f823c8c779848106f22d4c2dc8f1e9de73c8c33f83ed07ee2dc4322844d0d4610a42dc85bb020a2d4c52b80ab032127e67798b0713f22cc4397875f0b3e02447818b531e023c8c7928b710592113452b84bf0156064c0c64f0387820dc41c64ef58ca619da779c67f1e0627e477987c10d861ecc7978ba7091e3bd2797c2bf05720adc796c57b0c2a1a5a795c62109013bce33f88e711ca3bcc794c2bd1e4f161c10c821b1ddf3bbc2404f259d5a3c8e250849f16a63c045b84f078b3e3c1a790c57b05693c7e32386a29e3b062c11f81889e37113425e4f1989be13e278bc6dd0f421b4a78ac3650ce53c4e77b875e9e230fdc787c37908f13c361bc84809e171f14784c7b70e313c1e04882269e0b0f0425e4f038942127c5a98b7102a23c061bc8eff87ee120277ec2d70d653bee13682a49df30c141ad863306313bde3e187c09deb16743454ef38c8e09c447386a70d460b0c16585a90b72265452b8b53042e02ac127824b03f2076a778c6c10f953bbe1fe83ff00410c2e18583428aab12741b883230741154e2a980730aa9) (q (ReplayFast.packedGroup 6 0xfec08750038c66155a7ffc31309d53fce228865e9fb707fc0de4fbf840e156a7b0c64f1df53d0e1078782876b15fc1da4f259d0619747724f23860a0cfa77dc5cd0d5935be227865e8d7f16f435f439d8b7a0e72473c3711fb511b633e846c8f8719f479147b78076417a3d7c05b1add1d3e26c874e8f530f747ff44f989be13e23d3c6491f7d1e8602088e68d7b167c35e479f858e3c922aac5b50aa91cf626c873c8f3b1864821479b806a400a3cac4d920211e461028ff28f1f0b147b047638cfe1d8a3c3c07d1e850a8e34082a289d7135c275450789b2141a0dcc0270371024e0118092820f00d4083409d80660272050c0330141073e01b81ce8ef71a0477d432780720c9a194c03906510c9601c8324865700e419546a78cfe1a9a284c4d90a111bee3db86fa8ed31edc3b446cb8f861b2a3b8c7c30ee11c363c3870c8dab1e1c36a47418f0e1d02395c7870e551d963d0877a8dbb1e8436e47298f421ca23a4c7650e911cd63b287348dcf1d9437347838f221e0a3bec7910f1d1dae3d487a68e8b1ea43a2472d8f521daa391c7230e591d763ae877c8e1f1d7438746f58eba1bd235bc7af0d6d1d5e3d787568def1ebc37b460d8f3e18323c2c79d0c191b363cd860c8d971e5430645738f0a15ca02ac6cd00a91b1636580548d731b1402a40078d72001a14fc681053d0a9e34082a685431a0415042a58d020a92346c67d0d191aae33f86aa89db135c27644ef89ae13ba472c04111c90e9e02083a6a0b300ec82c503d89c640f2800c03d20013f0e01d8fc2a03f138480f50698b9e0b6a833c0d501293e2e26f8f8a9eab01047aa4f678ba23d9a7ccc03d1f313df62dc8f7c848702241214f4d805a3d327a4c1fd1e9103f601680fca0cb035c04a506380fa02520ebc03f03ad076601f81d883b700fc0ed41df807e077a19fc041067d0d0e0208342867b010419e433b80820cea1a0c04106810c2e020830a83bb00fc0ee40978056025a0dac4e503690c3e271830e820300b408040b1807602c2059c03b016514862708520966300b45984111807a0442089c03d0225045e01e8116822b00f408a40ad807602b2057c03b015d0266015809881ff00b407f410f807a043a27dc4df09f513fe26f84fe8a3f138428f451d89c2147228dc4e10a3514662708518837b00bc0de41c5805e07120e0c02f0381070e01781c2862b00c418a431b80620c6a18cc03106310c76018831c89fb137c27e450189be14021d4c03b075140ae017902aa02b168480a4f89807e3e2218bc031062d3be60188ef88e731ce42b9506186f2162235bc6b7000d417e0568085010e162272ec1cd0a52397282ec33f09c60c34311505b87f20fec0104ef19bea3a6425d8e9a8e7b16cc28443a58cfe16e41d286ab1de21cf21d4c0d1075241621d3c3a711c9416604380aea0af00ec01f8248a0ab25cc2518980a0a718cc2a286728cf719ec828c0410881413e1b883c107494136321864516e905f60be84d2a097346c1168e4ea0934124250849f168d41265a684a316cd13e63198f1509f1372e6b081591b95411632984430c2619da6b7c10b08c635ba6fcc5bb0b66296233dc653088219ec2214d6f8ca61104221835d0cf70c3419e46798cf2183c33d4cd199a235bc0b28df8a07b0d7c1b2830ea00b1194802503988ce134a6c1cd8302ce05a46454d839b060594675502b80ba00440e04fc9994e35240b58df899ef35f467b83991af13e9e2e183db0be51c962e1854f07aa17ba390c211058e3d8c390872520551ed633e8fa68e2f05d4240405780ae21b401890151016215c030806500c6405c29d80670e2e3cec41d8871058e1674315883b042221c442e85b30d491c5e13085c5042e0b3479f82468e0b13642db864b2089015e43687050062405402b903f1046215c41d88710b2a18ac10982c90e2d130626087779f921ed2383c1a105f9015e43687050cfa00c480a80570016019416181d72072208c42b883b10ba135c2ca821304da0a7c0e6864b0b6e1c741ce8791108e1c1c3bb85c3046640f428450478a4617c2822c1cd0a111c5e2dd86a58cfa1a92361c6c30e2d410e30984330ced1f063e187c11f1d1c1602b80650016075c81c8031202a410c81f805700ca002c0eb802b005e00c440588710c8e208c42b885d0b76083c16584d7039a392470c8cb509d2088c28487050465410e16787e0a08318ac2ca86878cfa1a1a81cc4e1207140fe32790208e231c6c3d48711051540f629182510be11bfe3c886fe980b057c602503b8b860f5c1dd46898cfa1a2281cc53b0ca2407a81bcd4f206b32bc0af8dc2a067170c1eb85f29eb314ec6ddc5bf0be11a963438f590d491cee3c8873a992f325c652815f1b75325e0ac8165192d3e9e7d38716a06310c4311502f84ea188a816c68104260b1414f502b8f9a3e3a814c2111ec5409e2c085f2a04b3d5c38e4b7196e21832617c1e3185d408e2e183d70bdd40862e086ae9c7b170416b86ae9c2f00bc0188e171c7e13a471e501f8b7e146a80ec4851e35406e24d8f10a033194c22e8672a02f171413085f0a02b137c319854509f11db63c8876c813f00cc04f50138dda065a808c5b30a0d1b1e3d086c700a9403e3b587a90f7140360998074a01710dc0c74ff9832e3fe422c50099fea3fcc33b50078ea21b663d786d8a00b) (ReplayFast.packedGroup 6 0x47fe7a491ff026619e28ffc1131e92006c33c91fd83f6076a45dcd29006e344401c8d251176113c46991f91e46348c2068cf923f7039c0978112a3f3144c28b8672a3ef12c469651f5835606f210cc27104320ad285fc521217e14628f9c50104063c627c9c10f1f26044a515c3c9078a28aa10dc155043547c609d80fca323189c8c851ef81b6037417d51ed819a42da8f5c5eb0bca16228f4c921094224928f3c03d007606428f2c2cf1e5305447c181511e513e0e3108f82a3c70b447cd51e189a6068c0d291dd0a9e477e2fa82f50cf1477679a80750aa219e28ecc45d0ca647641ef83dd1e6a19dc33c86130a760e9c21f51d98afe15e426985f30bde068c8ec51db8c8e3db28ecc54f1fcd475e86886a28bef3f9c2fac5f70aea17d23d3c4d90f4d47563188fbca3a71a3485a865ea3a3195c35851cf8f1a17628e6c31f077e0eca85dc5af09b214a485d51cb826604528e4c7710f65471e3dd877d0bb14716168910c9f0712041bf8f82a3870fdc21f51c18672196421f51bf9f2605442c382bca37b14b432f51bb82a20ada8dccfd50f9a3db28dbc379076546d68c7865ea367197c85c8506a3633db42b5829e8f1b1dac3c651af8cb214628d6c5350b7e17ba8d5c19b08be134a8d4c5c11f55469e32e840ea34b1e0c36651a3833e42ba275c4eb0712468639a876e9e2b0c741b38f14a33f080c0e2519d86ce0c728cdc3c107c23b6a3c9c7350f25466629182510bb5465e24a91958b1e1a3a8c9c7690f15464629684eaa31f1da43d2518d8a4a13aa8c5c3f70c45121e243868ea3130f9c5c640578aa2015c03a51878cd61994311410980360054084905aa30b044c079c0f301e2188a36bc7230dad460e09b80fea30304cc0fd8298a2ff008c06186b8a2fb13cc18c517b827a03347dd516b8ce245ac8bcc5a10ab11b8e26185f287771c8c37143b5876a0eea378c4bb1dc9073e0e786f0a2ef01bc238517581ba0faa8b9c06908e145c61b08340a2df173c16f86b2a2db04fc238516b8ce2156a8b4c0ef20010d361a686c6a2cf08241b686710ab945961d680b0a2c70c7418a846b08de004c2a690048def3f4c36641cf8dee073a8b0c0f50c45457e0fb81d6a2bb10dc089515b8ce20a62050c0770141456603d80cb015d181677b874b0c09455e34091550f061c743e48604a2ab180430491539eda4546785829ea29f07fc0e0514d8c5a121c3444fbb80623eea8a5c3f7088545262af8f6ca28f1b2c3d1514584da1f0a3aec079013d1b166268c2d0a0a3182299c6c50eba14ca8a1c59d228318b4343513fa16a1a2282dd05b088544f630d862108853c8e1ad8f22a27704ec08151398dfe3c1a89bc13f08d601b40d351358e061a3a899c0d3013144c60988114a25f06dc783512d81960262895c5bb0d551cde1e08b208aab0f0478185550e6e1cba894c6250d11449e3169096a227165c889512581de044256dcae707822b6a891c581057944860db83110a011a9e31d86a6a23f01a407f511d8b92196419c8518a2370db42ae51198c5e2ae288bc4d70f3143be31686889f6f0b4415f90ef1f6e1a5a88ac63d0f31276e2cd89da93eb16542ce89f4a2270c4c2775111855a188a353c68d0e061a9a345c68b1d0543b635886b30c3643b2887c6590c45435e2e490d6a19318cc864510d8c9e1ac2885c6470c822eca214c44f085144261368a74a20f113c2075105825e043a4edc59d13b5440e7c08704a20313643258798a1ff09ec3cc4f438b7a3d0a10dc21b057143f636587b2a1f701cc87cc06f08e541f6312907ca1ef09b415050f5826a0452879c1fb03b943c6035806f034d3ede2ba857b1f6d43be30786150d5e43b62c082b49f9b05540a982b31f9943ae03483eaa1d304c4087442787de109a873c211054543961f7840ea1c7084415250e18f8a437e35d868ca1bb1654315868ca1b704f403a50c98ca2432286cc6e702d9435e19c83b2a1ab14dc33950d386120c5239fc6550b8e1ab2394c7290e7d1d863b0875f0d763bdc346855f0d45432629b8f8b8a32147c2ba85cb1f1643240eb50d18e061a1a867c5cb0a3143360d681bca1971d243de50c9835613ea836c3050675122e245907d078241b43de50c78d0e3f4415050c58b2e113431783ef090a0c4c20783890e661d1a861c1fd0ab9430623285410ce542fe0fe81d6884f113c21350bd8b4a18d434a50bb8f4e197c85cc7710f4513e62a584f8a127169484950b7810602b285ac6bb0f493e1e1b88f86a16703bc858c133021d42be1ec84d2a15b007419e50ab87c20f0476e50a9834a3cd2853c2090aad429631385270cc1428e125824d042a076a850c13901fd427e10b82b48167020c059509d9c2a383432e8deca1371b143878256a133149c7ffc5971ffd3c967928eeca12f1674346509586263b0a849c6351e31400e329806f08c619e48018676a12318d42d2908f89321a527e1c0831f85423604180aea11715e434a50898c9e1ab2843c25f04b601d2842c44b0cf1420e16a90818b9e1aca83fc4eb081e1d243b7507d891641ee2cd868ca0e7084c8395079857e3cda83bc44f1dc941d61bc849908f141ce3468fd1054541c62e68faaa0df036c0d3506d8d8212f278dc4871e353e1e33e82131f0d41ae3188674a0bf081c2ab504381de043a808c62908a6197a1fdc441087e))) (q (q (ReplayFast.packedGroup 6 0x3d8a870d0e123b54abe3278fb0a55b48c428c455f8abe15948a952ab82a23e92954c36d08e53fae1028feaa54f0d5406486b8a54b035c04c52a386d211ba950cfe70ab54a7e2e890b6a53b05fc846529b8cb2147a94cc07300e2075c00d8112a52f18cc27d52958a260cf2949c57907714a4622e8440a51f346c07f528d81aa418a945c0cf216d4a262c0858707794a1e06b9062a50b1c3437652838ca61122940c0d101613cce1038f32a4ff022c0448588a4fb037410385ed04d149ee06d83ea8a1b14341d5833ca2bf06ac8af5279860a31aa93bc0d107c549d6777815300413fc60988ff0a4e7195c81052718b9e0b7c357526f8472033c3db50e5892243921c4c371071149b67b885dea4d7184c30c86768f3b1104329879d087d45ce1ae833c8a6302e4298424d80da45ca122c24d0b020912934c48924ae499e24a8988a4cb14ec33c526387fe11e28c6c58d23194986066908c9fcb09847f2525f803200741fe815708fd49760699062a4af122424a9256a4b7192422790baa4b318948eb5257834249562498b26a4a716fc28c525184da1e62927c6190c2619ca910c34f06060e54910524d8d921d5422c524b862a48c418383b2a493168427d51618676484c19f40f781ee4582923c303245d491625584a4a48700a41a786c8a4230d7c03a407980f24842920c65314ad48fe3918054a47b131491dc13f08e548e61dd8328a2b705048ad52378a26076a7fbcd151fee065a91ac1410ce20db4237523381a60252918c30506b60c52917c349064948b61048074a45715e41de512582e64492914c077016e027a913c5450b4217c2912c35f0675488e0778112a4431094192480784063d1a402c807100a01d290fc5cd0d6548761b484c908e10d3601c834ca43706b413a521980d201b4239521786d2036c1f1521587b24012909c5c90a3501fe03f80810b1107de0fb91f4a4230e6404f520f86061414193520d830642da811c13522490c26184831a876316848114241875e0ec42c44239847209042c4520b81020252904c06900e20f8a903c06f00e2144c2ad520586c2144c4725203803202c2900c13b01fd295e0368a56a3ff078c0d481b880071cac36480030649232e06288ca9e6703747994c6b86c60c523b4c7690ee5318663084b118d547e60418f7e985f02e45ef4b338a4a2cca612c4df09c22adc55d85291571308e6118c2f1849453e26f84e5229d47de09d8472a2bb2b1c560507f81a201ec04a4c2383de07a46114bcf817e031c5e74beb978e05945f54ff9801a016404a4fb980f602c27a5c35f08e53d2636f81069e4717b48534d29826e040a394c41f0e51348e0748100958f14945634b8d9572149c55f46d18da20272448c4df09ca22425c3cb87170a14b45c64b878a4e14a45c34d1b802a0252608c4e91821345608e81069a1b185c30e844299fb31c4632865d187d070610181c099f3165c189907e98bf312c2068c64989f319462d84bb18412ffe1408bf0920304e408148df89be138402f805d0aad234e06b83ea91971b1c29848c186be19ca45dc4a312d522c60a7814b1efd224610081c090d3313c62f842317fd21661b585ed105b03741f447d98b5a18ec7b6451786c2145a021c035008633f2394c355095e0e541928729079d13d62ba857b049510ee09a915c808f04d421b804586be11ba021c0430072349402284371a52011c3ec8d231df210f427a843b1a5d1f665988cf9007234940228437081a34a228bc1fd1f7110f61828318808f00e46928045086e34a41ad8d23081a2cc467c4045807234940228d29008e01c41ad81131a46039c2068cf8808f011469480391a4a00dc6888f491a5e011c089812f19f2103469183050629011e02180e719f2011c21dc0371a22460468a865d10d1011e01c8d251df2103469140458072349401b8d111e9234bc021813506be11bc77c86331a4606fc68684e910b1010e01b8d11007234945f18043026a10dc1af8113003a03cc28b833e808700dc688804503f607f433c8d151a5234bc32e81f917c600e469280431a1210ec68d8131008e10f40798d2d0d62043c48081a1058e0b2c4698891105a12847b388b0808f00dc688804503f607f433c8d151a5234bc32e80431a1204c408a88cb0342113445d404597c600e469280371a22010c6848131008e34540228113003603cc28b81da808b00dc68880391a4a2f8c02281b103b647e48c0443b826205ec08a810f01e20112023c0431a1204c401b8d11007234945f18047087610f4079819d021d10ee0898f4b0a2e03ca024c3790771011e0218d09026200dc68880391a4a2f8c02381db003606c40228112808f34a401b8d110072349401e8be30a26145c8fc8d2f01e6197408987d9066201d2022c43b087a188a021c193006e344401c8d2517c6011c21d843d0c4603cc0d8804303b6077c03781f903f6043c16982fc808700e4692841b1a5247dc01b8d110a2647e469780430cba460468a4043808601140248ff88ecb1d4c29840479a5200dc68880391a4a230428185130a2e47e40238d2e8a631bac0cb404797c603cc8fb80371a2200e46928043008a012402391811a2a19740898071025e33e40cb840d0dd6348c3b283050a62139c18c48c19a5200dc68880391a4a3c8c69191ff1e823d2468684ff1a5e13a4460844f11bd) (ReplayFast.packedGroup 6 0x4f2a9d1c65b16ce11a49d14c43889e310a996c6290a5a4cb28dac21122863f4414f51918a5a46d48c853d58d020844981c37126054f4e1f7844f18861e6284cc62921314f4632c8339238245a422453cf83fa07729e6c1cd264946fe0a88f83237d4f2e33e87970f321f143dc9148a7931dac37a827725e14f1e2948506a78b18ec7da535d8c520fbc9ae53c389c2154c638535187de4d429a7c6cb0e861e8c9a753c186ba0faa963c091062616643b687330dfe3ffc1c88d670a460efc9634fb384c23eca8a9c2c90b76084c8a953bfa4fe055a2c6c52d0b1a16b43e4877d137e284412985daa77b168c34d53bb854a1d2c3b353b98dd2065a9dbc5350be14ed62de83710efd4ece6218f1ea763098412253af8156063a9d6c5a11e314eae24a8688a7531bd43e35149a2921a329d3c3ed0c194e967dc818ca747113c75452c3a5824b0c23c53a18f663bdc3a591b0a73f149c39e539d8b66142a5c2c52d17094e6e0518244815f0334057539983f209a29c7d38f14fd4e5e248907aa72b0c1c1848480a6fb196c234849b163a4df459353939d363a8432e8e7a89f718d427d53918afe3bfa9c7caaf07862a3a9c6d2a525ee17ca9c5c15101d94df624a937ca713168c34a5255892a49529c3c1451e014e16305829ea59304bc96452ad8b7e4ab29c1c53522394e0679b85a3233a3a441898aaaa55b14d49568f18a6ff02ac122519da33a0c741b185eea6fb113c770537b82a20b629bcc1cd0a15183633f860ca6bf1a04784935ea6ef16ec7b6532b82ba4caa45dc8bb12ed4dc62dd9370a6eb16b42c790d0a2ab1c6c9ba460da2aa18343cc8fd526eb1f1c8d851558ade45529b9c18f0316020c05853718b7228da7d1c5c51f454dbe74d8e91081a35aa049c077016e024a9b6c36508e54dae1b08440a6d305540a98f7ea6cf2bbc571925b15f94d967088d8502ca33b29b1c44f13cd3f3e16e81511f9d4d861578588a6bf4d143cb501f8caa407a85fd2ef217d4c3e954836d261d4d7631f91471add4d6e1b2831c932b26541c453598cae49c29abc63526ab16942805353806200bc28047938f26177a984c3ef261110a61f78428a34f3ffc18991a6a22b136488a5351889e4d3e6b79335a66a103a9a6c07f012d4d2e9188f18a693160c311532f84da18b4997534786b2493237ac62d0cfa0fbc37a53458ade182414f532f87de4cba9a1c45d2683194c8a5533f80e20f9299ec1d523314cee1ab86c6a6730c4c1c453378ba20ee299ac52306223c62999c35124994cc632885189f0f166c2de8f86a65f19343e1532d8cbe100c8c8532b82b2104a994c03f008214828a2c64122894c9e18884fca64b16ac294863d0a110f361e680bf0bbe15a41c65323804a00a420b53218a5218f433047898f12176a37ac4d90de94c7e0758100a63b056c1c6531b86f211f2817c01d003e40ba98cc3791f411e1620787490f094c5e26c85b50f0535be3148d6ea5e318a4978510787de441a986c5af261941862e89060a62b0c4c8c85313828a11f2988c5d1076535be31f8d6ea61f01bc2ae530d8786176237ac6490f31001e37a8006a617171c32a851aa613113c209530783aa06d2982c019003a055a214c63f085137c61b38314965b16442c68b2c9b8f10143654d678122167c1124d5b86e20e3a65ccd5b1b8e057c65c4cc99ace33240b28df0a607167c3c1530182d637c27d4c5af1f510aee7938f8305752eae2968baa9f9f0af42c085871f9d4bfe30c8480a5fb26640e6892ca5f701fc04a52f98d961d9a97bc0d501310c1e183831a86330d9418c52d78a6e194428d52cfa59e4b5c18a52f5860e0c52979c6330a6e43247e4d23109fd33466688fc902ce05a464252f18c7e113c33152ef80820cdc01052ed8afe1202975c3231d951e263b88788a5d3091c12285d121194b9e0ea8020a57f4afc23c4b9b8a522e6a972c03d0076063a971d2311e324b861b092d8a5bf1884156847e8a2307dc28884faa5bb3d4c8008448a5b70c5496cd1f30ab63c6296bd2cf00e60d9c0de84faa5ab164c112525b8c52496a969cf271f060af2968c0ab03194b3e28091f303793e862e88fa085b3085c16c82bca59b01f404b4111826604428ccc5cb048e466428d52cb814a0ed2964c0e702214b1e12885f4a58b0de47e643ff88f611f41ff92c386fe0082960c3fd06fa11e295fc61d0b114af62e183b88d5f193c35752bb8a4e1c12868d0d11ed93ff61ee8ffc9fd3193c7f452b98a4a1c1295bc1a105a60bea35fc67f0d7d4a8610392a080af153c02b516386ca458a870c58f21c1000e01c8002a177192485d505d80824172473c59111cd46e632391b8a1cb18b487252598c764962084c063021144160739104a2ab159c8aa500380e2400a8edc5ad23b53fc601e8ff080f302f403c520f86a6483a92fc37d24bd45ee104917aa2d70db48b550c18ca24302852c63d21494ad61b2846ea52b0d8494a517d86d645f2286c3610a19487609f921ca2b708248ad523783fa48da959c3650629485e2649216a32316348c847a78b6a1e9a8d6c5a12359028605b80a093b7163c4ed49f58b1e27d239ec6430e791e6e08d879a8f2b190c3ca478f8d021e3a21ec13701f9010e019804286b70d6c21e4fb981963ee2958c365062d41b61ad906c874f0d741d34f5586b63d528dcc2c72372)) (q (ReplayFast.packedGroup 6 0x3dd44eb408f9eea2742046c37107863dd47d485d9071a07cc291808f011a2d2c12a831f0e121b441d151a580d2469295dc5290f2949563149350a35f083c1298d669fc74e447d54a9d8c52135c54e458d8ed618a426b858c9f5b084c0488253053e1b0c96a42a7892640a410892c70e39071e0e382a705ae24e2153c2a7156916369968798854f0a9c7d682bf1e6e3f8c7d681c7059a0b0c5578aab0b1a1f62523c4e1148d3f8e1538fad057e071c1668f3714222aac53f8769155a16fc9c04fad94de09b432081c712720b4c8a98a109697172c8d749899f5a1a52153c1c7054e2d2c1678fe313112d2e15381c705862d2c5808b930fb21f14784902913e12d2e0e382c30c820a9c92a82d31696476c6218a48a4ab0a9c7f1c1c705862d2c8ed8986969718a44a6c7c50d764eaa153c1c7054e0b3c16692550c523f8c3448988854f19040e382a7160209b44c482d322a6292a153d2550c82071c16186290d121ecc77b874b18860a9c16992bb14450a9e34e81c705c2098434e81c705c2171416186410c52495434487b31dee3db42dc856b0ec63e3c3a5849b267a2d2c4a688bb04da0a9c1bc931296973c445a581c705864f849db8afaa67b190499e81c69e3f084c13686410c520fbc78f534b8e360a7a99ec2c30c5225344c4826d092a1654868856b264d4aee13691b08ed34aec3b49098a5ff0de497f8efaa64f0a7c984cfd10d1946462df93b69e5718a41899190956718a498441c7838e3cac7db8ab3038e3cac7ef91e30c524eac3dd90691fa62ab455793cd14214ab62c7868c9ea308147a8523f80d209a2795c1c7255a0afc91f82b9056e161c795523fa47e071a87ec4d721fa437297cc333061d4ab655a92ad24aa126c50882cb1d554b7e1658924a55b071c9569255093626fc49c815101da4dec9be92df01220dfc04b8ceca55b071c7d2923f82a224e2887c13d034d3f8e32087b31dee310c4924f8b88e61112621c2cb26ed1c862278629269d071e53781c723a209b43208721058a24e48b78a10838f071c55a4b659e3248c47c54b1d8d62183c34b85750d652a7697c9314948f0fdc8874a3d877e4c620e3ca6f058e071c55787d90f8a3c2481489be93e748fc91741c7838e3e6c55a47218cb611a43408629153a26fc1f7844f04224eca0e3ca6f038e2ab439089be8a2308448dc420d839a1c6c7fd8288838f071c7ef8ab4838f27cc2df84e1038e168c52383790b12083458e86350a6a28f4288934b0a392c7632d846914de0b1c136863b038e168c340919d16ca1c6c6218b1c96cb3d8c5374b1d963a2d941898ea4948f27cc2df81c70b4629bc32d8a4704ce3f8c31a8535147a46b428892ac9fc7196c523826126e209b431d86291fc54ab628e835d07c53f8e54e8a8f07de3f8a4f9c9f30b7e196499481c70b46196c49c8b4d06720cc45238267234a21447f351a5821606649b94fe38d0228444df8aab14fe084c2cc84d706e24692523c5bf0be217cc29e853f148e0f8a5c7c01b02ad27ce0e3865b0b4609842df85f3202e14fc523853d171e220c4f98b4c971f168c80b853d0b7e09842f989e707c5291e03480db05320bf24f9c5a313e5220e0558882814701ac05190a2947b168c31a92ac93e716fc13090170be6144c9cd83e293cf0fdc9e88f00838f279c0e389f31fc61a041368f9b147a2e4c5b38fdf267a2e3a51ec68104da3e6c1628fdf264e28f45248a47267b13649f35327a2de4c9a995d32b0ef54c9e4bb93270f724f247ef8984a64f18a49d549f38cb63f8c23486810c52190413682c7172e2da41f7844f18c61e643dc914313e53f8e7f182c7058a26245cb935914953f8e8e88fe2a5131eec3dc8fd30ed64cf27f1c2c70c524f7c9d587b30e961dec10889f2838f2c040e391d11f362bfc7ef8fe2822f03cc08b41c796022c0c4f381c715de4f5c22783ef0596288c4a686410f721ecc3a6876b1dee4bc47be827f15c610ac1bc80ab063e2d4a57ed07b0e063df20e3c1c71605220e2e8911d06724a241da824b06d609848ba41c793ce0b2c511894d1602220c314865b092a071c57f86890b1e16b43dd87b91fa61df43b593dd0296053c9938afd267b4c8413e9324a64f19642e58b4d25de085499e41c79602279c4a682cb144612541fb864111062214314865b04c217149738afd0b66126c56b8f1108f203b4960859b20f62b8c2bc858706fe052c01087bb048e1db43998fd3038e475a973c5c507ee2d3419b849b08f203b42c3837f02964b9c1234b4d8cb20fdc224843f0a32042c95441c78b7219040e381d503562bf484c939d0a122bec1ca8523264e0e224f3d3db13ce47449d191d104da4d8a4f3d3db169a279c9d153cb892a4f2a5a6d3db27b22e5c3208b4ca7cf14a49ae53a18a521e3c3d88704988b4e849d54b4da4aa2c9c24d8c451e222d342dc8f6d0f924f544f853e5828a03b29f1c495265d279e13691b50c824f8424a89e6a7c318a413693ab0f661d2c15093df828a4f7624d80eca7b72c049ecc49509363aaa9ebd14313a54d9e80b90df848a07f48514fe38b1e2bbc3148afd26ce14a47f18d6f0906437c3d251c78786471a9dbc5a1276d4f4e1b583e2880310043cc53638cb611a48da93631d514f2e2d690e0988718a49e949e78cb611a431489e718864f2a9dac21327694f2e4f989e707de) (ReplayFast.packedGroup 6 0x1e363c69358a27f16ac294913ea6bf3f4481653598b5e0f142ec534f8b56176299ac2c514351ce61b88738a65b0b5c7ef50b98c8214a49e690b92021473e32b862308923d4c09a80f3021d46f632b914785ae1ac289fd1cf2021412689f8662a05b09b48164fdd8d1a41ec2c78b3c9e0b1b2c3d28743266a4042621cabd09ba2a2a529c6290a5a137459e47cb95962af4360c4d7228e46f21f3c213053d0e3632c86c085173c144f341cf839e0a2c1f386410f964d64621934f1366294c1c68a329407126c98d49f7893e3b923e5c1cf0516129c1f382c70c824d647b68fdd1f1e16e424f87cb13ee0e3459a8b1912ca220c59149f793fa278c48b888313d91f2e1f381cf058e4d643ec8f8f0c823db42dc828b1fba127c4fb84a71406126c3e58f111e1e2c8c5b68613090a16849964a039f1e1f648248ba7133e220c5bd49f793ee280c4fe89e3270627b29acc1cf07ce4d6410889c8a6b31f147848f62a6a316b42ec49df8b22277a981c5b926054d3e0e7828b07ce0b1c32087d91eda3f746218a5f106237e424f8535223a290a8a4c4a113751e8e3d287a30d763bdc8a44007804e001c8ff42a789ae165c99e428b87ce0a9c14d828aa67b1a042dd82130f054cb610890290b3e02448dc871d0ad21ccc37f838f22434484783438d8b2e1234108902901224cb48dc871d1faa15a439987cd071a12bc7ee51bd8c4e46f2996c6270c820844814809123721c7438d85690e661bfc3b5838f1e0e13a432f4b15878a0f2458a43e787ce0a9c7d752e787ae13428c4c03d02163ff28b5c3d709a60bfc81985f50af2435c8aac20922d53c1619c8b4c8e1306843844ea985a61c1a0e7c6410c4a31120dcc1a9039e06e25aac5a32065220e1698882916f42f434a85a3157122d62508f048d830ce422442a78c520b1c34e864104da0a9c0e3845322aa1dac32f85230d8222dc45a8b551e0244740a282a11faa1f343ec8f8f23112d5632d86c1054e22dc3208629058e09b40e3860d07de454c229932d08d24d6452182d31d5122d6314932d0c820b1c5aa90490f8a3c2445a50498fb23db42dc8b5a96ab18a499682c70c824d4245bc6c1054e190431482c704da18341f688b7142b126c78748b78c524cb416386410f961f14784934f116b4f7c87b47cb858e190432d8f6d1fba3e3c2dc883120922d5445b88b504c225cc16992e68d830a9c1f3c1c70c8218a422982c704da45543b5865f0a4618341f79153142a4ce436083e70f8a3c2487b9029028a3c044de43e78d3a1f647c78aa3223a0f9a360c453058e190499e87c50f963c243609029138a26ec24484a1078a12f299ec7d91eda16e454a53398b46405a50ac9a9141e08448dc85b30b72285488e8a0ca56f084495b42a7854e4cf2996c64118890a9e31482c70c8209b4153932d274e41d2996c499217a0b1c136932d01da0514150871d1faa1ccc3e687d9127e068426883bf138a2a1454a8ab90b3e124c99c532d893242f4163865b252a4d7c87b8145211711ec23e861321154a5624c81a1099e13442ef836920b701a41f242a78536126496085a30d2a183c309907526e203b47ae857f06fe0a9c0ab801b0012003c077905b0892116c22f833d1fce17c499685f2854f12649b880ed1eba0dfc2bf85871a464b342d186950c2641d430a860f258242f40d0814b099e116c163862919a20b940c085f108924a548cf833d036a4bbc4058841054e215a9afc9371faa1f3438d8629058e1904136868126bd4dc624c85a30d2a184c83a90bd0c520b1c320826d0d0211ec0a282a10e363f543e6935f137a29f41538a9ea6bf0fbc3cc84d70ace4d7c5485351a6a21f645bd8b5b26c716e49afc4a30d554d6631482c70c82267c3ec93518f8a4d3e163826d1e124d7c81483ef13d94cf614d82c0a65b14fc7fe48318b7620c2989c2d30315311613682c718890a2e320862904da0b1c622828b058e09b43208629154e0fbc30652b78b5a46e291fc5790afe17c286cd0d90e3d411e32c85cb0a353ea6035806905312cee037923e947b1b0c6b34801a46a134a2efc4cf25461342145c1c70bbe1904314828b100209b48a989b2906316e451c480184da190451e88011676068428885bb0b7220d44188a3907ae4c4a59dc2c70d3a0b847454a3d842209b434e8641147a0a344008b3b0b7616e46fc8a3906f20f5c86b4b3b858e19047b6879f0f8e05143b58eff0cc215e42bf90469003454c52f445785c20bea145c1c70bbe0a2c22b82611405115e95b89168517071c2ef828b04c24bdc7d48b3a8517071c163826d0c8218a495b932d05fe0a34814871b1cca37d47fd876b05120a2c3318661006e07a408e84571002232a996c511265a16cc2dc8b3513ce2c62996d1331f53024466645df87ee0b1c136869d0c521f643e487c70f8a1df47fd876b1e12177c996933d051a28f412889b313be1e3c2c88fa9028a3c044f14a3d85fe0bdc0d082e08bbf0b1c3ec87c90efa16b49a78251265a277c2c88fa9122e177c51e89e2a69f4adc9968916a54f176c2ec92a70cbd4cf6320828b0cc64c84082844b088619644fe532d858e1f643e28f09205114762df851c8def136437b8704a62746ac269845b1fcd2d2e29e86590b7e0cc428c478584c24ada26ec4d706261e12137c4dd04de1b2a384c2d325a11b4632c84428747)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee43b587bb0efa3f4c19883f107e619042c793210a5216ac99290c705220a3c95381cb028d14be19883ef011a2a9c32d808d0a5e11a40e3845306620fbc13785610b82168c53e89bd271a024467445618cb602342978469038e114c198864104de0fbc53e8aa30792164476b913f07c2158455046c1835e077a2b0c6551df514be19883ef011a2a9c19883ed04de126423c85790afe1a5427dc60f0d590cc604686410cb609b4198852f038e11a42298c6309f514be19886290c8209b427d856f09b2158434687b90f661d143a58c670a5e113c3c7452f8c520cc434687b30e9609bc0469145205a0b0c7ef897b22de28fa27dc6290d02104e3cc87ca8663023432d833108260cc426c826f09f61cfc56144fb866212646334413838e11a42298c62866309bc04686290c82196c13686810f2e1b2c3d287430d82071c23484532022103c19888730c521e5c3d290110a461b2c3a18453081e1c8439f84130b82168c2f88265038a38bc35984e905ae24ea209c4fb08250cc618885230c8209b43408aa721262a7c198852709d22a842978e2e8d8309b4340826f0d824d743bc88738e7e2b0c2948ac90b823bf44a147798d0209b4320826f26ba1de4291872110e64ce450982c51e3d21ce27d8ab70b8e3bf449d4779889e18a426e85270e7e2a0a360c26f0c520234360877921222a7a3bcc08d04de1de455185c11dfa24da3bcc6810c8209b40468a9d14f91b06340864104da1e5c3b9898105ae3bf48b78fdf0b82290c5ba93cd16f51ade1288d668a5f06fc80f43cd818a0f3227dc5290a4e2ae2209cab70d822afa198caa30d822a7a137c9e509f6174c31481cf0c8209b434089ff066243f49d587b90f661d143b5879922021d2c13793230826103c331865f0ade136c1a9828f0a5e1de443980fb054a051e0a386b68663073c4948ad113fe023432d833118c6319c24c8468866313ec4ff8629039e1904136868126ba148c5458331188527fe0e7808d089e2aa227dc4fb13cb0fbc494478d82be33a227dc6290c8209b434084fb0f321e343e5c7b9275513ee27d81c708a6196c046846918c51e360e78ad109f6071c22986290c821a0413681cf0f9618d42d2878c925302340e78aa88f1b114c31487971e091c8631a85a50e4113ee0468629039e09b427d83ed07de2df43c68b8327561eec3d987330e9640b44c18a4503420b4c59289ef04223dd41528b49028a4b423c6c1cf011a196c83a9295130513ee31481cf0c8209b434084fb1fba1ee43d987450f321d2c2b7878d089e319c3c7cc63098a4cac60f478d8d0209b43148641039e13ec7ee87b90f3215bc3d9874b0f761ccc0468b7d164a1dec8168145148a260c38489ef1eea2d2227dc08d039e1904136868109f6113c3c684d918ce12645da8b41175e318c2618c5907862d8c1bc85c900920ecc896923117aa0e0c624478d8d0209b432081cf011a13ec227935d14a62b4424c90bd157913ee5c18b7d164a126454e90bd16dd023627d862927561ecc3a5902d011a195c79c91bd12351c7e162892889f702348d4808d0e7e13ec38f808d0cae3ce4356857f1dfe05144cf8999274224b238fd1bd011913ee04686571e7219048388fab237a1cfc2bf8f5d0932071c49f893d2172282c5158591227d101e3d8878e873b16949a9428b873a1e3a046c28b011a18a40e7826d05360b0456889cb275608448da87b3058a1d2c4a28a1b054a1e149ef43079fa21dea145c1cf1106073c4a2808d0c52073c320826d0d020c1c0e38a8b0516272c10883310a4640443d587a50e663c24781877b270e2a6a198c5a31396084480b84fb143606dc81686c31e0d0a2e54584530b46196c55e8313080e2b142df828b169a467454d83311d820f042398ebd00d20f8a203c5272132463c808430789323d7407690bd060e052c76181011b0a10342038c42811b073c3c6808d092a124c5a0408d839e1e3404681c70e3e2cf424d8b1a8e3f126c7888b1b23362d72145c5c9051502369ac8b650b2218a40e7871f011a0fdc1bc8f112382130c86b471f8e3e4d645b285910f1a073c3208f7b0c5227fc26c85ab0a52197c4f287ab0f4a4f5435d93ab16c53dee0e7878d0c5219041368f01028a4d2c86385290cbe1e945038f0921c51c7e9ac8b650b2218a40e7871f1ef602368e393ab0f761ecc399873b0efa1d2c8168a9b011a286a8e3c78d238d3dee38f935916ca16443c68629039e3dec2d58529238e4eac3dd877d0bb20f0c54d51c7839e2b427bdc1cf158927962c88a0713ca471c9d549ff975e2d5c4ff8f7b27551c7e225935916ca16443c683f70c52073c78091c1028a4d2c8638a0704da1a041088091054a1c6c38f91010dce10140b750c78c5209b49d59289218d4d2e5d793ab0f661d2c3bd821113fd02362d7808c96cb073c545478d839e1e34441c49315151e360e7894526b21a041368641039e4dc40e3845326960b145458a1b0b220f24795913f157a2b1431a85a50cb22d94441852315361e34808534ba6b21a041368641039e4dc40e38453151616441e48f2b227e2af456286350b4a19645b2852320221eac3b5877d269615ac2ec5381a59a025c1bf8efea6fb02ac5a953718c52126496080ed217a0c6c7618d231b0a101c20687caa6b3073c565499586e2265258dcf1107c23b6c1e283c91635) (ReplayFast.packedGroup 6 0x201e017880697670d7c21d8437003a0cea5d8c2bf1f5d2e9601e804108912de64be849f130d2c26584893e92df25f4251896e96b3186c96e4b3987ee194c3064b0994ea054458491e710c23ca2584c2cf14e9280618992d093ef0da44ced21907d523d60a88fcf0c36188482748f3883e108c6da476380824842203c10f1f150a2e1458b0911ea23cc8f2899c871b024486c90e685171d8c4fb840717660a2c2508b59133a3c041c681450f8a3c245008407058e2eca3b1c40717660b1c1458b39094e1d8c8558b588ec7101c5d987630f8a3c244fb8f01028a28068738a00871b27dc1fb840717660de4780838d23922e924fbc28b16f2129c234828b089a101c4fb8bb294bb06048b449e787ee0de41c689e6880f267416b873f174a45bc52e81cd23a21ac43598b790c3215fc2e6848116b2051420385b485170a2c55842338b6e08ca3e1c211059216ec2fc428b91ea23cc4ce91e5051612645d8862d161231143e146b784221ada3e1c28b09322ec459c859b0c5a120c34687b30e9626743e18bb28f3f0b1c997428b933a0a2c5d9879f08fa03b498d837f16f22ce45ac84a31402124c048809719d51e7e96088f511e605447798b09028a0a2c5d98f2f22160b1c52e82150f3e11e431086191ca23f543df87cd147e3e3c7b68bb1174a16a498392bf0b4a4682728d02914011e7e0a2837916b216e43cf821114010a2e37b8bb11ca22ce42cd837916b215fc33e86ad0d661cfc30d86190c722e9423d8145133a0b0c16f8fcf14ba0a2c5844e518dee2ec496084791eba11f430c8b791df61ac4356873f16b2173c5d2834314ba0c8c4ce81770bbe01bc0e6849503ba3942662c1651989294e2e683bc8f8723d44798a53161245bc8168a5c8bff1c742ff83e68f6b0d7419f45b58c9216d2306d349090118261f786450c19181e32186aa8c031864356420d8c9608322fdc7b30d1d158e3da82a48723181c2fd86010c121f0a1c5c3910ac60e2a8a8c4e109be1562352c873201e25ea2fcc6a50bf217fc8a845f99eda17e43525025858e476a7b2c647236115ce26b859706e215ca119c2c5205a073481282328b6b16d47b2494b811a252a8d0c1bf0a42468428d46fb8df608927b1c4d71ec52c2e0468b0aa5db023457b504fa5da1ad239cc4d70b2e1ce48274f2785663c9a7f9c63f1fe54e9e1b0833c8b33135c2cc53a38d024ed29d0c8290eda1eac22984852022180c67c532ba65620a29cfc7b910e54e462f793910be14e760468b0c884f18fc2134897811a225a9cdc08d16214e4606e83e2a4c305d49305387811a2b7a1c6c5c906720e340bf83bca707149c3ca5363a6c61a129b8c2c912594d8e3dd87b91fa61dac9cf827d21494d76227934aa6b33e44491534b862621cc86590e4a367149c8d9532ba01e21ca992c09119d92bae0e78aea9e87114c0e345998b323d0a991c33307654c262dc85bb143d27fe1bc89fea60712448a192c70f75289e1638a2684431ccc1b8822126054c062b88220a5a3024466d4f638626165c2428f62a52b0fbc94a52a78c26183c2245295889a103a7b1c3c113291e9616387a496e319fc1368b711ec54a262928996a45b024466e51c9858e3e3a78dc44d1dc91aa62d686a88eef0f1424387771e353e1e24b8f86a38f03741f251bb84221dea622c647188946d62c78686a3430d84101855ca33b17a42c4519b804a00a420c518f859e46ea85ad0b510e545ee046894ea28b18f42c7852923a5444e2c7932523921a32871c92d04a6245a51dc5af0b6228ea5cfc5290a4a2e7a85cc6332171435e77b89e4a18f15142fa422184420e3a862c3c106e2431285cc5c10c9e3f62847c631211d416e9e2901f879227e280ec5cd07653ffe1d98fe186be0cfa7ecc5a10a8a489c82984f90bde3f6433a4fdd86d648b27bdc37926f93c7e2e68efc9e0b11a47724ec18782127480e4e0f94ae0a3a6c1c49f0c8a3ed2633c2d72219318e2128ecc98932d344394c438c761a8a5eac21520c12ed61eb84d296eb04fc03a835f06d20ed25b2c52310512d761b590a6969b1ecc77b8f90965b02ac1bc8ef306662d4a11bc1f9035e08dc0eb409d80ee027258ec4750c452c6e08a810f0ca603ca583c6310d292a7e048859f160d122e228848a83c73dac0fb851a8373078c0dc4a9d89be4f0a529c2dd1e5128fe31693aa9427059498049ff87ae4af2084c05b02112796322936292f718bc88949298c864e72439c62d272d20a63178ffe904f163c59647cb807645ea3d8c52717391e9698490f68f0b0b043c2438986263ecc80b83bf0a460e248d08ffe8517084c0e6828a8f1f4dcc067818e8ef3360c7078d4d02d632b2390d02d0f624f32106c26d041a40b237bc4990dee1a544c4860f0afe1ab237bc5750af23f84356456185ae2c72297c491265d0fce089801501610fc6089801501de02c40c6433185ae3e6a148c57f08f10a3e1b483e2828f0b14997408d828e0234137c493092a2a22046c1cf028e0234441873f07de120c31490bd2106124c320826d0d022a04541826f141502360468147092629f2137c5270ded051e13781470b8214bc19883ef011a18a477e908327561ecc3a5902d1245051e297833107de09bc04686290e7e420c9d587b30e960a3c81688271052051c51f428fa05a29020e5c07120b5051e29786292756)) (q (ReplayFast.packedGroup 6 0x2f1a15ec4e9178502a683f802d185e309405f8c3901722ee46088bc5179e30f45e9915d179a14145d0914f178613a417286170afa161430f84df09c22f2415e8a73131a02a435a8bf7149d41fe05f8c25177e309405f81591775309661280b920fe2f8a8aec3ad09c2138c8b94c3d86d64e1a61dc303064930e60628c38847f033c11f4c3584123eea612c0c7018a30946048c34985f00f48fc4c2b807200dc6154c29825230f2612c0c7185d2fd66148bf518752b1e2708c2522ba2b1c2968abea4234844638515d89c245746124b87970e2ac20a6c14d11894e1e26f84e1270d4e862649334a70f17b482f537d87de105a9a4c1fd04913136638921118b5312e30b861d0c3e18443064bfb8afa137c2bb84e10aa64a4c2f94bf78592015a5d0cba1189521a64348bfb083e10845fb4bfb989a10945fd51258262449299ac13f034d4c1e0b981a6a5bb185c30e922b807a010422251fd86d247da5c3c4df09c22e1a8fcc0e71efd429e2bb86110d293c8e01d8f229f13138427187b4987f3d0c22c4c1183f208f47c4423f847e4832604c07b20cd2fce1278fc704952fa62be857718222fa491585f097d32fa42bb90171f6607f48d04be98c2e18445ae8be8958f149c5634be9981219d23d8c03b007e093a02bc057187e2fcc13e84e109ca2fa45f982c300ae1ec4638857d0b0a137c2708c09048e09847f7855297eb0a1c5fa4fef8c2e137c270861123f219d27e3c4e109ca07e40ed4bff97fe3032791c02d09ca138c04180e90041317e2c7859517391ec602b86170aee184429190170cea1ec2629c26d188f08449934bf397e6311a604c4e109ca07f40ed4bf397e63022616c4991569302650d82d312892ffe5ff8c0897e708a45f981cd26912fce27084e517d3077c61840579882015c6388b5d17d20b8c177805718be2fcc61893a1188d2fce26f84e114b629842928a5497d315f42c282ef05c6091a5d0c4df09c60c6a5cdcba118251ec65cd84df09c20a2c3d88ba8974330242828c1c829b05346384b5d89c213948fe48f1891212545cb414d986214146294149829205347bf43b797d230da02bc4e118824b7433884df076e429c1b5805705e2134a45cd33514f10ede96e86710aee18445d08b5d076e0a5c1338fef270d0ede30b857d0b061874270803d0076010447883b7088a22e47e388ce97434b7402b867109c2139410481db0aee40cc5d08f23260e138401e88f1106e34340e688cf185a2fcc2118c2aa60f4b742a780570afa15dc2f983df10e23cd2791c0570afa15dc96e85f307be1384272820903b616143089057048e0a5c171938680af015c55a4b5d89be13845ae405780ae4df25aec36b1e45015e96e867109c2139410481db0afa161426f85770c220a5c5ae82e905c60bac82b82490d2e313c068836b00ae429a5aec4e109ca08240ed857d0b0a137c123930704c22d729d0c22b18714e1e34b8056a6fb4d2427084e50412076c61881cd14354d262708ac4a60f4b743388c4f05e2310296ec4e109be08242ac807105314b469c38b3ea57f18bc9d04be797ce2f960b2815b17c94a4e10391509fdf15f42bb82ef0be5317e2be85771fdd301662f8bee97cf30145f34c1189c21394132826103b109660f880c504b1301e6088c06986716ac2d78b5697d32fa42068c32984f309c61c822317ad48ae0fe8f88975b137c270806d00d6155a5d0c4e109c64e9a5cdc4e1173614b42928bac9737137c2708b9b174148462eb8c38a3f319dc1b6905ea3cb03bc8fc51c9a43246c61b483e8a3430dac8a84163a342370c0b18caea34305740b48c9ea1a343446a78169191943460b390d09fdb0da47f64e319c6239d41118cee92533f147c089289bbf377c65782231bd1439e0e38ab0a1a305ac65750999c223b6c2598ee8a09f384477084bb1db538b67378e2d04463392764c5752525354e5eb8bef02ca3082659c02d005600bc6a98cb302ca377a729c1a126e5318e25c84b71dad223e2a7855100e921e6307861317490b7e16f90e7110a0164020803b00be21e422e86311102223c43e8c631a5a128c37b889898c70f942619388911f18c41da84c30d2a15d4915487980b6017c23782df21ce2214020803d09320fdc7ae84490af2183c34a42df912a439c4428041007621e416f887d076a130c72990e7110a00ec020887d076a130c020803d1e2222042488c631b650b7e16f888f10f2016402f839307860f9476e804100762236693839f1d912096312914485bf439c442882505be2262412c879104a00ec02090e7110a40ec43e8013007a017c22590d10946220422e92a707ee224c18a8449209e189443986590f761ee4539876d0ed6426432f888d2217148c9d650d18076010481d887d1a5b3b7476783991a59209601d804121ce221481d887d09860b7c44c88251ca7125c77448258b72439c44284c90b36128c44087e508ba4b9444982c3209e189486842df8076010481d887d007e171c7cd91a914e622041918e53039a1f9416f8824a1cf129c02d8041007a017c87383f70892194c23950e7894e436602d805f08d5294e1bc8a52a157016c02f92af08e5413e31d863d1132171c5394fcf99ca374c0af8d7e988716e462145c78b8e19549944fa186be0da41d94f8b9f421ed49be4e518b8646da1ffd2c11de60ffa675c53b2661) (ReplayFast.packedGroup 6 0x217408981cd0b1a215c2d093528b1b019403384e70a4e15646ce8e1704fe3932202c02b10e2193c20244fd8c1e00ac43884059c7a1f82119c21304650e762d1908e865307342da41db8652347c69083951a3901862d185c10be100c62e183d7236d00be0af8dc8805701844368031101600ac0178223199a0afc0ed85bb0a2220ea017c1db005e389415f883b19660b241738e2a806301844368031073a1014748885706262102202c80b057e21040ed820f0b7620ec6b382c90c0a1be2201c2132371088631693ca843f16fc675406180c2076e016882280c33e443e286bb10e6450c407402d80c2125403081db0c5a4ab43dd8733005a0de442088471eea202a016c1db112e16b4030862d255a00b43d98ef700c600248709025058620ec3f08f93034205440c5402d80c21a0c24d862d112e076c95687bb0efa163c2d6802d005e00c44208a010c6613fc29185d9079221420edc86104c200c4016901500c218b4015880b10ae210418986bd2606024410f8cba80c321b41ce885703b600b431882bf059a1e047de884106260884030881c84432104189802b006248b20edc83b080a225c163802d080640a47ea87cd09fa08841ce88dd03b63e3c46c44fd912e40a438e876d10da13f4291933910c113f641488408807101401680090016207c27e881d0c624ce413a852308061d9c414880e80c3126440785d300c200c4033881507d615761e48ebc89fb207c1ce8816880b225c2d685111015100e31784d704da225c1638647005a19fc3a586cb205243dc1f7814516722042200c5a3160d0b661638c5284df0afc7d242218062238480a88f683b714ec99c402d8aba219c31288970c760b6426b867f20821ee4016826f0f320fbc3dd876d0b1a202c0e7859d0016019441d8861109a085c2e282cd04c2091c0ed884109220c4c352932b0442148c88e884684df219c16c855d20821ee43a287bb0eda1894341860b04de469c420402d90ce0b642ae889720821ee43b5867f0c76135c27386250d06429433192f1005a1e64135863710ba291c426402d805a00c420284031aed0b6642b889710ce073c017803105b213fc30a883b26f61f8216ccbe10f721dac44b855d10ce189431d85230cbe113c5f087b90ed615744338625112e18ec291865f08961eec3be840110161674005885d107621342e58535042e0b3432c88610b5a176c8cc8251246e092c3f08f53088205fc16c44018aba202c2ce889710ce189431d867f09b222243e487c70f8a3f4c3b586bb0d1a215c27e873d0cc2197c13c8400911322245f0c55d10ce189440586878b3a1a1a444c89710ce3e3c161806100ca018c03385031e7e2f8429484fd11ba1714130808d048e085c44444fd805e00c4291852909fa16844304be18f721dac3dd8fd3112e15744338f8f0c4a18ec330827d0e792dc63238b708abb21044368be310ce0234189839d00620194033883b059a0afc84f86151f7a15745f08e8e97c721b41ce8856940300ac018880b1402215a5f0c8570a5a21825efccf11d8e0e0c76f49e793ce3c0245ac8b51e26310a5edc4a118852f6625085b923ad2f4e2d08500979f352c655815f1b7d225e44b8f3b10e11dde2c7877691ff02441898cdc912f23fc8418896979b320c6a3815b1a752f2624e92ea978f195c8a5478d9baa1e346c04777893a1dda5e2c63d0a52404247fd06910e1225e44b88fe978716746234bbd8c4e46ca5dcc62f19f12dae19e8448963f42d46b74a4f9e864512342c58f0d090e7631a839c849f00fc01d85870afe093a448c7f109461fb238bc0cf27311ad60fe83610a26155a204c0d106ba0eb4901833c8777175c1ab909a86530ca475c83991d610ca61cf839b1d5d014e194913300a50ede5d08311180903962bb861105e61a5a029cbd701ca014c06080b717b6185c30e861f0c220edc791860c876f03045d08311076d014e1dd80e51a1a3e240298ba10622137c2708c3d08123f1c17a8bf1182e30745cd8c1308462dac4488c068813014c7e38bff0812300c1408c3088133f1c1768bf487770eec5eb40e597ae030c62d840917ae030405b8bdb22ba0ca409f836901ca185c30e844908d5102619480e517ae02dc204915d17c5102617a8c3d06d2185c30e86110cea11248b6432980a63082072cbd7018202dc0618053174213840728329077613247c484c317e22f646058c131832306c61e8c11084a0e1c5cd8b1e8777030c62d432998b6185c30e84c917b20af68ae844881cb185c30e844317ae030405b805317420af407283bb06522fc4263840917f90eee5d084e1182e2f8461b84c7187a30444348c5d0d8a0e1c58f4329818202dc0298ba109be13841948bd91816304c61e8c1108462e6c58f831316d50ca65d084c7081231a2072cbd7016e030c0298c1517f22f7c62a832901ca315a194c5830c3a1c5a15ecbd70186014c7c48c1517f2315462b81a101cb10845d084df12f20c4c4ad40a9826e069a029c053174202fc05c8c39184a2f3c5dc8c3d18222f4c5e2915d179a0c0c28280a9177a0af45df80e50d6a0ca41dd8d148d6b45745e6842517a10af65d0915d179a0c0c7918bbb17a2109491c879a815302fc6128c39179e30f45e980b9177230445e2915d179a141415e803b23ca02a215ecba109be138401782bd11b102a661280bf0152))) (q (q (ReplayFast.packedGroup 6 0x12c435404d8342468c34284d28097013402587df18ce21ba025c04d04de012c075841500a20764217864309b21bf430184168dfb19f44638b0904da18b41f786cb0e861d1c45044178fde105c3f3460383b2180c20b87d10ad221dc812826d27511a161e9881e8c071f542b4889d10fe18b424882c70d090766319845d0ca619cc33b854b0a9a0a5c0ec80410c062fd20ecc65308ba4a441fd91a303b1014644d87d30dfa1dbc02888a88edf1f4c3f581a10ad2133c43d84830f3d1bf63e9826f0c8619f426c802908961174454862d07de43943f587430ad21b2c136887a8c073054857442f8a8a0ec220ac8ad0fae190c33e84d900520094217844b08ba22fc31683ef082a1fcc3a185690d9609b4443442f8fe618b43eb81a10ad2133c269888709060f5c163868511b503ae02580eb10a9013e22e804e81d709bc02680eb0646190c7be87c7094624a43a683ef0dea0a1421744ef85962f82075c84b08ba213422e80518ca618cc33b86730a960a5c14a8075182a00a45d08023004a134c06b8c8d01d64282026c26f09de2324028804d11f915a61678caa80a346f43fe404d89da23e42b4862d094e013402888a30b36124483d919b0f761ecc22c87331dee1d446ad8fc50eae12922b4c7450f7221cc45144ef84de13b447c88a3082f18b43a38745273d013e32991c2809720fc13786fd0f5a165c277876f0e6a1d243b387710c56129c011802909220e3c1c58d5b0ad2012c0268051009e00a4012919b082e116430187550e82000c1e885250a0d1eb6315859709de1dbc3a4874780520094248937c8dfb13b443546e58896133a276c8650c62126485e8401160e1a642c582bf101220fc013883904223c1c37e872d10aa217c01380290a4a13b2137c0271cba23ac13788d10932227c85e88d70d7a2062137c489113e1fdc477826f11d21b94457863b094e397447580290046009c75b87470e921db439987ad12f60e2c80888d7077e0f2429186350b4a3c6447192311ca11b96011802907822f6c7ad838a84df20ac372826e905739744758023004e00a43b6873307160efc1e483c111c622bc2d185c30bde15144bd88d684df008c0138029004a05c40b7814510322a7c3a2826f1e0e1c0439a838b09761042137ce5d11d608441078a7304de20aa3fbceb111d2193c8a387f69d63397447586f711a2227c2468eb11d6f00a40128f4308213ac672e88eb0dee2344246802700521d1454f88189d5f0f241c54e8fa01e13ba6adc0230052356a72ec89f0b36008c01380290c5a125434687bb0e661bfc1c78571044e2062277c027005218ac2774e179ef20e3a6dfc1dd03be01cc00f833c801300247f6414980120522447c009111d1d8e00487629b77002496943ff80120ffa6cec0091e4d352e00490b8965b00245964d2180123f622fbc0090bed2dd60048b749a3f00248c44d1d801242fa15dc0090575341e0048ef299f300249614ceb801246fa659c00925dd32ae0048f2898ff00249624c5d80123ff262bc0091fe13156004927498a700247f54c4780124a8261dc009242930e600491e0986f00247994c3180124772617c00923b122c600488b0984b00247c14c1d8012458a60cc009210d305600490a8982700247e64c0b80124012603c009201130160048ff48f2300243c847a980121ea2601c0091fcd0dee004837a97ff00247c24bfd80123dfa5fcc0091ddd2fde0048f4e97eb00247a340218012008203ac00900e92f860e68be097e333341118e24944f0b2c5134be38b2a189c9b190dc97c316d47c089e496bb117426541178c3a1864309811696b3066c81c4b3987fa0fdc1a14a3b8b72191424e86a31e263b02500c00906d23f5a1e6c591079910161aa8404902f04fc40b42d98b3a0b624f9c62116b115962b29300800f00dc00348718c5621c247bc131260d23d6314910691c31894889420d858a083246ec3471875019e1af80668e2f08f438b48d987f24be2465c5ad1475027605b809c912f05d48f643898c5e0e2235fc62f258d137631784dc8353190c35f40078352001a444c63d227d21c633e90fc90db00241b682071fe9219e0f888ca90c3046c0718425000a3d22202c4af080921760ff82f690af2d3483d4851890a0c4c75b484d808200f41fb86530889211e020803d07ee4a0a420c0410076382468383991c0920ee7a18ab1089a25fa411c53f1b75207e0048f34903b00247ee48179f3a11c232ec65d19d120562f585a6800b1b54395809f000a0c92408c13316ba063458d44558072115422689f2901f1a4c778480b80da01ac2ad47e180121864339926b0412436a3c0c025004631fa352c00926d2462a330cd6b02ca3332302c0d122c917f6004861b0c422e9497c80208bb70b244cd45cb8242041a20cc3c907862b8a208c4190bfa1042123c217048d16ee00480751fd6081c33a458d801203747998feb0ce914f62e592d703ee4bca27ec5a10a8a4a5a202c127084230fc803879a83b3002401e900c80cf10dc21d801d067d019629e85ee80c744cc97b82fa805b3c24816402b841e359c361902c80170b7447a4009801200ac43891470fc100260048861005a208c01588710016019403386550c9e076442e88670ab63972004c06500c600ac43884050532219c016800b03ae208c00484fd011a20ec1688fdf24e6) (ReplayFast.packedGroup 6 0x191c14440e1835a140205ac6510a6e078a04dc9e11e7626b2003c6310dfa47542d1883d0a6602d41ce800701c226e45418a7f151640a4785809a81c3193c81f82e30ced026e42186070942127c53d8a7d01c23bd2003c5330136001c41e840109060844136829f0d7e1c7204dc39d0a6620f48ea85a30dfa20344e189bf0c960dcc14682e305de0384106903f137626a44e58371078212842e2933921be026c1d24373816a1bf44e1864b073a26fc003883d0c6219e433b85230c9e194c4e589bd0b66127c35583750f91038639282ef1f4e207a05ac0b5000e148c41e8533071215c41c48533042202d42918373107a1bf453d8a830b2e1c747ea8fd30f9a1e9c53e845d01c229fc54584a10c0d165e299883d04da0a7a2b8c2110896100424186bf17721c749c24389816a148c2d18401000e0dcc26b8533090626e44dd859710520e243b393a3135113ae6fd8d7102ca334a1edc28f12ea262c24e8982851f22ec250849f12d102d605a800709ce09940e291d525ee0b94179883d26b644ec2758e2a82e3130c14740b58dfa47542d18401107a001c05a906b0ca617d42618a5710c902d6273935b2276196c24181710ba60a548ad82f105c60bbc0e290170bea43cc95284c310ca02d4068886b07b613ae2b884eb1bfa13a46fb45719ae613a46b644eb89d613a40b28cce89d7059466a43db806e38a46ee8d511c3a389c685835303e6048c116909a86e7170c2d183730be2099434283db0e4a180c1b991d50b86168c2f882e505e64e3489d8007107a139c189935b199e35b40b28df686e7168c392844b000e14cc41e84010906148c2a88373077e0f6c30185970c5e20a41898bb90ece13ac305874b0ae20a7a301c00709ae14cc4dc8843042201d42318a7d01c218bc1f78b7115150dd63b6882886e7168c8ea85c3271a44ec41e85f305e60b947b44275803a007c13a431d83124c4c05840fb80e601bc2354007800e151418e84fc800f001c55e80e18802126431891d50c9e40fc2e091a91df60b8c17286771c1e180a003c6fd156e14cc4e085a3000e1c74814400793822a042cf809110b616cc26c82110d02196c37f8fd327aa1e0c7838d6715220dcc1ba825103d6170c3928fa70be24e3440f888f0a46046439e91ff000e1bcc07080fb0e2604041498c808a6714cc2a287c123aa0afc53847c18a66148c8ea82bf0dfa29cc41e886d14f21f04534486da3aa0afc3278e3d12611f0641487c10ecd14ce2d1901723aa0afc37e8a73063a215429948658bea17c42e1828e863b168c318831d1e32100424c902b038a01cc035806f052a30c4235865320d514ce2d18631063a3c6480b883d0cb6475437e8401090605c415f85d310ca4bdc17782f305ca3cf471d8e191bc6393465a8e4903ea02fc09484e906a6222c2994865863a100424c85a3202e20f432d91d50dfa120c0b885d30bea17c42e1886507c601ac03480b501a2036c0ee810310d60b8c83592410cf121ae70c8de31c9a39246ab8d0f03de13a41a98123006614ca432c07100e60da408181dd0cf20b8c7258e49081a355a18ec4010932168c8ea88651ed64d6c18e867906c60bbc2fa486590ca0bbc7ed8679003e4aca432c5f50be20d8c2e1831507c6007c03581bc90ab0734504483d90ca0b1c161903f23aa0afc37e883d0fae21544984865858640fc8ea82bf0b461bf4432854f0fae17141308fb321be00ec068888f103e0bf40cc894490cb0b0c81f91d5057e168c80b87d690bf0b144da48558b8a4ce4130854f1072028c40f82fc909f0fdc61784809097170c024483f8c8e09b48a9483983320674447482b998a358a410c62d1889206e0d281a31036223c23284c90bed206e0d281a31862223c1ee91de90330f7c1ee881f0cf217b417e41b3836616223bac21305920a8a20ec63f0eea1dac88a8507083a197a2dbc5b726f11cd639a82f69027204c15f8fb715963ef430a918f1289204e7db881317622ad2409c813090a0f2425385d3057e3cdc7db89cb157a0244189862f07161cc43968745262a066c94a8acf158a2aa4318865113ce3c541f08ebc90273edc545480981220f243fecccd0fef4a9474c47f380e243aa3f7cdb10706324a3f5cc8d070635fa3f3c14523751f7e2c883c9269d1f5e45c82c70fab0b2c50444598046030436441218242116480385ca8fa7128445a47d189b20c8c47347cf8af215fc03f92328f5b137c3198622877707cc1dd479f859244aa3b8c217059a092a3b7c6510a6e18cc33a474f86ba0eb493b474784be207c39ac63120d619dc43682f88dfb47542d186fc8e030afc53a46fd8ca214ec7ac82ef20d5181e2d986068d0b170c2d185ee8c8716fc2d185888c07168c2f944ed9e2e48a2266c36b07d512ee04887330dfe44841c54227833a066403a419f812e026400a911e82e3012c0b8886b033e089c2ce8808844f089c42a87cf10be352c2a285a110de405c4108b4d0d1d089e2e98227107d10462c791351b05089e01180270052166c34787bb0e661bfc1c78571044e204c266881a82e30afc41c8023004e00a4012883f1012213c54f82110e8a3c1c20887010dce1cd40b884bb0715133601180291d5d105e06b83e4882b01f40ab426f839613320cfc5951d1e43720cdc62f231903ae0cd819f00e901462d9832309461d3a025c26f09da)) (q (ReplayFast.packedGroup 6 0x20440c340e18ca6018c15f863109be169427c918b04ea4b3c18a80e08147194c03182bf0c6226dc34080a3137e406422e89b90a4619dc13682e3120247444e582c70c8e42444e08f1509ae18bc18988291ada3a8c6e387668147066c4e080a3139646f448440a380c60afc4db8007138a16b405184031351028e00389c50b4a194c27c84a70a7a26e41e4890905a6028c98c91491db9028e1f083eb22ea1744051419b800e18c44dc84e70ca63c544e283c90626129c75e83e113ce270c292819b23261f7a031c6311e6e11544e089b90626018c3298f151d21018e3188699093211544dc8f3713820c4c3178007138a26fc0318483137a11341f7929517721d0c32685251dee270c7b7873f13951156266800708aa29a45428507256e2a2a283c5611265115622a80911e6e0c4c66692cd272a3a42266c00705362c2431886970d3212642838251099a094c28c8a10899b0b3426682f68a3320242838063000e2a141298a0b059a3a2a283c0630a0e3a2c16789328a0f204c22a86310d321a5c2c580070a0e024414d848306262c242d683c90f260e2a283c4550c621a6424c80630d2e15e42ba8f37000e214c55783130122141c398872d1052066c2918aad0ca20aec78a906b259a333c1748cba8a0f024442984831eea0e2c54783bf05760ecc02492cd06b632ec11f8cce899b15ec2ba82cd1f4a415c17d84f524c2029c7b38f9d103d115679b800715723cdc266845489d304a4433445588aa2a02266c6310d32126479b8a8107922aaa22ac0910ff90e5e1e48396838b07148cf82950cf10e5e4fc86a88713060c0ba82fa86cf15e42ba803b00820ef21a6c62f15790c0e4158dee84531bc476e421b94920f0c51b42198d861dea050c2c714e9026e6658d6902ca37ca031c6310d32126410d809b0d0a0b0c03180071c4a3334750802703de08648ba83e10d7e0da41ae8363068a0e4c11486791d363a5474882f5007237d405f812b069a015436987230142483c68c823d1c8d086610d8ea1058618c40318ccd0d0a389410c809b0d2e15d43578f37000e3a641b38e9126b619cc1818651155e180c29285d5138214445c54367870613a41638b2e860718c434b86990cf20bd4407421b84320a6c04d86310d2e15d416186af1e6e001c103821b22ea155c32893290e8e301c39a91671de20dd210dc21901361a14161863100c61a5c2ba86af1e6e001c1a281e306da0dac1b0836704520e2410d86530cce39ec7128e99199a3a4474a8e9b03da030c1c18039060604b43638a7f0e521b4c22a844d013a0e5c30542b99afe3af42068ed684370b0c04d836706d60db402f873505ea0b0c0318ef11d323334748838314fd086604d82c30c621a5c2bd8579057214642668219056a186c31082730e8e141c1b08367061e086a283c2190ce640f410dc21b0041133604d82c30572097c12d86310d2e14643428063000e1bcc14b881f0a0e133450083631c4a333431886730ca229cc79b85b31d223a84274809115b116ce4e089d50a4a3a82283ce9901360b0c15c825f0c621a5c28c86f3103e15d42bc80070f063e8400386310d2e15d416186af0136094437982b904be146440f86fd05ea162c79b86990ce629e431c865114e616cc3928739063e29d429287890a0d1ce631886970aea15e41d94725901e2bea37ec6310d2e15e42ba836107651bce04d82c30572097c12d86310d2e14642bc8f37000e0be439a86510de619e482f84cd1f3a3a6498c87828de7186460283691f3a0d7c7bd86fd0f0636c413f8e7e857318c434b857505861abc3eb86310d2e15ec16182b91026054420041e380da078a35fd1ef22ea078e039826881371a1431886970aea0b0c2bd85790d32001c17b82fb052a0a5c04d91ef098e133439281a707c2017c1b4835d06c61afc339924f061e078c30d81b51a0e120204dc09b05860bec342863100c61a5c2ba86af0af2001c39c87c1034205d437981510e7a1e0c71647c18c621a6424c86310d2e0b0c00385750d5e0bec17b82970f820864409857716360a542bc81a7019a13d40eb86f3107a0b2c8f4483d9cb60a1c6da47c185863ebc0d380cd09ea0a2239cc09b05861a1431886970af6001c15c87390af60b0c15c82fb00c615d435781a10e7a0b0c17d81a10af60ae417b85750af238b43c186f3033a00ec40f83b31f420d843d8d24f09011e0e20c8adb15fd106620c8ad7078a2b4a39ec2c3139a275c4ea83a513a613d405583c91db2273a39cc931013718c434c849901351c4e6e48dd30bae376a04dc2c30c621a5c38984f505ee0bec066910f015605d479b9395000e0f8469480631cca026c6638d6502be373204dc6850586018c6668e9117e20e0c04d47138e263992392d1ef07d51c4e161863100c61a1434b85750d5e2fc41ce46fd80da23dc24046f387720ef48f793c08d7f02ac27a468585863cdc0e2829510b9182e34082c716de2c944f782110e71180e1638b908ae3194c2b84597896612c476b4571a6d619ca299c4b31b6114662bd85750f611006165891a874b0b2c4d5439d858e217a1c4c029004e008c658437586ea2c0c1628a4c86eb0b1c1658a2285130dd4162828886eb24741b9c2c7125d0a26165895683c707745fb86510a82230428c409b8136273440982bf0596243495589ac81370b1c162809a835b) (ReplayFast.packedGroup 6 0xf144ac4729818602f46394725995202dc682471b817e031c05c8c7a8e2304a408e8d328e0300ec06580748dfb14a45c246078c0e14b458a46fb817e02e463b46f3814e037a10dc5d31456086c51745258a5a14944fd46f1806633ea05dc0bb018231ca366d27101611b2e09992228d8708ac1178cf28d7f18cc78c4079873201e436b88dc83d31afc0f481f303ca38fa0f4c6bf1c6607a473046bf83ce07d40f88e348d7b07d499d46af8ec60db4867469994da2aa41648a0e8d0b18d42d292e1212509ce13989f28ccf024448a460785160f241e28b16870f325c5e64385873e21821c1c349072a21821c0c387070633b41c08cdc87070e0c1c28ec2870f3af467283871db5180e696839b072a34922fccbf11cc900be0178cbe8bab30043cc45af8aa60d847aa92d88acf159c365456586c60faa2a6c113030d13de70881611a9d137622e84d288ab18cc69043a590320f741ef87a9103e099417e434d827a036c40e431b842217e2186c74b1dee09b41638f64854b16743e141bfa2063e42004c03b001102260418089049506e606e85ed06d60f92088c4f7037d02d6077811080ff216422f8c3680c704fc2354007800e02d479d806300fe0b5c136893f1236242435f8932835b0fbc0dc419b8036005410e407fa21a02d2031c19b016a193c83580630c6219dc89d8f3b00fe0afc00381ad0ede1534539910d05ca0b9c0ee8efb0ccd06b603182bf00fe29b41f7819b016a193c83585230c6219dc2258a71037229a205ac1ad00c60afc03f819b054a16b405a8a690a2226e205ac063057e01fc05a89bd061a29b205ac0b52122018c15f834d136e024424980b5000e01fc53883130c0624c40d092c106361a64268434d80c60afc03f819b035a0a9432283ef092602d433f830d04da126485e89c109ae18bc26e86cd08961db45b28678861b06b403182bf00fe066c95b82a4816b06b403182bf00fe066c1528631061a124c1a68455137e09b4814821101220c2438e874b1272284439986ff05a63dd46b38f07151e09440db83a50ba23dec0558aab016a437c7e444558792115495b89bc88ab11346c1849f13f10d365368a6f089a360c24f901e861b29a495b89b8854b29e41368a8b0c62272c554864d07de0d3455a8489089a1a0410883c90d7e137450d8945157a16943b784bb158a1c7436182a515360514186434d8d02220c5458091093242f455e834d09ae1af436583a4861b0de47bd8f0d061a3e2a184c2c91f5906e62498bb8835b018c003870100c60afc0039109033601fc31886811596271455182c7042240a41f7871b1faa1f340d68abf0ede446455c84d716e106b61f791010c0e18bc24f88b709322aba0cdc07f00c6001c14682e30612120c2b28681033644341368acb138a2a8c1638647042240a41f7871d0e363f5437f8ffb0f9a12640d68aaf150a113424f8f0709ba1e7c30381b8872f27a48148b7c8337066c2b283090906018c171828d00fe0afc4de845513960b1c24c89bf1372113424f839688ab3cec7ef85d48337018c171910d0aca0844340806306121a4c17882ef05c601fc318826d0d5e1154342834d15522af41f7864d09ae1b343cc871b205a0a944a28a1b028a066c54d85af27aa2a2a22ac6af0aca0c2403182ef05c60a54146807f04222aa4562820d143630b456286810d862a6c22a89448d8712743e88a8a88ab174422a46bf858a3eb2357d2b70ac91aa669e8dbd02ca3262342c6310a6e02d48648f190b9241b20cdc0ab03351596031890105e20bbc171807f057e001c2b28f3b0d5e3f7c87985cd14e6199e4db8a6d14ea282453588550b26083c12985b51bc235543b981650df515960318309090601fc15f80070cce29e45368a750aca1d7c24c8a6f0792113424f84bc8ccf018c15f8a688c07120c04886bd14f229b453a83a50acb3bdc6c1849914dd0e9618987670df21cbc414838b0aca175c96a4309874a018c17186310d2a15d435782bf061229a41638a8a8613199c85e86030612018c15f8685212a29c2342c667217a18c434a86030612018c17185750d5e1a1484a8abc8d334a9466d4685858e0e92333c06312020bc484592cd21a10e96031890105c60bc466892cd21150e761ce83a48c0718c430186948c174b3406f46038af211e213ad05d04ea0cfa299c5331b3117564d489c3041a26da1d2c3a513ad16ce0af815b1a9115860cc81428abb033c03a45199a9e350c0ad8c8c89f3374c1e0c1591afd038613686470e2243da051c0cd019e0bf203fc07f01462a2c8de89328147001c031807f150a0afc28c8a6880ff13e4051865300c6001c31880e11e2a1584189807f01223c049668cdc80ff0c4c25383e10aba129c1f0831317421c0454a80910d0208441e08f6319b221442d480970d2601fa2b0c4f9090a028c03182bf000e2ae4538856120e24adc55e456184221a0455c83c90b3e129c1f08a911eea16bc1b8872f18b21dfa28cd2b7014513e603182bf09f229bc32980630c62146227cc65300c618c427c851988ba19dc17885078932133a27cca7f0926028c27c859304221a0432980070c62038455584d70c5e0c4c5d0918b04d6141c4f38f01155a05149dd918c8a0f29fc547938f0b5e265227cc007155d139e01f81fd00e913366c381591c25115605590a28807240433b419b848a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52621c818e813b0ab40a486228003000468a40938db61b7c36786d50126094c04e486d9d8e21b473548d7845a32d2464d063113d22ee7408db304fe3aaa457cdb51d0609fc756488d892a124c4b2452d944e14b41628b0e8a5b289c53243f18a5a0fc240bcb310315204627184e10b0615f47ff480fa50a065a404d28d0e211f4606890b682c7058c7088ced02b6375a1f8cb33165509360ad871283930db496c8552830b247c4b08233128d01ee89d807a815b1cb476d407d81b613248d8407b8e7e174c03d807d015a3d8490f90f5030a22ba056c07b21ea02b403d824d05ae420487a8773274901f603d813503924a8c0e4807d049b01ec05680d3026a346c08941c980f644348448811101101ee05692f700f501f6268846880f701ec056873f0ba601f40e4912d115d072603d80ad03921f7c83141c987e201ec03e85d311ae1cfc3e883c080fb02b403d83f1049a418c1f884f680f73d84056864f00f61cfc3c9910d058607242e9807d0906235c00382d10c06203a03ed0890afe02b488681c905a211f403e926302ad0fc61f882ed221a072440b82ed0d621864359857f11750fc6056925d0ba6223439f87d1243a072440b84c507e1223605681c9211215fc069813f20c6069c262847c8c07180c4468d2c839302b40e482d722de487c7dc818e90b335ac0b38df48393319c0e4473d817a0324689424d849a035c26843f190aa214c0b087128393068423440ad8392232477d86190ba602b442c8f0e815b1cfc0e483f12106232477d86170b9a1cf43ef80ac9193072446485d321061ce43ef826891931cfc0e485d308d21f7c3e888c911c6216445048e38bbe4cfc26848c9839211a42e9873f0fa2487426288c790ba21540b5885285231ac435986190521149629289c08edb1db435843f1839245bc23487df05ae487c0d09373026a0fc2330c6611be922e63f78dae915f1cf442cc36909862162450c8a110311db6359861b22451bee64981651a6d1bc624d889e868f001c16041db81761bea0e4c64f118e443416888c90ba622e44578c6705da2044174811f0e7e08ec1728007047e3d8446b8793126a1c6c24d84a70eda065c37681db0e361bc41a3809b0786490c1ca8961039239123b6c76d11b70f0c49948c986ca434c9ad92b30c66032a463d10d115e0bb444f48af915e22e479d8f61221a0b5c05988c705a21cfc3c988c91269235e26183e09193001c24d84c31192228433888d185820bfa464c6030ed9231e457889e9183048c08e8d36915f443445c90890afa15d47b0864f02ee04fc90b88c106da19ac03180f7098a0b4417381a52582055c60e8017259e070445748c1917242242bf910d0c9e0bac33a861302ee44dc45dc4c508f122e645d88b9098a0e1c00388c08f831f040ad81591901230688682d1058122fe6eb8d8502be33b245dc85111734224404c57f08f90d1e7498809068e3a3245bc2050f8522d66d88e55050239fa457c3810bf2243210dc4190426086a456c853103222a60b38854914733c470a81651b11228642e816510a9227e8689364913b059465f489b84e20082445d28d05f9221e40c885d02d2214a441c07d055a055a43fce0b10f733940b28d7e90ef37b46cc82811bc921b62eb8ebc89ef21b427b8d8502ba350a41ec2e3070d0f0640c87130782056441e40bb818a02ea3dbc4f70f6e3a72436c4f702b2059c6eb44f789ee370a28cc51910da40d2437c15f199921b628c815902ca327a435cdb71b42175c6d848679cbe09fc7334865850e0a0473e48619b5a367c13e8da490bf0b5413445bb81aa16ea42eccbf19e2175c672447180be016c238485b8f860bf242ac8551ab921663f9847090ab36242eb8d7e90a73b6c73985d71dd52146003849a9087033c2dd483d9aba175c6c444f989f2382a415c8291bd10f0638983c1103120a66ae81591b9120667a28de88f6f059c0ae8d3a815b1edc056857900323ffa408c1812045203e4b98969265e2522394c7290f8516162c28bf29013345c74b8e931b520e146b247678c4a42ea396c72d0ece0f0c4b546f1806a1bc23fec36525e91ce603987388fbf01b4034846e8fa30db42ad873980de11ba397c72f0e72386c0f78e608f87050414c47c1992a059469c472980e645da260c7290dfa163c260868e8f532f9c5e08be5177605645df455d840e15723cfc06b21191c463888cc902ce05a46414711994a284c6a3452d8a5a14a4594411f8e22047a3c9c35f06811e26911818e8f0716b4619477f9b4639e41438e388ee704d4911476d9c1234141cf8e028e8f163c2c989de8e532e7c5d58b98804700940148023190d1c9639287468de300e4378411f8e5234c408f8d448ecf1cb44ae41e983c207740f4475f867e4072397c7390e5d1c9606287248e8f1c9406480c119511cf61da835f0e791b36366898f0a522632366c52d2511032e271902e80f7032c03d86cd22b11d0e2ad855304064d5239ec5cd07720ed41bb833e8e23048c388473983e607ac0f887311c411cd60de801f03564582397c72f0e6307848fa81e88e5f07b40fa8e1e8b2f00fc0fc80748453165c11440c3818602dc69346078ba6181c37ec6fd15611ca609281230236364a2aec03b0ab91c9639280bf018e32f2392cca10186379a37dc6fb1a0602dc650471b8e361ca4392472d8792) (ReplayFast.packedGroup 6 0x235e2bd824891a7295451281cf14a1121624284530fa512d625a904e895312a445648bb911e19ca456ce111dc212c477444b783e61b2225acc631c1a12d470544a98952384c25b8ee4895312a42568e0c90f72694046895690cb023448e48638af215fc2f94843970e2a72407ca67058a2c42397d12d012e4a9404083b88e5b361c67781651c251bc66ec8cef02be361a12cc259018a203a361cb95039e2bfa116c6f11a9a32b40af8dc0845708b4361822b045e31d2361c8d718f108b6361815f045a08ac1178cfe845b34041168dc48d871b0c6ab822d19e91bf651a82c515bd1bc63788d4102b6322a378c16502b23272357c2cf03151a962be857717f617ba282cecf1dda141472d46318b8a4d9a311c5c30779181e1b683690be907460e882488b0b2ebc8c88ba2815b001c05645338b0622c477f40ad815a187c30882c10ca6211c35293dc890f00ec02083b4815b02b4243846308c2211c601426387ce0a7c108890684bb0974131807489732c047978a4a890f001c056849b090e0d1c231866b0ce2001c24d86532716462c58d82a905fa49a445d4487a47e3d721b7c495228643744e042bd97864c9c12dc595138108e600b8b8e815b01dc0568346839344cc67640ad927e0b3c4318cea8127121c18687b280ef024c03b85d305de0bcc1728fef015a137c27085d318422a7462d86fd096631ba056c5d31fde0da430b861d08e604d405682bd0b09028e37d8d9880ef01dc05181c90126174c00380ad1e221a4c2e88379047201220a4c8f91ac101de04982f3227611f40518007243201dc04985d3225a1c5c89d82e505e60bbc0e490e710fe12e481b8e131bca4a74432853280ef44ec04982f303924bdc03b872d10fd01de1fb809305e6072497b871b01461a442e98007015a096c89d921905ca106c0c7900b02924b9409a862300ea4aa49b6836f0d5e180c43f860700ed149601d884288fb11f444f451b8a362daa255c4b910f511f694684f68147406c05140ad83c62cec23940a381260b9417982ef25ee02b405184ab1f86416424d847c89571bc409d8b3101fa062a056c09305e60724292849b0956499c056452581260b94179818d25ee126c39744c19bda37fc13f8d98897312cc6c3816519dd12ae84c84ab1c1612b476e44ab895612e470943738b1e49b48ca424d8c6211ca0e4c5d301260da48ba41c38b5a16ac4cd409f86e60b2c48e4093849a024c2e981c9189a0da446984df09c2139400381c318e2309c29240938126093430b81c9189a0da489d85d311a6484426f84e10c22120c2258c7117ae22b4260809f184122b60b28bee8393174c12692b10c2215dc27081c911be185c30f8007115a1a9416048ad8ba6093495886110aee138445681c891971ad436a46d78af23bfa35ad04b045608bc688450186921b5a22ccd7519ae057c6e8402f805e3572126c093049a11641b685d325524c3c03781350ab6196424d86b50d221a4c465850091fb3bfc78080b186fe02c22fec3ab036617f247cc165198523be70080791c0d232e866918a915b001c9ee4459849a11641b485d31339219e3e78efe88b3093490c88ad110e217422c8b3110aa22840b988be88b3024c43580350836217410d923d05e20d1417382ad2276215408d879b0dbe1b6422c917f10cd22b61269219115a221e8318886917f057c389421b84362172456c85d24324cd410dc21b23e2228236bc79b000a1b7a04fc2f10ce901de6788ed11d8e34bc46e80770dae027a454ccdd02ca35da44ecd7b02ca3382443c0951107020477f4853913a3572126c8510125086e12688188127174c04988cb189a2eb48538c691f82418c8f89269113d024e049821b10a60db491d485390a6024c441921920c5220e10d8093255204ec27b48538436024c954813b113d1e1e0699334862f1e1c17e421b8126086c90c9335062e220c049881910a6221c09d88a8910f20644299219251e22a2441c3170126486410d9335110d0c5e04985d31e224722049c093115a19ac231821b1635024e44188ad0ce20bf433580071196118c32984610436106c93481a701a6033489d88bf07ee0c5c1c088ef19da39cc0498d2a915b232c4298883000e49a417e8901115923be6c2879b1b65220e17388cb0ca6086c1fb913b115a19ac27b8883113d18f631e8bbc91d72cb478048d984da29e21b9c2c506e516162be85848c871384321437786ee23622c6c3690b1923a631793028c5318a452743bb81920eea473c6591a39238e15582fc8bb7176c53948838c4603dc4414317862e4acc888925e8437086c4718f4d01d9238e10d82f10436050447192a908e60da445648e39196086c33888ac9197174c78883e0904f0e4c276421b843603b2398c20303691ad68699231089110661b2924a86df424c7b5836521f2433210dd1bd23e2174c1fb8f111eba4e2c960857906de0f84398906324ba01b490c8653160e0bf4161818105a6112419e876f0436214c35a86da8437209c46588f10ba60f8445686b5116a106410d91568e633c447ae857907ee47c439888e30d2a1cbc3078173027e3d2c22448e38ba60f8444f813f24ae4aa442947319eba15e49c58b0705811cbe8f8889e89db33b46c28d2b09da36ca36dce811b660a0472c44ed89da1e6a36ace691b4209fc73146cf81a246c2156c7310e5d)) (q (ReplayFast.packedGroup 6 0x3bdc28590e5083e1aaa188c31106264054572452f90fa16fc3288455139e2b9428fc20f11d110769848ad515a6287432284a305961aac3e286bb22862732164c78505910e460468b3e8687310c38191288593147c1648a450c5a28b424b82d9135d0b2628f82c916920d0c59242c984260b2420e852f0b36125c1b8830907224cf42ff452f8c5a125416c89d8883b2c4c136862d092a107228fc30f0a3e02840468a648a3f0c3c0d080a1106e28d4136852f0c5a12542cd82c30d1a0e943dc8c3920721bd42328a5b0a7617da1a1c62d06850e8e03a8c0310450d0e1628308861f0b149f1430b859200b64f2802d0f890c2624b8a90801307540048c6703423bf416b9147061215fc2e786190fbe28ac240430983423bf416b914709a615fc2e78619011f12040a79281031e072c911400980120c240478b7709b22e0c5be878316922be451f87bb164a4f544f7408f8612023c57b8b470b7214444f6408f811e0c261858ad103aa002418583091752192426c830f16190a161f783230c921eec3dc8fd30e9a1bd43d385b5050a148c842842a86130c242c784950c5a1a343dd873315da0e8c56f434184da1bd2184c341153e163c0d083090c9a09b43168495147e104c3dd856f0ada31b460f8c51166e1ccc2b1839526390d0654f8b56861f09b4209430b80120d0418581d516b60c3c5d3430b868200240ea8a770686128c18583431efa1f1478484a3058e40b475682d314b10d0e3c1851113c50d060ea8009014229cc535830f89460c2e19181a11d9e0c263c9834306160d0459c830f09a5028616393e280130754050800915f224bc0048b8315f22df424a91950f661d2c8168a4505a6147a004c08f15ee2dec0e78b7f058e00241848a4287fb150c504430986122c8a004c2d300110c26136830913d9023e047882115e5023e1fe85b30c5a125495687bb0e66023c56a45b3858e08821fec82115c1028605081d4874712541d141b995d62d7a050c1b915a206e453c80a105864f8a0dcc0a105a606e41fe8a768a6f40b44d944db94722d3c1f7821309ae18bc5b843fd84da19148a98a1883730b4c16181b9261219147b687c50d760ff48a189d487fb0b0c11041b984da0ff2050c0a10372237c53b81cf159906e60dc8a79014206e40468ace837320843168a6b129a3df2004c00903424b94328888509a606e4480866d0d960344896881f0b660d740a790cf2501002632884e121824c7c4ca81a108ce136c29282fd052a48d4004870111422b2228fc65103421384972853709a626540dc86cb0cda034440f835d219e147c94c937283730bf40dc8678932b06842698651218219dc1f280d10d9514de0d08537110b19bc39ac2c105f114de89d846508ce068426d852505fa0a5491a87010012228456544dba30a063a050c3ef014229dc54c8ad109460b1c75640a18c9a136c442864d0a6e028446c873516090286316864d0b72128c8eb8ead0b1e028229bc62d0cfa19341368c450a6e46d43dc9117157914de29b8b9c910b18b4535826d188a2d4439ac49510e114de26b841289b7194431990c90a6e4bcc3b790c104021cd220ec59b264d09e6990827908390fd626d83f50f3107560ea8c6721cd1a260a886888eeb0b243ba46f98c3619da344c2cf057e0adc30a8fbc83ab0754304c2cf02a2283a1ffce9b1b56108474f41d5932a07521fec4951e610756537860916062bbc4428b010d12439c24a90ef0f663bdc7be8ae301560de47bd931907aa285424d86130c4218641fe83ff137e41740ea91608d1318245818aef0c8a2c04511862d092a1a243d98ef706ea4dda304ca6f155a2d9c5cb90e7058e09b418686090df218bc5c484fd036e27c41088f07164d2ab64108b6914de09b432690e711e20fbc997887106ea2e2c555c5c504c2489a538c6c3156129be55a8a71104229ba538cb93160216b45384a9f8c9a09b426c84138cfa18b41f784129497341c78647c18f82292a548c3911f0d2a3e326925094ff35ac6fa81591b9d29c628889f094a304740cb4a4f8cd20bf2354cc1b17da05945e845b38d5216cc6538159190929367028d7902ca337a266c4cd1bb122c630e86171161292e6a28ca302be36e2524cce31afa05947044775a6ee3c2c3ba4a3b8936232251bc8531bd1216642c8e9c9033126c3db44b989722e5a150c68f0f663bdc3a582a11606476c57f47138e2620640ad885c8f131e240c6430385820c0a517d2e519560b02365c18d0d96063a515c77326e522c630f88b10c19286e2e1848714263e842fb4a138af215fc2f74a119cf2369c1408e42941f479c6dd4a098c26186433a49fb9b5a39f41408e4e917f215445f885c845708ac65c49f98af215fc97d49df8842107c6cb49d388a62d124cece0d133a37524e2c361240e139a4e1c07100d20fa24d4c453089a2a92432c865125508a64e182291351270e1148e0c8a9315242a38074937f188c29d905c936b0d8c97a49ad9b8612c46ec49ab87664a7c1da49a99c2612bc705499d82b633a24cdc5c304c2099c85b8048932b001c87344239dc236cc2118ecc92f74e74145495d9342252e1638950925f02345c04929929625fa48fc217059a3f92483ca89154e28ec54c430f86c60d74187425b8b3a096a47cc5ed05fd237e9cd8bb68d4f4dc44aa42158c4a1a9a0e8c21503a1) (ReplayFast.packedGroup 6 0x33a46ea8d812266056470640a182de08940504069a59a44cc03440a18142001c0b784a7140605140a880ab054e0a942d68747137a2a9c536869906350a964f48a4116f60a9457942a7854e2b2424782c8854f360c3e486ff054e272454491af14310a9e2478410815702ac16982a71ef50b26322841114ea1dd450b40a182de08940508aa8844b001c30482c1044a170c0038379094e280c16483d51f42212c0ba8ef08593129c1bc830b000e280c24d8a151a460b2438840a181423dec0b784a701560b4c153d31906ba0c3a050c609000e028443a816f094e280c96682c1060e126c50a8d23054e01b403981e30a96184c30c871107122dd433940a182de129c0038a030b9202843289329060d0c3e3f9927b0f110c2e01d80410c450c1e0b784a70912126c6918a15059222b452b88c88593184c0ce80630fc10a9e25388f111b20a9c56887b918be1a3a153cad10dea2b12151c09701324a9497b938d0032005c036806b0bea16fc967855884eb418c94387df09a5019e39785c9226644b495292cd00ce134a112c5c30e5d08662d085f2841b49f433c41b7812a19820b7c609001105b689391291f1a2772034c097013244b400a80690a9904ce69190630cc1038644f91f102c502962c98253041e0892023c211042626c2015c1cf13b900260ea8009093206848458d23259a227a004c02b14ee002478f8046809737d4666815b1b9d011e00481d5008e02ac0d082d30d961cd2023c02b008e237c41f81b6808f07540d0802b03aa0024052816f07ae0efc32d8047009604cc2678483041a19e493585231e1a05140b68a67148620cc5198a5f14b237e482690f70b221c747ea8fd30efa1f343ca85dd0d560c8421280e1136613a41c6416d828a084c151871d0dfe3f4c382816d174d0836146804d106a0834476416f858e203a099c4c32636119c07e928705821c42033c3b500ce0622052c1d5034200240ea80a5052a04cc10388d0826701ac14a8b5914123c3483180fd05821982052c1d50012134c2328487008e302c9658133014905b659a91af13f904ce334866f04e902960ea8009008e134c2438c0b25963f8400e920105820bfc97b86608143172419785412661011e2e486512652011c1ec83d3103e028433c926b0a863c3403a8d230ac20604160830a814317243289329098630ec1fe8f0e808f0de40d085c90ca24ca41dc84d3076602946058465066a207c2a18a092426074c525402b80123c7c0238a79008e00240ea802b07ae068426992e7090627fc0189319014a0d7c050846f07220504497859b0266189434687bb0dfe4f8c161839d0d6e1c1a099c52d27c5011e00481d5005620842e183d70342134c39789ff006202941af80a108de011c09d9319014a028431682a707ae068426985c308324b9c241844b0a32060c7b48a2722521ee43d9876b1dee198c7c8827f1172287208cc6250cbd02861eb81a109a6121c5ac888f143500ae00481d5014200ac5868b7d03424f8c16182c514c202ac38486cb167a28140a28ea904a20862015c0a103aa00240158af915be0fbc24a862d0c9a06842c7868d0f761ee43de87330e9a1b9c08c80ab05a61c240c789d7028a0414048816f1ef64c6418f83bf02da10aa08cc62d0b1e125434687bb0dfe2b7c51491af13ad00ae0158495232a1ecc3a5902d148a1c243f389ee805700ac38481450266046210cc2110432359a099c4970c9a09b47c687b30e961dec2b784128233278424a919504220c1a015c119092e193413681a10b1e015c8ca87b90f661d2c816862d07de4f8c04686f5005621c4161852d14b6051452a8651031618cc3b78133230904661878a34814300240ea81191612068405082c70592290405582d30d962c8417e89e9072e09441088a3c859309b4109862d092a4c9c2cd8b2082db10341c54119904207540d0800907260b24323862d092a088495682c305961eec3d987bd14421ccc3be8ef70dce1c249d78fb515aa27440a29223094a02440b681190eae0f349dc42c98c5a0b22185c5c90ca24ca40d082f905f6013414b866f0d96119429242c98c8a06842d6858f236a4dd43dd82c30efa1f5405593190d960efc22382fc854f18ec3228af48057104c2b78562801300241988009005607520dcc1cf168900ae3c2802a83530c4c2b9874911e900b61918426805706a40168a6716c62c445a0880f04da00ac38e83e680570dc43408213140e167c0158599262e09442c2402d835229dc01681b9054e4bb45bf42a7861606de0e78a62805b142c161802d168e290c591837104da084c1f3871d0dfe0a9c5b684fd225e27b2016c50b058600b441881b713ca1f243e28f09268a4f5429b41b79472084c26d902d09fa1c744f181b7227100b658c802d146506a63c282c914f206a45108c4915a906a60d483110b36125c20e862d09460d0c346852d21ae1eca20ecae9143e189442b43118c8a2b745698a1d059613bc312844f092a128c53987a31dd2085477285bf0cbe130c2c58f20835310742cd850b05860c445708a2106e2115453981cd0352083c4e84455910216fc328845513a2147c57843118a160b0c18889e50f8a1aec8a189b68a17068497283a518722d642328c030bee48d43834311a612287c165852f14e60734188850b2286273a285c6450f761ee43d98fd30e8a))) (q (q (ReplayFast.packedGroup 6 0x99c1ea91f1068a05d451d434583be063c1ea841905e6021494691f1033201a41fb84490ca63a7c68c8dab1ad6333474a8473016e0d141c2441983be0bf403482f708320f5438381990c0e11ca118c6b51cd238dc1188d1287ab077c04280690882348c2b083d50342495c24d842d05e63a72216c069208a02140ef8d230ac211041ea81a1033a05d4918849b24ba495c197841b085a247c231915f17a6145c2fa835d104e0f8a231c08500d211040ef8d230ac20f540d0849b24ae1b6a216c1df060d0f5602082fd04c21e3c1968c0283bf0f540ef842d05ca3eba216c1df07aa02140c0817700d2168c81984990a0e4e2426889890c0e117c953887907be0e8c47241df80d202140c083d51a460b4c0bb842d03be0b94404823b046e11dc32141df97d2168c17f831d03be06bc0d884552712262478892a7240a48fa22ac5a30d2211dc523858903ba170c039806b07c510b60428d2302ee10b4172844da51a1982216c069010a06041ea8d23000e168c0bb82ff21ce10b402084470296053c29992310e5a21dc44f86fb010e12c43488477054e486419385fd02e10a9e72b8281054d111e8319287243208a2216c06907aa001c873808502ee06042d1818308824a9c30384730d2a11dc3119209010d0f561ea8085251a0b940bb842d0cc11116423830a885b348c04243d5810a0b3c0bb88d0830f02b4822408790ee1a2c25988b4810b01a4042826104ce23f404340b182b64272043c08525ee021c17682f304ce098403480ab166202c2043c08525ee0f541728087030d0f561c38b31031102160348085034206741ea40799cda344c73580791b91109e19786070499077e0ef81d6883b15ec81344198342194c056926b088a19e402088388827170c76485f287ab3bfc780886327a648fa1c8c4cf0952439a042c069010a03b218ec5f30bea16fc9e742a39a6a05646c74085810a44ec034839107a9021617e82d305fe01a41f385a3000e1a442098b5509a60a8c1ef8085010f2cc428c40858312110418e8409010e0212209c3e700d2104c59893810a31104e0c484410e9e0ff2042c0850c850ff600383f58452439a1f3c2fd05fe0b3c16043d590c63bfa0efc82303bd0e461c88518879b0d2c1a88eb287971dfc13f827d1b350f1e3298214878b14cc5ea88ea87730fdc22084430cb21e820c8cb312276460c856844081633c0477f80b103210e5e77f853313f10e464419064871b1104221865906790e2e5988386854312e44fa82a086a72cc46918188866b0eac2c4432f8c1e184c221419581a205fc0ca4327886a40c2000c0350dd21bac36c80010d8d06560ca8440862343ec3e1430f86220c3c76a83531d690c864e2851310150c6e18d8c8902b634fa18dc16502b2326a188c355062106ce0ef86590a2a06ca0cac3ad03290c461a783571d7d0c3e1a883591d750c2e231846100e90b2602e805b053108965648225051506ce270927f01ee2c74473847703650a9e6f58d5f02ca330210ac103020244ec08441b9952a2a5c5358a0d0e422a4a0cac35d07d102ae6e780a190de35aa049c35d24f501a60b780ab066202ac0498069000e0654050868915e902860348007012606545c08069000e024c0508b450b7214444f5419580d202ac3448093014201a4003819503722d220cac09300d212240038aa913521f4c53e40ab82de02ac0498069000e2a92055c65b094e11a404980a101562d0c4e981951dae0f245894195894e0f82055c0930156028432d84a708d20f842298ed681570f1439b409380d208540ca816f0126028400384a7150e431455d80ab158215544e34215812605bc0ca8069000e0a2c1e2849d094e028423484a707c21134769419580d205bc0498451000e12742538f04815716fc2d18535235a18d49c883631e31024e034809301423edc0038a97011a29aa049c09300d202840038a9b152e073c5354093859e01a415f918f1e5a3dda034c16f00d2024c553848f265a2a8416b84a70662443455186291549024e03480a102de024c9968a9915860c8c24e82d7066244345648acd00f611442948ecb22e23b8a049c06902de024c9968c670eee1274247833105162afc894863f08a20c8c3dc874d1ebd024e050816f091e01a49968a9305ae0cc48868a9501562a5a034c0a100d22a3455485b902de1284553848f137a191c2364069814201a4568890702dd01a6050816f091e01a404981951efa1f1435d82a7150e189484b89b8832b12745458acf0c4a122a049c48f0cfa2a6c422884914f62a5c322849f0b3641f43128451042a1ee43d98761097a12fc3a6876b1dee0f2c1e381951fe6198c7e281f50d7209dc13f872707ea0c9c216406982de123c03480931efa1f1435d90dd054e2a0416485a1202a15148369017043e282c2778a82859305bc03480931efa1f1435d82a7091e104454242a7891e3e32049ca8b00d205bc24789cb054e449a034c16f153629ec2cd8069012629aa034c16f14f6123c25382cf00d20b244dd41b983722b82183c2c105ed0b2624d9324854f1eec3998f02854b123c1a1422594ea285c8168fd12251028678f80a08157114441240a1814202ac5528609011a29b2055c0a102de02ac2538469093e3c6a055c0a100ae05bc2538469089a272c545809101564b3467440ab86f212043098619263e) (ReplayFast.packedGroup 6 0xfdc329860901960f1c40c814b029e211c5fe918b24360c5427f826b103e120c8de814501ae17d46fa8e99054212cc74f4087809a021c05d80e080cf0954385870f0dba1bbc03388c1032d04e63f7879b0fd5021e05d804d00d2008c45b80870986120c48091bd08960a348ad85f51142182409c40bba25a02ea09cc28b12f62c2c31d862d209102ee02680bb01c202ec011804d028201a445b808708b63ea45fb915b1202120c26185f5114204e41228609044902ee01180bb1f52418a05dc023120206341718a7e810f008c188804d804601a405d84d30316194c14a9343007a347c0268087238e0d748e14087810e01a405d818b000e090c9a1418b8046021c7a6821503be02ec283818b010e06641c4418b8176141c11340bb810e01a405d817f268201a404380bb02fe11043a783f48177021c0a880bb068e021c011821503ad02ee011821500d246f40438f4d031606040858299040a460412282fb0402089c15f90e70e5a3da405d8ddf0739089e01180690316042c14c80870302081411341998c120b020c5c023010e3d3410a818f02730b8c330408780d2085409c851916624c4c0434139842a01a409c8653033104e610a8519042a0ab403491bd00462cc4850813903161104357801505320ba416982090c0a1c4c2fa822914e10ab6011818d03120b8c1c542438302089e304822385820bea10ad38100d107a60f4818c836306c476b41e985c61eda0efc2ef0cc1075e7a686608373171412e86e2833b22a4700419980d2085428c41959662348c89d810300e20ee20c3c2871c8105ee0bd928d029105ae74e8ccd02d635aa0c1cdcf1ad6058474e4149829237b20bdcdcb1bd9030e943866081270f2c50840858f3a2fd433c4023804602140d080930186348c9468499113d05de5638a9c818701a406180e5a5ee1462061cb311e3a021a049c0850046024c69180c303420b9451740c383421132049c0850342008c04982e5102e030a049c085034201a417c82d314fe021e598810306a644ec10a91ab033a1102042c085010e05cc01182f305da05dc7454087810a008c1798d29015601a4011808505e6021c0728866810f126c0c1408580460214034817b010e061c0c082f902a20b04003809300d246f4011808502f6021c0c3818105f2222c44f8151007a042c7b482c1000e439c349872d045230dc05d909d0a5a0f141f040bb896202ea0c3c02300d202140bd81990cc20b940c78187010e439c0498195045106660348085004605ec946808682fb37d474f84b31d31021e28c84f710a244b495290e703be021a0bdcb310206348c78e8b3a82ef39ec13f8daa81871464604818c817733a40b28d8080cf36643cd8d4e804705f40bb82f7000e019c0d0808500d2008c049c0770365008e03381a100d205f4003817705ee02ec042841b270205ec7808f1113ce05cc0ba86910d2611040218041065a48c404983c50e86008c0f4830f018505ee034817d02ee4e041fb80670342001c87380bb010a106c1f0819902f605cc0ba84410886010c918865900461a142a9830f055a030e0d9886b10aa089c42e811b0dbe030c36441b385160234584417b82f63f3a0cccead1d061bc40b9827f1b6905ee257878c82ef05f40338199034201a40bb817b05ce06cc19792a706be09320d9c6d70d2d05f60d9815102fa0c1a0d9c06901da019c0d0849a8363175c7734183a4ae3a720bec06702ee06849ee8068817734a4033409d86362f3a043d2a50451019e0be83e700ce227c24c809d07ce0bfc0be8067113e1a4c34882fd0a32060c0c0800705a60b3c0428069237a01dc14586c313ee28dc05d889f0a32106c25580871842088c0d981b1064d02761f3850705fa05f40338519030201a422083e705fe227c349872d000e02140dc8d0d03ae027487341d7848611dc19a83e083730ff41f3406782fa0bfc1f3800705fa0b4c167808500d246f4185831d254a44b426886910d260264966809700ce01ac0c48019002e005421d92cf03ae180c88d929b03710c76896807705161b0c22392a503bf106c0c484cd09f20434085843b09664db40ef430b86164a94269430b800e4a941fa417d87ce0bf400382d31a462cc40348189042a44ec32c8441081205f41fa42a79aba059e6f481671ce5089e42a879b10d5088e7058d4f1c0e34246cc86030a01077e6e188ef1a11067632c8408813b21dc25882a70df502160ef8085013a05cc17c8069237a222c17e8261033a0afc5988222833b0544160409d80d202740ce826504ce089c0cc82f31f7a0cbc3b192a6844f027403491bd010a06740ef826105f20afc691928d04471f5c7b4419d813a001c2d181df00d20bf43838199084e1a540ce86072479067604281df05ee02742d180690e0e0bf40cc84270d2a001c15f819d20c60fdc8de81750882110c918861b0c2e1964318822700e647cc11185a30d82115418e42238b4618c418f90e7115e27ec1ce852d04460f8c2e185f10a46232c469830b257e1bf2185c6a108a64afc31e8a30844717d445a8807095e38bc36a822319d1089e020819d03322fd4113835d0be902760ef808500d20f541a28041086a10c41af841904ca09841338c03180a0c2c8d282f9031e170c1d683af05821a949b0809d0b4218da1a2c1df0832098413383450062394a1a2c419010a)) (q (ReplayFast.packedGroup 6 0x19a1bec58f077e148c1be414389a6129c0b78455028611c478686130c321054244d2a50a3111c60a684d3077e120c9438f990c5a348c1a991950e5a028c2d687b926ea0dcc3b582c304a20bf4146894108c7198c21089368287134c1ec83d308aa120c40f926b1e1a0f4c1ec881f0cf2148c253816f077e050c2c7837da6a21e2c35d90ee82870df47cc814288c303448464455894e05bc4a241438cf2348c0a18c370403238c17f403380660802229c03326c1111e01993be887700cc888443180661f3a216c03324dd109e019918a883300cc8e7441580664c7a204c0331f45100e019927e87fb00cc83040f7806603da120c03304810fd601991ea81e700cc07943eb8066461a1f3c0330b110f862ce859b13c1051e4b48949028e24820efc1df06150f5649b893d0652246a1e5c949011a25c21e3c57b0b0217ba1e2c80b11410df64a5830a8033006400f837d17f10f063a083d082db0de498840f98782128c4b980f9219605b21e0c3c50686245c1e08964878b243c1e0895881f3113c55980f901390f06048844f19cd0ede1d79259068615ac487895911d225b21d7c9632656263a1d2c62d061104b609689a6872f166c48c899312ea0dbc048831306e2385a13cc625255a1ee43b5867d0b5614a413c88e08717129c0b743898b564f1a1a9c023127d0d162ed8a5a866b1f1435d91951285063637f8fd3031a4aec4898961235e249a196c7bb0e6605dc1888934864f0de499b431d8c5a4ab43d98ef7029a3dba18dc0e507810c462518f7512b50c3e59f83c316c102a657989d514e602a4573430b92fa267c9f18950855b4f8c4ab428f9ee24c32142c08703323dba12ac2c712a506364b1892b235e24520bbc9110946243a0a6c63b0c8a25fa09bc03308ea4442097c6150df104b64b98981125a13bc4cc406f80de259a06ec033269902a6142912680df264c99589a680af206c1d2405390121eda019c5830c3a11e40c686170c3a00cc02f805300ae13145d2916c80a700cc029806e80af00cc96e818d04aa010401f803d09c2015a037c18d04aa010401f803d0c2e187426f84e1174a11c443488cd117a230c462852718c22e6a029c18d00660954020803f007a185c30e84e1174a014c261805790d20532029c0330c3a185c5d2805b00be063423784d28067310402982f300a60bbc02b812f0066063467e812d1561015e097805301ba00cc0c6857d0b06184461e929306c20ecc02b8c4f116202a202bc6170c3a10fc2be86ad00ae0754147405381ba014c09b806e825f0374019818d0c2e187423491f706be2cc4224406f86360372029c06f01ba00cc0c6857d0aee17c40298c2123fa31bc6388c6509622e1a037c18d09c2137c2a980dd0afa185c2bb85f3234201bc30e861f0c2203f430640dd82ee15dc3088697025e0bcc06e41778066126a097c18d0afa15dc09785f102ed04be01980dd031a184418791a1116243c206ec0dd1aa504b66378c210962319206ec0dd0c2e187430f8611251a183206ec03301ba4a946a940dd8afa15dc2f98053831a210c6378c5b09663082019c4a7055a131c261831d187a0374185805307ba3d44601914f025a33f4097803280a70ab4188830a806730f40c68ba1005213840298d0d1f123f1c019886918462dcc99986c4863b0634156830b062215dc2be85f107ba4544037831b8b06187407e84808623130c2be85830c3a2cc468684811f123c8c07e83bd03950c2e15684c3076d0ab61858311055a0c2c2628d52862347c4625430f831a15f426f857709c217cc2a9430b89a60edc21e8c4a815b1174056403380663044615412d825a30a460b4033807200cc5ee428f851e31ba183c0d71ff220720c6c5830c3a063423c42c9893e1284455418d90a2185c30e861f0c220634164818d0c2e1844201412d825a04ac606418d8b06187423c8007055a0edc26286a90c2e15f4356805708ba130c40887a9031a129c0b788910582160c27284e302aa3152164d1f10c190ab69668c4a8543017c02c83ea84d703bc20a4245801e09120f4c1e912e1095602f805d22a1091602d80fe848713d431842278b82062a112c50f0aa508668828518842b37946ac8165196d08062f1919c830f218413f818683f7170410c41e99292073c4ba41df8e3e25420ebc19f09ed056e0eb827f04fa323c6c5815b1b21075e0eb8281196a378c0ad8dc483af3654648815b1b1906663208647134906462008944831b2fac6074073803237c2038c07100e60a620b5d25d02d5062e2fa91790be505d62f985f50b7e15620a5c07700f502a606c80a882830bb4172838681c3199c4b140cb921624640e789148157073c4a3408790ca0b2c43d4069851626840e78950809b194c220832f088601042b887e0804701a404383c70046013417880070342126c10a816a810f1824011804d027a0a6410081fb0412021c03982f505d60bc403491bd0bf23a2c1ce937f208e09140c88175015502ee3b18442810f013401180d300d20b248318396809b021c02680e1010e008c0cf912d259a07a2043c0870932021c0268023000e0c42043c069010e0f1c026845d015a2164043802300d20f1c026845d015a118433786530282211c05d85bb0cc102ee026808700d211741e380ad0cc201a4026808708ba02b417d82d30586008c33784610ce2) (ReplayFast.packedGroup 6 0x120c83d87b90f661dac77b81190a464d64312907b0f663bdc9a58f7d12760ec449a4137813e2502054c261059a216a052c5d30056130c87a809f094e120c01492b301521a7432380a5010e0b846d68ead1bfe3a9c752811d018e0d3c0cb89290dda128c1e040a5889609847d980a50bea162c312852323a502a639c84c3015204dc968873f028e09440c24137890604dc49441478c0e089a09bc59b0c5a1a343dc87450f763f4c05492b308964394189887b0b823ec439f86b30c1e3f84018813714e6051c2d08f190a461e9c49a4147944a0ca4572413785864cba054d08310f502961308fb30bea168429183ae813f011c2b4802b008e1194233809f014a1174054807b128902a6316845d090616b495687b31dee4d6432284011ed902960a380470ad224fa04fc2cd183236ec17d8a4f05fa19bc09b4047805611741c5802b008e1cfc341809f05860a2423384651832088a04fc09f00561174023873f090602941568982814b476c3e286bb2329027e0a3802b008e1cfc22e86830151011e015845d0716051c015845d0d06011c886807b05860c2a023c1470056119c2328047183211741288683090602a40a6809f068a260c26c864d0dfa0e7433e80910c5a3e341f787bb0f721bfc3cc8d67014a0a7448e414d8d0600ac023846708ca306417092f722760c0a054c95d0615011e015845d0716051c015868300524acc22e848313b6053411182c302ee0b547b0908900f615d435f86710152011c136862d264d05de341802b044611740148fe109860b840b682e105860534319814700561a0c01492b308ba130c16082ff0ce21afc27f85750af63d04124912d1d3e086c4b78b0927c62df20a6c1470056119422e84c309060534327910d1e7201ec161862d12a2011c13682bc829b1a0c16082ff05f6207c16182e1029a174439786f2829b120c0a6864d0c8e260a0a6c62d0d060c2c9ba839712cd01461f78050828f00ac23384650986112c2418c030bee431c33882fd05fe051c16782a907d60fb412d862d0d1a1ee43a2840f12760c4c49941478056119c2328c03098617dc33882ff0d060b020a1c1cd1cad04ce1ea893481af0dec9918020818716841d885352066151c62340ab841a0bfa04ec08d150d023e4a3808d12c500ae24c802a8103030c53f402b8056019c19884d30056019c8b782d7228e46f477e921f0c3215fc047406f813a0204116406780ce134c015873f0906420c03780ab1fc603e406b83df1f36026416188651252040c099844f1339035e0ef8865020624a406b935f232d03e6168876c8157134c015806f00ce420c39f848308ee02ac07c85c11f36040c43282c304720514099814307ce100c10e41438c4a162c2d0907314e6251c3b4894e826725c44a983a512c503e6055814521061cfc0e59043178e077c43280f90207255404689a281f324a42c7862d01ae0b1483940d794e609e44a940aba106478c05583e5238e3ea410040ab83c601c4100406f89a6019c01592af0c9e422488681cb0afe040c03780ab128501be240861324d601bc33940aba21a0b4495781cb21061cfc241847520863fa40ef858f0c5a051c34687bb1fa60f52040c421083e0a8c4ef406f860e20f2033c4d300560f4c1ec92ff243e41c439f908305a24834014833f14a500ae011801f803e250a014d3050031007e011802909a6007c1ee83f700ce035c269801f005202041eb8483028a01bc01580ab0c4a0efc2cd907b0f761ccc0f48f73019500ae07c8add0c5a0b6401540f987ae0efc2cd80f90c5a166c34687bb0e663dcc48a40f995d218b43d2406f89a60f5c230928707ee0f7c037891f120242cc22084430cb236fc09980a3042a0aac1438f6880cf019c1dc40d789a6007c316848307ae0efc1f08a9b0d1a1eec39989cb1ee62a2a040c3d707ba0f7c40f9265109e013c33c833d0bda015e100930480530e2c4a2805709a6007c1eb80291202122431691cb051a191c24192870e5a05dc4a090970f72028c3b584628053251402b84d3003e0f5c1ee83df094e120c014808100de250495280f9126d020649484a303d101be10085e50bd601ba014c08100320cec18a89411e4a3b947418e131d9e3b141e685ed007200a42748e7481034a1c4a08f250e5a17b42f385e101d20804223406f88ee114c09940679662035a02bc4a702de007c26983d707ba0f7c40f80570cf2148c2a28067058624d41b787b31dee27944bc932b12b5019e33c852300dd007e03384d30906050c1fb8081029a065406b92870046072c821835306fa1104197844311460d7432c83e5067a1b34035801f037a3f220a6c1430102019c1fb84d309060f647868133031a0534145418d8c8e43bc3dd862d077e16b41b9937504a20b0c16082fd00460fdc78691c102a642c4220831f075a0eac38c818c829b073c58440d78a32120406b920a8287008c4a2408180ce134c027934306ba2cc401180810396105c82185188103134c0338023009e0d749a183f707b24704786881f2006410a033c455094e05bc241814300ce02042d6814d066a465419686a2810325f4145896f20ed019e26984a7127e072c081848306fa19e4033851901ae025404087b080cf120c1be85ad039604541df928708c2198439688a305de0b8c877837303e6076c7b487bb0e6624d425183110596)))) (q (q (q (ReplayFast.packedGroup 6 0x92402e805b0532003c011815701fe00fc01d803d04da0044049806105e601bc11581de80df0b143ee4061807e00f40ad87c080230164006809504920844008805d037a003c011815700b603fc2d18041007a017c161814105c20a7c2e385c100c21c742ac8227217a3cdc31a9357077e120c0a482e7256a12ec03781848493008c3f241cb83960b4c3f1423b912a073c47d41ab807600f40d54233808200f477288f31d9d086e01d803d03121fb210ac05900be0d9c1f241e3808200f421141cd80b6016402e805f100a0b4c41b41378b8a04da0e5c03f00764ec20d5c1890fe105f62e085c70076017413082d5214505a632585b682970fdc32987ac81eb03d444d8156820b438c4cf40f38046250205ac37913fe170c2169032814717443b8407988a6111a03bc0f3087243d2017c0771bd200bc0be4077816a372403c8e71004604148f88853250e44b47328e751cde344c1cd84b312d6104c1da898700ee052c051898b05560c9c96f8e68816b01e47388145227620a203cc193004639d403c841b08423684964882b10a602d4100826a80f3041473a84b1004625dc22581691b4201e40e590e680f3064c0828d5d00f220aa0b4c193004604140e691051a2620ac42992871cde12c40958355187e1d4c2984167835648da03cc4051cde4a1c429402f82c201e473780db020a23dc952802e80f305846ae8e6505e2398c09282e71cd207a46e48025026200f40828167034e05e473a80431a261cf41cd875d0da61af473b807903fa09f471b407980ea3eec5fa836d00f239b420f8e7082cf05840f480d3005d05860739182820b078c0b481e3020a36840b0816702e603b20b3c1671ce204146d0821522d2372210ac16103c64f920b0c1051b42078c73991251b9208540b08d5c842b04148fd8da082cf059c6ae8215020a36840d09104842b078c372420586d6139a0b3c1e31ce605846e48167020a07a46d0416782ce078e0828da1094e078c73884c509862cc46f48e6f1aba031c09182151056086c6898205086e39b41a480052025086e0bf81cc842b106c0f18e71098a04146d08b311aba08166f481051b4204d40ac92231b91078e0828da1007a112c0159133020a368401e844b0056078c01781e981de05cc87441e383c6041610281e9020a05a4122802a840b44ec0f4c1051bd2214c6ae81051bd205649668dc88147002498280a324490416082817c82d337a47398193054e05740b48e651b9232fc7a680e900460c5a0f1cb311b410736882912d10a505f673282f105ce1b520a1ccef195e12c467440fb834a068c03a40eb8bda1352052c45d0ca603ac80c8613245619e405285f507ba0f7c40f40a581f611740758679040a194c80c861324560a5c0158c5d014903ee22e80fa81d7117429d854f028603ac02793430f420734077817c839b11740e6854f0aa214ec5ae84cf18ae19ea0e6c3d7099505f6874802a81d7050c2a785510a7611740758bb509a61ebc62e414388ba213207dc1c1103502ae32780472041029633c82f509a9014e3b28c3e808f073416b82d505a205f4023886500a620ec23480ab24fa029439f8f3c8157011c02990e702fa11a417282ed1de1029698581430445014e16b82d505a2011c0be81db05ca0bb405587390fbe09a410a8103014a014c09d85de80a7076c16a804702fa02ac3ef873904d20bb416b82d105ca085408180a500a502ae0ed82ed0419011e0be81db05d20b9416b82d505a20bb40558047005607a2023c00708ce01ec2328c03008e267a055c17d039a076c17482e505ae0b5417682c3015603ec52b81e310bd02ae0558ef11271078e003826d1a96098c7ea87bf111a086c4c881e31381086e86e894282fb46a410d817c844702344cb41e38c5a2f0a0bed07105aa078c41681cd05ca0b5c17682510e7e05f449282331309011e3278047211215fc10684d108f2119c309858c84371cfc0ed82d705a2195c838821b1fc508762e686011e1d03ce079900084370fdc176820d08b629740148b6a842b170427d8fbc83d302ac26a41cd85a207a417282d705aa0b44281823b123a0734723420d8056133a0f4c73f14e5076e16b82d103b61f920efc08d105d076e16b82d504a21f742e382330ff1072e4809044838300f48284195857e4ef20c6c91f1f660ea420441858046256a0bbc55f061a17ea0a6cc5d180617ca0a4cfab05c1001605e83990009051e22d845f1805032e31291d2815300ac261804508be116c60188630bee027c24183f7090247c406580a90233456c10040cb88be116c601886307ee120482185f70a46107434185c51f660464966858b0b42032c43d80290472051c31b8149038207a41db84351bbe21fc1ca889c81530b840544149889203dc19e92371966020c124414798060b048b54137883a0922051c049076a17247f040458906027c01580a5008a1f7c39c8137128a0a6c87a814723e209d40518b090f860c7413f8148828f06646dd82c30c5a4dd41a9413781f2420c3e1826904010116052802b0986112c87a809f090604dc34e8647125201a48ca87b90f661dac77b8f7d050a476c0f485d104aa05b40248625008a44b4331813b04fe028a09bc68310f601ec84181de82330b34054d15b05f9029605480a523c62512054c09f0056029409b89330e7202a431286470896) (ReplayFast.packedGroup 6 0x4348c180a11ad5033607780cc81e303bc06d88f681df093c26393e501cf008c89840cd826241ba050d2a510dd00769b789b506c615941f192310c45001600281a1220a43a400284c501de060a002c13101ce001400e810d20dd00760988023021d00160f48dcf01ce10dc74a841b1d3e3a641a48395003a05e40868d19000a1d6c9228e9d230607e4050401d9d3e039c21b8e951d320e541a481e9007210cc21c841b02624004882801d01e235ac01280cd05da00bc06481ed1d22237439182eb1cf6079c092805483db0d9418c87ad08e5033674f8e951d320e5474591d1056e07b406683b483db25d4163894881cf04c40738112819b033499a40e7a24a373c0f680e70141096e74f8393073e09565d98e9483db008c3c341e79cf6079c0f68e4703ee3892127c1e91b9d044673d81ed02223892124cb3114fd091613f8e8a83eb44b468c415d89664a1c74c41119cf6079c0fa8e4702223a8207ec15d01fa373a11ec2e5031d08ee328865908dd07e606984c50936001c4438468835f0c14286917d246e144c0d783a707cd013e0fc804e846708f4945422b82aa00320f1d1bd00f6078a113c1a103b5087e2c8828f10e5086e0a8805e8007031c1ca800283c706840f184ce842b131c0154211a27634a426941cf8046247204ac1550129072e0e7893080cb01942df81cb00d60532032c5bf07ba0192106c1a70bea1354133826500b1078e0d091bd00f600aa0efc3f701da12042618862831703fc0c540f584ce05c2006c00d01e9076e006820c81f7003407d40a9801a02a206bc00d01ad030e00680c2837300340dc4147801a051a014c00d0051007e006801e829b00340a64045801a0112033c00d00cd00ae006802a813f003404f4019801a00620e6c00d0699072e00683a2838300342a441bd801a22ea0d5c00d04b901fe006807e834f003440d4189801a30d20bec00d140105c6006888e82df00346dd4165801a36720adc00d0bed052600682ba828b003467c4141801a31fa07fc00d18b902560068c5480eb00346294061801a30da02fc00d184901760068c1880b700346094059801a302a027c00d180901060068790807b00341bd403b801a2ffa010c00d0041004e00680748023003440f400f8b5614a41c491cd0bb10036011800f0fda00340c4400f890e003601e80230076004c007800d00223f2c0ab4011807a004402c805f26360f9201ec04f093200ee01e801300220164020803b00be016c3ee824f16a60f9202dc03d00c2200c24a805b00ba016402f88050fd218b442b40618026004402c805f243e0f9201ec04f002600f48f3404f80220a82009c01100260a8201ec4a70022016402f81510079004e253801100b2017c00982cf007b00240e083f709863c3c1f240138026003c00681571762016c02e805900be003c009800d02ae0b4440280110ff60b0c110880280270044009803d009e131c10a82e70d35013e009805b00b200fa01ec0130022017c93d8013008200f425384c9098e11040b788030fe212540f1401380b2003404a80608023004c24a80108027013c07f84a7014a05bc00981410992131c0f187f08283013c0098041007640ec30181a10fd903fe0a080ff028a0104027803b2076224400987f10fda08cc90e860281ff016402d814101fe05220a2c04f00260504020803b007a110481d84c90c061fb20a0c04f0342004a027c05b00b2004c01fc023034d004e008803f092a004a01fc0410076170c1bc83bc8027050402c8041007600f47fc803f002605140278441048a1de40d5817119ee2104524816519be0e6463e4145802600fc2538ff902b600440b787ed0fe205f4020821f0ff20c8c1228a4c802700fc253815b002605bc4484013807e056c0a08145002201040278013114a1ffc2cd81510c5a1e94449401382b6050402083f7007a112432c86390882112c009805f062a21e400881bd02a21fe43f4859b17c6032c88587f4837b073c16f41ab8fda22cc0a8808d10f900fe7fc815b048a00fc39682c901250626020803b0c0505f61a187fe82b703fc02d805900ba017c40292e5058603fc0a0815111320044453859b02b62354247814502fa240c3129073039905f6008848f01fe211c99788ce829301740a4415b894e050407f815b02de0294481808d02a222620adc0ff00b6017402c814980be20120a0c0ff00b6016402e805f028220140a08011092a004401d87db224e1ecc77b830d1f221f9448f87dc828300ec01e818881ff478c0a480ff094e46a4020803b20763e6c0a082c3255e0044007800d02ae086c3ff87e502fa18943ee83090fd1052607f84a723523e6c0a08fb10c324abc2e085c7001e003402e805f23c6076c0ab818b098e11ea0a0c2dd001103fe02d805901fe0cc40d340ffa156070495785c7008200ec01e80ff031206ac49c87f90ffe11445e48a530fd903fe007800d23c60cc40ab409383aa24e2030c2450a3100fe02d8041007a017c42384730881004602c800d002200fc00382bf032a3ef404a860f0c26018424c805d00b60a64011800f01fe0164020805f034e101c87390d9070e0bfc11482b300df11dc1fa406180460afc003805b00b2017414c8499034e0be201fc0110c12200a008c011000e00fa008c01110060cc411d8904807f008c40140118396203402c800d012a)) (q (ReplayFast.packedGroup 6 0x1447cd804703f501464d385a1016a46b47d98051028e04b2028c5a1016a25cc8d68999089617d4291806108be01444c04061a18e17d430385a1016a3ecc03081c108de077c059860a80c3068c0d2801d038217d202cc0590326018402c819300c6227a039c4b509aa24e2031c0590326348c0b14061a59a075a02cc49300b20244011890880b30724708405580da01ac06d80d902e900de16080028067282424040278156009c00e826704ca00cc01b885080a71a04547403b80760252027c42f018501062618214807f0bdc00e82f8807b11140424001823a000201cc12904b1009e013801d08f9009e0138265006604ec07a80391412284c8f8847e804f007401986790bda12d41338265006e009c049403780b200ac075867880670bbc001402784ca099c3298445006600442a7924f004e0d7421f40278ca6099c132844500660a5c0de861504c200445a58f3d0a9e0ba41779053038a029420d801d078e0ad4778865b06ea3a146f78e871c46390c744812b018e009c0f78037268d00ce1328267088a194c8298261003a19e493285e30bd200cc01e82f90cf24f3c09781c5007e0abc22981b5007500fe1a382f8807b001c00e803305f20b040b7803384ce0994222867902e2499413093cf0a9e04bc3299053038a41143ce810902160b840b28033036a00f4472403980c205f433c4035830e27ea012c6210c3602ec4f9401d85e6000a009c653015a19da002c36d09cd000e002800300e637d2001c0050006346405b8ccd017a1fda001d12d000a33340608e65000636ac17a8e7b05da0912002c03f1d3600e400280551d3100160098039094e00fc74d80051d3e12c46fa80db0039004e01f8e9b00723a7c2578e9901a212c46fa800307fe36ac0028d6b01c6046c01280350b961b7c02786c900261034748401386c60784088813d002500e60018039007e0ffa01cc05300c6013c01f8e9b000636ac0028d6b01c64dbc2058e9d02423d0c0158e9f0072010468c4039800a35ac0018dab070a00e2020c7cb0081014e027803f1d36000c6d580051ad6038c08d8025006a014a031c04f007e3a6c0018dab000a35ac071811b004a00d40f38052809f00fc74d800506aa0d441ac834b1d323a447508e950102073473d80031b560a040d78e4680833a840f982f51cc900fe020803f1d29010602080051d3e020474c86611bea01cc0018dab1ad60e0c0fa403f800a010453f8661251a00fc01781e503e607ac7238ea102ce389201fc03f008237d403984a7000636ac0028d6b0236009401a80811d32013c36386eb14a1013e1a4834f1d2a3a4418292b2808300fc262800502d6060a01fc03f000636ac0028d6b00820d941af8e95009e1e6c2128e9e809f3a4474c80031b561b7c39592211d3d010601f8e99000636ac0028d6b01c6046c03b813f00c611cc20d865b020e1b8436f8715008239ec1408e47009e00bc0f882928083000c6d580051ad6046c0128035008219c40178ea101920d5c25b407780ee373c01f8e991bea031c0018dab000a35ac071811b0cc23a7c0ae809308363fda03bcdf5000a05646b5403f800a020409f80db007d01562578e9e800b34a400240538d721b642e540059bea3a7c00284b122763a6a002d13b03b6000c1ff8e9b1b5637d408e893903aa11040028e9924f24a947488ccd06a202fc0294005800636ac74d83ff023a031c1aa805280070014001807700aa028496481db03a9028602a80770006001404084d3012501de0028df51d3e12c474d84b31d320da400184a701a5015600180050ee60922001c05500062cc49b74003800600e69188e94800700146fa80551d3604ac74f84b10072106c05c834b187e1d4439388dd064a3a4418080a1083602e402a8e9b069600146fa812b00723a7c2588c3f0ea21c9c19583250602237474887550e82031c00183d10a5637c47504055804600e409a80051bea3a7c02a84b31d320da42568e9d00ee093424d40558072008c49c4039883602e40028df5019a3a6426980c7086e3a5401c834901ce35ac012812301aa015439180ee81ab001406684d308b604d40f0801301aa001406684d322d2092206ac00501ce0924330818101aa0bea077d247245e3a4418092b281cf0334002913b09a5033600281db09863a7400281351bea03f404040b9800a2cc4040800501720e4c74f8e9909a60e5412a40b9817203340ea80b9000a37d474f84b309623a6474d836901a704d423540cd966200146fa8e9f127212cc0408e98817300146fa8e9f0172033474d84b1127103361c98e9f086e3a541ca839f1d3234641b4927681730e4c0028df51d3e042c05c84b3095a12c474c8e9d1d360da412d84731a321b3c8ea849a8173001459881c7156202e412d8d1902fe29fa05cc65307264dbc05c835b1eaa3be486a40b99d3e3a5421f839507f202866358e9880e702fc05c81f5199900160b080e71ad600140b98dcf10de034c443400581423a6474f80051d3612bc49c80cd034a01ca066cd6b225a0332039c00501423a6409880431a3202f40778ccd00e64bdc7458e9b1ad6049c012802f05ee08bc1dd8ea103124dba039c0051d3635ac093802501423a641aa8e9f095e039c20d82eb05da39ec01781f1249a4dbc9c98073246503be6b5815f049d0336437824e8143039c0788dcf019a) (ReplayFast.packedGroup 6 0x4d0c01992cd000a017400040058af215d44f38ec924960ecc2a9808306ee10d42788427006e054400640018ba600ec2bc8f5d0082019c26280172686015401992cd0e4a47c422f845b0aea1264253841b10fe198402d806f09e213cc0ce834f00fa4554405855b023e00140f08877032e000437d407d87ee08ec21d82c080df18dc2a990c3148e08ec2908023066e003202dc14f00b500ce02a92cd00aa00ec2bc80671eba117c22d8041002e01bc019805d80aa00ec2bc806723e23d74262845f08b6010400b866100ba08f402d405d9f8608fc067805d26e500ce764823f019e00cc03a803480df015401d857900ce47c47ae84c500822282033c03b0af23d74020849900aa005c9a183f70da2110489e802b246210f4033801d005e21b442a840d0361019e2ba8fab0af6174c29183610ab60c847df8203036a00dc0a8815302aa035c930808100dd00ee02a80172686174c1fb806724ba00ec368832f088611040448041087a48c4971822500fa10f45ef82b90bae021203ec3f11dce36242068ec6807700ec02a806724ba005c20d84c523e2132478892611db634ac774839b09d900ee00b84831e22022403385d300fa117c22d8055087a3d740458587258249749a184930046007400681a501f6231c0028203036a00ec0474089a5823c441fb86d1088245cc265406780aa076c8f8806700824a1c44f406780aa4b34011806700aa134423b849903b647c400b9343094e106c04489e70cc2025c12082af006d025e2e9816d13564a2c1e2408987261c6c1da923110fe1cb40ce84a5069e1d643ad86dd0e8204e41e7406780aa076c8f8805b90fe236c49a405587ee03b424085790afe0154015913b01ba146202ac3f709020dfc2bc85d301da3c3400b9343098a1b4419784410b5e48cc020801d042222fa00bc0230ba6015424c83f700a23c347f1805b002e12041bf9233220a010400e88bf00ce148c044406780a23f8c545401780b6008c2e98055090612641fb80511e1a3f8c020910500ce137418d844b0a46005c5a08b3f0c82163c06540178b2213e418783c3002e2d8a044c9a7043e25d202dc0230ba60154241849907ee014478684810afe161c020910500b6022410c84f901ca44b41e180971531022602d80230ba6015424183f700a23c34240837f0afe161c0209105015e48cc00e80891f9e0f0c04bc62d0442215c161824b1241022601185d300aa01441fb848106fe48cc88284991e1a010402d897307863f3a02dc5d30046015424c805112ca088416182c702de251a02acf1101da07a48b4826f208501460f4916903b5005e32080ca800f008c003809d0396005a003c09d002e001c01190e720f201441a98055091a02242c883c90c763d0c7958485111225e44b689e713190156011893280a30afc00381491a46008c7cf90790b46009c0ca847700a23ea403b81b680a300fc100805b00aa43c47ce85c307c605d200bc0171026001c011887a8037420c78f90710b9a0de497f802900a201243da8a52802f005c0528813013a1cfc84180a1039e1da453940178dee008c409809d22f6008c003881300521cfc2d286351e6e4b3c00b801b0472025c080851905ce3e747cd92da814b204c0508023128d0286046809d800e03ca04dc07b03b5025622e81da8113127c228905a810b007401740818aea235a03bc2f1000501be49e891b037e2512036c28b15962e3455f81bf142d014685b80b30fa201b43af404b81b64e82021c22314e5009e013913b25ee010c00e889e804f010c013801d0721010e0118261010211dc97b804b003a198402185eb0bca114c03b404384c20074013807900de020423b928b00a224e402592f70cc21cb41728f69010a0bbc0bd80430906266c38d822910fe12ac2258781195e34246a7839b245204944b88975121e1b4c34f859d0d7a032a042d28b134e1a9c25082af12e60fd495e4051803a00ac054804113fe01444b94081a5ee012c00e851880df4bdc011806f057e0b94025801d01023da203bc5e500ee0fd2040c02700f20984043406f80960074226804b003a4bdc1c3404b84c20074011913b005624e4114927d033e01bc0254079808e3e6a025c01d004e050c4ce804b01c226b417780b080df00748f8802b004e439c7a6801d23e208a42f585e501d201bc17c802308ee01e2037c01d045217ac2f2806f0566008c22340778336111a037c22900de12a202cc02705f9015e5bc89a08067033c2cb402180b2001c5d8809d14d1004601381a70906133c26883df002100660d380a5052e0a5400c80ff1001006614b80ff041900462338171247e006423284790022282200cc007098a027c95784c308ca119c052838b003200840199055134d00ce0d5884b06f21574067928b00ea00ca00cc0a50716131404f92af0986119422590c70bea148c91a853b00ee008404f80a520aa00c419f8057003101de5a08b83035a2e8a010c4c5013e4abc052838b134e119c261913b098a027c232844b014a0e2c01092f7218e17d44c0899112ca148c0d64021813608b423a807709d6056c335866502e210ec07b82390d4e00a4010825f0b8a022203bc2ab0581018e02284d080c30b1c136864702ed0146130802704ce01440a38917125a268c4c0820f0b7a0264446899112ca4d6c0d4831301222f2a028c01d09a6))) (q (q (ReplayFast.packedGroup 6 0xb200dc01b007500b6016804c803703cc00d89671f6201b4047401b8c4a19f431d801b016a00c42c585a1063e45044af87bb0f72135c7e9874d0ed64e0c4b08339030a113c97883ef21fe10aa00dc935008e1ecc77b8f7d0035011e31286871219010e12f80a70145007e0238fd31eae010c025806500aa16c439f804d003e192c9e692b90a1205a402980290a460c7c32791c5221a3d843198675009e0b0c49a90f3042608d41cf8504808f019402a871d00ce24e4023806880cf019c38e806500aa01a6816804e80cf1eac021804b05a247147ef8053178a0132032c5cf05b63cec0324043a3c64abc03240178086005a030c48f00c1011e1688008808b008c022803d003a01ca022c01d03b5008626b80208087011c004400f9076003c0218929079601943b380f2801f003c1454009894e474402286b100ce0022022cf9b23a201bc025910d052201a4022406f83c601bc00e910d002d01be8e8809a80db0b44033c76d2106002c90f86550c9e195c033822703421dcc9b98fa900d9019e005864f00ce01a600e801680cf002c90f80b30cae3e6430d86550c9e019c15a806d21e60bbc7a68fa90462418c02a8045113d019e2c086b28017193c87380f900ce0b4400586571f3201a4038908300dd01c67cd864f0cae1ca47d48071243e0fa4114406f8016019c32b8f9900d20b4432a806d80da0802034c2d10caa43c4178906900d101b679e803480d71284152406983ba00d2033c2d121d9001e0039054806f001c01b4065800e040a02ec0071029016e003898080ab001c4964053800e268a028c007134d013e0038954809b001c4cc404b800e267a020c007058100fe0038942807b001c24d403b800e2592019c007122d00ae00385a68053001c4c8401781e600bc0148017006600140158253122100ce4be8f97001d00ae49190691251005e20d802f00521cfc84180330056003c021807b24b6076c00b83ca8067001c841810480570b4490f849505a23f7c20d906922521eec7e981328053001c01491e3020500a68f1802923521cfc0218929011e2c7c43985230f7617d47e9908307ae219419483ca805346a44bf896310e61ee439f91e3132e0d044a9402588ba194c04a81a3034a01dc1fd804d007a19e41b0810f0a8642b200fd2fd000f007c003402187de18bc029401f8932008200dc0050309003e0468950801b251424a801b01e618942c7868d0f663bdc007801f001a24e45ed8934803f18942c7868d0f663bdc9e28937094624d2007c0f30c4a163c34687b31dee1f64161816f0f7206640078f99126e1dac312867d07de4bc413b827f0ba9003e1bc80f30c4a163c34687b31dee4f143dd877d001a279c49c800f003e14a441284af26a1007e7c88926801f03cc312858f0d1a1eec3be8fd303321744007893c8037072c0794017802e006a000c0010135005e77d8619243e17347868141043a225c0208ec8800b00141fb8023002e0034028801f08824d0c014800103b6022400e81a503460b9c02081b30bea0d84273838d083a4ba444b884a803f3ebc0068036802f000c00080ed00820fdc240857f0af20014015801d0be6005c9a181b2802f000400683f701da12047f180410afe15e4002802b003a17cc011895d05ce10c48828458801b00140118f9717620034076816f02920b9c00f400d800a076c011800d02a600148748088801b000c0118051000a3e5c5d8801f03461104000829b0082007403b800d06c2069427382ab006900362fa8b08800b008c00083f708ba116c00b829b1762003432c804b00a2054c0aa8449196609c42138637004a001402091ad0075009600e80fb00ee14e40e981bb0415003600b80010096003421c860f002e3e5c14d845b08ba00041fb8153004a3d7478881450af215fc3fe80050992007493080fb10c607448f9806c800b13440028b08804b005c0008041098a009401d400d802e116c22e802300020fdc0258155006610ec213800d05624b0401f84c51f5201d417d404b85360fdc076848102de052402082e510c62c22019c45d002e2ec431b845f000200cc027803b85362c22019c3f70046014422480170536116c000833d258201042628b09004b117c22d81470232056a00bc45b00460fdc01480170cae3bec39f86b11fc60cf452e92a70831005e011802908be116c22e83f7002e00cc0a381df00a21124012833d20ea013c4ff86370106003421340258066008c0a381df00a2005c22f845b08ba01948c885790b4618dc7ae92cd01ee109c02084c502ae056c041853f01be0092019c02308ba00040344017804611740008659002e06cc22f845b028e00cc7ae8041098a056c22b82ff22aa06e2019c5790afe218c91f814d0096082447c4017886a1964011845f08b61174000801700660b8417281b30062077c2e2818b00d6423401d80411eba161c9a4923e8077056c0fe81368067117400081b3028e0bf426484c510c63d7200bc4350cb2117c22d845d0046000417182ef002e2574043803103be1714121879f0315005e48082f105c63da4177845d0046000403492cd03bd00161ee83df1eba15fc2c3857925823c441fb808908be03fc00b80050c36208c8b98448802f15fc2c38005247e0814398400580fe165c0ff851b0c3606d2000c06708b6174c01d85791eba010424c8055002e) (ReplayFast.packedGroup 5 0x85c49b8f7d126a00741fe4013801600fc0088931127624dc00a90248017002c00d80368017251401f800b127618ac0098c451261004e01f8939001624ec3158595002624d43238bd8802724e401f801f1212123c02180991266024401e8cec801724e400580f3007e004c03089308027191c00f80210b5a00fc484848f082211b449b84a1029600640098934803f246c01f8f910f8a1aec8a6400b839624e401f848f22521ecc77b890900d624d432d869d1f22246c16685d10006002c12380a303ee44b4718800d093e009c49b801f13ce24ec5f1893c805318b401f4017802e0d4a008c01106a5001e0038352804f06341a9402195560d4a00fc5a106a500762e9802a803701b47ca40198436006a00ac0210f8d004e1998272801f3e6408b8f0c80170b9400e801323a201e4841921f00161e3c00f8b3b019e0fca005c6b100163f7c90f910d23a2003a009c027002a004c00c802f003a045c7cc90f5022a08a478689c280330054017801305de0b9400e8251098222bc1ed8057096612b4014837902de12041f6802d0032260c4ab867d232a0dcc326826d0c5a159c3d9402d893e16b41b9805a80530f6c02b84b3095a00d411b82330052006424f805a80530de4128800d06e616a40e1804907ce1dbc02e4015803a0b9400a818f05de009c38b8034802b004c01782e5003a00540138773045205fc3f98788802b005409a802f003a00a200ac013022647ec00a801d005900be0098092805b419c28c4029807a12a2009c0130082182414d80271612003401f401387ee0bbc172801d00b2194c0568013087e19e43198361040e155c4f3882d0089007e8de807916761e2200dc22b00bd006600f8050802f001c008c011094e174c9578027034e00bc04f8e11018a006474081f1007204a489381970f661bb477b870d04ae3e444a24007802e00a449a80050036001c079893710e61ee43b58745092216843128afd24aa183c7d88944802f00b40148935000a03cc0038625003625e42488afd002e264a016c01b005224d41b88005000e166c079849110e64d7418987bb0e660e3c04889108053001407980070c4a006c1eb89ff016a00c489685a100c648c49cb83810f7213143b5802926ba0c4c9168910805325e44e08d6f25e2024432e4007803603cc0148005000d00a64ff80b5006244b42d09231006623fc0144007805a016c00f8051126a3df43e4873b06e2001c01d8029003e014433f84d71efa1f1431387c70ed61d3431d83ef08524bc413d87968077007c02885b9235a464429a83bf07420c7c929851d0c1e4924130915e805b016c00f8051126a3df43e3874d000e)) (q (ReplayFast.packedGroup 2 0x6003800b00020012003c00b002e00fa002c03f001600140068006800b251401f800b0022001401491b50f663bdc3dc80130cfa24dc484822107de3df40c889350a7a1744007893d0e5e24cc88080910506324a009c00b000a07640124005801600144a28013007e002c008858f22821ecc77b8f911236) (ReplayFast.packedGroup 0 0x1180050016002400082e70005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27892 : (runProg 6 (evenMask 217) (s27892,get4 s27892 0) p27892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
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
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h26 h27 h30 h42 h64 h78 h86 h90 h91 h96 h102 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s27892 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4113 u15 15),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1010 68),(R Z5187 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u42 Z2137 42),(R (R Z6229 u64 64) u128 128),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u57 Z2920 57),(R (R Z7467 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4388,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u27 Z1349 27),(R (R (R Z5357 u26 26) u90 90) u102 102),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z6737,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7729 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4727,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1659,Z5570,Z1659,Z1659⟩,⟨Z2611,Z6923,Z2611,Z2611⟩,Z3533⟩,⟨⟨Z743,(R Z5027 u15 15),Z743,Z743⟩,⟨Z1935,Z5815,Z1935,Z1935⟩,⟨(R u117 Z2745 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4189 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,Z5226,Z1082,Z1082⟩,⟨Z2196,(R (R Z6346 u64 64) u128 128),Z2196,Z2196⟩,⟨(R u121 Z2944 121),Z7520,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z304,(R Z4497 u102 102),Z304,Z304⟩,⟨(R Z1470 u30 30),(R (R Z5385 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2409,Z6781,Z2409,Z2409⟩,⟨Z3231,(R (R (R Z7768 u30 30) u64 64) u128 128),Z3231,Z3231⟩⟩,⟨⟨(R u4 Z555 4),(R Z4926 u15 15),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1773,(R Z5676 u102 102),Z1773,Z1773⟩,⟨Z2665,(R Z7013 u111 111),Z2665,Z2665⟩,Z3596⟩,⟨⟨(R u96 Z794 96),(R Z5053 u15 15),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1998,Z5861,Z1998,Z1998⟩,⟨(R u117 Z2780 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4266 u26 26) u90 90) u102 102),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1165,Z5281,Z1165,Z1165⟩,⟨(R Z2237 u111 111),(R (R (R Z6566 u30 30) u64 64) u128 128),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7587 u64 64) u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4599,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R Z5409 u26 26) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R Z2480 u64 64),Z6834,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3337,(R (R Z7811 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4949 u15 15) u26 26) u90 90),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1816,(R Z5707 u102 102),Z1816,Z1816⟩,⟨Z2700,(R Z7065 u111 111),Z2700,Z2700⟩,Z3692⟩,⟨⟨(R Z914 u90 90),(R (R (R Z5082 u26 26) u86 86) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2032,Z5970,Z2032,Z2032⟩,⟨(R u117 Z2834 117),(R Z7304 u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4298 u26 26) u90 90),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1217 96),Z5309,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2276,Z6682,Z2276,Z2276⟩,⟨(R Z3074 u64 64),Z7641,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z387,Z4686,Z387,Z387⟩,⟨(R Z1605 u91 91),Z5533,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6868 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3428,(R (R Z7845 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R u14 Z659 14),(R (R Z4997 u15 15) u102 102),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u68 Z1854 68),Z5751,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2722 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3759⟩,⟨⟨Z970,(R (R Z5137 u86 86) u102 102),Z970,Z970⟩,⟨(R Z2077 u102 102),Z6082,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2891,Z7411,Z2891,Z2891⟩,(R (R (R Z4058 u15 15) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4125 u26 26) u86 86) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),(R (R Z5194 u26 26) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u42 Z2147 42),Z6298,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 Z2927 57),(R Z7476 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4398,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u27 Z1363 27),(R (R (R Z5361 u26 26) u90 90) u102 102),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u42 (R u14 Z2361 14) 42),Z6743,(R u42 (R u14 Z2361 14) 42),(R u42 (R u14 Z2361 14) 42)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7739 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z523,(R (R (R (R Z4905 u15 15) u26 26) u86 86) u90 90),Z523,Z523⟩,⟨(R u65 Z1694 65),Z5581,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R (R Z6945 u64 64) u128 128),Z2635,Z2635⟩,Z3545⟩,⟨⟨(R Z753 u111 111),(R Z5040 u15 15),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1945,Z5841,Z1945,Z1945⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7172 u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4219,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1129,Z5234,Z1129,Z1129⟩,⟨Z2212,Z6406,Z2212,Z2212⟩,⟨(R u57 (R u42 Z2949 42) 57),Z7537,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨Z321,Z4517,Z321,Z321⟩,⟨Z1474,(R (R Z5389 u26 26) u90 90),Z1474,Z1474⟩,⟨Z2455,Z6787,Z2455,Z2455⟩,⟨(R Z3235 u64 64),(R (R Z7790 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4933 u15 15),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1789,(R Z5693 u102 102),Z1789,Z1789⟩,⟨Z2671,(R (R Z7030 u64 64) u128 128),Z2671,Z2671⟩,Z3645⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5057 u26 26) u86 86) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2007,Z5865,Z2007,Z2007⟩,⟨Z2806,(R Z7251 u30 30),Z2806,Z2806⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4271 u26 26) u90 90),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1178,Z5294,Z1178,Z1178⟩,⟨(R Z2241 u111 111),(R (R Z6625 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3013 57),Z7597,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4609,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1568,(R (R Z5413 u26 26) u90 90),Z1568,Z1568⟩,⟨Z2498,(R Z6844 u30 30),Z2498,Z2498⟩,⟨Z3355,(R (R Z7822 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z637,(R Z4968 u15 15),Z637,Z637⟩,⟨(R u4 Z1825 4),Z5724,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2705,Z7073,Z2705,Z2705⟩,Z3713⟩,⟨⟨(R u27 Z926 27),(R (R (R Z5086 u26 26) u86 86) u90 90),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z2044,Z5994,Z2044,Z2044⟩,⟨(R u117 Z2844 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4303 u26 26) u90 90),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1231 u86 86),(R (R (R Z5328 u26 26) u90 90) u102 102),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R Z2289 u106 106),(R (R Z6698 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3088,(R (R Z7659 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z418 65),Z4697,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1637 96),Z5539,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2576,(R (R Z6877 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3469,(R (R (R Z7850 u64 64) u111 111) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R u14 Z667 14),(R Z5003 u15 15),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u68 Z1862 68),Z5801,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2728 53),(R (R Z7134 u30 30) u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3776⟩,⟨⟨(R u4 Z980 4),(R Z5161 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2081,Z6122,Z2081,Z2081⟩,⟨Z2898,(R (R Z7433 u64 64) u128 128),Z2898,Z2898⟩,(R (R Z4076 u15 15) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4154 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1032 53),(R (R Z5201 u26 26) u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u42 Z2158 42),Z6318,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u121 Z2932 121),(R (R Z7485 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z248 14),Z4411,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u27 Z1404 27),(R (R Z5367 u26 26) u90 90),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u42 Z2365 42),Z6755,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3203,(R (R (R Z7747 u30 30) u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z541,(R (R Z4912 u15 15) u86 86),Z541,Z541⟩,⟨Z1712,Z5586,Z1712,Z1712⟩,⟨Z2648,(R (R Z6970 u64 64) u128 128),Z2648,Z2648⟩,Z3575⟩,⟨⟨(R Z757 u111 111),(R Z5045 u15 15),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1950,Z5846,Z1950,Z1950⟩,⟨(R u53 Z2756 53),Z7189,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4246,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,(R Z5253 u102 102),Z1146,Z1146⟩,⟨Z2217,(R (R Z6446 u64 64) u128 128),Z2217,Z2217⟩,⟨(R u121 Z2973 121),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z330,Z4543,Z330,Z330⟩,⟨Z1485,(R (R Z5400 u26 26) u90 90),Z1485,Z1485⟩,⟨Z2461,Z6798,Z2461,Z2461⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z7800 u111 111),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4938 u15 15) u26 26) u90 90),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1799,(R Z5698 u102 102),Z1799,Z1799⟩,⟨Z2690,Z7038,Z2690,Z2690⟩,Z3674⟩,⟨⟨(R u65 Z851 65),(R Z5069 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2022,Z5869,Z2022,Z2022⟩,⟨(R u53 Z2810 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4286 u26 26) u90 90),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1182,Z5300,Z1182,Z1182⟩,⟨Z2248,(R (R Z6649 u64 64) u128 128),Z2248,Z2248⟩,⟨(R u121 Z3027 121),Z7614,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4653,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1583 96),(R (R Z5417 u26 26) u90 90),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2504 u111 111) u128 128),Z6852,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3382,(R (R Z7832 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u109 Z641 109),(R Z4975 u15 15),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u4 Z1833 4),Z5742,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2710,Z7086,Z2710,Z2710⟩,Z3725⟩,⟨⟨Z944,(R Z5106 u86 86),Z944,Z944⟩,⟨Z2055,(R Z6018 u111 111),Z2055,Z2055⟩,⟨(R u117 Z2848 117),(R (R Z7369 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z3926 u102 102)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4310 u26 26) u90 90),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1279 121),(R (R Z5334 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2293,(R (R Z6710 u64 64) u128 128),Z2293,Z2293⟩,⟨Z3098,(R (R Z7681 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z427 65),Z4708,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1644 96),Z5553,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2597,(R (R Z6883 u64 64) u128 128),Z2597,Z2597⟩,Z3488⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R Z5009 u15 15),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u53 Z1874 53),Z5807,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2735 53),(R Z7142 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3784⟩,⟨⟨(R u4 Z987 4),(R Z5176 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6174,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R Z2907 u128 128),(R Z7449 u30 30),(R Z2907 u128 128),(R Z2907 u128 128)⟩,(R Z4088 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4169 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R (R Z5206 u26 26) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u42 Z2162 42),Z6334,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u121 Z2937 121),Z7492,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),Z4420,(R (R (R Z280 u78 78) u86 86) u102 102),(R (R (R Z280 u78 78) u86 86) u102 102)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z5371 u26 26) u90 90),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R u109 Z2377 109),Z6770,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R (R Z7758 u30 30) u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z546,(R (R Z4920 u15 15) u86 86),Z546,Z546⟩,⟨(R Z1762 u106 106),(R Z5661 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2660,(R (R (R Z7000 u30 30) u64 64) u128 128),Z2660,Z2660⟩,Z3591⟩,⟨⟨(R u96 Z790 96),(R Z5049 u15 15),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1984,Z5855,Z1984,Z1984⟩,⟨(R u53 Z2760 53),(R (R Z7201 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4257 u26 26) u90 90),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1158,Z5266,Z1158,Z1158⟩,⟨Z2225,(R (R Z6490 u64 64) u128 128),Z2225,Z2225⟩,⟨Z2999,(R Z7578 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z339 4),Z4552,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1497 u125 125),(R (R Z5404 u26 26) u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2469,Z6820,Z2469,Z2469⟩,⟨Z3325,(R Z7805 u111 111),Z3325,Z3325⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4945 u15 15) u26 26) u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1808,(R Z5702 u102 102),Z1808,Z1808⟩,⟨Z2696,Z7057,Z2696,Z2696⟩,Z3682⟩,⟨⟨(R Z888 u26 26),(R (R (R (R Z5076 u26 26) u86 86) u90 90) u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2027 u111 111),Z5954,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2820 53),Z7296,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4291 u26 26) u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1208 u32 32),Z5305,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2267,(R (R Z6669 u64 64) u128 128),Z2267,Z2267⟩,⟨(R u121 Z3039 121),(R (R Z7629 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4674,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1593,(R Z5526 u102 102),Z1593,Z1593⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6857,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3422,(R Z7837 u111 111),Z3422,Z3422⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4991 u15 15) u102 102),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u4 Z1838 4),Z5747,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2716,(R (R Z7106 u64 64) u128 128),Z2716,Z2716⟩,Z3753⟩,⟨⟨Z966,(R (R Z5129 u86 86) u102 102),Z966,Z966⟩,⟨Z2065,Z6042,Z2065,Z2065⟩,⟨(R Z2880 u64 64),(R (R (R Z7396 u64 64) u111 111) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3963⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4376 u102 102),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u27 Z1343 27),(R (R Z5339 u26 26) u90 90),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z6722,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R Z3103 u128 128),(R Z7688 u30 30),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z440,Z4721,Z440,Z440⟩,⟨(R (R u96 Z1655 96) u128 128),Z5558,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2607,(R (R Z6900 u64 64) u128 128),Z2607,Z2607⟩,Z3527⟩,⟨⟨Z736,(R Z5023 u15 15),Z736,Z736⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5811,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2740 117),(R Z7155 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3793⟩,⟨⟨(R u68 Z1002 68),(R Z5183 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 Z2123 121),Z6210,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),Z7457,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4104 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4116 u15 15),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1012 68),(R Z5188 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u42 Z2138 42),(R (R Z6230 u64 64) u128 128),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z2921 57),Z7468,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4394,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u27 Z1353 27),(R (R (R Z5358 u26 26) u90 90) u102 102),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2348,(R Z6738 u30 30),Z2348,Z2348⟩,⟨Z3158,(R (R (R Z7731 u64 64) u111 111) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4728,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u1 Z1663 1),Z5571,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6934,Z2613,Z2613⟩,Z3538⟩,⟨⟨Z745,(R Z5028 u15 15),Z745,Z745⟩,⟨Z1937,Z5816,Z1937,Z1937⟩,⟨(R u117 Z2747 117),(R Z7167 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4190 u26 26) u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,Z5228,Z1088,Z1088⟩,⟨Z2198,Z6350,Z2198,Z2198⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7522 u30 30),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z315,(R Z4501 u102 102),Z315,Z315⟩,⟨(R Z1471 u30 30),(R (R Z5386 u26 26) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2418,Z6782,Z2418,Z2418⟩,⟨(R Z3232 u64 64),Z7771,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4928 u15 15),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1782,(R Z5678 u102 102),Z1782,Z1782⟩,⟨Z2666,(R (R Z7015 u64 64) u128 128),Z2666,Z2666⟩,Z3613⟩,⟨⟨(R u96 Z803 96),(R Z5054 u15 15),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2000,Z5862,Z2000,Z2000⟩,⟨(R u117 Z2781 117),(R Z7238 u30 30),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z4268 u26 26) u90 90) u102 102),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1166,Z5283,Z1166,Z1166⟩,⟨(R Z2238 u111 111),Z6581,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3010 57),(R Z7588 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4600,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1553,(R (R Z5410 u26 26) u90 90),Z1553,Z1553⟩,⟨Z2491,(R (R Z6838 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3341,(R (R Z7814 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z595,(R (R (R Z4950 u15 15) u26 26) u90 90),Z595,Z595⟩,⟨Z1817,Z5721,Z1817,Z1817⟩,⟨Z2701,(R (R Z7067 u64 64) u128 128),Z2701,Z2701⟩,Z3707⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R (R Z5083 u26 26) u86 86) u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2033,Z5974,Z2033,Z2033⟩,⟨(R u117 Z2835 117),(R (R Z7306 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4300 u26 26) u90 90),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1218,Z5310,Z1218,Z1218⟩,⟨Z2278,(R (R Z6685 u64 64) u128 128),Z2278,Z2278⟩,⟨(R Z3075 u64 64),(R (R Z7642 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4693,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1633 96),Z5535,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6871 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3430,(R Z7846 u111 111),Z3430,Z3430⟩⟩,⟨⟨(R u14 Z661 14),(R (R Z4999 u15 15) u102 102),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u68 Z1857 68),Z5752,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),(R Z7128 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3762⟩,⟨⟨(R u4 Z973 4),(R Z5146 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2078 u102 102),(R (R Z6098 u64 64) u128 128),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2892,Z7414,Z2892,Z2892⟩,(R (R (R Z4060 u15 15) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4126 u26 26) u86 86) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,(R (R (R Z5196 u26 26) u90 90) u102 102),Z1018,Z1018⟩,⟨(R u42 Z2149 42),Z6302,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 Z2928 57),(R (R Z7478 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4399,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u27 Z1364 27),(R (R (R Z5362 u26 26) u90 90) u102 102),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2362,(R Z6745 u111 111),Z2362,Z2362⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7740 u30 30) u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z526,(R (R Z4907 u15 15) u86 86),Z526,Z526⟩,⟨(R u65 Z1698 65),Z5582,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,Z6950,Z2639,Z2639⟩,Z3547⟩,⟨⟨(R Z754 u111 111),(R Z5041 u15 15),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1946,Z5842,Z1946,Z1946⟩,⟨Z2753,Z7175,Z2753,Z2753⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4233,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1134,(R Z5247 u102 102),Z1134,Z1134⟩,⟨Z2213,Z6422,Z2213,Z2213⟩,⟨(R u57 Z2951 57),(R (R Z7538 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z327,Z4520,Z327,Z327⟩,⟨Z1476,(R (R Z5397 u26 26) u90 90),Z1476,Z1476⟩,⟨Z2456,Z6788,Z2456,Z2456⟩,⟨Z3237,(R (R Z7793 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R u4 Z564 4),(R Z4934 u15 15),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1790,(R Z5695 u102 102),Z1790,Z1790⟩,⟨Z2673,(R (R Z7033 u64 64) u128 128),Z2673,Z2673⟩,Z3647⟩,⟨⟨(R u65 Z840 65),(R Z5059 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2009,Z5866,Z2009,Z2009⟩,⟨(R u53 Z2807 53),(R (R (R Z7256 u30 30) u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z4277 u26 26) u90 90),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1179,Z5296,Z1179,Z1179⟩,⟨Z2242,(R (R Z6626 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7600,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4611,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u27 Z1571 27),(R (R Z5414 u26 26) u90 90),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z6845 u30 30) u111 111),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3357,(R Z7824 u111 111),Z3357,Z3357⟩⟩,⟨⟨(R u109 Z638 109),(R Z4970 u15 15),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u4 Z1827 4),Z5733,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2706,Z7077,Z2706,Z2706⟩,Z3716⟩,⟨⟨(R u27 Z932 27),(R (R (R Z5087 u26 26) u86 86) u90 90),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨Z2045,Z5999,Z2045,Z2045⟩,⟨(R u117 Z2845 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4305 u26 26) u90 90),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1235,(R (R Z5329 u26 26) u90 90),Z1235,Z1235⟩,⟨(R Z2290 u106 106),(R Z6702 u111 111),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3092,(R (R Z7666 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z421 65),Z4701,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1638 96),Z5540,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2581,(R Z6878 u111 111),Z2581,Z2581⟩,⟨Z3471,(R (R Z7851 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u14 Z670 14),(R Z5005 u15 15),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u68 Z1863 68),Z5802,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),(R (R (R Z7136 u30 30) u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3778⟩,⟨⟨(R u4 Z982 4),(R Z5162 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2082 u102 102),(R Z6130 u30 30),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2901,Z7439,Z2901,Z2901⟩,(R Z4077 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4161 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1038 53),(R (R Z5202 u26 26) u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u42 Z2159 42),Z6322,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u121 Z2933 121),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z251,Z4412,Z251,Z251⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R Z5368 u26 26) u90 90),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u42 (R u14 Z2366 14) 42),(R (R Z6763 u64 64) u128 128),(R u42 (R u14 Z2366 14) 42),(R u42 (R u14 Z2366 14) 42)⟩,⟨Z3204,(R Z7748 u30 30),Z3204,Z3204⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4916 u15 15) u86 86),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u42 Z1729 42),(R Z5654 u102 102),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2649,(R (R Z6981 u64 64) u128 128),Z2649,Z2649⟩,Z3582⟩,⟨⟨Z758,(R Z5046 u15 15),Z758,Z758⟩,⟨Z1977,Z5848,Z1977,Z1977⟩,⟨(R u53 Z2757 53),Z7191,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3831⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4247,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1151,(R Z5256 u102 102),Z1151,Z1151⟩,⟨Z2219,Z6462,Z2219,Z2219⟩,⟨(R u121 Z2974 121),Z7567,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z333,Z4544,Z333,Z333⟩,⟨Z1487,(R (R Z5401 u26 26) u90 90),Z1487,Z1487⟩,⟨Z2463,(R (R Z6805 u64 64) u128 128),Z2463,Z2463⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z7802 u64 64) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R (R Z4940 u15 15) u26 26) u90 90) u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1802,(R Z5699 u102 102),Z1802,Z1802⟩,⟨Z2692,Z7042,Z2692,Z2692⟩,Z3675⟩,⟨⟨(R u65 Z854 65),(R Z5071 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2024 u111 111),Z5870,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2817 53),(R (R Z7289 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4288 u26 26) u90 90),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1186,Z5301,Z1186,Z1186⟩,⟨(R u42 Z2254 42),(R (R Z6650 u64 64) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z3028 121),(R (R Z7617 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4663,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1587 96),(R Z5521 u102 102),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z6853 u111 111),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3385,(R Z7834 u111 111),Z3385,Z3385⟩⟩,⟨⟨(R u109 Z644 109),(R Z4976 u15 15),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u4 Z1834 4),Z5743,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2713,(R (R Z7094 u64 64) u128 128),Z2713,Z2713⟩,Z3727⟩,⟨⟨Z947,(R Z5108 u86 86),Z947,Z947⟩,⟨Z2061,Z6022,Z2061,Z2061⟩,⟨Z2859,(R (R Z7387 u64 64) u128 128),Z2859,Z2859⟩,Z3930⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4311 u26 26) u90 90),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1280 121),(R (R Z5335 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2294 u106 106),Z6716,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3099 u128 128),(R (R Z7684 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4710,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1646 96),Z5555,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2598,Z6888,Z2598,Z2598⟩,Z3489⟩,⟨⟨Z732,(R Z5010 u15 15),Z732,Z732⟩,⟨(R u53 Z1877 53),Z5808,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2736 53),Z7143,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3786⟩,⟨⟨(R u4 Z989 4),(R Z5177 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6182,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R Z2909 u128 128),(R (R Z7450 u30 30) u111 111),(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R Z4097 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4173 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R (R Z5207 u26 26) u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2189,(R Z6338 u111 111),Z2189,Z2189⟩,⟨(R u121 Z2938 121),Z7501,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z281,(R Z4469 u102 102),Z281,Z281⟩,⟨Z1447,(R (R Z5372 u26 26) u90 90),Z1447,Z1447⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),Z6774,(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R (R Z7762 u30 30) u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4921 u15 15) u26 26) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5662 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2661,(R (R Z7008 u64 64) u128 128),Z2661,Z2661⟩,Z3593⟩,⟨⟨Z791,(R Z5050 u15 15),Z791,Z791⟩,⟨Z1986,Z5856,Z1986,Z1986⟩,⟨(R u53 Z2761 53),(R Z7217 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4258 u26 26) u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1160,Z5267,Z1160,Z1160⟩,⟨Z2230,Z6498,Z2230,Z2230⟩,⟨(R u57 Z3000 57),Z7579,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4595,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1498 u125 125),(R (R Z5405 u26 26) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2472,Z6821,Z2472,Z2472⟩,⟨Z3331,Z7806,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4946 u15 15) u26 26) u90 90),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1813,(R Z5703 u102 102),Z1813,Z1813⟩,⟨Z2697,(R Z7058 u30 30),Z2697,Z2697⟩,Z3684⟩,⟨⟨Z894,(R (R (R Z5077 u26 26) u86 86) u90 90),Z894,Z894⟩,⟨(R Z2028 u111 111),Z5958,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2821 53),(R Z7297 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4292 u26 26) u90 90),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1213 96),Z5306,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2273,(R (R Z6670 u64 64) u128 128),Z2273,Z2273⟩,⟨Z3052,(R (R (R Z7631 u64 64) u111 111) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z378 68),Z4677,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1594,(R Z5528 u102 102),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6859,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3424,(R (R Z7839 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4993 u15 15) u102 102),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u68 Z1848 68),Z5748,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2717,Z7109,Z2717,Z2717⟩,Z3754⟩,⟨⟨(R Z967 u91 91),(R (R Z5134 u86 86) u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2066,Z6054,Z2066,Z2066⟩,⟨(R Z2881 u64 64),(R (R Z7397 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4052 u15 15) u86 86)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4377,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u27 Z1344 27),(R (R (R Z5352 u26 26) u90 90) u102 102),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z6725,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨(R Z3104 u128 128),(R (R (R Z7696 u30 30) u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u42 (R u14 Z447 14) 42),Z4724,(R u42 (R u14 Z447 14) 42),(R u42 (R u14 Z447 14) 42)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5566,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2608,Z6910,Z2608,Z2608⟩,Z3528⟩,⟨⟨Z737,(R Z5024 u15 15),Z737,Z737⟩,⟨(R u117 Z1913 117),Z5812,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2741 117),(R (R Z7157 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3795⟩,⟨⟨(R u68 Z1004 68),(R Z5184 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 Z2125 121),Z6214,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2916 57),(R Z7458 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4108 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4118 u15 15),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),(R Z5189 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u42 Z2140 42),Z6234,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z2922 57),(R Z7471 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4396,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u27 Z1355 27),(R (R (R Z5359 u26 26) u90 90) u102 102),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u42 Z2359 42),Z6739,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R Z3179 u64 64),(R Z7735 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z493,Z4732,Z493,Z493⟩,⟨(R u65 Z1689 65),Z5576,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z6940,Z2623,Z2623⟩,Z3539⟩,⟨⟨Z748,(R Z5037 u15 15),Z748,Z748⟩,⟨Z1939,Z5838,Z1939,Z1939⟩,⟨(R u117 Z2748 117),(R (R Z7169 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4200,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1100 u30 30),Z5229,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2207,Z6394,Z2207,Z2207⟩,⟨(R u57 Z2947 57),(R (R (R Z7530 u30 30) u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z316,(R Z4504 u102 102),Z316,Z316⟩,⟨(R Z1472 u30 30),(R (R Z5387 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2423 u15 15) u45 45),(R Z6783 u30 30),(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨(R Z3233 u64 64),(R (R Z7775 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4930 u15 15),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1787,(R Z5679 u102 102),Z1787,Z1787⟩,⟨Z2667,(R (R Z7021 u64 64) u128 128),Z2667,Z2667⟩,Z3620⟩,⟨⟨(R u96 Z804 96),(R Z5055 u15 15),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2001,Z5863,Z2001,Z2001⟩,⟨(R u117 Z2784 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4269 u26 26) u90 90),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1176,Z5284,Z1176,Z1176⟩,⟨Z2239,Z6585,Z2239,Z2239⟩,⟨(R u57 Z3011 57),(R Z7590 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4604,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u27 Z1564 27),(R (R Z5411 u26 26) u90 90),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2493,(R Z6839 u30 30),Z2493,Z2493⟩,⟨Z3351,(R (R (R Z7816 u64 64) u111 111) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z599,(R (R (R Z4951 u15 15) u26 26) u90 90),Z599,Z599⟩,⟨Z1818,Z5722,Z1818,Z1818⟩,⟨Z2703,Z7071,Z2703,Z2703⟩,Z3710⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R (R (R Z5084 u26 26) u86 86) u90 90),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z2038,Z5978,Z2038,Z2038⟩,⟨(R u117 Z2836 117),Z7323,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4301 u26 26) u90 90),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1226 96),Z5311,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2285,(R (R Z6686 u64 64) u128 128),Z2285,Z2285⟩,⟨Z3086,(R (R (R Z7651 u30 30) u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z398 1),Z4694,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1634 96),Z5536,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6873 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3455,(R (R (R Z7847 u64 64) u111 111) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z5000 u15 15) u102 102),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u68 Z1859 68),Z5796,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),(R Z7131 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3763⟩,⟨⟨(R u4 Z976 4),(R Z5147 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2079 u102 102),Z6106,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2895,(R (R Z7422 u64 64) u128 128),Z2895,Z2895⟩,(R Z4068 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4128 u26 26) u86 86) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R (R Z5197 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u42 Z2151 42),Z6306,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2929 57),(R (R Z7482 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z237 14),Z4400,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨Z1394,(R (R Z5364 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u14 Z2363 14),(R (R Z6747 u64 64) u128 128),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R Z3183 u30 30),(R Z7742 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z532,(R (R (R Z4909 u15 15) u86 86) u102 102),Z532,Z532⟩,⟨(R u65 Z1700 65),Z5583,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,(R (R Z6958 u64 64) u128 128),Z2645,Z2645⟩,Z3548⟩,⟨⟨(R Z755 u111 111),(R Z5042 u15 15),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1948,Z5843,Z1948,Z1948⟩,⟨(R u53 Z2754 53),Z7179,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4243,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1135,(R Z5249 u102 102),Z1135,Z1135⟩,⟨Z2214,Z6430,Z2214,Z2214⟩,⟨(R u57 (R u42 Z2952 42) 57),(R (R Z7556 u64 64) u128 128),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨Z328,Z4529,Z328,Z328⟩,⟨Z1479,(R (R Z5398 u26 26) u90 90),Z1479,Z1479⟩,⟨Z2458,(R Z6790 u111 111),Z2458,Z2458⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z7795 u64 64) u111 111) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4935 u15 15),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1796,(R Z5696 u102 102),Z1796,Z1796⟩,⟨Z2677,(R (R (R Z7035 u64 64) u111 111) u128 128),Z2677,Z2677⟩,Z3651⟩,⟨⟨(R u65 Z845 65),(R (R Z5061 u86 86) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2010,Z5867,Z2010,Z2010⟩,⟨(R u53 Z2808 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3863⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4278 u26 26) u90 90),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1180,Z5297,Z1180,Z1180⟩,⟨(R u42 Z2243 42),Z6634,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7603,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4612,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1581 96),(R (R Z5415 u26 26) u90 90),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2502 u111 111),(R (R (R Z6847 u30 30) u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3359,(R (R Z7829 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z639,(R Z4972 u15 15),Z639,Z639⟩,⟨(R u4 Z1828 4),Z5736,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2707,(R Z7079 u111 111),Z2707,Z2707⟩,Z3719⟩,⟨⟨(R u27 Z935 27),(R (R Z5103 u86 86) u102 102),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z2046,Z6002,Z2046,Z2046⟩,⟨(R u117 Z2846 117),(R Z7356 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4306 u26 26) u90 90),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5331 u26 26) u90 90),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2291 u106 106),(R (R (R Z6705 u64 64) u111 111) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3093,(R (R Z7672 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z422 65),Z4704,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1640 96),Z5541,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2583,(R (R Z6880 u64 64) u128 128),Z2583,Z2583⟩,⟨Z3472,(R (R (R Z7852 u64 64) u111 111) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z5006 u15 15),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u68 Z1864 68),Z5805,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2731 53),Z7137,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3780⟩,⟨⟨(R u4 Z984 4),(R Z5163 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2083,(R Z6158 u111 111),Z2083,Z2083⟩,⟨Z2904,(R (R Z7443 u64 64) u128 128),Z2904,Z2904⟩,(R Z4080 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4162 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R (R Z5203 u26 26) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u42 Z2160 42),Z6326,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u121 Z2934 121),(R (R Z7488 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4416,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u96 Z1438 96),(R (R Z5369 u26 26) u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u42 (R u14 Z2367 14) 42),Z6768,(R u42 (R u14 Z2367 14) 42),(R u42 (R u14 Z2367 14) 42)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R (R Z7753 u30 30) u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4918 u15 15) u86 86),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5657 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2658,(R (R Z6991 u64 64) u128 128),Z2658,Z2658⟩,Z3586⟩,⟨⟨(R u14 Z771 14),(R Z5047 u15 15),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1982,Z5849,Z1982,Z1982⟩,⟨(R u53 Z2758 53),Z7193,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4248,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1155,(R Z5257 u102 102),Z1155,Z1155⟩,⟨Z2223,Z6470,Z2223,Z2223⟩,⟨(R u121 Z2977 121),Z7576,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z334,Z4546,Z334,Z334⟩,⟨(R Z1495 u125 125),(R (R Z5402 u26 26) u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2465,Z6809,Z2465,Z2465⟩,⟨(R (R Z3263 u111 111) u125 125),Z7803,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4941 u15 15) u26 26) u90 90),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1803,(R Z5700 u102 102),Z1803,Z1803⟩,⟨Z2693,Z7046,Z2693,Z2693⟩,Z3677⟩,⟨⟨Z859,(R Z5072 u86 86),Z859,Z859⟩,⟨(R Z2025 u111 111),Z5871,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2818 53),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4289 u26 26) u90 90),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1203 u32 32),Z5302,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u42 Z2255 42),Z6654,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u121 Z3036 121),(R (R Z7622 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4672,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1588 96),(R Z5523 u102 102),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2506 u128 128),Z6854,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3386,Z7835,Z3386,Z3386⟩⟩,⟨⟨(R u109 Z645 109),(R Z4977 u15 15),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u4 Z1836 4),Z5745,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2714,Z7095,Z2714,Z2714⟩,Z3729⟩,⟨⟨Z956,(R Z5111 u86 86),Z956,Z956⟩,⟨Z2062,(R (R Z6025 u64 64) u128 128),Z2062,Z2062⟩,⟨Z2865,(R (R Z7391 u64 64) u128 128),Z2865,Z2865⟩,Z3938⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4312 u26 26) u90 90),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5336 u26 26) u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u109 Z2328 109),Z6718,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3100 u128 128),(R (R (R Z7686 u64 64) u111 111) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4712,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1649 96),Z5556,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2600,Z6892,Z2600,Z2600⟩,Z3495⟩,⟨⟨Z733,(R Z5011 u15 15),Z733,Z733⟩,⟨(R u53 Z1881 53),Z5809,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2737 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3787⟩,⟨⟨(R u4 Z990 4),(R Z5179 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u57 Z2097 57),Z6190,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2910 u128 128),(R (R (R Z7452 u30 30) u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩,(R Z4100 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4174 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u86 86),(R Z5223 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2191,Z6342,Z2191,Z2191⟩,⟨(R u121 Z2942 121),Z7503,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4477 u102 102),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1458,(R (R Z5383 u26 26) u90 90),Z1458,Z1458⟩,⟨Z2406,(R Z6776 u111 111),Z2406,Z2406⟩,⟨Z3211,(R (R (R Z7765 u30 30) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z551 4),(R Z4923 u15 15),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5673 u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2662,Z7009,Z2662,Z2662⟩,Z3594⟩,⟨⟨(R u96 Z792 96),(R Z5051 u15 15),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1990,Z5859,Z1990,Z1990⟩,⟨(R u53 Z2762 53),Z7225,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4260 u26 26) u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1161,Z5278,Z1161,Z1161⟩,⟨Z2235,Z6514,Z2235,Z2235⟩,⟨(R u57 Z3001 57),Z7580,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4596,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1499 u125 125),(R (R Z5407 u26 26) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2475 u64 64),Z6823,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3333,(R (R Z7807 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4947 u15 15) u26 26) u90 90),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1814,(R Z5704 u102 102),Z1814,Z1814⟩,⟨Z2698,Z7059,Z2698,Z2698⟩,Z3686⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R (R Z5079 u26 26) u86 86) u90 90),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R Z2029 u111 111),Z5962,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2822 53),Z7298,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4294 u26 26) u90 90),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1215,Z5307,Z1215,Z1215⟩,⟨Z2274,Z6674,Z2274,Z2274⟩,⟨Z3072,(R (R Z7632 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z379 68),Z4678,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1595,(R Z5529 u102 102),Z1595,Z1595⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6862 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3425,(R (R (R Z7841 u64 64) u111 111) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z4995 u15 15) u102 102),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u68 Z1851 68),Z5749,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2718,(R (R Z7117 u64 64) u128 128),Z2718,Z2718⟩,Z3756⟩,⟨⟨(R Z968 u91 91),(R (R Z5135 u86 86) u102 102),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2073,Z6074,Z2073,Z2073⟩,⟨Z2882,Z7402,Z2882,Z2882⟩,(R Z4056 u15 15)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4380,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u27 Z1346 27),(R (R (R Z5354 u26 26) u90 90) u102 102),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z6728 u111 111),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7704 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4725,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5567,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2609,(R (R Z6916 u64 64) u128 128),Z2609,Z2609⟩,Z3530⟩,⟨⟨Z739,(R Z5025 u15 15),Z739,Z739⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5813,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2742 117),(R Z7160 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3799⟩,⟨⟨(R u68 Z1006 68),(R Z5185 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6218,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2917 57),Z7459,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4109 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4120 u15 15),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),(R Z5192 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u42 Z2145 42),Z6294,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2926 57),(R (R Z7473 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4397,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u27 Z1358 27),(R (R (R Z5360 u26 26) u90 90) u102 102),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u42 Z2360 42),Z6740,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7736 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4904 u15 15) u86 86),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u65 Z1692 65),Z5577,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R Z6943 u111 111),Z2634,Z2634⟩,Z3540⟩,⟨⟨Z752,(R Z5038 u15 15),Z752,Z752⟩,⟨Z1942,Z5839,Z1942,Z1942⟩,⟨(R u117 Z2751 117),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4217,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1101 u30 30),Z5232,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2210,(R (R Z6398 u64 64) u128 128),Z2210,Z2210⟩,⟨(R u57 Z2948 57),Z7531,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z317,(R Z4512 u102 102),Z317,Z317⟩,⟨Z1473,(R (R Z5388 u26 26) u90 90),Z1473,Z1473⟩,⟨Z2454,Z6784,Z2454,Z2454⟩,⟨(R Z3234 u64 64),(R (R Z7786 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4932 u15 15),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1788,(R Z5691 u102 102),Z1788,Z1788⟩,⟨Z2668,(R (R Z7026 u64 64) u128 128),Z2668,Z2668⟩,Z3642⟩,⟨⟨(R Z806 u78 78),(R Z5056 u15 15),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z2004,Z5864,Z2004,Z2004⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7248 u30 30),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4270 u26 26) u90 90),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1177,Z5293,Z1177,Z1177⟩,⟨(R Z2240 u111 111),(R (R Z6598 u64 64) u128 128),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7596 u30 30) u64 64) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4605,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u27 Z1566 27),(R (R Z5412 u26 26) u90 90),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2495,(R Z6842 u30 30),Z2495,Z2495⟩,⟨Z3353,(R (R Z7817 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u14 Z607 14),(R (R Z4967 u15 15) u102 102),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u4 Z1822 4),Z5723,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2704,(R Z7072 u30 30),Z2704,Z2704⟩,Z3712⟩,⟨⟨Z917,(R (R (R Z5085 u26 26) u86 86) u90 90),Z917,Z917⟩,⟨Z2041,(R Z5990 u30 30),Z2041,Z2041⟩,⟨(R u117 Z2843 117),Z7334,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4302 u26 26) u90 90),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1228 96),Z5312,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2287,(R (R Z6697 u64 64) u128 128),Z2287,Z2287⟩,⟨Z3087,Z7654,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z415 65),Z4696,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1635 96),Z5538,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2560,(R Z6875 u111 111),Z2560,Z2560⟩,⟨Z3456,(R (R Z7848 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z5001 u15 15) u102 102),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u68 Z1860 68),Z5800,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),(R Z7133 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3775⟩,⟨⟨(R u4 Z978 4),(R Z5158 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2080 u102 102),Z6110,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2897,Z7428,Z2897,Z2897⟩,(R (R Z4073 u15 15) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4142 u86 86) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1027 53),(R (R Z5199 u26 26) u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u42 Z2157 42),(R Z6310 u30 30),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u121 Z2930 121),(R Z7483 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u14 Z243 14),Z4408,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u27 Z1403 27),(R (R Z5366 u26 26) u90 90),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u14 Z2364 14),Z6751,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7746 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4910 u15 15) u86 86),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1706,Z5585,Z1706,Z1706⟩,⟨Z2647,Z6962,Z2647,Z2647⟩,Z3550⟩,⟨⟨(R Z756 u111 111),(R Z5044 u15 15),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1949,Z5845,Z1949,Z1949⟩,⟨(R u53 Z2755 53),Z7181,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4244,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1137,(R Z5251 u102 102),Z1137,Z1137⟩,⟨Z2215,Z6442,Z2215,Z2215⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R Z7560 u64 64) u128 128),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨Z329,Z4533,Z329,Z329⟩,⟨Z1481,(R (R Z5399 u26 26) u90 90),Z1481,Z1481⟩,⟨Z2459,(R (R Z6792 u64 64) u128 128),Z2459,Z2459⟩,⟨(R (R Z3259 u125 125) u128 128),Z7797,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4936 u15 15),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1797,(R Z5697 u102 102),Z1797,Z1797⟩,⟨Z2689,(R (R Z7036 u64 64) u128 128),Z2689,Z2689⟩,Z3671⟩,⟨⟨(R u65 Z849 65),(R Z5064 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2016,Z5868,Z2016,Z2016⟩,⟨(R u53 Z2809 53),(R (R Z7271 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4285 u26 26) u90 90),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1181,Z5298,Z1181,Z1181⟩,⟨(R u42 Z2245 42),(R Z6642 u111 111),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z3026 121),(R (R Z7604 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4620,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1582 96),(R (R Z5416 u26 26) u90 90),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6848,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3373,(R (R (R Z7831 u64 64) u111 111) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u109 Z640 109),(R Z4973 u15 15),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u4 Z1831 4),Z5741,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2709,(R (R Z7081 u64 64) u128 128),Z2709,Z2709⟩,Z3721⟩,⟨⟨Z940,(R Z5104 u86 86),Z940,Z940⟩,⟨Z2052,Z6006,Z2052,Z2052⟩,⟨(R u117 Z2847 117),(R (R (R Z7361 u30 30) u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z3910 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4309 u26 26) u90 90),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z5333 u26 26) u90 90),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R Z2292 u106 106),(R (R (R Z6706 u64 64) u111 111) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3094,(R (R Z7677 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z424 65),Z4705,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1643 96),Z5552,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2585,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2585,Z2585⟩,Z3473⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5008 u15 15),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1871,Z5806,Z1871,Z1871⟩,⟨(R u53 Z2732 53),Z7141,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3782⟩,⟨⟨(R u4 Z986 4),(R Z5164 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z6166 u64 64) u128 128),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R Z2906 u128 128),(R Z7444 u30 30),(R Z2906 u128 128),(R Z2906 u128 128)⟩,(R Z4085 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4166 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R (R Z5204 u26 26) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u42 Z2161 42),Z6330,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u121 Z2936 121),Z7490,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R Z279 u78 78) u86 86) u102 102),Z4418,(R (R (R Z279 u78 78) u86 86) u102 102),(R (R (R Z279 u78 78) u86 86) u102 102)⟩,⟨(R u96 Z1439 96),(R (R Z5370 u26 26) u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u14 Z2368 14),(R Z6769 u30 30),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7756 u30 30) u111 111),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4919 u15 15) u86 86),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1761 u102 102),(R Z5660 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2659,(R Z6995 u30 30),Z2659,Z2659⟩,Z3589⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5048 u15 15),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1983,Z5852,Z1983,Z1983⟩,⟨(R u53 Z2759 53),Z7195,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4252,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1156,Z5261,Z1156,Z1156⟩,⟨Z2224,Z6474,Z2224,Z2224⟩,⟨(R (R Z2998 u90 90) u106 106),(R (R Z7577 u64 64) u128 128),(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R u4 Z335 4),Z4548,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1496 u125 125),(R (R Z5403 u26 26) u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2467,(R (R Z6817 u64 64) u128 128),Z2467,Z2467⟩,⟨Z3317,Z7804,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4943 u15 15) u26 26) u90 90),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1805,(R Z5701 u102 102),Z1805,Z1805⟩,⟨Z2694,(R (R Z7052 u64 64) u128 128),Z2694,Z2694⟩,Z3680⟩,⟨⟨Z864,(R (R (R Z5074 u26 26) u86 86) u90 90),Z864,Z864⟩,⟨Z2026,Z5872,Z2026,Z2026⟩,⟨(R u53 Z2819 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4290 u26 26) u90 90),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1207 u32 32),Z5303,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u42 Z2256 42),(R Z6662 u111 111),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u121 Z3037 121),(R (R Z7626 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4673,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1589 96),(R Z5525 u102 102),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6855 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3390,(R (R Z7836 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R Z646 u78 78),(R Z4978 u15 15),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u4 Z1837 4),Z5746,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2715,Z7098,Z2715,Z2715⟩,Z3750⟩,⟨⟨(R Z964 u91 91),(R Z5114 u86 86),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2064,(R (R Z6026 u64 64) u128 128),Z2064,Z2064⟩,⟨Z2878,(R (R Z7394 u64 64) u128 128),Z2878,Z2878⟩,Z3950⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4373 u102 102),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u27 Z1342 27),(R (R Z5338 u26 26) u90 90),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨(R u109 Z2330 109),Z6719,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R Z3101 u128 128),(R (R Z7687 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4714,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5557,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2602,(R Z6898 u111 111),Z2602,Z2602⟩,Z3498⟩,⟨⟨Z734,(R Z5022 u15 15),Z734,Z734⟩,⟨(R u117 Z1909 117),Z5810,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2738 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3789⟩,⟨⟨(R u68 Z999 68),(R Z5181 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6206,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R Z2911 u128 128),Z7453,(R Z2911 u128 128),(R Z2911 u128 128)⟩,(R Z4101 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4182 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,Z5224,Z1077,Z1077⟩,⟨Z2194,(R (R Z6345 u64 64) u128 128),Z2194,Z2194⟩,⟨(R u121 Z2943 121),Z7510,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4493 u102 102),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1469 u30 30),(R (R Z5384 u26 26) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2407,(R (R Z6778 u64 64) u128 128),Z2407,Z2407⟩,⟨Z3230,(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),Z3230,Z3230⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4925 u15 15) u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1765,(R Z5675 u102 102),Z1765,Z1765⟩,⟨Z2663,Z7010,Z2663,Z2663⟩,Z3595⟩,⟨⟨Z793,(R Z5052 u15 15),Z793,Z793⟩,⟨Z1995,Z5860,Z1995,Z1995⟩,⟨(R u53 Z2763 53),(R (R Z7226 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4265 u26 26) u90 90) u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1163,Z5280,Z1163,Z1163⟩,⟨(R Z2236 u111 111),(R (R Z6530 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3002 57),Z7586,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4597,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1530 96),(R (R Z5408 u26 26) u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2477 u64 64),(R (R Z6828 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3335,Z7810,Z3335,Z3335⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4948 u15 15) u26 26) u90 90),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1815,(R Z5706 u102 102),Z1815,Z1815⟩,⟨Z2699,Z7063,Z2699,Z2699⟩,Z3691⟩,⟨⟨(R Z913 u86 86),(R (R (R Z5081 u26 26) u86 86) u90 90),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2030,Z5966,Z2030,Z2030⟩,⟨(R u117 Z2833 117),Z7302,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4297 u26 26) u90 90),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1216 96),Z5308,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2275,(R Z6678 u111 111),Z2275,Z2275⟩,⟨(R Z3073 u64 64),Z7637,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z384,Z4683,Z384,Z384⟩,⟨Z1599,(R Z5531 u102 102),Z1599,Z1599⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6866 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3427,(R (R Z7842 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4996 u15 15) u102 102),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u68 Z1853 68),Z5750,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2721 53),Z7123,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3758⟩,⟨⟨(R Z969 u91 91),(R (R Z5136 u86 86) u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2076,Z6078,Z2076,Z2076⟩,⟨(R Z2883 u64 64),(R (R Z7410 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R (R Z4057 u15 15) u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4385,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u27 Z1347 27),(R (R (R Z5356 u26 26) u90 90) u102 102),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6733,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7722 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4726,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5568,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2610,Z6919,Z2610,Z2610⟩,Z3531⟩,⟨⟨Z742,(R Z5026 u15 15),Z742,Z742⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5814,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2744 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3801⟩,⟨⟨(R u68 Z1008 68),(R Z5186 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6222 u111 111),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2918 57),(R (R Z7460 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4112 u15 15)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27892 ok27892)
