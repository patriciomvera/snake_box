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
private def s33971 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126454441484390) (lf 155653) (lf 155653)) (node (lf 12550791339) (lf 1035945572643422294) (lf 12550791339) (lf 12550791339)) (node (lf 5973368901) (lf 8486529217773582450784) (lf 5973368901) (lf 5973368901)) (node (lf 1859763) (lf 972878684514615352) (lf 1859763) (lf 1859763))) (node (node (lf 11476787339) (lf 1135002771930857477) (lf 11476787339) (lf 11476787339)) (node (lf 1396180759832100886) (lf 1144031961552699436) (lf 1396180759832100886) (lf 1396180759832100886)) (node (lf 6510321741) (lf 118757188722776) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529086) (lf 7674638256163890004000) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 118208171548823) (lf 1080977169192976462) (lf 118208171548823) (lf 118208171548823)) (node (lf 13624713411) (lf 9372026949020989390894) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 13154148420) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506491) (lf 7231979461982978293816) (lf 3506491) (lf 3506491))) (node (node (lf 15100813471) (lf 1144046255204073477) (lf 15100813471) (lf 15100813471)) (node (lf 51132458639373) (lf 1035951066443415628) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194605) (lf 127552744914956) (lf 7584194605) (lf 7584194605)) (lf 3441009))) (node (node (node (lf 1597603) (lf 102263507337260) (lf 1597603) (lf 1597603)) (node (lf 34637904994319) (lf 1080990365010231398) (lf 34637904994319) (lf 34637904994319)) (node (lf 103367511432038939215151174) (lf 9371981942711529554020) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974951) (lf 1044939577087557694) (lf 974951) (lf 974951))) (node (node (lf 113810124972175) (lf 1008908580038639674) (lf 113810124972175) (lf 113810124972175)) (node (lf 11585104751532957843482) (lf 1117024657037197356) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690051105) (lf 1022407285701640218) (lf 53332690051105) (lf 53332690051105)) (node (lf 3383707) (lf 7305658340891777351716) (lf 3383707) (lf 3383707))) (node (node (lf 14563877015) (lf 1117010363385823237) (lf 14563877015) (lf 14563877015)) (node (lf 98531217785703672605851654) (lf 8486430117691059191866) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404901) (lf 14496522328) (lf 132506789404901) (lf 132506789404901)) (node (lf 3440975) (lf 114361826525264) (lf 3440975) (lf 3440975))) (node (node (lf 6778363941) (lf 117658348077100) (lf 6778363941) (lf 6778363941)) (node (lf 100949364581849158054887438) (lf 1144050653250650188) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735143) (lf 855762000834707470) (lf 8523735143) (lf 8523735143)) (lf 3473785))) (node (node (node (lf 1368199) (lf 125351036813319) (lf 1368199) (lf 1368199)) (node (lf 8781442908838841073806) (lf 1035923578652311596) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510288983) (lf 1022399588180606988) (lf 6510288983) (lf 6510288983)) (node (lf 136905775456441) (lf 6125012669280108625942) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5435957261) (lf 1135009369605242938) (lf 5435957261) (lf 5435957261)) (node (lf 8523341883) (lf 927837185985052718) (lf 8523341883) (lf 8523341883)) (node (lf 123709823844512) (lf 1022413883442593828) (lf 123709823844512) (lf 123709823844512)) (node (lf 3490077) (lf 96768163708966) (lf 3490077) (lf 3490077))) (node (node (lf 12550627467) (lf 1117015861950873696) (lf 12550627467) (lf 12550627467)) (node (lf 5436416071) (lf 9298167921729048674362) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052579048063144) (lf 9933258764) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490135) (lf 118760007204926) (lf 3490135) (lf 3490135))) (node (node (lf 8486285992611741450374) (lf 1116988375703683118) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750412365) (lf 9371972923417646891086) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 103364428988442) (lf 1974385) (lf 1974385)) (lf 3473791))) (node (node (node (lf 1646725) (lf 139647037456428) (lf 1646725) (lf 1646725)) (node (lf 1080961229026295952) (lf 126450682921004) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1008925627905540248) (lf 124807187382286) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1711436586065690716) (lf 114359276273686) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10134659219) (lf 136347495530501) (lf 10134659219) (lf 10134659219)) (node (lf 12819341473) (lf 9298122879135705120814) (lf 12819341473) (lf 12819341473)) (node (lf 130307766132933) (lf 1022435874480783408) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178801) (lf 11140841510) (lf 3178801) (lf 3178801))) (node (node (lf 105014032031895) (lf 1080990361923141637) (lf 105014032031895) (lf 105014032031895)) (node (lf 14564335817) (lf 963883575726948428) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 96766418878476) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3506533) (lf 972891875030270032) (lf 3506533) (lf 3506533))) (node (node (lf 15637749927) (lf 125354929586252) (lf 15637749927) (lf 15637749927)) (node (lf 1080987069898670280) (lf 9371954913417183887446) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1085498367919587504) (lf 891802896105521188) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 102265185689658)))) (node (node (node (node (lf 1204357) (lf 131951999639664) (lf 1204357) (lf 1204357)) (node (lf 837765199679471754) (lf 1144031963700510806) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 186923151458386) (lf 8855473106447699329120) (lf 186923151458386) (lf 186923151458386)) (node (lf 16712114405) (lf 104466222317630) (lf 16712114405) (lf 16712114405))) (node (node (lf 5167489035) (lf 1144009971319816197) (lf 5167489035) (lf 5167489035)) (node (lf 466969) (lf 1117015860944044076) (lf 466969) (lf 466969)) (node (lf 1024093) (lf 1859732) (lf 1024093) (lf 1024093)) (node (lf 17114775790) (lf 12617777184) (lf 17114775790) (lf 17114775790))) (node (node (lf 963853893275631750) (lf 1135020364117164037) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8338874188302428700867) (lf 927843783054819386) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 13288366150) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195205) (lf 118759604551736) (lf 3195205) (lf 3195205))) (node (node (lf 2885984291) (lf 1135043454465704056) (lf 2885984291) (lf 2885984291)) (node (lf 100344827939109294114947084) (lf 1144037459110920268) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501005) (lf 81373390684174) (lf 8389501005) (lf 8389501005)) (lf 3539313))) (node (node (node (lf 303109) (lf 5100634119) (lf 303109) (lf 303109)) (node (lf 91277957943850287122169870) (lf 1117024659587399792) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311441748167) (lf 9150666050922397696102) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130775) (lf 13154549828) (lf 16712130775) (lf 16712130775))) (node (node (lf 6420178585566483398790) (lf 1026922978548154426) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103916399583387) (lf 1144050653250650156) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555800657) (lf 1022413883174158368) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260681) (lf 7231952429390097743908) (lf 3260681) (lf 3260681))) (node (node (lf 12416458905) (lf 1135024762768031830) (lf 12416458905) (lf 12416458905)) (node (lf 127008023060679) (lf 9371873833230728282170) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 811102) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244369) (lf 127555966140510) (lf 3244369) (lf 3244369))) (node (node (lf 1026913085091496068) (lf 131951999451180) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 131405666967751) (lf 8855401038958056620110) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735087) (lf 882783598598979598) (lf 8523735087) (lf 8523735087)) (lf 3219847))) (node (node (node (lf 335877) (lf 126450682658823) (lf 335877) (lf 335877)) (node (lf 1450033) (lf 102259682132012) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 124807187365900) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641107641) (lf 87970996813846) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 9731956877) (lf 113254932774917) (lf 9731956877) (lf 9731956877)) (node (lf 12819325087) (lf 1035923578652557358) (lf 12819325087) (lf 12819325087)) (node (lf 827491) (lf 936838889090973732) (lf 827491) (lf 827491)) (node (lf 3277089) (lf 855787294433984550) (lf 3277089) (lf 3277089))) (node (node (lf 6241345549) (lf 1144037459715145824) (lf 6241345549) (lf 6241345549)) (node (lf 5973286981) (lf 9298185936127558189114) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052578913616040) (lf 82472767504396) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3162463) (lf 7674737355146901635140) (lf 3162463) (lf 3162463))) (node (node (lf 1384489) (lf 927843788423544890) (lf 1384489) (lf 1384489)) (node (lf 62128917192781) (lf 9371981930616901648462) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992432) (lf 10335977498) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 9060319237))) (node (node (node (lf 1384601) (lf 927837189676056622) (lf 1384601) (lf 1384601)) (node (lf 20669988900) (lf 139646433067052) (lf 20669988900) (lf 20669988900)) (node (lf 1117015867454455960) (lf 1022435872199081998) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1711436586065690716) (lf 7010510430214329516058) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10403111059) (lf 138547391594572) (lf 10403111059) (lf 10403111059)) (node (lf 12685090993) (lf 8855446057362144362542) (lf 12685090993) (lf 12685090993)) (node (lf 8707908163813707907236) (lf 1022435875017654328) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3391797) (lf 103365904941104) (lf 3391797) (lf 3391797))) (node (node (lf 720663361889681550) (lf 1117019160351539302) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 5302231115) (lf 1080977167783411788) (lf 5302231115) (lf 5302231115)) (node (lf 1941675) (lf 12617613324) (lf 1941675) (lf 1941675)) (node (lf 3424615) (lf 13959413840) (lf 3424615) (lf 3424615))) (node (node (lf 12416589993) (lf 138549069316172) (lf 12416589993) (lf 12416589993)) (node (lf 8855446076609906933904) (lf 9298185951520720978006) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 974947) (lf 828753600833847334) (lf 974947) (lf 974947)) (lf 113260301500421)))) (node (node (node (node (lf 1204359) (lf 138549069316101) (lf 1204359) (lf 1204359)) (node (lf 90673421184014633310388236) (lf 1117015863494377568) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1761367) (lf 9150666047623862812768) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 12617678942) (lf 8523817079) (lf 8523817079))) (node (node (lf 79174300680324) (lf 102263507484730) (lf 79174300680324) (lf 79174300680324)) (node (lf 8120639513) (lf 1080989262411497516) (lf 8120639513) (lf 8120639513)) (node (lf 53332690001999) (lf 1022418280549646358) (lf 53332690001999) (lf 53332690001999)) (node (lf 140204243271870) (lf 108862389141536) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214797335) (lf 1144027564110495822) (lf 2214797335) (lf 2214797335)) (node (lf 109964384813188) (lf 1035930175722324026) (lf 109964384813188) (lf 109964384813188)) (node (lf 66527500755045) (lf 124808529166416) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260743) (lf 936853188714823742) (lf 3260743) (lf 3260743))) (node (node (lf 11476983971) (lf 1144050653854679160) (lf 11476983971) (lf 11476983971)) (node (lf 52232238784583) (lf 1135032458745249868) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980517101) (lf 87970459942926) (lf 16980517101) (lf 16980517101)) (lf 3473779))) (node (node (node (lf 1351813) (lf 117653515894789) (lf 1351813) (lf 1351813)) (node (lf 105015240155303) (lf 1144050655398183032) (lf 105015240155303) (lf 105015240155303)) (node (lf 135804250415255) (lf 9372081023002843512934) (lf 135804250415255) (lf 135804250415255)) (node (lf 2039929) (lf 13959856208) (lf 2039929) (lf 2039929))) (node (node (lf 7600842271574514024582) (lf 1035930177802911802) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 855787295844221082) (lf 7896044228741662457902) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12986944728738600517712) (lf 1022431475360464928) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162383) (lf 7674701308757696561188) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 1144031962157006934) (lf 1269787) (lf 1269787)) (node (lf 127008023109831) (lf 8855401027962940342330) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803301) (lf 7674485122781442850828) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424597) (lf 8117450202418946539582) (lf 3424597) (lf 3424597))) (node (node (lf 1368103) (lf 837765198806204462) (lf 1368103) (lf 1368103)) (node (lf 1071971074416656582) (lf 8412724217184495861838) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16175194319) (lf 720658413683736598) (lf 16175194319) (lf 16175194319)) (lf 3441021))) (node (node (node (lf 1106053) (lf 136347495268357) (lf 1106053) (lf 1106053)) (node (lf 11216124826914660876304) (lf 1026922976333217836) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709622509769) (lf 1022431474018287628) (lf 123709622509769) (lf 123709622509769)) (node (lf 1121531563521802424) (lf 96767089967126) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805715085) (lf 123154228576332) (lf 10805715085) (lf 10805715085)) (node (lf 17114325151) (lf 9150512897748741242926) (lf 17114325151) (lf 17114325151)) (node (lf 1859779) (lf 124807187578918) (lf 1859779) (lf 1859779)) (node (lf 3440941) (lf 7231979452087373643814) (lf 3440941) (lf 3440941))) (node (node (lf 156136825372684) (lf 1080989263820882020) (lf 156136825372684) (lf 156136825372684)) (node (lf 7047159881) (lf 9298194943326812946490) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 87970325725196) (lf 893003) (lf 893003)) (node (lf 3408225) (lf 114362363281476) (lf 3408225) (lf 3408225))) (node (node (lf 3825541157) (lf 1035930179480633402) (lf 3825541157) (lf 3825541157)) (node (lf 101553901350691461298454544) (lf 9298276019115222040654) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192074449) (lf 891800697082265632) (lf 132507192074449) (lf 132507192074449)) (lf 131950321729543))) (node (node (node (lf 1006739467) (lf 1008901982968873006) (lf 1006739467) (lf 1006739467)) (node (lf 2523172) (lf 1135020364117164076) (lf 2523172) (lf 2523172)) (node (lf 14765670554) (lf 124805711036454) (lf 14765670554) (lf 14765670554)) (node (lf 139104597410012) (lf 114359544709146) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 14161240211) (lf 139647037456460) (lf 14161240211) (lf 14161240211)) (node (lf 104466222612656) (lf 8486529190285791756334) (lf 104466222612656) (lf 104466222612656)) (node (lf 57731273252903) (lf 127558584074344) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522869) (lf 114361021104176) (lf 3522869) (lf 3522869))) (node (node (lf 855771350710796430) (lf 1144040757645852677) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1663171) (lf 1008923970718318668) (lf 1663171) (lf 1663171)) (node (lf 1859787) (lf 107761535320076) (lf 1859787) (lf 1859787)) (node (lf 3359083) (lf 14496284760) (lf 3359083) (lf 3359083))) (node (node (lf 1400875) (lf 1026933975342153806) (lf 1400875) (lf 1400875)) (node (lf 680003) (lf 9298194958719975735382) (lf 680003) (lf 680003)) (node (lf 2023669) (lf 1044926382948024358) (lf 2023669) (lf 2023669)) (lf 117658348478550)))) (node (node (node (node (lf 1335435) (lf 139648581034110) (lf 1335435) (lf 1335435)) (node (lf 26941189349415) (lf 1080989265498603620) (lf 26941189349415) (lf 26941189349415)) (node (lf 48934106488855) (lf 9372063005305799114848) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 936853186030469182) (lf 8523800679) (lf 8523800679))) (node (node (lf 9961448974183116652550) (lf 927843786880041018) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1531963) (lf 1080990361923141676) (lf 1531963) (lf 1531963)) (node (lf 1576312652513853518) (lf 1022435872735952918) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3449251) (lf 10738188320) (lf 3449251) (lf 3449251))) (node (node (lf 5973155865) (lf 1035945571099918422) (lf 5973155865) (lf 5973155865)) (node (lf 1630279) (lf 1144016568389828666) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 124809066037336) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440973) (lf 12752224318) (lf 3440973) (lf 3440973))) (node (node (lf 1351717) (lf 95668115193900) (lf 1351717) (lf 1351717)) (node (lf 52232104534087) (lf 1135033558256894028) (lf 52232104534087) (lf 52232104534087)) (node (lf 7584211047) (lf 91268994875406) (lf 7584211047) (lf 7584211047)) (lf 3375481))) (node (node (node (lf 319495) (lf 123154228576300) (lf 319495) (lf 319495)) (node (lf 105015105904807) (lf 927837185984806956) (lf 105015105904807) (lf 105015105904807)) (node (lf 9076770979996205891734) (lf 9372081032898448162936) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693419988264353848) (lf 1044956069761974364) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 3288473615) (lf 1080966174210916410) (lf 3288473615) (lf 3288473615)) (node (lf 16980091067) (lf 8855274920576303972398) (lf 16980091067) (lf 16980091067)) (node (lf 123709890896033) (lf 1044959918857977888) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162391) (lf 107763145932836) (lf 3162391) (lf 3162391))) (node (node (lf 102815008776331) (lf 1035951068658057312) (lf 102815008776331) (lf 102815008776331)) (node (lf 8486466157489772093574) (lf 8412724206189379584058) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835899561) (lf 936830095749414924) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359063) (lf 8117504245614475083838) (lf 3359063) (lf 3359063))) (node (node (lf 96218610196643) (lf 1008901984646594606) (lf 96218610196643) (lf 96218610196643)) (node (lf 1071971074416623758) (lf 9371954909019137376334) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040911023) (lf 891795199524126742) (lf 16040911023) (lf 16040911023)) (lf 3359103))) (node (node (node (lf 1646727) (lf 138547391594540) (lf 1646727) (lf 1646727)) (node (lf 16174686383) (lf 1144016568389681196) (lf 16174686383) (lf 16174686383)) (node (lf 136903762043033) (lf 15234859020) (lf 136903762043033) (lf 136903762043033)) (node (lf 1024123) (lf 103364160110614) (lf 1024123) (lf 1024123))) (node (node (lf 14027071633) (lf 126450682920965) (lf 14027071633) (lf 14027071633)) (node (lf 140200551768223) (lf 8412679163596036030510) (lf 140200551768223) (lf 140200551768223)) (node (lf 13134568226422340206660) (lf 1044959919260631078) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3408175) (lf 108862791794726) (lf 3408175) (lf 3408175))) (node (node (lf 105014166282395) (lf 1135032459349426276) (lf 105014166282395) (lf 105014166282395)) (node (lf 15638012103) (lf 9372026955618059157562) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 90169349013516) (lf 909355) (lf 909355)) (node (lf 3375461) (lf 114362497499206) (lf 3375461) (lf 3375461))) (node (node (lf 7046897705) (lf 1144016570537721914) (lf 7046897705) (lf 7046897705)) (node (lf 123709085573265) (lf 8486511197877514797142) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057856689) (lf 10738630688) (lf 132507057856689) (lf 132507057856689)) (lf 10604306476))) (node (node (node (lf 10403029131) (lf 1035923580733145134) (lf 10403029131) (lf 10403029131)) (node (lf 7986470969) (lf 1035945568885194796) (lf 7986470969) (lf 7986470969)) (node (lf 1810525) (lf 12617678947) (lf 1810525) (lf 1810525)) (node (lf 1139544861982818492) (lf 127553684439066) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10201768068) (lf 1026933971449659397) (lf 10201768068) (lf 10201768068)) (node (lf 103366442483872) (lf 9298194936729743179822) (lf 103366442483872) (lf 103366442483872)) (node (lf 108203214782563297027211302) (lf 990896378270679102) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359035) (lf 855787295641944120) (lf 3359035) (lf 3359035))) (node (node (lf 10805829785) (lf 1117024658043895920) (lf 10805829785) (lf 10805829785)) (node (lf 51132458688525) (lf 1117010363385823308) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941613) (lf 118756651761676) (lf 1941613) (lf 1941613)) (lf 3539307)) (node (node (lf 3959775267) (lf 1135020366399242318) (lf 3959775267) (lf 3959775267)) (node (lf 14430134419) (lf 9372026971011221946454) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 936845489449074736) (lf 2023651) (lf 2023651)) (lf 125354929586181))))) (node (node (node (node (node (lf 548869) (lf 126454441500774) (lf 548869) (lf 548869)) (node (lf 11745452171) (lf 1080981568917209174) (lf 11745452171) (lf 11745452171)) (node (lf 6241804357) (lf 8855464099248444571744) (lf 6241804357) (lf 6241804357)) (node (lf 1728691) (lf 990893083024130104) (lf 1728691) (lf 1728691))) (node (node (lf 13624270987) (lf 1135002772535476270) (lf 13624270987) (lf 13624270987)) (node (lf 1396180759831953430) (lf 1026943867054456876) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 8389402717) (lf 120956211978332) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902398014) (lf 96767761055776) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 118208171532435) (lf 1080977169327194190) (lf 118208171532435) (lf 118208171532435)) (node (lf 14161584323) (lf 9298276001523035996206) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394310) (lf 15235317828) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522875) (lf 7969849224932702535736) (lf 3522875) (lf 3522875))) (node (node (lf 15100813465) (lf 1144046255673950320) (lf 15100813465) (lf 15100813465)) (node (lf 100344827939109294114947140) (lf 1080987063388209228) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501029) (lf 720657313769455630) (lf 8389501029) (lf 8389501029)) (lf 3457393))) (node (node (node (lf 7158066364012550996100) (lf 102263641554988) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637770743823) (lf 1117019162029260902) (lf 34637770743823) (lf 34637770743823)) (node (lf 103367511432038939215151126) (lf 9372026978707803340900) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974935) (lf 12751896638) (lf 974935) (lf 974935))) (node (node (lf 113811198713999) (lf 1008908577555300359) (lf 113811198713999) (lf 113811198713999)) (node (lf 105016045559987) (lf 1135039055815114796) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332690018385) (lf 124807187480602) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178761) (lf 91270471270436) (lf 3178761) (lf 3178761))) (node (node (lf 10805780629) (lf 1117010363385823239) (lf 10805780629) (lf 10805780629)) (node (lf 98531217821732469624815622) (lf 8855364999165921312826) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835916005) (lf 14764761180) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457359) (lf 13960183888) (lf 3457359) (lf 3457359))) (node (node (lf 88255274378863047984037892) (lf 123155906297900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100949364644900102929465358) (lf 1144052852273938508) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927759) (lf 104463134605326) (lf 7449927759) (lf 7449927759)) (lf 3506553))) (node (node (node (lf 1630343) (lf 125353386082348) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715651726) (lf 1080959575597105196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5973401673) (lf 1022401787203895308) (lf 5973401673) (lf 5973401673)) (node (lf 136905775325369) (lf 7010456384819777716246) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288604689) (lf 1135009369739460666) (lf 3288604689) (lf 3288604689)) (node (lf 69823216705583) (lf 963865983540887598) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709823778976) (lf 1022418281489170468) (lf 123709823778976) (lf 123709823778976)) (node (lf 3522845) (lf 846777896155938854) (lf 3522845) (lf 3522845))) (node (node (lf 837756402512576650) (lf 1135030259721961477) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5973286983) (lf 9371954898024021098554) (lf 5973286983) (lf 5973286983)) (node (lf 8855486620552901755048) (lf 6051207673089068548108) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178841) (lf 120959030493246) (lf 3178841) (lf 3178841))) (node (node (lf 1035920284480454790) (lf 1135002774213197870) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62127843434573) (lf 8855473096552094679118) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 855768601528352794) (lf 62129856913489) (lf 62129856913489)) (lf 3506559))) (node (node (node (lf 1253521) (lf 837765197128482862) (lf 1253521) (lf 1253521)) (node (lf 12550824099) (lf 131948912148524) (lf 12550824099) (lf 12550824099)) (node (lf 1117015867454570648) (lf 1022425976594284558) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 208915598884972) (lf 120956346138646) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10403094675) (lf 136348368306252) (lf 10403094675) (lf 10403094675)) (node (lf 12819308721) (lf 9371909855430677545006) (lf 12819308721) (lf 12819308721)) (node (lf 128108474179749) (lf 15235153968) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260721) (lf 7969822198936891752496) (lf 3260721) (lf 3260721))) (node (node (lf 105014032031887) (lf 1080990363332509798) (lf 105014032031887) (lf 105014032031887)) (node (lf 15638077641) (lf 1008919572671742028) (lf 15638077641) (lf 15638077641)) (node (lf 1958125) (lf 101164465455116) (lf 1958125) (lf 1958125)) (node (lf 3539301) (lf 118761215164496) (lf 3539301) (lf 3539301))) (node (node (lf 11879653541) (lf 126454441230412) (lf 11879653541) (lf 11879653541)) (node (lf 1008921229322158224) (lf 8486529212276024311894) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1085498367919390896) (lf 990882087907852324) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 10603823109)))) (node (node (node (node (lf 1335429) (lf 136350046027781) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 1026943870946803808) (lf 24741897609229) (lf 24741897609229)) (node (lf 186922882973764) (lf 9150621011627589025888) (lf 186922882973764) (lf 186922882973764)) (node (lf 16980549861) (lf 107764757200964) (lf 16980549861) (lf 16980549861))) (node (node (lf 5167521805) (lf 1144009971790233646) (lf 5167521805) (lf 5167521805)) (node (lf 991289) (lf 1135030259721961516) (lf 991289) (lf 991289)) (node (lf 8389369933) (lf 1022405086409916438) (lf 8389369933) (lf 8389369933)) (node (lf 140204243271870) (lf 7231979448788838760480) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 963857191877664902) (lf 1135020364721520718) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1613893) (lf 963872580610654266) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 15235334214) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293509) (lf 120958627840056) (lf 3293509) (lf 3293509))) (node (node (lf 11208532131) (lf 1135043454599921784) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939107644646129676) (lf 1035953265466703948) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389500973) (lf 9933275150) (lf 8389500973) (lf 8389500973)) (lf 3359091))) (node (node (node (lf 565253) (lf 9060319276) (lf 565253) (lf 565253)) (node (lf 91277957943849737030778894) (lf 1135039058096914544) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311441748119) (lf 9298240003512342544486) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783975) (lf 108861584031814) (lf 17114783975) (lf 17114783975))) (node (node (lf 7600770206283894702214) (lf 1026922976333217799) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015911276699) (lf 1144052852273938476) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555800609) (lf 1022418281220735008) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293449) (lf 855787294299766820) (lf 3293449) (lf 3293449))) (node (node (lf 14563942553) (lf 1135024762902249558) (lf 14563942553) (lf 14563942553)) (node (lf 118211393151171) (lf 8265105217603160948794) (lf 118211393151171) (lf 118211393151171)) (node (lf 132506789404841) (lf 1859678) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260753) (lf 1540190) (lf 3260753) (lf 3260753))) (node (node (lf 1026913085091496068) (lf 136350046027820) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114912858267791) (lf 9150548944137946316878) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 108861181181966) (lf 7449731119) (lf 7449731119)) (lf 3375485))) (node (node (node (lf 598021) (lf 126452897726508) (lf 598021) (lf 598021)) (node (lf 62125695688749) (lf 927843783054671916) (lf 62125695688749) (lf 62125695688749)) (node (lf 8120967257) (lf 1022421578413490188) (lf 8120967257) (lf 8120967257)) (node (lf 136904835801273) (lf 846766899965755414) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805715087) (lf 113258623778892) (lf 10805715087) (lf 10805715087)) (node (lf 17114325179) (lf 1135002771931103278) (lf 17114325179) (lf 17114325179)) (node (lf 843875) (lf 1044959919126413348) (lf 843875) (lf 843875)) (node (lf 3309861) (lf 882808892198256678) (lf 3309861) (lf 3309861))) (node (node (lf 6241394701) (lf 1035953265466703877) (lf 6241394701) (lf 6241394701)) (node (lf 7047028805) (lf 9371972912422530613306) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 84671790792716) (lf 909421) (lf 909421)) (node (lf 3277151) (lf 891820484667686980) (lf 3277151) (lf 3277151))) (node (node (lf 2751782949) (lf 963872585442574394) (lf 2751782949) (lf 2751782949)) (node (lf 62127843418129) (lf 9150666037728258162766) (lf 62127843418129) (lf 62127843418129)) (node (lf 111225344864161882050265136) (lf 828750302298964000) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 113258757996549))) (node (node (node (lf 1646745) (lf 963865983540641797) (lf 1646745) (lf 1646745)) (node (lf 20669988900) (lf 1008919572671741996) (lf 20669988900) (lf 20669988900)) (node (lf 14832787611) (lf 15234875406) (lf 14832787611) (lf 14832787611)) (node (lf 208915598770268) (lf 96767358402586) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 12013723795) (lf 138547525812300) (lf 12013723795) (lf 12013723795)) (node (lf 12685090977) (lf 9150593962542034059310) (lf 12685090977) (lf 12685090977)) (node (lf 9003056068993060733092) (lf 12348842040) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424565) (lf 12617908272) (lf 3424565) (lf 3424565))) (node (node (lf 855771900802187414) (lf 1135033558256893957) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13893198019) (lf 1117005965339246668) (lf 13893198019) (lf 13893198019)) (node (lf 1958115) (lf 8117423153333391573004) (lf 1958115) (lf 1958115)) (node (lf 3457383) (lf 127557308317776) (lf 3457383) (lf 3457383))) (node (node (lf 15637815465) (lf 139648580960332) (lf 15637815465) (lf 15637815465)) (node (lf 1080987069898621072) (lf 9371972927815693402198) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 974931) (lf 103365234294822) (lf 974931) (lf 974931)) (lf 113260301500423)))) (node (node (node (node (lf 1335431) (lf 138549069406332) (lf 1335431) (lf 1335431)) (node (lf 11068532859376786292748) (lf 1135030262003892320) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 48934106587207) (lf 9298240000213807661152) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147495) (lf 1540244) (lf 8121147495) (lf 8121147495))) (node (node (lf 9463480452) (lf 102263641702458) (lf 9463480452) (lf 9463480452)) (node (lf 16711622825) (lf 1117018059967332396) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 124807187447830) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162371) (lf 114359947362336) (lf 3162371) (lf 3162371))) (node (node (lf 3825410071) (lf 1008923973335646294) (lf 3825410071) (lf 3825410071)) (node (lf 1026930679425286276) (lf 1080966172667117626) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642343) (lf 13959454800) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342663) (lf 972881985733853246) (lf 3342663) (lf 3342663))) (node (node (lf 12013854883) (lf 1144052852273938437) (lf 12013854883) (lf 12013854883)) (node (lf 61028331806791) (lf 1144039658134208588) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980484325) (lf 6125057700878335901710) (lf 16980484325) (lf 16980484325)) (lf 3506547))) (node (node (node (lf 1613957) (lf 117656670355500) (lf 1613957) (lf 1613957)) (node (lf 97318524477583) (lf 1144052854421438588) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108004270019068102) (lf 9298276037806919712880) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 66527500640313) (lf 118757188681816) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1187857) (lf 1035930175722176519) (lf 1187857) (lf 1187857)) (node (lf 855787295844155546) (lf 8264979110216524578862) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12986944728738600517664) (lf 1022435873407041568) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244303) (lf 104464611000356) (lf 3244303) (lf 3244303))) (node (node (lf 3959644171) (lf 1026943869269082208) (lf 3959644171) (lf 3959644171)) (node (lf 7896134315035445444742) (lf 9150548933142830039098) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789388489) (lf 828743704692326412) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473749) (lf 8560172060188781084734) (lf 3473749) (lf 3473749))) (node (node (lf 6912548903) (lf 95668115439662) (lf 6912548903) (lf 6912548903)) (node (lf 936862535504150670) (lf 8486511193479468286030) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175194287) (lf 747680011448008726) (lf 16175194287) (lf 16175194287)) (lf 3473789))) (node (node (node (lf 1187975) (lf 136348368306220) (lf 1187975) (lf 1187975)) (node (lf 11879702697) (lf 1035930175722176556) (lf 11879702697) (lf 11879702697)) (node (lf 136904298930391) (lf 124803965763596) (lf 136904298930391) (lf 136904298930391)) (node (lf 9187586568371679461560) (lf 846777895082197014) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11879456909) (lf 123154362794060) (lf 11879456909) (lf 11879456909)) (node (lf 105015911243935) (lf 9298086850338686091310) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859747) (lf 1022425978204897318) (lf 1859747) (lf 1859747)) (node (lf 3457325) (lf 8560145025396877279270) (lf 3457325) (lf 3457325))) (node (node (lf 156136825421836) (lf 1117018059967332357) (lf 156136825421836) (lf 156136825421836)) (node (lf 13490512069) (lf 9371981919621785370682) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 846766899294666764) (lf 892971) (lf 892971)) (node (lf 3440993) (lf 120959433146436) (lf 3440993) (lf 3440993))) (node (node (lf 7046766629) (lf 1080966175754420282) (lf 7046766629) (lf 7046766629)) (node (lf 123709085573321) (lf 9372062995410194464846) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192074417) (lf 936836693356052512) (lf 132507192074417) (lf 132507192074417)) (lf 138547525812229))) (node (node (node (lf 2885787659) (lf 1008901983103090734) (lf 2885787659) (lf 2885787659)) (node (lf 20669988900) (lf 1144027563506122796) (lf 20669988900) (lf 20669988900)) (node (lf 14765605018) (lf 91269398224934) (lf 14765605018) (lf 14765605018)) (node (lf 139104597409980) (lf 118757591285786) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 83572884127876) (lf 963883575726948357) (lf 83572884127876) (lf 83572884127876)) (node (lf 104466222612640) (lf 9150611976940543574062) (lf 104466222612640) (lf 104466222612640)) (node (lf 108203214782563847118798918) (lf 1540195) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408183) (lf 118759067680816) (lf 3408183) (lf 3408183))) (node (node (lf 1318945) (lf 1144040758115811430) (lf 1318945) (lf 1318945)) (node (lf 1663115) (lf 1026938369496236108) (lf 1663115) (lf 1663115)) (node (lf 1859755) (lf 108861046964236) (lf 1859755) (lf 1859755)) (node (lf 3391851) (lf 14764720220) (lf 3391851) (lf 3391851))) (node (node (lf 3154485291) (lf 1035941174596911182) (lf 3154485291) (lf 3154485291)) (node (lf 679955) (lf 9371981935014948159574) (lf 679955) (lf 679955)) (node (lf 2007267) (lf 11141283878) (lf 2007267) (lf 2007267)) (lf 123155906297861)))) (node (node (node (node (lf 1597579) (lf 95666437472300) (lf 1597579) (lf 1597579)) (node (lf 26941189349391) (lf 1117018062517633124) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232641470535) (lf 9372081019704308629600) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523800663) (lf 972881983049498686) (lf 8523800663) (lf 8523800663))) (node (node (lf 9961593089371192508422) (lf 963872580610506757) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1414197357364863018) (lf 1117019159478976556) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 1843297) (lf 1022438071759241238) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 127554087092256) (lf 3482023) (lf 3482023))) (node (node (lf 10268893333) (lf 1080981565829988357) (lf 10268893333) (lf 10268893333)) (node (lf 56630687899719) (lf 7896134307331279798330) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738601) (lf 1044959922616074328) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457357) (lf 13154877508) (lf 3457357) (lf 3457357))) (node (node (lf 6778298403) (lf 102265185058860) (lf 6778298403) (lf 6778298403)) (node (lf 43435743043599) (lf 1144040757645852748) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523751535) (lf 96766553096206) (lf 8523751535) (lf 8523751535)) (lf 3408249))) (node (node (node (lf 581639) (lf 123154362794028) (lf 581639) (lf 581639)) (node (lf 105015105872015) (lf 963865983540641836) (lf 105015105872015) (lf 105015105872015)) (node (lf 1108004270018969750) (lf 1022395190134030348) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 13872496543862660726840) (lf 14765162588) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5435957263) (lf 1116994971095728186) (lf 5435957263) (lf 5435957263)) (node (lf 16912982202) (lf 9150422825756193669166) (lf 16912982202) (lf 16912982202)) (node (lf 123709622460577) (lf 10738229280) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326231) (lf 114360215797796) (lf 3326231) (lf 3326231))) (node (node (lf 10671579275) (lf 1080987064797626464) (lf 10671579275) (lf 10671579275)) (node (lf 8486466157489704943750) (lf 8486511182484352008250) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803273) (lf 972858892768444428) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408215) (lf 936853182406590526) (lf 3408215) (lf 3408215))) (node (node (lf 127004935774371) (lf 1026916383156109358) (lf 127004935774371) (lf 127004935774371)) (node (lf 1071970524325265550) (lf 8486529207877977800782) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114718415) (lf 82473304965142) (lf 17114718415) (lf 17114718415)) (lf 3383707))) (node (node (node (lf 1187973) (lf 138547525812268) (lf 1187973) (lf 1187973)) (node (lf 132503030849681) (lf 113254932774956) (lf 132503030849681) (lf 132503030849681)) (node (lf 136904298930377) (lf 1022405085873045518) (lf 136904298930377) (lf 136904298930377)) (node (lf 1040507) (lf 12617695254) (lf 1040507) (lf 1040507))) (node (node (lf 14027202705) (lf 126452763508812) (lf 14027202705) (lf 14027202705)) (node (lf 1144019321196232862) (lf 8486466139891008454702) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 13134568226422340206628) (lf 15235072038) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3440943) (lf 114360350015526) (lf 3440943) (lf 3440943))) (node (node (lf 105014166282391) (lf 1144039658134208517) (lf 105014166282391) (lf 105014166282391)) (node (lf 14027399365) (lf 9298276008120105762874) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 846767998806310924) (lf 811083) (lf 811083)) (node (lf 3391845) (lf 972886377472131142) (lf 3391845) (lf 3391845))) (node (node (lf 11342766245) (lf 113260301500492) (lf 11342766245) (lf 11342766245)) (node (lf 132505178595473) (lf 8855446079352376918102) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057660081) (lf 747687708029403172) (lf 132507057660081) (lf 132507057660081)) (lf 95668115906606))) (node (node (node (lf 11476770955) (lf 1080959577006932014) (lf 11476770955) (lf 11476770955)) (node (lf 3825524759) (lf 1080981565829988396) (lf 3825524759) (lf 3825524759)) (node (lf 6510321741) (lf 15235252372) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 90170691190816) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 1026933973664432206) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 9371981913024715604014) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 1044959920871243838) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391803) (lf 882808893406216248) (lf 3391803) (lf 3391803))) (node (node (lf 123705863954585) (lf 1135039055815114757) (lf 123705863954585) (lf 123705863954585)) (node (lf 51132727140421) (lf 1135024762163740748) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194661) (lf 990868890144440332) (lf 7584194661) (lf 7584194661)) (lf 3285391)) (node (node (lf 3959775243) (lf 1144027565653999694) (lf 3959775243) (lf 3959775243)) (node (lf 1728707) (lf 9298276023513268551766) (lf 1728707) (lf 1728707)) (node (lf 2023635) (lf 11812372528) (lf 2023635) (lf 2023635)) (lf 125354929856612))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 131951999451141) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758563) (lf 1117010365936238678) (lf 12550758563) (lf 12550758563)) (node (lf 6241853509) (lf 9150612004428334268512) (lf 6241853509) (lf 6241853509)) (node (lf 1108019663920054450) (lf 101165002637368) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 11476885643) (lf 1135002771930857479) (lf 11476885643) (lf 11476885643)) (node (lf 1515577) (lf 1035951066443415596) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 9932922974) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544365527102) (lf 101165807632416) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 711652314142883974) (lf 1117005966212005966) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 13624729795) (lf 9372062977818008420398) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 1022435875957178438) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3350935) (lf 104465953177656) (lf 3350935) (lf 3350935))) (node (node (lf 15100813457) (lf 1144046255808168048) (lf 15100813457) (lf 15100813457)) (node (lf 100344237589254090412032012) (lf 1117015860944044108) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315693645) (lf 747678911533727758) (lf 7315693645) (lf 7315693645)) (lf 3482023))) (node (node (node (lf 1089541) (lf 5100634117) (lf 1089541) (lf 1089541)) (node (lf 34637770711055) (lf 1135033560538775654) (lf 34637770711055) (lf 34637770711055)) (node (lf 103367511405016791359471638) (lf 9372063007504822370404) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114800375) (lf 891820488291565636) (lf 17114800375) (lf 17114800375))) (node (node (lf 96217938911371) (lf 1008908580172857402) (lf 96217938911371) (lf 96217938911371)) (node (lf 105016045559963) (lf 1144046255204073516) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690018337) (lf 1022407286104293408) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211529) (lf 846777896021721124) (lf 3211529) (lf 3211529))) (node (node (lf 12416393365) (lf 1117010364392734806) (lf 12416393365) (lf 12416393365)) (node (lf 118211393167559) (lf 9150512904345811009594) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108608659625) (lf 15235514460) (lf 128108608659625) (lf 128108608659625)) (node (lf 3490127) (lf 14497054808) (lf 3490127) (lf 3490127))) (node (node (lf 125905424130211) (lf 125354929586220) (lf 125905424130211) (lf 125905424130211)) (node (lf 114912858300615) (lf 8265105228598277226574) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449927727) (lf 7305793436785970806798) (lf 7449927727) (lf 7449927727)) (lf 3539321))) (node (node (node (lf 139269) (lf 126450682658821) (lf 139269) (lf 139269)) (node (lf 8781505959783715618958) (lf 1135002771930857516) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120901719) (lf 1022407284762116108) (lf 8120901719) (lf 8120901719)) (node (lf 136905641238745) (lf 6125039690877872898070) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5436088337) (lf 1144016568860000314) (lf 5436088337) (lf 5436088337)) (node (lf 8523341871) (lf 1008901980485681198) (lf 8523341871) (lf 8523341871)) (node (lf 123709555343520) (lf 124807187562532) (lf 123709555343520) (lf 123709555343520)) (node (lf 3178785) (lf 7010591501604692099110) (lf 3178785) (lf 3178785))) (node (node (lf 2214813709) (lf 1135030260326170720) (lf 2214813709) (lf 2214813709)) (node (lf 7047028807) (lf 8486529196882861523002) (lf 7047028807) (lf 7047028807)) (node (lf 9150634525732254580904) (lf 6124994649384040972300) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227993) (lf 12751454270) (lf 3227993) (lf 3227993))) (node (node (lf 1035923583082487942) (lf 1144009973467955246) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535523155985) (lf 9150621001731984375886) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129454063665) (lf 972862191840198682) (lf 62129454063665) (lf 62129454063665)) (lf 3539327))) (node (node (node (lf 1384593) (lf 837765197262700590) (lf 1384593) (lf 1384593)) (node (lf 12550824083) (lf 136347495530540) (lf 12550824083) (lf 12550824083)) (node (lf 1117012018962432152) (lf 936826794463068174) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 208915598884956) (lf 10067099670) (lf 208915598884956) (lf 208915598884956))) (node (node (lf 12013707411) (lf 136348502523980) (lf 12013707411) (lf 12013707411)) (node (lf 12819308705) (lf 8412724199592309817390) (lf 12819308705) (lf 12819308705)) (node (lf 9003074085041039229124) (lf 124807187726392) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309873) (lf 101166881374256) (lf 3309873) (lf 3309873))) (node (node (lf 105014031999119) (lf 1080990363466727526) (lf 105014031999119) (lf 105014031999119)) (node (lf 15638143177) (lf 1026933971449659468) (lf 15638143177) (lf 15638143177)) (node (lf 1941731) (lf 855787292689154060) (lf 1941731) (lf 1941731)) (node (lf 3359079) (lf 990906273539784784) (lf 3359079) (lf 3359079))) (node (node (lf 12416524453) (lf 131951999451212) (lf 12416524453) (lf 12416524453)) (node (lf 1080978823360086160) (lf 8855464093750886432854) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1085498367650955440) (lf 11007066148) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 10604290124)))) (node (node (node (node (lf 1597573) (lf 136350046134392) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 1035951070201561184) (lf 26941055082509) (lf 26941055082509)) (node (lf 186923151409220) (lf 9298194964217533874272) (lf 186923151409220) (lf 186923151409220)) (node (lf 138555110105316) (lf 114361826967632) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5167751181) (lf 1144009971924451374) (lf 5167751181) (lf 5167751181)) (node (lf 8120639529) (lf 1144037459110920236) (lf 8120639529) (lf 8120639529)) (node (lf 16980386013) (lf 1022407285433204758) (lf 16980386013) (lf 16980386013)) (node (lf 17114775742) (lf 104464342564896) (lf 17114775742) (lf 17114775742))) (node (node (lf 963857191810515078) (lf 1135020364855738446) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 6778626117) (lf 1008908577555447866) (lf 6778626117) (lf 6778626117)) (node (lf 1908841) (lf 1022435876628267088) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 12348801080) (lf 3162439) (lf 3162439))) (node (node (lf 11476967587) (lf 1144050653250650117) (lf 11476967587) (lf 11476967587)) (node (lf 100344827939109294114897932) (lf 1080989262411497548) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315497005) (lf 7305586271203111387150) (lf 7315497005) (lf 7315497005)) (lf 3391859))) (node (node (node (lf 1155205) (lf 113254932512773) (lf 1155205) (lf 1155205)) (node (lf 97318524510375) (lf 1144046257351671920) (lf 97318524510375) (lf 97318524510375)) (node (lf 135804250415303) (lf 9372026979807314968678) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783959) (lf 13288767558) (lf 17114783959) (lf 17114783959))) (node (node (lf 7600842263877932630150) (lf 1026922978682372154) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015911211163) (lf 837765193303277614) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555735073) (lf 1022424878290599968) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326217) (lf 12617809956) (lf 3326217) (lf 3326217))) (node (node (lf 14564139161) (lf 1144031961552699397) (lf 14564139161) (lf 14564139161)) (node (lf 127007486173379) (lf 8412679170193105797178) (lf 127007486173379) (lf 127007486173379)) (node (lf 136904835915977) (lf 15571116136) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375445) (lf 15570796648) (lf 3375445) (lf 3375445))) (node (node (lf 125355399856260) (lf 138549069316140) (lf 125355399856260) (lf 125355399856260)) (node (lf 113813078204559) (lf 9298122896727891165262) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 114358739402766) (lf 16175194343) (lf 16175194343)) (lf 3391869))) (node (node (node (lf 598033) (lf 131948911886341) (lf 598033) (lf 598033)) (node (lf 11215841098488869093392) (lf 963872580610506796) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510288921) (lf 882782501033508876) (lf 6510288921) (lf 6510288921)) (node (lf 1121531563521933528) (lf 846767999477399574) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11879456911) (lf 117653516156933) (lf 11879456911) (lf 11879456911)) (node (lf 12819226783) (lf 1144009971320061998) (lf 12819226783) (lf 12819226783)) (node (lf 1876195) (lf 15235055652) (lf 1876195) (lf 1876195)) (node (lf 3162411) (lf 891816091453014054) (lf 3162411) (lf 3162411))) (node (node (lf 156136825421850) (lf 1035953267547095140) (lf 156136825421850) (lf 156136825421850)) (node (lf 5973352521) (lf 8855473085556978401338) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 6493974566855176880140) (lf 893027) (lf 893027)) (node (lf 3318163) (lf 108864805060676) (lf 3318163) (lf 3318163))) (node (node (lf 7046766631) (lf 1008908581716361274) (lf 7046766631) (lf 7046766631)) (node (lf 101553310987325458780586000) (lf 9298239990318203011150) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510795824) (lf 103364831641632) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 117656804573189))) (node (node (node (lf 1646761) (lf 963865986695086126) (lf 1646761) (lf 1646761)) (node (lf 2523192) (lf 1026933971449659436) (lf 2523192) (lf 2523192)) (node (lf 14832722075) (lf 82473305006102) (lf 14832722075) (lf 14832722075)) (node (lf 139104664395965) (lf 12617728026) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14161207443) (lf 139646433067013) (lf 14161207443) (lf 14161207443)) (node (lf 12685025441) (lf 9298167915131978907694) (lf 12685025441) (lf 12685025441)) (node (lf 9003074083391570215076) (lf 15235219512) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473717) (lf 7231979457584931782704) (lf 3473717) (lf 3473717))) (node (node (lf 855771900802187406) (lf 1135033558861054054) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1695947) (lf 1135020364117164108) (lf 1695947) (lf 1695947)) (node (lf 1958091) (lf 104463000387596) (lf 1958091) (lf 1958091)) (node (lf 3539303) (lf 990910671586295896) (lf 3539303) (lf 3539303))) (node (node (lf 15637881001) (lf 963883580558852174) (lf 15637881001) (lf 15637881001)) (node (lf 1728595) (lf 8855473100950141190230) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 855775198598119462) (lf 811091) (lf 811091)) (lf 113260301967438)))) (node (node (node (node (lf 1597575) (lf 139648580960261) (lf 1597575) (lf 1597575)) (node (lf 11068532857727317475340) (lf 1144037461258649696) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232775721031) (lf 9372026976508780085344) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 882809990501924926) (lf 8121147479) (lf 8121147479))) (node (node (lf 9664831620) (lf 927843783054671877) (lf 9664831620) (lf 9664831620)) (node (lf 16711622809) (lf 1135032458745249836) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701903) (lf 1022425977131155478) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293443) (lf 118757993938976) (lf 3293443) (lf 3293443))) (node (node (lf 3825475609) (lf 1026938369496236037) (lf 3825475609) (lf 3825475609)) (node (lf 125357547602052) (lf 1116994970222952506) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129454243913) (lf 15235416144) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375437) (lf 104466221875262) (lf 3375437) (lf 3375437))) (node (node (lf 12013887651) (lf 1144052852743716988) (lf 12013887651) (lf 12013887651)) (node (lf 44535523106831) (lf 1080990361923141708) (lf 44535523106831) (lf 44535523106831)) (node (lf 138554573168868) (lf 7674584203072756809742) (lf 138554573168868) (lf 138554573168868)) (lf 3539315))) (node (node (node (lf 122887) (lf 117653515894791) (lf 122887) (lf 122887)) (node (lf 105015240155279) (lf 837765192095219756) (lf 105015240155279) (lf 105015240155279)) (node (lf 972895731106496662) (lf 9372063014101892137072) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1693419988264484952) (lf 14496727128) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1140973581) (lf 1035930177937129530) (lf 1140973581) (lf 1140973581)) (node (lf 846779546229620890) (lf 8412553062806469427246) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709890961617) (lf 1022438072430329888) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293455) (lf 7674728330355460833316) (lf 3293455) (lf 3293455))) (node (node (lf 102815008776339) (lf 1026943869403299936) (lf 102815008776339) (lf 102815008776339)) (node (lf 8486430125394151096454) (lf 9298122885732774887482) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388457) (lf 103364026269708) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490133) (lf 107764890763326) (lf 3490133) (lf 3490133))) (node (node (lf 6912532515) (lf 927837191353778222) (lf 6912532515) (lf 6912532515)) (node (lf 8781587041621250719886) (lf 8855446074954330406990) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718439) (lf 828744804740825110) (lf 17114718439) (lf 17114718439)) (lf 3506557))) (node (node (node (lf 1253511) (lf 136348502523948) (lf 1253511) (lf 1253511)) (node (lf 132503030849705) (lf 1080966172666970156) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709622509721) (lf 1044959917515800588) (lf 123709622509721) (lf 123709622509721)) (node (lf 1121531562716496056) (lf 101165136543766) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14026940557) (lf 125351037075461) (lf 14026940557) (lf 14026940557)) (node (lf 140200551866543) (lf 9371873826633658515502) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876069) (lf 936839988602601510) (lf 1876069) (lf 1876069)) (node (lf 3506477) (lf 104464745218086) (lf 3506477) (lf 3506477))) (node (node (lf 88521357615255) (lf 1117018060839911524) (lf 88521357615255) (lf 88521357615255)) (node (lf 14027399367) (lf 9150666026733141884986) (lf 14027399367) (lf 14027399367)) (node (lf 909411) (lf 7231862344203410636812) (lf 909411) (lf 909411)) (node (lf 3490145) (lf 13154107460) (lf 3490145) (lf 3490145))) (node (node (lf 3825606697) (lf 1116994972773449786) (lf 3825606697) (lf 3825606697)) (node (lf 132505178595529) (lf 9372081009808703979598) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507191877809) (lf 972865490375082016) (lf 132507191877809) (lf 132507191877809)) (lf 139647037456389))) (node (node (node (lf 1812062219) (lf 1026916381478387758) (lf 1812062219) (lf 1812062219)) (node (lf 4228325415) (lf 1008923970718318636) (lf 4228325415) (lf 4228325415)) (node (lf 120960373571738) (lf 96766956167216) (lf 120960373571738) (lf 120960373571738)) (node (lf 139104597278908) (lf 120956614574106) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 83572884127876) (lf 963883579015348302) (lf 83572884127876) (lf 83572884127876)) (node (lf 104466222547104) (lf 9371972905825460846638) (lf 104466222547104) (lf 104466222547104)) (node (lf 108203214782563847118798886) (lf 1859772) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424567) (lf 120958090969136) (lf 3424567) (lf 3424567))) (node (node (lf 6509830161) (lf 1144040758250029158) (lf 6509830161) (lf 6509830161)) (node (lf 51132458688581) (lf 1035945568885194828) (lf 51132458688581) (lf 51132458688581)) (node (lf 1663147) (lf 114358605185036) (lf 1663147) (lf 1663147)) (node (lf 3457387) (lf 127558113624156) (lf 3457387) (lf 3457387))) (node (node (lf 3959791659) (lf 1080977170870698062) (lf 3959791659) (lf 3959791659)) (node (lf 1761491) (lf 9150666042126304673878) (lf 1761491) (lf 1761491)) (node (lf 2007251) (lf 103365905383472) (lf 2007251) (lf 2007251)) (lf 123155906297863)))) (node (node (node (node (lf 1335443) (lf 95666571690028) (lf 1335443) (lf 1335443)) (node (lf 34637904994343) (lf 1135032461027147876) (lf 34637904994343) (lf 34637904994343)) (node (lf 47834326425623) (lf 8855473108646722584676) (lf 47834326425623) (lf 47834326425623)) (node (lf 1040503) (lf 990896381559013438) (lf 1040503) (lf 1040503))) (node (node (lf 81605370723237347941498886) (lf 963872583899070522) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1414197357364863002) (lf 1135033558256893996) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 53332690051161) (lf 124804636852246) (lf 53332690051161) (lf 53332690051161)) (node (lf 3514795) (lf 846768000416923684) (lf 3514795) (lf 3514795))) (node (node (lf 10805780631) (lf 1080981567239487574) (lf 10805780631) (lf 10805780631)) (node (lf 56630687948871) (lf 8265069188806141919290) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751456828358694338600) (lf 14496325720) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490125) (lf 108864268386374) (lf 3490125) (lf 3490125))) (node (node (lf 55528357437477) (lf 10603823148) (lf 55528357437477) (lf 55528357437477)) (node (lf 52232104501263) (lf 1117024657037197388) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211023) (lf 103363623239694) (lf 7584211023) (lf 7584211023)) (lf 3424633))) (node (node (node (lf 1171591) (lf 125351036813317) (lf 1171591) (lf 1171591)) (node (lf 7010555477762724118670) (lf 1008901980485435436) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1108003719927611542) (lf 81373256507404) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1693419987324829752) (lf 1212510) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 2214731789) (lf 1116994971229945914) (lf 2214731789) (lf 2214731789)) (node (lf 1564735) (lf 9297996778346138517550) (lf 1564735) (lf 1564735)) (node (lf 123709823844560) (lf 15235022880) (lf 123709823844560) (lf 123709823844560)) (node (lf 3440925) (lf 118758262374436) (lf 3440925) (lf 3440925))) (node (node (lf 12550660251) (lf 1080987064931844192) (lf 12550660251) (lf 12550660251)) (node (lf 1646665) (lf 8855446063959214129210) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 990873291277959180) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424599) (lf 114361960628286) (lf 3424599) (lf 3424599))) (node (node (lf 127005338427555) (lf 1035923582410866734) (lf 127005338427555) (lf 127005338427555)) (node (lf 1712209) (lf 8855464089352839921742) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 10067542038) (lf 17114718383) (lf 17114718383)) (lf 3408255))) (node (node (node (lf 1253509) (lf 139646432804869) (lf 1253509) (lf 1253509)) (node (lf 16174686377) (lf 117653516156972) (lf 16174686377) (lf 16174686377)) (node (lf 136904298930329) (lf 1022407284896333838) (lf 136904298930329) (lf 136904298930329)) (node (lf 1007675) (lf 104463671476246) (lf 1007675) (lf 1007675))) (node (node (lf 7674638256168252850316) (lf 131948912148485) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819341497) (lf 8855401021365870575662) (lf 12819341497) (lf 12819341497)) (node (lf 13134568224772871192612) (lf 124807187660848) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3457327) (lf 118758396592166) (lf 3457327) (lf 3457327))) (node (node (lf 105014166282383) (lf 1144039658604183652) (lf 105014166282383) (lf 105014166282383)) (node (lf 14564270277) (lf 9372062984415078187066) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 7010510422517748121612) (lf 811051) (lf 811051)) (node (lf 3424613) (lf 120959567364166) (lf 3424613) (lf 3424613))) (node (node (lf 11879653543) (lf 117658348077132) (lf 11879653543) (lf 11879653543)) (node (lf 132506252353737) (lf 9150593984532266614870) (lf 132506252353737) (lf 132506252353737)) (node (lf 132506789224625) (lf 103365100077092) (lf 132506789224625) (lf 132506789224625)) (lf 95668115922990))) (node (node (node (lf 13624254603) (lf 1116988374025961518) (lf 13624254603) (lf 13624254603)) (node (lf 4228177943) (lf 1117010363385823276) (lf 4228177943) (lf 4228177943)) (node (lf 8389402717) (lf 12617678971) (lf 8389402717) (lf 8389402717)) (node (lf 69826438225983) (lf 7010510433512864399392) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256777027746147745798) (lf 1035941170838618117) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 5033730115) (lf 9150666020136072118318) (lf 5033730115) (lf 5033730115)) (node (lf 135805324288199) (lf 12751495230) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440955) (lf 103366441812024) (lf 3440955) (lf 3440955))) (node (node (lf 10805829777) (lf 1135039056419192944) (lf 10805829777) (lf 10805829777)) (node (lf 44535388872717) (lf 1144031961552699468) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389533805) (lf 120955675049996) (lf 8389533805) (lf 8389533805)) (lf 3375473)) (node (node (lf 90067113590792198824411146) (lf 1008923974879150166) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728659) (lf 9372062999808240975958) (lf 1728659) (lf 1728659)) (node (lf 2023603) (lf 103366442254392) (lf 2023603) (lf 2023603)) (lf 125354929872996))))) (node (node (node (node (node (lf 1138821) (lf 131951999623280) (lf 1138821) (lf 1138821)) (node (lf 12550758539) (lf 1135024764445753430) (lf 12550758539) (lf 12550758539)) (node (lf 1531274456747098180) (lf 9371972933313251541088) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 16980582645) (lf 12349243448) (lf 16980582645) (lf 16980582645))) (node (node (lf 13624369291) (lf 1135002772669693998) (lf 13624369291) (lf 13624369291)) (node (lf 466985) (lf 1080987063388209196) (lf 466985) (lf 466985)) (node (lf 761933) (lf 1212515) (lf 761933) (lf 761933)) (node (lf 115457101795695841518534718) (lf 855787294031331360) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7895918115861830975622) (lf 1117005966346223694) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 14161600707) (lf 9372080992216517935150) (lf 14161600707) (lf 14161600707)) (node (lf 8781695141208057757862) (lf 124807858077766) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3547567) (lf 114361557975096) (lf 3547567) (lf 3547567))) (node (node (lf 1008894837821472912) (lf 1135043453861691397) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 100344827885064449117683724) (lf 1135030259721961548) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315693613) (lf 855765302590816270) (lf 7315693613) (lf 7315693613)) (lf 3506545))) (node (node (node (lf 106501) (lf 8926101548) (lf 106501) (lf 106501)) (node (lf 91277957943850287122169894) (lf 1144040759793533030) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038389123694614) (lf 9372081021903331885156) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130791) (lf 990899680093896772) (lf 16712130791) (lf 16712130791))) (node (node (lf 113811198828687) (lf 1026922976333217797) (lf 113811198828687) (lf 113811198828687)) (node (lf 103916399648923) (lf 1135043453861691436) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332689952801) (lf 1022408385615937568) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227913) (lf 7010591500505180471332) (lf 3227913) (lf 3227913))) (node (node (lf 14563877013) (lf 1135024762163740677) (lf 14563877013) (lf 14563877013)) (node (lf 127007486189767) (lf 9298086856935755857978) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803303) (lf 127558583386206) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211601) (lf 14765490268) (lf 3211601) (lf 3211601))) (node (node (lf 92370051022980) (lf 126454441230380) (lf 92370051022980) (lf 92370051022980)) (node (lf 114912858300559) (lf 8486466157483194499150) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735119) (lf 7674728318260832927758) (lf 8523735119) (lf 8523735119)) (lf 3187075))) (node (node (node (lf 204805) (lf 126452763508780) (lf 204805) (lf 204805)) (node (lf 8781505959233624260750) (lf 1144009971319816236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973401625) (lf 1022408384273760268) (lf 5973401625) (lf 5973401625)) (node (lf 136905641238713) (lf 7010483406417541988374) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5436219409) (lf 1144016568994218042) (lf 5436219409) (lf 5436219409)) (node (lf 12819325103) (lf 1026916379263598638) (lf 12819325103) (lf 12819325103)) (node (lf 1013430876934635680) (lf 1022421580024102948) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244321) (lf 101166210285606) (lf 3244321) (lf 3244321))) (node (node (lf 6241394715) (lf 1144037459580928096) (lf 6241394715) (lf 6241394715)) (node (lf 5436416069) (lf 8855464078357723643962) (lf 5436416069) (lf 5436416069)) (node (lf 9150666052579047833768) (lf 7010438364923710062604) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3277145) (lf 127556100358206) (lf 3277145) (lf 3277145))) (node (node (lf 1035923583015338118) (lf 102265185206330) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62128917192783) (lf 9298194954321929224270) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992464) (lf 84672328220698) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 8925839367))) (node (node (node (lf 1646737) (lf 95666437718062) (lf 1646737) (lf 1646737)) (node (lf 102266595197074) (lf 138546787221548) (lf 102266595197074) (lf 102266595197074)) (node (lf 9150593986187843141784) (lf 1022431474152505358) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1711436586065690716) (lf 87971265249306) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 14161191059) (lf 138546787221509) (lf 14161191059) (lf 14161191059)) (node (lf 12819243169) (lf 8486511175887282241582) (lf 12819243169) (lf 12819243169)) (node (lf 9003074085041039229092) (lf 1022421581366280248) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375413) (lf 855787295105073200) (lf 3375413) (lf 3375413))) (node (node (lf 7010483411371519295630) (lf 1117019159478976517) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1663051) (lf 1035941170838618188) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 103363489021964) (lf 1941707) (lf 1941707)) (node (lf 3408231) (lf 120960238452816) (lf 3408231) (lf 3408231))) (node (node (lf 15637749925) (lf 136350046027852) (lf 15637749925) (lf 15637749925)) (node (lf 1080987069898670224) (lf 9150611998930776129622) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1085497268139327664) (lf 792724803814817830) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 10604306508)))) (node (node (node (node (lf 1138823) (lf 136350046150776) (lf 1138823) (lf 1138823)) (node (lf 11068532859376786292772) (lf 1080987066475348064) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 186923151458372) (lf 9371981940512506298464) (lf 186923151458372) (lf 186923151458372)) (node (lf 2023543) (lf 120958896734300) (lf 2023543) (lf 2023543))) (node (node (lf 81000834017446539126980612) (lf 102259682131973) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8120639513) (lf 1035953265466703916) (lf 8120639513) (lf 8120639513)) (node (lf 16913268957) (lf 1022408384944848918) (lf 16913268957) (lf 16913268957)) (node (lf 17114710206) (lf 107762877497376) (lf 17114710206) (lf 17114710206))) (node (node (lf 1253401) (lf 1144027563506122757) (lf 1253401) (lf 1253401)) (node (lf 97926681079912863791333380) (lf 1026922976333365306) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243941) (lf 114355853836368) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227975) (lf 882809993186279486) (lf 3227975) (lf 3227975))) (node (node (lf 12013838499) (lf 1144050653720461432) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 1117018059967332428) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 7674566188674247294990) (lf 16175177957) (lf 16175177957)) (lf 3424627))) (node (node (node (lf 1220741) (lf 113254932512775) (lf 1220741) (lf 1220741)) (node (lf 97318524510351) (lf 1135043456143425656) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311441649815) (lf 9372063008604333998182) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 114359142170704) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842271574581174406) (lf 1035930175722176517) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 855787295844221098) (lf 7600896323561772761134) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332287299617) (lf 1022425977802244128) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195149) (lf 7231979450987862016036) (lf 3195149) (lf 3195149))) (node (node (lf 7969822190145161576596) (lf 1144031962022789206) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 127008023044291) (lf 8486466146488078221370) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835915945) (lf 5903597691702104670220) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391829) (lf 7969876249829001691198) (lf 3391829) (lf 3391829))) (node (node (lf 125355601207428) (lf 139648580960300) (lf 125355601207428) (lf 125355601207428)) (node (lf 131405532684431) (lf 9371909873022863589454) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114734831) (lf 9530228750) (lf 17114734831) (lf 17114734831)) (lf 3416479))) (node (node (node (lf 79791760605869320014184452) (lf 131950321729580) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11216124826914795094032) (lf 1008908577555300396) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103972048137830297584074776) (lf 1022425976460066828) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1121531563521933496) (lf 91269531746326) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14026940559) (lf 123151745384453) (lf 14026940559) (lf 14026940559)) (node (lf 17114325167) (lf 8265069182209072152622) (lf 17114325167) (lf 17114325167)) (node (lf 1892579) (lf 1022418281623388198) (lf 1892579) (lf 1892579)) (node (lf 3375405) (lf 12617826342) (lf 3375405) (lf 3375405))) (node (node (lf 1279072873855795212) (lf 1080989262411497477) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 7047094345) (lf 9150620990736868098106) (lf 7047094345) (lf 7047094345)) (node (lf 1007725) (lf 7674566187574735667212) (lf 1007725) (lf 1007725)) (node (lf 3375457) (lf 936856480941473860) (lf 3375457) (lf 3375457))) (node (node (lf 3288670245) (lf 1026922980225876026) (lf 3288670245) (lf 3288670245)) (node (lf 101553901283135817486237712) (lf 9372026966613175435342) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312604388730732592) (lf 855771900063236128) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 125353386082309))) (node (node (node (lf 7379454317793767374980) (lf 963865983540641799) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 20669988900) (lf 1080977167783411756) (lf 20669988900) (lf 20669988900)) (node (lf 14765670602) (lf 87970863144992) (lf 14765670602) (lf 14765670602)) (node (lf 139104127525053) (lf 108861986488346) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12013756563) (lf 139646903238732) (lf 12013756563) (lf 12013756563)) (node (lf 12416589985) (lf 9371954891426951331886) (lf 12416589985) (lf 12416589985)) (node (lf 1892455) (lf 124807321976894) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 104465416306736) (lf 3506485) (lf 3506485))) (node (node (lf 855771900802154638) (lf 1135033558995271782) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13893197963) (lf 1144027563506122828) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 7305793435686459179020) (lf 1958059) (lf 1958059)) (node (lf 3309929) (lf 120960775323736) (lf 3309929) (lf 3309929))) (node (node (lf 8560118009301034123428) (lf 1008919576832639054) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 712787) (lf 9150621006130030886998) (lf 712787) (lf 712787)) (node (lf 1666398940256026706) (lf 882796796362391590) (lf 1666398940256026706) (lf 1666398940256026706)) (lf 117658348077061)))) (node (node (node (node (lf 1204363) (lf 139648581017726) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 1035953269224816740) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 9298276029010826690656) (lf 52232775720983) (lf 52232775720983)) (node (lf 991351) (lf 891817189756682302) (lf 991351) (lf 991351))) (node (node (lf 1171471) (lf 927843786745823290) (lf 1171471) (lf 1171471)) (node (lf 136351858360472) (lf 1144039658134208556) (lf 136351858360472) (lf 136351858360472)) (node (lf 69825364418639) (lf 1022431474689376278) (lf 69825364418639) (lf 69825364418639)) (node (lf 3416479) (lf 120957017227296) (lf 3416479) (lf 3416479))) (node (node (lf 5972959257) (lf 1026938371845161046) (lf 5972959257) (lf 5972959257)) (node (lf 125357748953220) (lf 1135009369000869946) (lf 125357748953220) (lf 125357748953220)) (node (lf 66528037642341) (lf 1022438076188426328) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391821) (lf 1044939579771912254) (lf 3391821) (lf 3391821))) (node (node (lf 8338730055520019054755) (lf 1144052852877934716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 52232238784527) (lf 1117019159478976588) (lf 52232238784527) (lf 52232238784527)) (node (lf 1957999) (lf 7674593210272011567118) (lf 1957999) (lf 1957999)) (lf 3252619))) (node (node (node (lf 188423) (lf 123151745122309) (lf 188423) (lf 188423)) (node (lf 131403519221903) (lf 95662612267052) (lf 131403519221903) (lf 131403519221903)) (node (lf 1108004270019068054) (lf 9372081028500401651824) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1693419988264484920) (lf 120956211937372) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 2214731791) (lf 1080966174076698682) (lf 2214731791) (lf 2214731791)) (node (lf 855786745484361882) (lf 8486340039101441851438) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709890961569) (lf 124805307940896) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326223) (lf 8117450188125295378468) (lf 3326223) (lf 3326223))) (node (node (lf 10671579283) (lf 1035951066443415557) (lf 10671579283) (lf 10671579283)) (node (lf 8486466154191170060422) (lf 9371909862027747311674) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 855765302456598540) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539285) (lf 891817186132803646) (lf 3539285) (lf 3539285))) (node (node (lf 6912598055) (lf 963865988372807726) (lf 6912598055) (lf 6912598055)) (node (lf 1071971074416656526) (lf 9298167932724164952142) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040911055) (lf 855766402505097238) (lf 16040911055) (lf 16040911055)) (lf 3539325))) (node (node (node (lf 1384583) (lf 138546786959365) (lf 1384583) (lf 1384583)) (node (lf 11879702673) (lf 1135009369000722476) (lf 11879702673) (lf 11879702673)) (node (lf 136903762043081) (lf 9396051980) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121530463204868280) (lf 855787293360242710) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 11879587985) (lf 125353251864652) (lf 11879587985) (lf 11879587985)) (node (lf 140200551866527) (lf 8265105211006091182126) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731139018789) (lf 1022435873809694758) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522861) (lf 8117459196424061763622) (lf 3522861) (lf 3522861))) (node (node (lf 88521357615247) (lf 1135032458745249797) (lf 88521357615247) (lf 88521357615247)) (node (lf 14564270279) (lf 9298239979323086733370) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 7674584201973245181964) (lf 909387) (lf 909387)) (node (lf 3514795) (lf 127556503011396) (lf 3514795) (lf 3514795))) (node (node (lf 7046832169) (lf 1135009371282964538) (lf 7046832169) (lf 7046832169)) (node (lf 132506252353743) (lf 8412724221582542372950) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057856721) (lf 87970863104032) (lf 132507057856721) (lf 132507057856721)) (lf 10604290092))) (node (node (node (lf 9597722763) (lf 1035923578652311557) (lf 9597722763) (lf 9597722763)) (node (lf 4228325399) (lf 1026938369496236076) (lf 4228325399) (lf 4228325399)) (node (lf 14094516378) (lf 124806382125104) (lf 14094516378) (lf 14094516378)) (node (lf 139104060407996) (lf 10335535130) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 10000416900) (lf 1008919575289135182) (lf 10000416900) (lf 10000416900)) (node (lf 104465954111648) (lf 8855473078959908634670) (lf 104465954111648) (lf 104465954111648)) (node (lf 108202919607636519910162470) (lf 972881979761164350) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3473719) (lf 11811930160) (lf 3473719) (lf 3473719))) (node (node (lf 1297089471455625232) (lf 1117024657909678192) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 42336231399437) (lf 1080981565829988428) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071986468854513834) (lf 8117540246923703418892) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3506539) (lf 15570108510) (lf 3506539) (lf 3506539))) (node (node (lf 3959808043) (lf 1117005967889727566) (lf 3959808043) (lf 3959808043)) (node (lf 14430134467) (lf 9298239994716249522262) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 855780696156258352) (lf 2007219) (lf 2007219)) (lf 123155906617440)))) (node (node (node (node (lf 1597587) (lf 102258474057733) (lf 1597587) (lf 1597587)) (node (lf 26941189316623) (lf 1144039660281905252) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232641372183) (lf 9298194966416557129828) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 104463537520702) (lf 7986798679) (lf 7986798679))) (node (node (lf 96217938927759) (lf 1008908577555300357) (lf 96217938927759) (lf 96217938927759)) (node (lf 1414197357163397146) (lf 1144040757645852716) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 53332690051153) (lf 15234940950) (lf 53332690051153) (lf 53332690051153)) (node (lf 3547567) (lf 7010510435711887654948) (lf 3547567) (lf 3547567))) (node (node (lf 12416393367) (lf 1080981567373705302) (lf 12416393367) (lf 12416393367)) (node (lf 98530627489893313900199942) (lf 8412643141396086767674) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205353373736) (lf 15235481688) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408207) (lf 13289095238) (lf 3408207) (lf 3408207))) (node (node (lf 6778331173) (lf 113260301500460) (lf 6778331173) (lf 6778331173)) (node (lf 100949364644900102929465414) (lf 1144046255204073548) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584210991) (lf 12617629710) (lf 7584210991) (lf 7584210991)) (lf 3449251))) (node (node (node (lf 1237127) (lf 125353251864620) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651750) (lf 1026916379263352876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777753) (lf 124804503011340) (lf 1777753) (lf 1777753)) (node (lf 136905775456473) (lf 15570468968) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3288473613) (lf 1135009369000722437) (lf 3288473613) (lf 3288473613)) (node (lf 4228341807) (lf 9371783754641110941742) (lf 4228341807) (lf 4228341807)) (node (lf 1013430876934635680) (lf 1022408385884373028) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3473693) (lf 120957285662756) (lf 3473693) (lf 3473693))) (node (node (lf 12550627475) (lf 1117015861816655968) (lf 12550627475) (lf 12550627475)) (node (lf 4899528773) (lf 9150593969139103825978) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052579048063176) (lf 81373256466444) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473751) (lf 8560262132181328658494) (lf 3473751) (lf 3473751))) (node (node (lf 783718705347707014) (lf 1080959578684653614) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535523156041) (lf 9298185947122674466894) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040714415) (lf 828747003764080666) (lf 16040714415) (lf 16040714415)) (lf 3441023))) (node (node (node (lf 1384581) (lf 139646903238700) (lf 1384581) (lf 1384581)) (node (lf 16174686353) (lf 123151745384492) (lf 16174686353) (lf 16174686353)) (node (lf 1117015867454570696) (lf 1022413881966198798) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2072701) (lf 107762206408726) (lf 2072701) (lf 2072701))) (node (node (lf 1812127763) (lf 131950321729612) (lf 1812127763) (lf 1812127763)) (node (lf 12819341489) (lf 9150548926545760272430) (lf 12819341489) (lf 12819341489)) (node (lf 134706081112293) (lf 1022431476434206768) (lf 134706081112293) (lf 134706081112293)) (node (lf 3522863) (lf 120957419880486) (lf 3522863) (lf 3522863))) (node (node (lf 87421577519247) (lf 1144039658738401380) (lf 87421577519247) (lf 87421577519247)) (node (lf 15638012101) (lf 9372080998813587701818) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 7674638245168773726220) (lf 614443) (lf 614443)) (node (lf 3457381) (lf 13288325190) (lf 3457381) (lf 3457381))) (node (node (lf 12416524455) (lf 123155906297932) (lf 12416524455) (lf 12416524455)) (node (lf 132506252353681) (lf 9298167937122211463254) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919587536) (lf 855774099086491684) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 102265185673274))) (node (node (node (lf 10403045515) (lf 1116988374160179246) (lf 10403045515) (lf 10403045515)) (node (lf 1396180759832100902) (lf 1135024762163740716) (lf 1396180759832100902) (lf 1396180759832100902)) (node (lf 794717) (lf 104463537561662) (lf 794717) (lf 794717)) (node (lf 14093884496544902529118) (lf 91270202834976) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 118207768879251) (lf 1035941172919189582) (lf 118207768879251) (lf 118207768879251)) (node (lf 13356277955) (lf 9298239972726016966702) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 15235268670) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473723) (lf 12617973816) (lf 3473723) (lf 3473723))) (node (node (lf 123705863954577) (lf 1135039056553410672) (lf 123705863954577) (lf 123705863954577)) (node (lf 51132727140365) (lf 1026943867054456908) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194637) (lf 9396011020) (lf 7584194637) (lf 7584194637)) (lf 3408241)) (node (node (lf 11745452195) (lf 1026938373388664918) (lf 11745452195) (lf 11745452195)) (node (lf 6241853523) (lf 9372081014206750490710) (lf 6241853523) (lf 6241853523)) (node (lf 1859795) (lf 855785094202769464) (lf 1859795) (lf 1859795)) (lf 126454441230341))))))
set_option maxRecDepth 524288 in
private def p33971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x257c03750b7819e01ba85ac12d00dd42ce2298436a163097c12e806ea15f16cc12150ad8b760db434890ab8bf611ba854c62b0b6a1a2a853c65d05821d5283ed07d0d151cf63cf873ca14b04b40f490a381b601ba850c7070e05427e37b909d8f0a1daa84dc65d05820a6a84cc6f9212f196c14d50958cce1eaa849c4770bf61a42848c2b91f65423e38b908d8f5e1d42845c31d1a15405e2659016a11318642d0867ea10f033405550858ae217fc23a5083863a13ca7e1cfc3055d42062c886729f8f12042c6808d1f8d40ee046830d07153df628685de9ef73dec15a8f7d04c640ea7d9c6750cee17dc7d946a98d52013a7bdc575040a081c7bd47738ee61ebc38f507f85aa1a3a350c6a10d9d41f62fe82aea0f7166c33f50798b66178a3bac7750ac141de2d78688a0e7123483985670ced41d62d9823ea0e7123433a90718bea11ba837c62d0d1140de301826304ca40dc23b506d88e2180c15b46978d2e1eb2835c6a10f56198a834c201058e0aca833c2010aed419605383b6a0c705041b98fc120c51a1632d8684a0c7081c0a082b4a0c3019c0358186a0bf16c42ef505d8b4e1a1282dc5af0d1d1d5630e86828d3b1a743aa505981d2043282bc59b20ab187433f44639dc209ec732445f88be01ac23150538c5a4146165868ca09f04f47c6443b8372091a21ac43b0bf610d2340c5a90cb618741628680a09b0dbc1b580228cc3196c330904b8dbe412632d86190b421a0227cc4cb09f1411e2c4866aa08b07840ed84e6a087133c26981c0a0831a843b88560a07f19a42b087ab0f761dc281ec71d0eae1b5281dc26506e640da81cc087027e40de1b88022a06b143c27a50338ed21efa818c4d109a6008a817c3c71e7940b630d84970cfd40ae3d9871b8f0a1c6a814c13d0565409e2c083c3204b0da40468388a0471eb43d7877ea043166c80fc65b0d014076266860b0b26139a80dc20104851bee12585cc8dbf402c3dc46d9899615843b986970db21d9c3de822b09f20e74343469b89961bec37f86970d361b643b38775045613e41cd85608d3f1a7c36f46db8db61da63cf8768a03307cc12582269f133e242b05017863a13e239fc76b0f0a1cfa80ac1f70541404e1f78420a01f15ac2b1900ea0230fd4237467f8cb619fa807c60b09cd40363dc87bb0e29402e3dd87aaa0131e1436e5007837e16e40e146a98ef61aa2802c2ff066906a601881db0351039e1fa847081cb039c072860481f300bc07c50038bfa180c2195001805e04940374fff8a020d647fc41a9831606a211cc239055a06441044ff980823fe27fec04103be01ba079c0e301e53fee071812501e53fe60e18021066d3fde021835900dd3fd674d85c51d253fce1528142812300b40484fef80823fba7f8c1db1fe13b9e17282ef05d63b9a7f8c0410316070a118c2311fd93fbe0e1800b00dd3fb602081dd03891c363d3870c9fd718947f4c5bd059e1a2a7f3c1a10d313f962c9860b0ce53f8e149829500dd3f861b1806e9fbf196c30d83ef1fbb3f6c33487ab0d421be43c5829b0aba17ba7edc54d0aa63f662f7829b1faf1e3c3cf86fc9fab038407b4699890e0c3404684c909ba1d7434c8fd38da21c647e8cf970abe0e2a7e7c06308c12e5638e85610d3a1dda57bc3ef088210821f3ca21185a196c1f382bd0c3a2e545f684930d061ef434b86fb05922d341668af71f9307dc14d4b95985a28845ca83e6978716fc1dd4b95857a126c16482cd169a2bdc2d481f71f9604c47c78b9517853ee609b813b00453ede1fa8f8f08ee25961b883348ccf1eec37c43e79442126c616896512c6199c0988137027604f45a683e71f6e3ee42498bed1f922bdc7e6c2c30b5207dc7e5c65b0c3a0a847cd86809f93029c2df83b707760d54195802303fe090c12b83ea9f73199c09e8b4d0262196c30e82c10d061ef434b86fb05393ede5e1849b172b0f845ca83c11f6312547b447399f4a12c21f3c49b06da11b45ca8bc3090212541e08f6507c30f8403383e68ccf196c23f86670d421ce43dc8fb71f7211dc1b68bc30b4e3ec27dccfb70cb60fb41fa8bed0c36110433f84230b4e16a407d8bc315ee029c0b846678cce2d3454c8b950e2a1d3c2c6808d1f8e2f0c7c78fb71f722fb4161844115ee12cc053817302d93f1e1e08f9186d20e227c0c6290ca1199e32d8f9115323e043dc86a10f563f1c61584830ccd3f1e15c82b305623f162b48fc38bee19ca7e0c60308ed3e0632d896512c63e047dfc2b71f7b15d410282071ef33de423b4fbb8656008a7dccf451f6f12542498bc31f1e2fb27cbc58d1f2d3e5626485871f293ed615c82c90ce63ece2b482ae9f63187433f4faf82d608d40b44fad888212c27d5c4cd09c93ea62fa84749bbb06846ee4fa786ba19327d2cf830e9d3e8e1fa8fa186da11ba7cfc36d08ed3e762c586629f371ef47ccc7af0df53e5e04682149f2b068426e4f93878212c27c8c49509262f0c5f6813d1f1f0db47c6c3f508ed3e2e32d85a903e61a042b087bd1f131ebc3b94f8785a21a3a7c2c2ff06a618241894f838f761ee2333c58b0ccd3e0630e826312ca1a0c33f82bd058a165c2d38a2115ee2f0c10080a7048e090c0ee81c29eff1a743e14f7d88ea180c15a4f7b88ea3de61fd83fd00450c16182833a8a8312441b4831d073d14fe29f806d0a81) (ReplayFast.packedGroup 6 0x44460548081010615da183c33709a20c1c302510f87ee0fe4011510b9d123c8c2578f249eff168427a47259efe1c921d3c0cf074e43ba1d2c3a512c943be04180aaa1cf00f40208240a1c727e424b8a06a1a31824298864ca19b161c0d0820e8caf195c846c04308690e8e1b483c1074541ae30c861b17e105760ae84c49b47368c10f8ed4a097412c24a84931759412e5db849717bd13963048fa709c93cee31484370bea1942717c10108b238ba71bc5a90b422be21b7c01b06de433232bc629086a195c21b4e2f8c5210d421b83550caf0c1c19a46558caa17c432b4e1786ae0d741844dd388b643426e8c121023e19426d0c45d0989362671b814b1a7d360e6e98d83072a37424a2c057002606aa485cd871c320e5470b48db9c5e36241ca8e2a912f368479d83951e6d1ee62d883db0bc51dc62d8853b07aa177a381c7030e0e43ba3afc65920d51be60ab847680a3018402f805b00ba01447508527211a3fac485803321b6412c2c586f9115225740fa82c120151be602d805f00ba3a8429380611fde09642d9908d0a1a3fac4a28245047e07c42ba875f0df20b0446d46f98992162c32c89730c42068426d910b0eba1eec3cf86f90f161ec414f85ef0cd204c41f6847908e91d7e264858b0b66196445888c50fbe068430c85a1014e136c88588970ebe1eec3c287650ee21ee437690d709ea1584135839904ea1a1a4a2c58b0b66196415e82cd0fbe07d40d089452215412e030805f00b601740288ea10a4e42347f5890b108e208442f82c1209600cc86d910f107d423612c85b304020b1c7f7823e9003206c15f88208f5b132c2d2862122351dae423881b1042132c2d28621036e07dc871405180a2443448588010066436c3d6858b0ed621d4454895d1d4b07cc161900a8ed7242c40080510f5a44340d0876b10c6222c16091148ed71dac46dc03103423aca3d6d10d1036200488b876b857e0b1446246dda11a1eb21cdc18105ed0146028805f0016242c40081bf220a0af432c803321b644742c5839b10ea22a44a681f31f92132c0db86210b4a1bfc34d878511f61b743b585b1044e3a9427a439b9216200488e82bd0cb206841cd886303ea0a6c465c6f90f7644421cdc90b100244740d084c90016001c2c5805100be06fc88282bd0cb2016c006803100c207cc8738fc90df21eec3ac86cf0f56442c26e82150cd216bc2d88381015a0cd446d88cb073623ba873c1a1220a00c487388b0a23b0af488bc801222d446e0db84f4a01719648055119890a2242350c6a10df1445e32c803321b6206c410883f1f92160c8354ea38bea10ac3284ddb8f761ee4824480180a2017c00581bf220a00cc86d8801221a014402f800b037e44646ed805100be002c0df802f1d4621d488b894c9d47162c0d0861d00a2017c00581bf0062445488d826b04ea3a8a88dc4c90cb21bb437887850e0e1d7c3db879509ba19a420185ee9bb700bc018888b12ba25cc0d08ddaa23300bc40d885f108e445e16281b71bd944560188eb2900300cc86d82c90ff6017c0058051037e441416487d703422002889c4c90eb21b9c26d826b0a1a0a1432751118dce09c2400c2c9005e00c43ed88011bb706dc6ed510f8b06198e32c8662a20b133c882510d8c4a37ba37ac6fd0f3e1bd4140510b89921d6436784db041e3a9628682490bc1392e7528e4b04f63a72884c6ed0da71e1436951078b620f5c1dc46658cb21992882c5270c4e24a2881d0fd03620924113510183423ab287fc5b107ae178a87ec527213316b42f0500b8cc6402c84c4f0f9e1e3c5a391c7850e453c3e26b8f0ea0d741ac37c50fb88521812485c90b0a1a00cc86d895910b243e60d085870992136c87bc75f0f0a43d63768270a1e7099c30250f18cba07dc15f829aa1df1f1482450ed83ea426a875c26b21d31d7c3c286eca1cf06dc75150e58eba1e7c36850e389ea1cfc14d50e18ade178a7ebd0090dfd33667eb85ee998b0684662490b921600c4666890b0066436c4ac8d0309ae34b20e5c1cb19b137c62d883d70bbd37be2d7868a928b1eec37c829a873707cc2c3839a9217242c2f8803321b62564028800b00be3a840df8929128a25b26c9c1a11d3925167508883036e014402f800b037e00bc0198def005e00c46ed84d71be124a62d685049217242c4ca86250b5e193c2f082e30d15242e01990db12b2364c48585b10bbe0f5c49488e9061a00cc7aa4929928a124c49490df891e3e8a86ec62908a619326c9cd931d4316cc12c85e09b2700cc86d895900a2002c02f88591b2625b431385ad037e14126c9c05f00a2002c27781c100c200341c783350b0e220c0f9800700b602b4018839b834218642d3865b058a06dc6c98ea107361b6286dc4cd0c1214c427250d98f0a1d7a04dc0350135435e2d084f28d4f1e5c353804ea1770f4485d804ea1ab1d743cf87b0a1a7047c03750c3a18a430c32846b98f4e1ae2868c45d00dd430e09490c28f1b1ebc3c685eea19f048408250cd866e0eea865c45d21930f7c03750c78f3e1bd23c7c79f0f1e17ba374c7af0dd11d163cb87448d631e9c358473fa13a1bfa393c61f08421cfc27946af8e4e1ea435750c58256430e06b806ea183036403750bf82e60be285ec30b080d24d63968408926724cc49a806ea1771a9c3cb8728a1730ba42f0495f92ba)) (q (ReplayFast.packedGroup 6 0xc2c27651d78c22475a8f1c06301e947862db862f0662140a8d7c1a109b541f616582b9235e41f433951df8c261e3a8eec1a104d5471e2c491c6a3b70c3426e51d9854e18128ebc6690dbe1a0a8eac72f0f79118e2318f0ca35b1a3434785fd2359474e3178604a32b16dc8ca51818c12460239dc72f0e754746312868ca00f182480351cf8c3a185c61a51cd888a101a8e5c6210c462fb28e4c11b0209471e2c58a62a38b18840db87ad213f427c13f51c3899618843c74e2f8b5638ba8e0c207056546fe2868504a37b1ab43d551bb80da01a423450bf84920a1485f51b98242042a8dbc6f10bdd46d60ef81c4a36701940348186a3631434273507d8ac615a483e51af8be217dc34591ad8ade0aba8d5c06307d546a608e8104a2e30fbc8b851a783ea0a828d2c5bf0aed468e1f78406a3431ef48cfc6970cd146762c18668a33704a403751818c4e46028ccc7b5232f1b040a7519586620ec28c9c3030621452e31585b50d111ca6163914a8e0f1c1c39451918ea21d3c34b8f83231f19a42a5867ea303148c822c5030a12158c2dc9045230206fa8c6c6df0cc5462e2dc8502a313181c31385230b26432c2738293230f063c0d35185881a19a48c1c7350f69401e31385230c9a193c21f829308420c6428185090ac6401c8c0c18b09cd45fe17f8332a2fb198c8bdd095053945e62c2844107de11ec186840707061c6c399517783c215228bac45b0a5a19328b9c1e1037d45c62228420a2df164c3058670a2db1e548b5c63522d31cac3cc44e58a6e139289fc593227d459e03f80a8a2cb181c86583650ca1458e34b879aa07f0da481f516181d2457e08f8104a2bb0f64262515b803e0cd28acc3e107823da28abc1851fc545560f68542a2a7144431b5151848609140ff81c2a29f1b94352514d824a03d28a5c201055d45260d09112816301fc0584e9b9d363a543198e84a28f1a94372824ea28b14447e5c5851f9520064008f76a287162c3345141861a3d4a89fc60b1f553f6e314806908b219547ed8650a27b182c2c9913b891a19c289cc07f210d44de03f80aaa26b159c33851338c4a1a22898c25704a601ba897c43f0ca944b6167912b8b7a1a3a894c4d9224f101c39a87608a830f042a0511183ee4442892c2b91fc9448e2228f70a2430db4246846ea22319a484a82a0a1af16ec8374fad88fa3eb281fc65903ee40fa865c6070c9d420e0f58542a03303a40825015889618d27f9c6a50dca09421fcc43508660fe40824fdd8a1a13627edc6090a853f2e18684d89f9307dc1504fb783c6069a7bfc1eb0a8d3a8e31287ba815f03340574e2f83e61dd21d9c56d0765200678686331ee11eee2dd86888f5f1a4c34a47a9888a18d23b5c8010ed51b662d586d88d3716ac34d47a78cb23f723cfc03d22211e7602a8e2e86df003c1b7472789961c9a3cbc3dd2195153e2a78fda89cb133427247958c3e420a3c9c0431f6d1a662c686988f230b047e545418b4615023c5c4cb1efd1e162fd8ea28f0719747e4477b8996435a3bcc59f203110ee0ff843a8ecb0afc80a47558cb61d523adc0791fe513de26584f689b3132426c44f3899613ca0d1c02903450c3e015830e811f009c04740fd806e03f204cc0350131027601a809c864300ec190432380760c8a18fc03b063d1a0e32d868289eb132c27a47178f5e1c5a397c7af0e5d1d5e3d7875a8d5b1eec356472b8f761d92371c77b0dc51c463bd872a8e1f1dec38847078f2e1c3a378c7070de11b5e38386d68d871c1c36147418eae1d0239ac7570e691c763ab871c8d831d5c36047758f0a1dd23b7c7850f051d763cf879c8dd71e7c37547318f3e1cc2389c79f0eb91c1638287128e9b1d343b746e58e9a1b92365c74d0d951c263d4870883fb1e9c0fe46938f4e1a4a3a4c7a70e9117be3ca85ee8eef1e4c2f746cd8f2217ba356c78b0bdd15863bc85608d571ddc2b041fd8d9a07f2027c6ad009d1a96355804e8d471a9402746958d46013a002c695000940d62cc84cb2069417632d905c8537197414d42a18cba0a8214ec65d05390a7e32e829e8cd3196433446878cb61a1a26dc4c909b5137626484dc9fcf16347f34965808625921d2c043074943be01e90ee9c2f134470b50cf807e433a843c03d210d24a62678928a23f16f483f50078082401a88ec0d3012141162669044a00b010c8025059807e4162816c5a7205908e604282389ff700bc7fd4fff83c23ffa079c02f01e5446e06a8090a22f01e404841bf808206fa0e0c0410381070e02081c2838f01040e3433780860cda19dc04306750cd602183348667010c199433980860ce2182c0430609071602081c4812700b4049419789a6065a184c4d1061103de01780f6815b00f405640b1807a02c2285c4cf0a153f560178fd4820f00fc0834109807e0422086c03f0219042e01f810a815f00f405740a9807a02a2055c03d01550256016809481eb00bc07a4105807e0412273c4cd09cd13ae26684ea8a13133c2844507899e141a282c4cf0a09140e2678502834f00c40d341af806206ba0d5c031035506b601881ac862300cc188431580660c52189c03306250c5e01983169f3b19647ce44e9899a13a2276c4cd09d90e9e01e83a6928b00c44a250db8b1e436a821c04120853e160198f848ee71dcc2b0511586da15da349c6930009) (ReplayFast.packedGroup 6 0xbfc302826300454e0e3d990d909b949a62bd9268a703032c89b537f84b242ba9bec0d1222d4dee23f848926f545b630f844522d94dee0c09379890e2e1a9bbd04b18354dd62d68502a6e717ec2fa864c8d531aa43a3844ea6e30c449ae830107614dbe2c784e6a45b0ccc971833681e303c4916536d80560d1c354536b86ae01ba04dc07501354da6314870ea6cf1c140275365896e4d8e095846889f713ec0e085b30a8d489e0969226a6c314040e1535f825a192c1b28464a6bb0bfc1a98310a6b718b499e434186820c7a9acc1ed00dd4d5e2b383baa3d705548f553558a624d4e2c785e0a6a303a4084534f83ce3fda40cc819102e01ba9a6c5bb0d1d4d2e1b084bb08cd0d1601d8344a693018c0338468a68f0d8406c83e2a68b1e343b384f8a68707b42a2534187b2374a971c5b70a0901ee03d807d0aed076e0ed92e281370e5404d432185f613c4190533f82c6459a1e7c12123d5023e1a380bb06fa01c404783cea67b16ec3484df186060c521d7c58f1be108de1d683af0aed08be11782370aed4cee03e8090a673018c03583e2a66f01a403585010a8d4cd61ac850112c94cce00d80ac9f9f049c07a470f80ce3f3a001c70f0d52000c18f52e981864ba27f0c0db1fc14cc61ad8310a65f136c693c7570ecd346e68d84a51a4d4cb603f9030999702dc63341cd8a1e2e5a0e5c1cd0396332a90dc4cd09a6486a995c12708d14ca60678077012107360e981cd197d314605e80c518a14c9e007805301214c9603b80aca6470d5c23453218bba455298fc12301f11c1e20a8706a63b038c07b46b18d62026298dc4cd09a64bea98cd3171802145c60453178a22144c60153158cce1b9a989c34d261d4c4600b8090995b135c65640fd822203f2987c0c31fe54c362fc85ff086d4c2e6968d1f0c6633b2984c4cd09a606ae0f381aaa25316141869128a60f347c68a84af19790c4e1ad8312a60b09ec6455303824a03e2974c6a725d1453e8a7824ca6030d5c32652ff892e27ba97ec13b026e40c297dc1e5035534663df90489a0f135c1354c9d9a0e346420c8c9ca5f301ac0348542a5ef0d8c2ee92f581b60fa233cc60b0cf14bce2cd8611203d1c1e1a684a307220c7c38383cca5e3158c2b48242a4530484914442f824210bc977c35708c94bb617f8312a5d70db41db47458e8a4ba63638176a5cf077c0e152e581c2046c08452e38316069a970c1ab0352079c28252df84c6081415751738a1645cc28152dd89da079c7d552db820a413c08452d987920f1c56052d78282470296ac12701e54a7e312929ea5a7036406d82f4a5a3032c8b352cf8bb617542bb52cd936a12544dc52cb807e00f40b852c985923efe09e9037027a3efa81bc603206d4b1e165905aa58b13140c18185257a14ec961c5e505de195295ecfe300de14f432a43a588a618a495e83df07ba3f8c32886550bea149c1d28432a57b15b42b384c50bc6177c0c192bca583187480f52bf8b5e4a7a95ec53b21614aee8c6867e8bcf42c42f2c5e70ac617923cac4cb0f294ae63039080a56f19a48b18634a56b188c35652b38c5a1a32948d2910b8d45b62ce84cb0a2645b2958c72b0f554abe3d9876f0b8d4ab61f08f68a5570b2c8e8503788ee0dcc81b52a987ea10ca953c3310c5e10ca952d04f027a15d415b52a38a2e18d2950c13d05614a7e165868aa53b0db41d8529ba4da18d294cc63522d213ca94bc6e90f354a5680f855905354a4e31b92918eba1e02947c5210b5a177a946c17b08aa1312945c5af20dd4a260bf915ca50f13641c192858e3a1d827d3c31706be3e9a941c1e7035d4a061af8316a4ff148c329527da18e03ec140527b850a10fc328527983ea0a6a93bc50d0492172293ac48924e715f433552718eae1dfa937c51709b149b63ab879aa4d73e0c80f47898dae1e22934c50f09b1499e3b785c8a4cb17ec329526387ea1812930c47d0cd50f9e1f38c08a4b7496c867525f8a7a0144037525d87c20fac06783baa4b703ac076910f8c8a18fc30240ff803a005c07f910ea4b3042492bc0ed01d6181235bc7050d6d49560ff81bd0b7208fa929c263040a0ad2928c12301e9493e08f81df052d48ee325923b249b163c2a246bb896a178a1dcc7050d750ece1d983b8a49712bc7b8524980d2119a923c0db07d549160318466a48716f416c868ea483112c2208a7ca47f04ac233523d8b8a3dda91dc64b0a8d48e607490ce868b0d14353523783da0d943258548a46b0eac0565233802a01ba918c3170622118423280150a72374a917d09d0d9948b60778604a457076c0df5229885e0422913c64b052d0276038809ca44b01dc06480aaa12f199c84b52238cba48843ba86ff212d48862f4921fa03e3e6c14d521d82063eea90dc1e30355486623e8664a42f0fd421b52158a96407a909ccd90f05484635687988d4b341466b84f11a35147e352874d0a3d443e8878436a41f17f43018436a41b0c64213520b824e03e2904c6d31f2d481e095846100ce061a902c08d02a5480e13282b4a40311048ffc3ef081147f60688094a3f713b48fcc1991f2d47de0648094a3eb16a434351f38dd609b28f8c3c116ed476e2c291daa3df16a457451ed9806068454346838c221a0a357c44108962fd2047c6af011d47ae0748106a3d32c8c1e08b12a3cf15bc15b51e58332))) (q (q (ReplayFast.packedGroup 6 0x424aa66c2a90aed532ea54878ca99319a48ce858916fd46c60cc860b2361516e9e7836528b5531e3cc94c58c2e1ab2a61c5b50a05484630a92110f5153061ae8316a97f18b49cb54bd8c1652ee2c984eca17b11ec22594630a2e42f486c85eb0f4218d2893c033006213b285ec30d224e518a31ec7310eba18f431c850d0bd642f47d5545387de514aa5cc75d285924a60d88928a3bf132c8ef549b888a1ea4a4d8406a96f1bc43db54b5833213a203dc07b012552ce9ae8faaa96315c430254af86a21aa281ac61f206952b632c94ab87de46faa54c55d053551662869458a9270fbca4954a788a652963149216a94701ac1f25277837a49da187c4d7061d421e10082b70566098c13294190ada0dcc1b890870082008aa50c609280949962fa9264a93f0c341c1549d8b7e0edaa4dc50d06163eaaa4cc3490d51525e3138502a92b0da43ba503f8b1216ac81f54938c461e9aa48c0410086142aa21c5992885523e30b87a6a91b0c2c2744779836e1de2a45c131029952262cc85130c2613d2a43c62d25510f2e1e580bd0b9a52162ab8388a90700ac013838ca903144c3098636a84b50942e451bf899646faa3fc0e501ed51f60a28388a8f70db423950f3803e008487954798e6a1bbaa3bc3c3070551d61b69064a8e742743ca5471880e51be39a8776a8db132c2d18774a8d7168c820546982620a7a8e6c3ef2399519e2ce9458a8cb1c7437751158b7e4452a31c30d24dd5186333872ca8bf04c4239545d8b7e0ec23d4c6150f511e263c485cca8b701a42a44df59bea034c69a54598786171a938c59d0a2e15ec18683c324de49c42e35457861610328dfc61f0f1d1b2e804876f044e17240d891be800b1b2c00254558b6a18ac2825453888a1022a28c1bd032d513e00d801f02850c0e181835f062151362bf857b1721512e30b878ea89302342c68212a88f0da41c554458b1a1dd28b4c1b722d1510e28985c8a8833ef481b82b4a87f11c423986030aea0ad2849c2b70ade15d4849543d8bf611daa1dca25036e270aa1cc07b012150de356875881a7034c04a430186020c52a1ac5230c4e1412a19d405281a0c42a18c6090a464604a17d35d09d5387670e8dcf029634daa16c615088a18e2a15c043065e008aa14c06d08c9509e2b684769eb70c747ad54258e561df2a11c23f047a16fc89b5421837a008a9fad3f508dd507e2898c20a83b00fc01e816ea8374d747d58359281d41b6836857508e53b8e2228ee2a833180c1538474a82f13342bb836d06e60dc4843831103b613b2843c23f210e091a27fc1db09fe139aa0ad003219e10f2807c60b0b2650347bf8fb7201d504e2a384e6a8230c44a07d2dd0a8e3eaa27dc1db09f6403aa06d40500da0d7c0d384e6a2d3184c2cc851309ea45a431b540b8b02084aa04cfbd0e8340dc15b44278c46132c18e93450eee09f43a08426a80f029c0b6540589da4b740d350658b7e4192169c20105a60adaa01c079012550060fb86f7836e09fc11390090ded49de2dc823f24ee14129ffc0a10765041e0708106a7fb09242f244db8b06136a9fdc47108e60ff49fcc37300454fde1fd837108dd4fd62ff8576a7e716c41db468b8c4a1a2a84fc1b7213e4fc628887aca207440c88253ef8a2e4f7a9f6c5630be21a2a949d2930b914fae2c3851727be49b48d74d53811a354a997c57b0a1e4cbc9f253e98dae1eda8c6d18d203d43261ee90c8a167189485953e78cc642543c153e58a1e1eb29f1c181059a0bd29f0c1f505361bfc37e86d30dd60684866826b04920a1417853df8516185c31b46d98cb61b629e1c1eb27854d162659344a4bf14ec92f523186ba48c28d0c57d234148ce0199232800700ec001430780860c1a9ebc61d27ad4f7630892ba81ff017407f51c981c24722910c55524413f6e0358fdaa583166c96050c1807e430204dc0bb01350c861a5832089f7078427d523b86ca48ea8bac62722e9454e3099152a7b70d7423253cb82424f2a9a5c12b2695489e0f69226a6c307849b0534786ba0c42947c4bb268d49be2bd926e8f2b168c3ca51c78b1e4a3a04ec0b501391e2e2be91c68ef718643c547658c321dea358c65d0ec902e605c824f0d621b82976c12301e50d4e1a992eca64b0324992517f86a645fa802c35320094f662df80a7048d4f5e160921ea343468496053d58c4a41da9e9d35d0a05152e2a58553243d4f4609e9068a79f0d9423453cd8bf611d285ac1e921694f2e2188108a7931e34379827e8d2b0d340638694a78f035404a53c586c211929e1d0b10a8d4f062df9166a77f01b403581bf003a04229dec60909cd4eee2b383b6a773114c21a53b78b7e0ed2919c3df24660c429dad31101e94ece0699116a76303348b353af8ade15d41dd53ad81aa445a9d5c6e30d914ea6314843ca74f033c0564fe183d63f829d2c087010a15da9d1c0db03d6177413053a181b20faa915c18b24554cc617f9330a73f033c1f15315a62a09b29cecf79273704fc01150c1823a43029ccc62d1bdd4e5e2de82d90d154e5611780cd0f3d468e24291a287070da41c15393a04617329c8d1bd0cd14e3e2fa85fb0ca11e1621a86290f0a10ca922c355066909160339244847b09142b7823c8cf3164c33c538d8f8a1a129c5c47f26f64e262448a12a70f149c32a538587fa11ba7c2d0311f0a) (ReplayFast.packedGroup 6 0x228e3ae93de913f16448b6470d9686196c30b88a3113e3c0c59e92f30b361f043df909d0ede1d7467b841128962cec265851329021d9431a828f051a1e3c1f88b0d0afe17242e383c30d2a1c341a0548d814e5232a25c65b25e61efc67b87c10ede43642cd9573170d33de318845f16560fbc2228cf7289555ce267863107ea18bc58694631672182c2c9860528b24114801843d2acf04849e75459961a15fc198935d163a51647d54f0396862e1c2c88f031676508455982590b663a842f183632ade033c4e6955f814e0f8aa88c065013e4542a10c28b0c2e06dc13f86f327a71ba41364f03970e1644145865b0c2e18c42d693d308be2cac1f7844519ee3c0c3c693c90f3606c431d850d0bc2141417485f121014f4e2d68b87051618c431789cd299e2c349ae917b16720c3478093031c2945ee2c8860b27a545b62d682591d42178c280951107c530361fa955f1f1d2e1e5c38c0d22d9108e30b8445285a09dc2114c0daace508432e905b2ae6304c5ef90a922f63032ab9c65d20b60afc854957315ae2ba4573917b899645eaab9d2432ae5539ea73829eaae727f4a9187b1295a42a450644278b46109aab3c6312842117c32e86170582306c5f083ef088a34743c787b11f3a2a32a8dc58f0a423a82a10d42105820afc5098c1b297e2bb2a10d2b3284154663d987b1213a1d74a8c5421858255eca9187ab0cce0a7c0fa8a8ca2db2d04a1092b320b62cf4854916ca8432d045a18b8728422cacab9844507de0b1455989cd0c2e1ec43d5873d0eba3e0ca16902d04ee2c74212836d014e0c645e15421a8422d0aa46c5bf23c20cc49d783b304860d8c12c9246a8432e1c1628ab3139a2d0445086310912508459e86650afa166c3d987b1213a1dbc3ae9579026e04eca468b3b2a33520413a9488a91b18bc2dc94cf285649de0ff9276a8432d045c389cd058a2acc24483f50c2e2284452863104b216cca108b3b0b42123c5868fa308de039c9fb8589208e2c742b3857506e604dc01187b3047e436438d909d291a4aeaa10c5b307ea533c197848f08de039c2ba8373026e508411f54cf8c5e0fd421e84330a0604049e7548d8b4e185c0d881bd03162cec8a2951509ea2ce41c8850d291a0e0a5c3d577170e4acca8d92b3299d2e1eabb8b872ace546a908c4892ad12e1eabb95751836185c5c3517b8a26484267cccf91826303457685130d621cfc3d64cf9a2f619925dbd5192a452e1e9bc8b87091e33e47d18bb70b4e407c3e09563151555fe2449492aacf4a6c30b957d0912559aabed5230f56199c14e957b826255e624780e6aaef2d04abac489091e3d0aab9cf9d149d55c6750956f847a07848a8516d8afa2cac59d916d0a2642b43d48479233e1e6aa97c58f2a5d55b61b183e2a99f18c422f929b299e3d02ab4c59b2341559e318845f14ea559cab4556b83ee54b2ab4ca8d14ea0fbcaaa551b8c622f7c22f951aaacf111467b529b83ea3e7484a829aa4df145c94d926eaacb4c7407b82650561558e32e81f5288b0da4a22556187de111467b878eaabf18bc19892a72abb48e421e555b83c20712aacc1b72911555e09e90372549555632c878d0f1e1ef43d89214aaa7184483d55518e6a1022aa7c2b125be4c74a9c554d8b0e1aaa908c3ef2421552e267853f1a5955262bd824b235e439687290cca9370fbca4d5547850a0bdaaa2c35507d5550e3978766aa83068487b91aeaa7f293c7f38b0caa7b04c423b48cb83ea0684465829eaa770234186858721b21c6c3698fcb071a512428693fd877a4ff2a9cc1ad1bb953eea7d8a8ca0f3096483c46c3811a102439987370e6a1b4c36187a31f2e51240a98199049205cc27382f70a1a0a1431d5537a63e0bda90fc6150a35451e16185a903ee487a49ad3a50285146e1f784450d5a24d228cc0a70b7e41942ba8242852307d4308865b0992161c0d086cd0bde436436986f1214246bc866821504d60a6c28d8519017e0a441619146aa6b164433b55338cce1d62a98c6c502ed54be29085e0aa5b16ac1b49040aa5733dc7ec5479881251e4136552984b208f2a93c0a702dd54962c78faaaa4712243325521a95a1efaa8fc7b10e62102290ad2150cd15476992816caa3711147a053f9a7ee4fe423755198f563e0c3339294aa2f14443bd546b899651aaa8ac5a109f12e965b88ba514ea409c5ed4bd9a8a62f62a89d1bd0cc5544604f823ca827069ca0694128157032c055550f890a411aa86c3011be211daa76c63108be123c5b894ed170d542e808856d20dd542630584e6aa0f15b47c65505811a3582a81d3c701a6178aa80c13d01cd53b624494eca9ff1644338537989124de2a7ecf830d9d53ee5c48fe7180d53e60988f8e820f046c08354f7866218bc2db9172a9eb023498e94031a794f4e2d6852127a63eaaa79c0a7047953c6051823ca9df4a0418b835b0bbd53b62228f6e85a704f416954eb836e13e2a70c65b29c1532e32e8f99299553a62d4901ea9cf051c20452ffa5fe27f2a72c59b29c715f48c6526ba4d61eaaa6fc6fd29bd538691085ef0f1e4284a6fc7bf252948862ae9220a9bb05bc0b5807f0159419e2d99066a9b70d7423454d986b210d2a6bc437086a0fdc19a54d5828204fc818516d96562c748b68b3aa9a73c2c9818e3aa9a347cc3d854cf888a29d2849c2d7027a)) (q (ReplayFast.packedGroup 6 0x517a5d9cfa317660a4415e957d2a5e2ce2938c61724e20a427ecc1f70c2e0fbc7ec5271857a273450984890b0646342ac926a9a4f4fc46939144a4df0db4a1e87baa4d70a6c807d0950cd13f0e2d6952e98fb132c6074947aaaa15342aa926b0cd11e96186926e84d71bac13542d3811a34d2148c29105a641f4822828b04da1bc43d2942d25662f7a27dc1e920010b4e27d828b1292251c14882d30572559463e826d18f21b9ca6283ef17c2555c50a4fc180c6098227dc29105a60ae427d82b3056215d47e04ebfaab22f6227dc29105a60ae4ab286311f8649c427d813d1d7e382227dc60b05724b7c2c9940d040241a409e94170b72403c27d941300ca508a938c2911f860ae4ab2927105224b7c0d693e1289628f49f58ae4a8970b14704527185220ae47e19069027a49c29f0ca871bba300a7e1c2b90b2242047f28fc30bee08049f082c51e314f8651e954f15c946f626491bd23394e66145826ca2db0cac18442d3a2da0b4c9bc848f1e860b1467b8aec85a70b4c148820126f2123c9a182b3056e17dc13194190ace0dc4a195343a63a38ea2bdd4d10cd10b4e8b682d326f2123c2bd82c51e853afe16289b885a70a44100934326f2123c9cc8ebf24e204f407382d329da50640468373012635f275fc2590b6608fc1218ef5035247dc75f820d1af94e669bc8a8b0d8653229b3c59b0b4e2ed29a1c29120d24c749bc848f1c754c5e0948186a4e3283c50593eb1345474e30b87ab1f06108c4dc516d983641162448cf785163026a688664977311a421c4b87851647ca494c62f125115ee2bd86c3851653422bdcaed233a2b92211c2c529d10a465c384230af61b0c959916f08f242a430b82910cba146c145826d0dda1bbc84e873517b2132c28987ad23a5146e604851b17b51b0e5c3857b0b26182c30b8cf708462ee45f083ef088a45bc23c8a8d171207d43614bb999ee2e1c2bd8291182a108c8b78479151a2e240fa828b04da1bb4373871b0cce409c5dc829e9e7f0d9ca9e4bd79f564d74822457ba2da3cfc211861719ee0a4432e86310af611e4a7d90a90a7e49c45eb8c010a37132c28d52718c2e197426485171e8e0afc8e9c51b13fa490c56b517b8d1a17c48bd86728af745b4211861719ee19742bd8c0717ae42a41f7828b180209b484fc4cb236d15ee5c38f3f19ee15ec28b909f0d1a17c4338917b8ac61a3a8b6cf3f19ee4acc603857b0a2e427a5dcd4f91771427eaa08a8c9e7f33dc14884230c62305485492b30a7e302422f8bdb262e111479f82bf141e490c5744f03a86e518a780c3f523a533de2118ae785160b0430891f329bd0d069b3834089ff300c5c1914518110a465c3842309fe0a4432e861705163c048b78cf708f23c0c5778ae72732132c28d8ad69e070afc98a87829e0313fc82d94fa89ff18445c3829108460b0427f828b1e0233de30585910b663a8431d8cf70a660feca0b81ff286513fe211863109fe2e1a780d1f30dfa49e43c18a3c99ef182c2c882590b663a8431d85e32ade14cc1d3941708ee07fca279432913f07d49eb44ff852213fc145889f18022a0c5729279126706dc37e90c704fd227e145889f11a34c5493c489f950a427c51e44ff8b2209642d98ea10c76178c1b18545268646cc17b4291970e42a414886170b5a16442118631113e117c5f083ef088a13fc5c4865d180e53bc264830d0d5a3cbc3ac82bf1f962bbc2868ea0913f42a4317917b29f51c363df868685230a442d684cf170e1644386836d0aee07c444f84ff8c1614848bd84ff2966141a44fc63108be108c1608611170e164432e94ef11a21bf4ab0889e91a3426c211489f96e22f5c1868f348e1b0a442d68b870b22108c318870d04be2344305852122f6471c27f889e91a318c4386825904be0b0430888d107de451c56b48d1851618c422f865d11a22f5c572844503ee54aa468c5ad0cba132467b93c90a1a06c42ef889f8a0e0d541f14291913e16b4317949108460b045c385910c620a44a67833106524d748bd870d04ba097c75390b1052e24cc468828b061a3c02753c10102f2537267bc65d09921ab42f7875921423f2c93c8a5e8523227c317842305822e1c2c885c10c6230348bd870d04ba06bc14885ed19ee2ec4535828b27c206841748ea699ef0b0430889df1372268c2c683691f150a463fa87f314160a444d1470d8b5a17842f185290a561c341f148a1803a050a44fcb870c62164412c85ad0bc63a84295870d0a522284a46889f299d22862c88ea10a5216b412c85e3181a0f8a386c06301b20a5c17b44238c2e108c8548b3b0e1a2cf428992b3165611148968ab322d61eb2386cb87084637bc9cc85f1165653fc1f78445051611e4a3c4423970e2d0c3868423167616841628ab3139a2c3431d8b3d0a2615fc31b87810b8e0ef41e19475163918de28986170ed21d74a4482750c6d18ee2c882590b6617842f195112ade0d8caaf442396861c341628ab3139a196c45088a5170e33dc59583ef088a18ec59e8423092e2c741b69475014e2f0c1aa832d07d6491c06c823d280e06f47dc442387de554c3df873d0eba108a31dc5b90c2e164412c85e12a5e143459c828b0992531c31d4cf796861c341628ab30b7227345c38631291a533c58e832926ba2c342d3889f167a49c459c860b0b2651647d587810a1a) (q (ReplayFast.packedGroup 6 0x2ebc349cfc7150113fe573958b09fe0fbc94b940717fd04ce099869289ff13fc94b54718c2e197435686e7273113fe27f958b15ce185c32e8445280e2ffc8de952317d61ec4a4791c3057e2fcca8d8ae2a80f112c148828b091a534a689c7b12a45315e145863889ff5644ac58ae709fe0fb41f78bf918ae2ffca9187b30f561c6c33390f114122b8c0c082cd16fa2a040fa9027053e2ebc098940698af2b9cac58631224251c450444ff95ce185c32e84ff2aee1ec43d587310f1e199c2ae8c57088a348c680cd1d096e539c65d4c578cba185c57384ff2aee1ec43c7855d0f56199c3d9871b2b162fe45be829f21e204c45718a091d4e2a048138bae89ff562c57386170cba13fc22295a10996348c2468c37174630c468e84b51a260f0c5ea836d0b6e4bac1d891f726ba315c1be8d00ab43197430b8ae72b1613fc3c6879b2b3f0a2ca1644ff97fe2fe45be848d09fe45bc5f5559d9a461e3aacdc2bf137d566624695908e7f1cfc35855978b26449a34dc69b0d61423e84784b0ab17562c14c82bb05163bfc9818e1287070c341c15095a12a0a7aacac52109d1562eac584792022039c8b78301252e4c742028e28a4db14448a2926d202946561fa836d1f464a9c25a9194ab271b040a85519aa4654648be558bab165646148844b252d563ea01809306e63e32ac6c0a71785562e246934301cd56267e38aa487070f041c152918b32144c9485587a12a43c294bc61705164e6494b86388ee70da43b9558585a242a2801c62d0c0a10f4801812124ae0412ac1c50d227d56065128513145555f6316957b85a21a32948d291202952d628694b4aaef19a4823857d173d531e31794c6aaeb123ca3d5573878e1beaab2c4931ee155862cd85c6aabb15fc53354458b4e511290ac79b0f321a5c7c19214aaab47dc1db54958b125252aa9c4c90b0a19742d481f70ee9553e8f28f96aa8319740fa85810ee954fe0988f9eaa7b0fb423b552f892a41720d1c3d70985001600281a2aa5700fc08090c8aa0f0f5c26282f921fe17942b39195247707b491d54cf8b7e533a753c1811d4d53be166839a9f2302342c68f90a9db15d412054cf814e0902a64c59121fd3e4e24a8f92a98f0cc421e54b3891e3e82a46c5911d4150f60fa943ca90f11c423985f5226951c624681810982130c9f8836128c3018c1f254598b4e125c34353ef8b524fbaa25c2cd02d52ede1608bb68807100c714543d8b364f5aa10c5670ada17828cbd1970e01505e31785b90a09504e0328063052d3f060348fc0a81b1a84a24540ba6be13129f8c4c1278a130a9f7c5a715a54fae16d82f4a7c702346b446958b92171c34a8634a6f31ef47cc90ec8a0f16b4283527184ba43248d8d28d098a114485843298a5218bc2d683290a053f6612c93e29e07132418694709e0305a40b582cd26493b8e2cd85a713e93afe4e491e113a13a9e166940699f318bc21b4bd9a04e29625d9d02714992e960318ea69253144c3b248d183e6092ca24451baa0e41ba27fc4c91e05108e0fb808d04960a6c350940a852313fc494912509fe24a42c9860b0c2e0a4415e863108460b3c1688fe522de0b7c16e847911a226e45d98bd90cba07dc14d86ff0dfa1c6c84e8731174a3afc28d4ba58c561eeca298ba497b318c422f8a4f167a2cac145824b1dc52ece49484ff0b26108c14882d1059e3f94318860b11a245bc23c82df057a16bc5d989cd2a5e132ca54946117b1234631683f520de4a2c8a5856d28363e34aae94868847108c5a1842305220af4546828b11a124a6211829112520b2c1648a1492530a4415e8f01059e0b4449489cd1fb241bcabc914b0ada04c4808847919f13f665098489292627f2494c2911e020b4416782bd0c6216bc837845f1252273432e91b1088a34747ec51b185220b444fe492992522bb2780c42305220af45a18c1b0912524cabe8be095af07dc93544ff88460a4427f82cb29f513fe211829109fe0b44a7d44ff85222b5c16d8f011372282c14882bd0992273432e8fd913fa41bc8a5856d1f1a04c435886ff21b2427427f93f128c62e02780c29105b616bc8378bb30992282a5d9c291057a26e44e6865d1fb227f256bc42305220b3c50a492989122acca498ad69147133c78044239766228c15c8fe505220b1c30b892908462b145728fe7147924a65c387be91472b9c4518bb305220af459e92f30f82436449485931672518c586492985220af44518b3d25e61efc3ae86eb17660a2c9f793df04de46c459c48a38c2e0a4493882cd1252228c211492995ce2aca451c65b0c2e18c43df88a308be4de41f784451a3a1e3a451c29124e2228c28687bf218e0b34573861705220af4559942105162cec494827ea7c354fc59c537995ce2caa838d0710ce149c657389cc9147228c3df4bb385222ecc9bc82c924e2284a9bccbb305220af49bc8b4118264bcc3de8f9921da2a2a9bcc291057a185c5d99379059a474c960842315d14de65d9927185220af48e992c1141d474e3de86972a452ece1488bb305920b1c9bc91d30cca284a5d9c61705222ecc5a08a13059a451c5764bb3a6f2185c14882bd0cca1eac7c1866708462ecc166929515652ece33d829105b6096433d829105b616cc15e861726f219943d58f83203e169c2ac87552092199c24792711766273497f82a106da) (ReplayFast.packedGroup 6 0xf2445a8b21093610940dc8b2f06da110423d84b109262d4c2dd8ea3169e188c3d28b450b26182ca0d83b124ba0d6c1b1913e916b2c441b483c103722cbc248838f0936109445a8479088245e42588b450ea61d3c2c9860b0e621d747c1949b205a2d3c5a993d5255922d658881b9165e0f04248838f0936110423d8f6d1eca22ce387828e8877124c30d907a884b2d444598b51084a2cec0dc8b2f08822d442128b3b116a2d4c0dc8b2f0c36124c8c884b1077a2adc3d5843a956f2d442128b3b116a2d4c0dc8b2f0c36124c7c1902d0cfe2c842d49475156d22d65a88c570afa22d262bc8af169e06e45978615084a2cec22488b30cd21ec43ae8c56916b100c5a648b3884a120c59d444385a24432212c42516a6110c5a788af85a24742223c41f1eb9110e2128b5308862d342be81b9165e18541688f870d1a158c2b685f10bf611bc23c866b0f621cc43ae88b4888710942018b52884b2c44a8787b10f563e0c0c081b9165e40b4590836d0e7a1ecc3b7858907de186c24d88b3115e294c55b80a720ca2f0c9f983bd06322d342cd901f0b8e173415e81d702de03ec7ea84251bb2110c22392e894a7533ca8748b5888a4a8ca4d8b448407184433f41b983722cecabe8b53116a12341018b511622543c3d58f830d02362455b48b581ce04dc58880f71163121c71d41b9aafa06e45a94229834209c20dcc229092a06e44588b4f0c2219fc3e1869d16220f04240844b096122c611481b92afa2d4c24a88b5087e2c4423d8f9311621d3a45ac3f50c5208a4abe8b53092a06e42198b1106320da41e0861d073e1c9433f48b19f06415221dc47d2286294a114cb212b062d4c1b6843b07ea448431d8ab7058a2cec5888f8f116222d497e81b90d021f04804876f2b4608a45a683c92b4108a61b685b10b224bac2f18577012e09240f88228ab472c449d6931d1a82023452955a18afe17341258a528c7716fc16690652b1a18ec1aa92472a220faa21dcb211f4610ec247559183fe445221dcb211f4610ec10181812b170f5c262558385a24d6a101cb4d04062d42abbc12b00de0d5c938c36107653fbe0cc901c9d7f1cc43ae8407254618d418595831689080e2be820288772c442298b4f1d7e4a2c5a984b5096e114422a843f091a10ea75fcb4d162215fc4e8848d040510ee30888b1116a2d442c4950f0f621eac3ae8f830c7218d4142850d0876179c1018ebe887722c445a85a713a2407c10182bd24e20e6a116c36322a9080e5a8822d04060af45a6957d16a62d440dc91a084072d441018ab7045a2d340c086690f661c6c45888b5162210ec590902714a510ee0538f8f06da48742df9475178605bc0ff843b06aa0f640808fef27b1080e1018b50a99f1eac9d7cf830d01080eabe8b530d021ef434b8202845b122c5884203aa1e2c420dcc1b9169a166c2cf8b53297e2ada0dcc59703722adc2d4906f16a506e62cb88b1116a52fc5a985a71642029c10181b906da51d497e921d03fe4b3c16691508373080ca5f8b530b4e2c8445888b504aa08b4a6781b9243b029c1b68fb906562f0a116d4bf16a6169c59080a7116222d40ff93af06563ee2101d4bf16a6169c5908597116222d40538259059a090c11e81710322080c90e93ae813307740c8822d037d01c60388098aaa311ac3025257821604143149256aa97181c338551b84ca0ada7e9c08d0b1a3f4aa8cd5510ddd54560499403040e0ad2a61d143034209ac3d851a584024692a42d4850b8d136e26d90d5233951c680e81db0a095186266954aa8b30b5c7df430f86960c3a9f9c3d727e503fe02a80fea89b186ca2c54298c32545297dc57d289946be2c391aea52f063c97d50eb9fee01bc01e83b29f0b010c7c250ab8b0e46bc0d090eaa01f14446114fd9a01e0a726c4c2bb1fb11a6e0fb81b70d3533aea6e80cd02dd2fc62c2838295b736246eb4933926643c2437c48d10de19c483885f10ada1a22437c5630ace42ac3444695890a524a27fc109002e03a4056816c88070b4482d43ff8ada11ba147c36107c50a3631594c28267185c32e958b02660a2c22283ef0c620ffa099c1332b160a34244848716f50a36146958b02660a2c23c861722de4fdc18a914b290e4c74201828f0992132c5f143ffa85a1e6c3c68ceb1a3a04b4a148296851f19742f786f104d90a36ac58ae7026611e430b865d09124e6494b8bff0dce0ffc8b786ad09922faa099c4ff026616bca388bf107de562c7c3912d2a461eac33390f1136d04cea388bf107de13fcac5914b225a548c3d58667051a43c4435886f02662b6a146d0f115b906d60359460826751c4a9187b10eba1ecc3b7909d17e20fc41f986170afa5204289859929125464147828d0d2a06d40995471a8e25642a73c191038d523e31587baa8e32fc41f784ff2b1651c4145912d23e62b8437e90f0a8e32fc41f684ff091a11bc2b3856d0ce234062f8868897e3562c30b863117e23404148845f08963474a384d0197e2185ca38855d0996153433487b10f561cc43338d23291e1114680548f97e219a43d5866709fe562ca4790f1057a42a4500924315b551c632e8d138f1e344a5f8d58b0c6251c4a739471099613fcac5951b17e2111494b551ba8e2123469154e78522117c2258d1c97e3452c5f854d3849251221e5c0c3079513fe82284fea80f))))) (q (q (q (ReplayFast.packedGroup 6 0x469c5504bf188f62fc2602cb8507ea1cfc61a836d1f1e531ca4d8c2897eb11ec7814b858a922fd424d845f0a92110439f956518692bf60b092388f230fd41b694c718191cfe51482d1229630a49218afd036e4acc346868f17ea17ec2b685bb08ee2f2c098873f202d15262a482068e8316943a0454992f225dc51492c90a9212346198b5523221e42575c1f529a51e462a4848d18662e742c484790cd21eac3338a2915d630d234dc2c129251526514869b186a152423980e728f60dcc5fa8b9d1796125c5508487011a024c6bd4549a7ee25e44bb813d1f722d54098869b186a3f348e782c115fa07fc3c8846f0c0617ec5c290a10f6e1f14a919049203e30cc614859728a24fd42c98548970b43b4550479182620db45e585a70f2207d4550469b90de30cc5c28b9d0b120db45e5856d0cb21a24347914b0bfa17ec3078c2908e204c451482bd05b2424c57e869b16a92e164378c3327ee11bc80884730bf62fd43dd868d0d12452c5e585bd18520cec57e831d145205649f88069036e12240e28ed6967f16ec1dd4aeb92f225dca2c8b55248643c457e4a11892a27da3c4c57f0b3e092c3c4944892831c744a04207840e2cfc5088a892bbe3062544c207167e0b04508c207167e2a240fa8a11182e34646088591170a2bac60c92790dfe428436987c51f2e41240cc81a118163014929c5212a1134665448aeb1832166c103889f167d2bae68c8aeb2b1a30441038b3f1512108c5c24bdd86aa0cda508ca891f3a284457582072b0e2cfa508ca890b16494c508939705b252fc854860f17ba302c26595a587de544a80bc61f202d56362018a10aa9b199c87854b1a96211daa02c3ef0c365382970c6190d0d4afe2fd86889267188449947a7a4f21d7e7cd944c8bd31eac33545518ebe0a7a1c6c5ed0bd21e9a1c2c38d0aa20e1294dc4cf099a151294ad50f21aa476a929cc19040e2cfc1608207167e4a6c5444b53ab1a2d4c9ec517385824b027ebc61d252934669218a109283132432e81f52a991aae264858506d21aaa3a0c2bf21e206dc7eb8226840f081caf195e10e8241a45758c0b036e494c0e395e71d9124fe3b48d1885ff07b414b4207abc6081c60295e10e82494caf38a8905620acc2fe856f25c206847554207abc21d048348941127e578c92982b1056617dc2fe82650ad215bc103940522e60bfc01147418572305c5448f9d0f563e0c3a082cb058e569460c47418572305c5448f9d0f563e0c3d890c70f66427432c95e12bce1d042fe860f056e080457594e9183218b43158bdd181606dc2d284f92386107414147418572305c5448f9d0f563e0c3d9874115d64024af38a890d02306495f90a918221de46054741abc2250449f82010e8146668cc9142abd3068466350178b46405aaf3ca11057a250449f8fbea40703dc98e9202abcb1d647c19020abc70b2450855e1827a2842a89c6592a25577e15e912b057e2baaaeed5ab183211045fe55db82d601fc0b755d98266272a2a4c1a90a16152428255d782662932aeac13316ad574e0998b34a84f509c348477388f23e821d1c4c90b0a1dcc1d14fbd855a3ef2ae8c359066938be2648e2e870716147e5847b070555ae32e956aab9f158c1d855cd9f9643643d0844b08f640542f59128ab97063410455b3ab663f2aae4c7b12a1d57062ef95c10bc1571e2fa85f108aa040421b55c582662d628b8c61522e1231609988c4ab8704cc5af55c181b60f8a9c0c157270156fe0998b18ab7b04cc58554c78b6e0cc4a63815f077556ee1aa84c4aacf14443b25153a2a619828cad1e1254e4654ab394c6aa2f0b0c4e151538f661ec484e875d2a2e09d48a955b98a1a4972adac4452b6956de34089b6ab6b0c34a87918323454a662889298a8c7518cad9d0d52a1d56c61629568ab5f0b148c6417582ea0532109c0c70182084aad6cae7164d56ae22582909c5f161c71755a986560ec2ad3c5a70b522aba9f9c36d27e50e0e9428382aa7712147ce953b0f6556963408aea95770b0455d4b3b8abe2cea7c4c1f31f111d4639787509e1f3c3c75555a38bea17c421e4fd985823f6266cc65b19b2426aad0c50f1445560e0468d70a9370b04824535988822fea82ac5a720a94a8e2208f709f5b166c34246dd878e498436e8faca07f122c81f52a181b60f9292ec4851f96435433451fb83ea0a7a8c8c61d176d15261ac81e70a9145e62be9260a2d717642bb5163807600e4a14513b8056103a852c2c9254141968b1950e9edb04cc4e74f658c2645ac3bd4ebf826622d262bc6130afa144c95b4b53863206c4a144b519386092c4d64ad58b3a167c56a4b4f80d601a42a18654964318245904b4d9f0651325a2c5310bc92cee105838a965f0f041b49178964316bc31288b09623181c89d4ab7876227461ab8336916b06e44e848b18b1e14c49aa90d109ca177c852864e8ea70d8c9ac41b983722c42212c36d2b1906e621281b916761234a43931d11611d3e2dd8f8687131ccc38d86d3071a0e24185855f23f506e60dc8b2f084a22d459087531d462d4c249874f0b221dc424d84411ee211840938e3c8ea7126c0dc8b2f169e11243a98b530926117c7b84753916a2c843a785b11f0d1d3e45a8b21162210940dc8b2f169a2adc3a9874f1f0610ec5a98ea3169e0fbc220847b0c463afa55bcb11169a) (ReplayFast.packedGroup 6 0xb664618b85114a010c01e889305b222641d984b5181a2e14452803d008622641d984b5008600fc7d1889d090a111c73142d985b222e4449805300b20e3c1e183e51ed2010c01e88659b5a0e747ac42d9970a229443282d9118d21964498865007a010c5c288a5220e226400a803f00b210fc60b8497113a114cad183f5117a0c4421e893b2a1e18bc3d987b1116a43643ae91450c6a22b460cc50d2a49305e01e8043220e2264608cf691ebe0e546d74865807a010c5c288a5220e226425a82d9118e2194606c48b1ee521962d38b85114a12ec2c48497113a1f84229941d117a0af449d918c85b300f40219107113201042da905b251622d444e831d1db206dc3f082d910c92e1624d8055008600fc02c8b8507ea10f43148468970b126c59fc05500b21182514c36d167d25fe02a805927aa11a249dc6110c26231c2da88b48407169c10145b58b6a18aca48491f86ae0d841d8491d8b624a72481d3f71f724fea3e8c527292d18f6332863ba96e09c21e2c58b1f1106e6018934e811706e4045819b078a18f431d897d12fe4b24515463b85721ebc3e8813d0c751f46a1f848d0fa2124c48e891f28811f4649d893d288118f631e8a2c8f5f0ae4839463d930a260c96443c5878a26144c18a2d0592555a1e2c7af0fa20db47c78fa3209e04fc0a08479141e20244038a2b206227941e285f10c1e18bc31483e70a9256ac9368a190b2618f43df8681137e080488a463d8b260a2c31e43c586da413c4f28f8f027e201c0a0880920620fd44818549232a18441f3926d1432182c1e249038c0e0f161e286048fa30fd43d787d1027a54044818495127624f46098b85052218a42a44903827a24045e68903057251023e8ca0f092a27d23d7c7d1145625f416487ae8fa31234a8080e713ca121ca7a89a88f5f28ac4bf95568d5300fc021843c878b0efc02186a883370f140dc808b03361ebc51689e50b121f44a8787b10dd64e641368a29050a114c3048a192b7219523e8cc0d100e20241fa87d1206e52c2606c9e5091618a45cec5490d86411a3e8c809027e201c0a0903113ca0fd493182ab054e098c1df931d063250aca878a211c121ecc3d8909d0dd650a413a826c8f5f28b44048a0f092a27d47c78141100e04fc8188fa308f20fd435487af0fa12d563de8697228626a23e8ccf70a911ebe1fa86290cca1ec437586050c1226a41148a188d53098c7dd83be8c77280c2498a0e878b066c0dc808b0d5228b431d848907de186c09f865901ee27942c4950f0f621cc4204841720b20f12354c19b1405194e501849713e918ee5168a030c3a2024403940907de122415e8946878b31b49c843bf8bfa5052180c3f50c5252c20cdc08b0372066c1648b9c8337022c09e830120da4b2c7df8479004a1f440cd891d209e3e3c952856711be24042fb91270b12125433589510f661ec486c871b0e621bac8ed949f273209b4186819f077e0f1414486a9081d066e09e92cb1f7e10440cd8f9f0bea180c46f82b70ad2449c4278fe712a10c06164808a8337247424b8900811706e45ac830116ae022c59e8493092a2cc44e98b2324320fd41b68f8f298e22d445c88b70f661eac84e8f8320921a0415e8ab916a607fc90e408b93a60c045ab863b162611e4a8787b10e621bac3ae819b01162cc47c78f8d0ace0dc4329843f08a2114c204840f062215242f5830d04e22d1ca5a86348ca70dcc1b88575117222dc9cc826d04e22d541428199294e18a408192a90046195432893350bee065a045c19b06022d5c31d8b132a1e1ec437587310f6642742c4847903722d6424b83ef28a62c8c8c2840916aa3e7c185830d087e10542fa85fb168e022c2758653033209ce142827283370c045ab863b1626543c3da86c108f204c40a8808d14a9022e28685230eca22d2044d50f0f6a1b040a88089011605343d887310f6643642c4830d24ba476c8c2840f03a60d440cd83f107e6045c3d7463b86022d5c0dc8b590c762c8c24b8b311626039c24593428c770c045ab947b09124c7415d8e0e860306e45ac863b091a4fdc1808b31092e2c8ca3d931d22de2d1c18a8c0d1625302e1868e26860318ec24680e720222c4c4e98c0b2b8e182c0798b470602303618684871c4d302e2469135202118ee0dc8b59167a124c24a8b3116460fd47c7836d18162cf42498b3113a612545918b13298e2954a01863b011a35b41628ab8981706e45ac8b3d09262cc44e983f5092a2c8c1b68f8f298e22d415e816302c20b3455c81b720921f0484e9429063210f41d984350c5230161b08bcba6920faa0dcc1b905a2274c16581b8970b510481b866d296106e60dc92b3170a2f2c5018a0f10de28ac8548a21091244ac4df81b7202e27943b38589233d2f2e2488a02970b4d344fa41b9977255ec3168b85166242a45dc81b909222cf44378b1316ae16242459243157206dc33492b1202d2ee609e90930bfa180ca134b9d96b228b44c289831f7d2e16346868f0bf615b42dd847713ea04f45914aa1882a1064732497980864daa4bbc10517711d5616289c08a9315245aa897912ee4b24514473f811a465c8d345498eaa2e1439f8c350a9212545e58a291f1e301409887bd1f322a8439f82c118691d5639f8c35058215245ce849b0eaa45645e547558e7e30d43aa87bd1f322e147c781311543)) (q (ReplayFast.packedGroup 6 0xadc45a8a17014a1a4464e8af099d3332c05e8c3e9997332c05b932918d5339e1d584cf09a24912671c36319d90c7e17d831e99bf030c6714235819a08d2665c0c50186332c62e8cde992700fc6494cd3807600e46694ccf822a33a2665c0c5199502e666780b919cd3286650820692eb25d448c4ced899a133c6764cef89763302676c5dd210533961f7840c99bb07841204cd19a5a3eec68a4cc78bf217fc30085f3296133162b584cd0aca133c29f91970bc53276161807499333e246814c95993a326420a841719293266682841f1931330e08e91ea998304ac0c34cbf82aa061a653c5f90bfe329601f80430871328e1b0932a994313342679318992703848184c918aca17cc3384c8f807a324a5eec4cf09a22f7263dd5ab089d31860ee8233208508d611a933e98bb01dc88e423b8ad615948c2823b216e178211dc23b0aca3a8483c81e11b5d08ee2fc85f3191e08ec327422d807a01041234075845a33b403a8275099e134c8368075057a08b46308d2d0ad615cc26684cf047608fc12c8c5d0a7d02e613e8c9080eb01d405c82df19fd31762fc84cd099e17cc7ac864e8387133c26981dd03850ad662e8caa81730ad463d82b5058e02e415d807498f7318463d4c93805e134c268807f01c6008a646c57d0b06308a63dc56b0ae608fc11d8cfa98c308b42fc85650be61434750864f1a1530be0fa926a856b0ad452380b9160e133457a8c2f15de120c8a187b321b215ac2b291af0a1a17848074c2f985e133c26981c7017201d415a822d0bf213342f982bb24da330c6638cbf05160b2413d8b050ca232340908453021530be26684d3035902e605c822d19d902e667f807505720ad41458c2f059a02e2617c22d0bf2133457a8abf148e2c148cf850d219502e616d80b90a1a26bc2668c2f21f22d2a617c4cd233e287a11dc4cf09a607840e140b9845a17e426685650be6193c7508b5d184a2aa4685919e80eb0ad46178cef045a339426784d3050e324c66881c3038e08ec118806903c2318466e8c7b19e201d40798ca280eb133403a80b90a1e0b3450f4c93845a339413d8c93194a328408d8c7a994b038463d4ca181ea31ea62ed305194d30be2678a9f099a308426981ad19890ad626784d3042e071c66d8c2f2002133426784d3036e308484582c9056a0a9417081ad153e06846608ca51942087c0a28c5d23ee311215ac217045a15cc30082f9056a4b4466e821f18c130be8008217045a17e42b98601099e17cc81b81b721160b2416f82b519ca09ec1458c2f0ca248e46495037899e134c8365001a06e133c2698217038e400466d508b899e133461084d3153e06b4af45037a06e1e0c37f909d0f5a13342678c21233e2a7a836c1c719b540de26784d3042e071c66d85f90be608b4286864f042e133c0998c2ea00322d40db8abe845b33d41168d2d191e400416e82e9045a42e48078cdb256233fa807c4cd099e2bec580850f15e930be61781b7160940062b5857305d20b7411f4f89899a134418a4cd799ae32ba685d037099a133c2a4900f1859335e65384f1197125d64ba8d2c999b160c9c1919c991f133c26992e698e311fc2448c1a92eb336c2788d0a827304d409c9030845b133c67a925d0c9613344ba915506c608b417584c492eb497432585650be631c46668975052a097c8ca8f8892eb17e42b585710bfe133c01f803d008625d41da84391222422c4984c71a4ba08b432584cf09a607b40e1856521fe41b48738c71099e00fc4ba888d261a06dc4988cd7191e10646694c71a4ba439c29d822d0ad615942f183df099e134c0f681c320023f8c4b9888b036e31c2873c22d0ad6159492e85e307be133c26981ed038615cc2f990e7047e0a5416e8f88845b08b42668c070a1a0a148558a8c999b1334267925e845b08b4666525f86c64c82116d25d0c96133c26981ed038615ac2b984cd0aca17cc14a822d05c60b7417290e7048219cc98380cf06c6497c8aa422d899e134c0f681c30ad615cc266823f254a096411652b1843a338a7c4c67324bd33369848f892612133c26981ed0386133466d8ccd036e49b69368af49f1313342678c211f122a7a952d25d0c964c1c1758cf4a4db0684523525d899e13340f6854500d60a5a8e7d5bf1741469e36b8214a33f46bca999278a32f07ac94d51958ad6159417485e2a17315ac2b290b8a30b133c269825d04b20702128c1d501860942656ccad194945660d08aaaa26b16642ce8bc8a16f07848215093899a133c03380650a8541b626784d12ba140de26790370a2e143c6175037899a133ca0f8c249f7717146714f89834233327acc65106ca420a778c0e926593b669a48ed786c20fa275dc291040d39ee0f995489b5f0d8c94d4dad8ad215bc2f04d4b9a96399c0a48d509a97051c0a58d4a9af737640a58d409a330d8485b4c359cf635441068e8295130a445444c339d2e3d9c2538f7298533a5c7b784af1ecd305e0d08de4981b3bc475d820d1ae92e162b193ba927700bc0188de491730604a6e48ad895a12ac7b148938a7614f403744478be217d435442d985b22e144528053008600f402c844708a6181c44e8893113222b4608849710de231a456c3e5096a53fa449c607076612d4338856326ad111e02a805908ca0b645c288a5008600fc24683f5202210f42b385f10ce1) (q (ReplayFast.packedGroup 6 0x3e0c8b940258602197c4068025033612243e38073196e213c2c180510cd2159c3d888270e620c34044840d026254f2039c19b127601cc41341898c1213aa039c8170602166c32d8217005e00b401984850b1249cc3d9876f1a8238a4643837706fa1dd42e68073031207f40e780bf0dc209320cdc93b0602082c0d0830f090a450c3da86c105a6066c0b9920485a700bc01682d2861f237c406803321b6235a0cdc3010cbe0aec163858b090a0c3c180820b005e00b40cd808d1a7d0c3e180825905ee0bf6142857a841724ec40b83010b36162c40686310cb600bc0168025006635047148c87041a082c70992751bf61ecc17482ed213a1dbc3ba8e071bb2172417e837703a2045405e84d706960c3c38587090e9a1a8c8b1851c86030c044748ce910b10c062b9830119f633a446b43018602203430382b9058e3ecc8408833061a32c441c884e99630ae46544833805e00c46ee882686030c0462388211fce2242180c833102e0b04406830121da42843e28cb1197215cc4a88cb520922532658c81721da1bfc86c8cb111d20c346784cb1a35e1434a468fe711bd0c06419880d0012002c42c8cfb109e181ca4682670a1a0c043ac8fcb104d20ce419880d1962216467d86070cea209c1868839891a209c2e0805b0066018441c83eb07923d42658c817196245ca419c8170b36002400582671066227c67dc8590ae620fa419c8171066166c44f88269067205c160880d061a33c430383010eb233ea180c4c9102e0b0430e880d0cb6199c35690ed053a0fbc0988301106533ee406830d005e00cc7ca8fcb0a1a143c4238e150c4e0b748654cf190b243b4a998f948b93166c2e44ced8b22552a674c02f005a02346a04c2f858230ba673d14321aa3e52670c58d2075337e15c906899b709dc6a14cd9811a3562665c1b1220932e6019895921b625f265bc80d006620fc86d884e996b149ca464cb1a6f2205a656c84f220a211a649c6c31f3920366499045101932762cd8bb78afa4aea406c8531926205c01880330c3a2edc45d8c9d0bee180c40684770ace13b44718fe712a9203609e880c993b324c40b861d176e22ec16382010b16198c3da86c1056e04c42448151011a238a649cc93193a209a649ccad192532be30e8cd8995b15cc64e8c9f11ad32a601780311bb9327e0178031182d32766498c9f193a3f9c4294c9d861a0174019805f193a04cc41082b9052e0a2c77d4c9d861a017402f8297006200cc1458c9c993f324c2b9805d00be255414b883f051600bc016808d1a6532760d08ea899370c340d08eb6992f123c6bb4c93925e017c02e8297005e381a645c02d006631de6c08f5706fa3daa3c8c7911f1d136e0d084da98d73e4c7d2820298d3341c7ca4c678342356262fc4950405316e289894c98b313243c74c558342354a629c5790b0615f48938950902f205c7f58c508dbb15f436e495d8ae625747f388ee98a3217c017802d1a82023447748c5811a0c346b84817902e44b44624c4f9a6a37340a28dc0989712447ad4c498c5a485a36ec4910db9311e45485731181311630985132029205e88f8816925f0a2c4c44817931e0174017805f00c20a5c1458817125e11942228e00902f263c145805f00ba0a5c40b950108f200bc6fe82b9132a217c2c5857a918b23144c74c438b1630ba620c1f5219930fe26490410d9e433261dc33508792dd687291ae95e341943d44703861a3e5237ccfe710bd1a462be86608ae7182cacb44058e0649e21dcc041007a15d42b6824686471fc424b87ec856b07841ac85010a85048e067835507564ccc19a40df843e093205cc0b91e9e0e547a540b9873a0e5c7a4404d824647f462c804d017e02d462f85f90bfe18042f980b9191e52c205cc0bf18ed013619180df261a2f740268c99061613342678ce30172070c1778c8b196632e466b8caf08322f8c98d8cac817301340e182b50172327c13d8cda8173070c17380b886470c8c62c40df98b2030468a83b918b202fc05a8c5f19ce048c095836101be17e42ff843d08c10ee609180df18b202d41dc8ce718d50ee61778ce306c217e42ff85f30c9e10f491f4123809a32f206fcc59017e02d4060804d1932133c06f8123064612ec5ee84b51916316c6548caf196a32dc6718c61083e0e0466b8b748647030468a41239a2a17e42ff84bb18b6339c21e40df8bf217fc21b8c59017e02d40268c990246037c1dc8323191612e42028c9a877332642678cb318d2338425c8ce318c2325468b86a507022dd2191c0bf016a013464c84cd099e0c8c62d8ca9195e338c630841919ae2dd41868be28647326425c84051a49037e62c80b5018201346588c9718ce343419180df1a210c8e2b885ff0df1048e62c80c1009a2f746588c971a1a34440c080df882e326426689ff061a2772052c123030d01360268c99017a02dc66f8ccb18a230ec6718c6118aa311c6738c4f05f613c40528c410ae6310c06f869106460ee407e469199ce313c20f8c528ae7323c61f40a5817a332c66f8c5119c6315405b8c3b18c2311c6738c4f09e215cc01e8ef1014915ce64c84cd099e00c42b9894c814b332c05e80a5189115ce26b8c44814b33a40178c93199602f466f80b7187631846238c5119c631546738c4f09e2326490d8c4509ae0b7c2fc856b0ae6180426684cf1896) (ReplayFast.packedGroup 6 0x1c005802d001238fa016c031006613ac9f684e88017003400390a900a2002c019805f00c2150c2a3868b004b158ca504009801a001c854800900a215cc01289690a1e2552012c00723a20032003c00d05a2001c3f24009800e014446f40078012001c028890100b601841f2800d00be452c47f8025005a24142a38513191500b6006800b0066189437094a0804b002400388ff00a2240402d806107ca017c2a188fb0a1e322a003c05b00c2014400483e5004a00b4018805f000e21ec1e18261181a206a003c0730b1a07cc1b4800d00a20ddc00383c312fa19647ce87b328da452c4b1400780b60144030800907ca08641258007041a070210cc05b00a2009402f826100c200241f2802f1bf101ce0288377109e01cc42c41c1805e00b469c400780a20ddc4be85890cb216ac02d806100120f940068007004a02b401680310066332475a8d951aae0e0440390470f661eaca4a956b044622dc16b8eb080e715fc32c8663078615fc2d5836900b60184028800907ca00340038025015a002c02f87b30f561c8c3b785cd0b8e143403983a118ca0c64a96828d043207046cb4073878615fc012800b00be086c10f952d037e3352006c07318a1002603980510012260c0068073004a222c125885e801b01cc00488ef00a20024039802500b600b402f82612a0a217a004c009001a082e16b8bb8801b00943ed820b001a092c3eb40098e9e0024003814324dd0b4e2be82bf27cd082e028874f100d00360288025001a082c43d82cb116e1a8ca47896284173a8c105857d001a0094169830105a21f6a180c57d057a4f9c2cf80250016017c16581bf0516185c8b49293116a1434a2a42d3857a009443e93e7059622ea006c03100664cf42f8862500c2014402f862b0a8e13ac006935b066e082c62985bb215a0db423c83b10cd20ef43d987b10ede1d74180854912a20b4c9ef4301804a17342e7859f0ae621f2105c20b06ee3a8c497420b86ee01444be8377004a220c2cf85bb0d1e0af416588c10416452c4b6420b8c42500202ed2790342199c889405186020ddc02885630066436c1058073004a017402d800b00be01840df910505764a7c445899510be257c477837512e50c061bb8073060226544c78c9310bd0c06963820b06ee0aea105c20b06010dd632c81f30b4a0dd2105c05f004a002c0df91050066436c01883770416220c42c895912da06dc6c9420b80be009400581bf220a0ddc02885630066436c01885c100e61964105885f103632b441f929f036e1dac74e84d71d95082e02f8025001606fc1bb80510ac600cc86d807300ba016c016803100c232a44af820b10ea4a7c0db88a91ab63a7410686a2860300c4039802500ba0024005805f0ac2263c42981bf052e0c044aa81a11c960424abe81048603009443e802f060225a40db8dea8ac3017c02e8297051600bc6fe437786ee1582370c5630d111a8e0fb87408ae70b4c62d43778d4641f41bb86070c4a1b8415e82d105ba193c28687df0ae61fec8cf87d68dc34744351437786ee017403084690dc20ddc148802f0ded1be628b8e7a8def112c71a46e18ae625544298fe711c51b5e0d08cd88d4701cc4ae885e8c6f16445884379836e405a05cc0b91b4e36a41c88da486ef0ddc2b9807300be017402d806110de257a1bbc07310de1be447742d38a2e14444b142278b2216bc2f0419b8b620f5c94e407380e6089c0cd85a906ee0de431b82b905a518de0198f1b061a209a1bcc19b044e01cc64f837780b6009402f82610ae600bc4a8883f049637ea039c073044e25f40cd8377049621621bbc02f1bf6016c113802500be0982113c22706f200bc016893b041a3502113c19b06f207cc2e08073044e0ddc65c8959060225b403989890c2216a449782c50ded0dde64f8378844f00bc709819b0b520de40f9857300e60ae41bb8c47058649e437f91472012184430c822712aa332c4a643778cb6066c2d4837903e60ae401680310066161c31b81a1187e35641bb8eb88c6f066c0f98891219a0b0c84b86ce86f30de42b0c02f1c250de603988590b22066c2d482b910420b0c0fb8783228e1bfc30886192012214c881884685a72084126c1f727ad066e012881b004a01cc4418573193e21d2039c24d05a6166c0128867090a46842b082bd05a60094433950f0f661dbc1bc887100e615f42cd805d00121f6c0c086370212066a31bc5c1004a016c00580610c52114c26283bd07ca171ca7b850d10f21934287860910e9158601282d310ce543c3d8875d001600c4019805f10fa518c43a81bf051618dc9ef942d10f21434436862f0a0a158c274407385a600942b0886710c601cca87456185a6158488c95b08ac30b4c2be830f85860c3a1bcc2d306f21ef434b917886f3126c169865f004a10ec340886d20ae125486f886886eb162426481a106f23e541ba91430f661b4c351877486eb0dd41c091a70ac10de62c487590ec61c4c82086d70f6208541bc91428d470ddc10a451d8b5a1f42187c1f720150c062c7830085a70094169887b0d021ef434b950f11bd0b4e12682d3004a21f4649881a860300c4019959485a7009401990db10ea219c044881a849b1a043de86972a1e3e74413420b8066436c882894c83fb1b7c939419b827a05aa044c30d090a339a012c301102e464401240738f56)))) (q (q (ReplayFast.packedGroup 6 0x245420dc3ef28de102a139c7f90f9e060422784c1098a229c23c83d705821a444a74049808e000c34c802b071e106c3e78273092e24543fc84530092529c423844f200a040407c88a705823852139c7630b42186440587bf0c321d1c139480b8f9e1a1c16087f9089e229a139c5a10c3200a4375876909e6143413986548ec70c6418e89150ec3114c0244747805610fc229891507de404c39d840a88371a64023841b2a4240b23a1c2850ca91cae162883e8837106c2d086190e561d0c48d472b88361f34395904922e60af43f7890111351d0e298858f10623a842c595af10d51cae3de869724e9106e22986e508a6012e31486090ca2193429b8295052601bc441802b1932009c26280d51a8203948a640478d32106c490804b008e2632227c2c91201012eabe880a808f1ffc4c3872b0936011c02588e10b121214823913b0f661eac227871b1f061d0c4ca90890e921262395c7310f62543c470441b8d321ffc4c388e1008b137439895c880071a643ff88450b0a01144c389890ec21cd426e85850ffe000c4c340498c524aa2022c8450d32106c3b18585000726243b0871d0e6a1d64395849b004e00ac242838b070a26542ab8045008e012c024802b2276103422785eb0e8e1c4400183d10a1e13ca3b1c58513121d8439a84dd80561214672441b8c421ffc2c28029005613743b0873511b21614015802909ba23f44c987590e561d8c378891d0caa14343b283190ef616843b087351f0600ac42887850d0e249c20a841b08152476014827291fb00a47f593d511024cbc4bd48d9805610fc229840b07de249a422c6990ffe21144734851805209d413748458b06262438987b1108a11e433448458b0626243b087350fc60604244913b087e13023ffc7ff11c21ffc89e89531fce21423ffc607091a21bc8b78ced2a9619d42bc82b911b21ffc46a884511b92366014883d10ef43dc4c447ff8ffe26044ad88458a1e43e23ffc5a10cb6132c01487ff03ea3e5c36886cf0e26199c8208369131223e4a34947a8fff3f9c45346998052263c4b587ff126e123446c916f12961a6442247ff88fe23643ff897110ee259c59d88fd0c22126c4c7896b0056009c0148b750e661cd486c871b0f46476c1c2901512960ef41e4850d0c16164c7d5896126ba247259dc02700560f0462f900d070921de59d86bf10ed2cee4c7896b004e00a401590d90e360e141de83c90782258447e85910b62177c29891db129521de01380290056054c0a88131108a3f4c39888771f2e1b5438e8385095e103a43bc98f12d607d40f988b519be21da3ffcb3b12ce1894abd87fe9677263c4b5886f126e23642408b3b16eb00acad5840e9677263c4b5886f126e1204014802b0e623f4c4224b2187920e12588d2851f292b561388abba21208524cac0270056511a4c7c8d90b12009c014802b091219a43d9871b0da60e2c2af821510892626014802b09b9260e815838a92fb07140e3806d00420cd2003c0071a3104e600381389127001c4494979800e25e24b9c0072811240e003890292db001c7de4969800e2c824b1c007243922c600388b08bcf001c2f3495f800e55da4aec00721d52566003952a92ab001c8d84951800e51024a6c0071f7124ee00393f89267001caab492f800e421a482c007285524060038fbe91ff001c86448fb800e4302477c007273923a600390b491c7001c9e148df800e4d0246bc0071f09230600392c49177001c7f048b7800e4af21d2c007074922a600392fc9123001c918488b800e44c2441c00722ad21f60038dd290f7001c8614879800e43123cbc0070f2d21d600390b090e3001c7bd486d800e4132434c0072071219e0038f7890c7001c7fe485f800e3fda011c007004501be003806e907f06dc41f48599ad208347564853858a2aea427c58322a64672423c4530c52529c954816102b656ec3c9483fa02e40cca26483988a612f2419c4c90f19209e0bd8da090430fec1fa833a9037001c1b090a2902f01a407c43cb8afe0f2a2b0c12b0ac120362c58c2e878b19641e243bf8c060efa403c585293d154e2a98b3a8ff711fc90046b5810a1ad21bac3c306e91f960fa8b74823b047465f433f857e24ca18fc33f063d0fde1fb916c8fbf166c56a4071816a01c23edc15725a11f5e32c93908db3186436c47d18c264a423e3c65923791dd632d94448ed70f7491947538afe51da3a6c00706ca07ac862470b83aa4ba2384c1e305e11bdea679046876b158c2b383b48dcb010c01f83f50c5210e2370c043007e0fd49d446b5800e08149cd463bab56081c2208a048c6714ac84c45cf800e3f8a2b9c0070ea515868308466889b18cc6bc43418076113422083408a5319bc88544e980ce01942a343a1800e17ec326938f03da466a1bbc00729aa498a1bac3690b3a0e7a1b7c07f06dd083e2c081f30496083a180c1a10c750a36375827084470a2c8ee421b819e48d210cc0070bfa180c354916d004507061618a2681bf0f241e18b1c80e7181c286850f0c9a189c45a4061800e01bc85a81eb0c9d017e00380db1fc242d4327405b8b7250d40ed943080a3163c29893bc8067001c01f90d28063073c10680c1072e087c04e86b50dca037a017cf391ad60df4798402d8a52177a006d1fd01a60bd2005cf9921e100260f994490d4243c2003c00d005e) (ReplayFast.packedGroup 6 0x123483e82b92b3244946038c252572181c3398c23152e15a41e4808d240634d49e38e0c84df18e43cd872f0dd2103c8f2826e904b4f4c3cd481589aa41f403a82b9102a29a441285f70bfa098ca3f9538904b42944f5481fa406384240ac30d1fce135483e82b9102a42042fb881e902b41f42468a8d00ea0ae440a8607104a17f4416cfa728fe382a412d07d0572207e85289ae902b2a5c55290bd15511ffe40589cf057227844d287ff141602341e488119ad24f1c791480ba87a2692402c08d090e34f23ffc7fd091a21c43fcd31d1c251fbe03591aa8fc739841be8d488fab35041be8e30876b0f6c12d80a3076a178a3e9c13123f507f60fe843a8f9b125463547c9899a18243024787850a47723b5c6071f691d8e1b693ad2aa91d4e16191f48e9b08041638242848f189c1428295052609fc0d8850b0a0a091c11f80cd10bd1c9e31385230c12193a38ec35507564e7a367c2570b9e1af630390cb0ca21d341794699a5721644313852721fa0ba486546918b424b8231ec72d0dce09b493d840886a70d4c6f894c10865138e2d885910bbd106e2d685910aed102e2c885e287170d8c1f54387811a1c6c369954f07090a362c9860b12622a040fa8b7d051a1c0436a86ef24f251247cb826d057a28241248199050a4ef427682f706be14e41bac17d02f201ba146ca810b26552c305847916fa02342468be100ea1b0438e873502a2054ca0381311f3e0fb42fd840928fe129471e42158b1a1b4c38d808d1fa101260498095002e478a023c69900060124014804706ea250c42b8387042a21dc4ab421590ae08544bd8029051a264c7f582cb253e22042dd820f036e24243688769202e4acc493428d90ae00a41c58881058e102c14687be88171f4c21d8927126620421c5c38b041d08563e98027005225a4298858f13263a8444081f3042a0e2e9d786ce870f16344734375805218f20bfc3750ff5011e0248027005205fc4738825111e162c023417f804e00a4015817f070e1624666866b0f661c6c3698385132a0e2c1de855f042a20f441685310b1e417a1c3c027005200ac4a188bf0816215a0bfc387004e00a44a188bf12f6215c0fa857f02fe40f410a4387804e00a401585890cd61ecc38d86d30716157c10a883702fe2132023c1f5008e19aa024c2b9005200ac1c3888f103e01247e94387805200ac02482710dda1bbc86c8735081e339438c86bd004e00ac0a9841b106e0e1c412441b804e1af40a9843f0f7e1b44014802b1fa607d47ca88cf119a1f8c10a88d5094a18a4853957d0b0243444c0440b9fa607d43988f97081e1b54360871d02a60e1e257838486eb0fbca37417f804e00ac590417b81aa0f9204fc1b5097d012e3918374809300a41464047a7d20852022c17b02fe01ba001c6990ffe011c0228003132622bc4084003808e1a643ff8003008a255c26586190092249c04f804a84d3168418e84970e4d027e1f7865b0d5a1cb446c404b808e1a643ff80450006255c0258655052a0a4c3048049124e1f4c40881810422242418e872b11020b3413485cf1116027c978823d1fe24ef2134c957098a009c015835b06aa13ac6b781a70032446a108c18125121d8c262404b8092249c2d0850d0a6e14c44bd804b10220604013802b0982131423c83bd11ce0e142bf87190e3a1da43c387ad0b96220412494ee80971f4c14285cf102200a494489090f2a1d9c3748268809318243e984530c52437486886510a6e25ec14285cf11062044014802b25121304484847911ce1d4c1358718808b011c001869900560114024804b030222bc4ad8609042224b422986290ca200cc260890f08f223b448e94650ea50846304841b115e15f410888af03020e1c26084c50e6611e41de871b290623b2108c50d005610fc108890f07de1e54aa1840a883722bc265862121ba138c496404b8096106c40a44e387de196401586ad0dce1cb448e84dda25e102a20dc6990c4a1fe4304864d087e114c3f7861f0cb2132c015841a809701243fc804b10290e1e015848919c908463ea85390a6e14342cc802b087e1174229887d11be24b41f7840b0c3e1ccc84e84f509e606c418c87ad111216fc44580a329da4eda025c5370c121a640158c991d46012c19c8ea30c1215f410883870fde0c743f44387a41600a40158de109c63892139c0e51f9d08468e886250ca20a1417284c108f215ea025c6251d4609ca024c6990996012431288af00960844298880484e7114ca6b8dd124ad012e312804b042341dc4a7404b915e1894304864d0c9e1174149880521b6163c2d7876b0bbd012632c8027005200ac4ad89810a62163c3a38ea110ba243c44488ed0b1607cc1b4952d0d9e1c5410893fd070d0116023869900060124139804b00661d1c30c84cb09ba1a4402244dd8cb2246c1f786ad0e5a137446e40458fde01143f1469180661a4402287c9089e223ca9091728ec70f4c2e746918f9a113c466889b090a0b0434840338c12114c314864d0ca214dc29c82950066010c3b1885e806718a422993b907f24a2401947cb8a1a13ca025c8c90f96202c418804b11e520c63e587e90302113c260889508f21a6a405c6990c321964265802b087e114c47983ef28de468a3e7c7bd0d2e543a3b1c88322b91d1e29883ae84e723e430c8659099600ac139843f08a6)) (q (ReplayFast.packedGroup 6 0x1a6427381d9088621ac286919f110629843d68a36870721ac286844309ce07648cf808f110233b423c85910f0612344148a3714720e0c51e482f90d6143422184e703b2467c0478ced08f216447cc87570f0620a47e58a369053467c83c82cd077a157c4ce44f7a33e00ec01c882f109220a42d184f70ece1d5c7e5408f90d64ae42c88ced11020ae4303888f05da04ac94785e30ad6225492b86070d324ae42c88ced0572139c0ec8443110221ac44782ed096e04ac8fe928f0bc615ac44a8187019618fc29d850d0b82023ca27846b066a10f4387408f89aa5304905808f0f260ce2047d19f1c2a34dc4858e19011e361a44ac63f107a004c00882672aa24b2a447c86b0c7e14ec95c84e70886223c440860705ee096412f8895283a53746e88874912b4ae42738443111e0bdc886920b1c3e21ac29d8ced091a2254370845910e92256440887713f628542488a0890ef4bfc24a849313d921ae435844309aa09740d792b905be139ca60920b10ed0a3e25a828e90d74ae42c88ced09ce110c44790cb0c52179425a870f10d5223e26a94c124160a4c91382dd111d22062c892b90b62110c26a94c12416139c44085e104ba0b7c447c1af10ed22062c88771088607642738ced08f2143429e863f11020ef41ed888f0abf16147e5830d0eb24a1c333855f0535223e22184c903b219742738ced08f21a64303919f10562984037845914ba0fbc30f88898d5a18f2441d0d91f9522062c892b90b62482c27385e305be388a42bc01f0042099a428c169289602b228fc06d00d21182221c4430a62147c0284443888607ec0ec84e719da11e4428848d011a215c60392790dfe1bf4380871b0e621b047e388718ff605445e094f917d5215e676848d0c0e4ae4312910d0b5e4a2c3dd82dd05be1944459840a90a34f545c9444383b207ec2738ced08f21a642468443180249e45c586ff0dfa1c04046871b0e621b047e387fb02a22eeca7c8be28887139c0ec840503f507660ec853110e24ae415c89cf08862d2c34c88b503f61434273893f10a21eb4166885690e34ae415c8699116a21c40ec850d09ce22045248fcb1bb61d62440c84d03b121c60ec850d25720ae487c93d514b107662c88ea10c0e4ae415c8699116a139c18b8fab0a3e0764438888126060b746ef81a1036e28d2440d2b905721a6445a86070b223a8418b8fab0a3e07644388ced091a139c86586550c52482c387886b05be21de6ef8e2109ae3852438c1b7156921ae2f285e10b620a3a28fc5910c0e0c5c7d58ced091a25140d7806d00ca01a414988b708c218a486541d98b22181c18b8fab1d42139c31892b90d3233b423c80470572170442e80d305d20bb416f8fed1d8a3a7c73e8ed31aba3b440ec80bd022a135c1a588ab0a3d2176676848d0b223a8427392b90d3217942f085b110ba0f8c0328063038a03e46f682dd21964da432a485d80d601b41b080f9038a195416e8dec862f33b424685912572217480e94c1062e19541ad82e90bc9217642e82e91f6e1954010934690bb17942f0835b0b620c441f1802100ca069a428c7ad1569139e27382c109ce4ae415c8699057a33b42c882c510ba266c51a848d0b66523412c90792ade14ec428485d89ce0b1495c82b9057a33b423c859110ae0144298913f03323a8418582710dda08545564857a5720ae467685910d32123442b8ea1155a3f9c55a48578a1a14ec87c89cf156a16cc12c90792ade2146a88955e909b143487c44e7857a443495c82b909ce29644268b4b1fce2c62426cced08f20144298913f03320c2c13886ed042a2c62273c2bd221a164434c82bf09ce1434298853b109a16cc12c90792ade00f406788930b9e0bdc0bc8a1f21f226ba426ca4721f22bd2273c2bf057a443467684790b22181c7508a47159a3f9c57a8fab09ce0c2c0cc821521e9211615f8a46908716442d9948d04b241e429d939f04850e961fa83a508ed0fc62d892ea83f70fc40fd8845152e26941668a3f108318748a3483d82f205f444943f385721af20fdc845152e0fcc52881fb23222a520fdc3f314a2211454b884303f62a448b982c119fa20f442080049087211454b8a9315ce29441f9c843120226921f8ca511086113c4d24353830a060c1a9889308b612ec2f34353830a060c45b889307ba4b0a143c3df07ba173c32a85dd05ed07ee4228a970c3a20f442086990b22552c95c8607151e0ae426585a114a20b042468a8303f6001434341fb908a2a5c4218493092a269453b8a6d0c520d4c1b685b11f1e0fdc454894d2aa207e60ca8576800b187432d87bf0f7a1bac3c78f9904da09c41f883f321360a1c0fc81fb000921164228a9323a20b444d24845908a4b1c0998a50908b44b451f914b151e2a442899559213a1e849ef483f86160c342768c06906f301c28690f9151920c637587310c0e3f9c243826d04e2301c14281990b2613b4185840f19ca10fc7c08be08e5f143c8d744138c2a1da43ae91df09e6104c31a413584ca04d415845a58b4a53aa37cc28b0c2e18e235ec6bd05e119e615c872f2a6a19e483e86751f6619dc2fb8607058e15a4a8a920310621be44028acc906329a45528a971552121c18685171c724a0471346f9900a2e4c5cf86f9174120560f987888e5f41f415c88150e5e3f945c9426f8516185c137472f902a) (q (ReplayFast.packedGroup 6 0x5364326422d8ad2158c11645eb858a28d2281c2c11089009e0158029004e355227bc4f716860afc57744f785820b1455944e79fca073c58687e516fd0fce27382bf07e5139e4d884d9858227121f9c2c513b10c5e0e288630c4e14b4980850284ff076c0d78253047d073e0cf8a490cf20ae4162899d27a228da0cfc2c1057e067a059c0b30f7a3e640e79279011e298c52f8783053a28dc0988feb133a29a4166861d29960fb47cf8a5b07c240ba0e7c0b30f8242743df808f039e298c52486790572196c7f281fb0c3a316413f85fd0c4e1ca453093e5146d09fe33c8607057219cc2bc85631fca023c53181fb0f7e431c3e0909d21b20c5c14281d9036209fc2828a610a1e4f947a382c7146d09fe0fd850d246e1364200827f1e810c5e41583f304ff0b244ce41cf862e073c45a82b91e320b244f141cf816609fc3e0900921b21cbc0e782b91fca1de478c82c7158d073e05987c121b209fc397859909ce1efc86386eb213a402458786210ef2073c55684f709ea07642868285219513de266860728fe09c41368e2303320a1413d82cd203a194492d8dbc89cf02cc18b827f0f7e1cc431484e7161a1fec58544e78bfa02cc3e090d905721dac7f289e30e5e278213fc08f16260ae413f85fd0ed6279213fcfe504fe2e3218bc0b30f7e431c3e090d9011e181c3138443062e2c4c5c68679057246bc339850d0ac6432c282828503620762221c6270c0e164c2918bd6862f160431380b30f82181c18b8b0f0cf20ae42cd86731e32158c1638ac7049607cc36543178c4e02cc13fcf830c0e0e620ecc61d04fd073e33c8b191fd62ab2059c0b3039e076433c83170c4e110c3dd8b18888716dc1a886270c0e49e433383990f762e4a18bc1d9039e0c5c33c8ea316310c5e0ec81cf062e3a8c5cd431783b2073c04783171d462e7a18bc0b3062e07640e78ea30b0249e437e87310ff62df431492790dfa431c37587310cce181c8a48b930b263f948b784e508f2110c328843f04e24794207444391e2188414282dd05d2173c19f827f159a06c4a78418f831e13b218bc1d90cf2073c059808f17062c345c4858124f23fac3338ac50886092c3518b8083b3073c059808f03b249e433383171706160422190491701110e30386270b6e45241a88b7e8733161c8a443518c4e110a18bd2790cce023c3038317204217ac307847f0c790c5e93c86fd0dd61cc4303847f04da09c43fd8285033206845bb8b8d0c52164c1a8420f887e103a0ecc1cf011e181c0ec820f057219cc2b492c10116207a107cb1308762c2c82487911169076658682b911a6254409e89de839f181c0e78b6303b251345b8820f161a0ae43398567209e277a107c1cf16c602cc0ec944d16e218a432d808f170616742c0860703ea49e437f86fd0cce4274375914916fe13349319189170209b430c869128da0a141cc87cb219507665c486252af6277a0e7c08f07c202cc30381cf03ea49e437f86670da607645b48581062e2dbc7f5862515824524125820f16ca066480e85230e822d9a18bc08f287a2da20ecc0b3011e0f840e7952f011e07645cf86252af627920ecd2790dfa1bac39886670c0e160418b8629229207645c9859322de11e41368271050a06641a8c65109da10fc185840e83b30f1c2ce8feb2afa07644d943178b0249e437e873d0dfe1b4c333860706a22df431183171736189c2739149159a2e4c10785231fdd139e30385b90c4e45245c984438a4651c21a8c3c70b3a49e437e873d1fd607645618623062e2b2485482d113650c5e248831d15ed07662c092790dfe1dbc37d41cf811e073ca97867916262c641e389c705a23cf20e7cb0905723c6416489da816702cc52f419f94d23fac51b40b3811e298c0598a5b033e29a424a8fac833f1894abd899c816702cc7518a68816710ec8248a5d0f222982047c6070d324ae42c884e703b2110c04786370166073c4148a611056297c53483170d2212542498a5b033e297218bc6990166139c0ec8443011e18dc4148a610c4219743df87bd18b23e641f6878305360a7451b81f1026226741668f9f1085073e312910d05ba19420cfc7711f0102ce04784430992076432e84e719da11e495c85910c0e20a40cf80b305ba1954328850d0c1e3f2c2af8759077a199c35690790f060fbc51d40b388860c3464c84e703b2023c2c880b30b620db42bb81f10536199c3a140b388860c34273808f09aa02cc32a92811e6902ce221830d2572139c0ec808f105218dc26a8ced08f20bac0e7850d250202cc2af8e8b1e5e12bc41d41cf8886135414981af25720ba41758ced011e139c318869908f2011c2e0885d062e00e47998e8b1e5e3bb475781d306a2045c98740b38886135414981af25720ba41758295061a139c0ec808f105218c434c8ced08f2011c2e0850d2502224c2af84f71d163cbc7768eaf01660d3408b81cf1fe5067e221830d193233b495c84e703b2023c41484d50c621a6423c80470b22170430386290dca498c32686511f4e4a5c28682eb05ba0ba43b88e8b1e5e3abc2af84f71dda045c0cf93128ee31dc417487b90b9d1d0e3ac86e71f9609b428687429053467c93c850d0dfe1bf432a90d90dd60a14634438394b629843ca8a5c811f0e0c435850d0886139c0ec808f19da11e42c8882887070e0c37f882f0ece) (ReplayFast.packedGroup 6 0x1b9c86c8fcb14d2067c30e8e1b1c2a100435643938c52003415c8607031f13342c984e5031d0d068db8270845b0b0471141cf839e02ca0c7d26302a7215ca198311031d00361a083a3001a181c33a848d02a608b47f281fb0cb6197433c84e6801b0e8c3038675091a054c1168fe503f60c3400686730aca11e40478529072613243078627064229e453d95e524d114a61d186070cea12340a9822d1fca07ec18684c90ce6159423c882d0c1e18941908a8089cf293452c8b2f0c4a1eec52543a38c0e19d42468153045a3f940fd830d0ce6159431483939f4e0e2ea3f8e2886833f940a981fb0992181c33a848d045a19cc2b4856508f20c341c593e10cf2480c32d83411f4e382a1c5c1fb0992197441683418c1e18a41908a7482a700340a986070cea12347f380b2867b189c865415382a619e404786071fca0034339856924060cf478c82c90ffd0cf670482c91431054e3038675001a11e47f2808f067a2d1c5c681f524f2023437f86fd0e021b4c37586c1289209b485f8152867b181c33a848d001a0d0419e80b2868b04543854341877a0d043038675091a00347f280b307920f0c59c8bb10846202ca3a8ae48683181c33a848d001a3f94059834506820f246038feb15c90d063038675091a0034339856508f23f9404780b3068a0d047f58b4b180e49e404686ff0dfa1c0438d87310d82409c4384345801a181c33a848d016619cc2b28fe504960d145a5808d0c4a51fc6fa4345801a181c33a848d084602ca1a0caf50c4a1eeca3f83e11c190cf6046881086430fbca378ce485f751fc98180f90c4e2d3a159c1af25060a4c32a4253852606ba119cbf1061a2c42116c00d0165085e0b1815705e904761ec83d300dd02762b38563007a010c1dd4071a4963da2027cae907862b3a013c6a1053d00363038675091a009c1598709057a00340478ead1ad23cb401481d300e2491c1f0874306c20d541ad833d071e085c32a8f251e3e3c6c177803b1d1202f408b8345009e1acc382809d0642367c1198ece80e3009c79682bd0c0e00346b487091d5a047415986730ac61a2c7f2808f1e4608b478d94c10c9a01c431391ed0df6143c2e181fb113e301a116c37d09ae07461608b9280e3181c33986750caa0bbc2944027823a0a6415986070ce6158c15e868b1fca023c0f58027248e150c31394910d9e21ec35e9237221613da013c50d023a0a6415982490e120af4303800d0ce6158c3458fe5011e0cf418b836506c60d641af8217004e08b431486411dfe3ab47918d691e363c7c79281d101820df401d82fb02321a9c27387070d660d04220807107260e8a116c2bd05660d7c1b1836500b2143435e82ef023a0a641598249057a00348858f231ad23c6c1be84e6823b0acc15e86070ce615a42b387b9045a047496f82af0bfa180c13286cf07160d641af830904a50e2e96f864d1c2e094e96b8022823b0acc15e87b904ae094c3038673045a1c24006808f023a0a542e787410716206c1ad8ead1ad2181c3268627116a3f943e58f1b1e5a135c0468b0e8f9707ec52a850f1e591d0679182b3057a1ee412b86070ce608b408e85cf0ac6159c047881f123e023c30386730ac60af434582b3049204743dc8257045a173c3e582ef050a1c2400685791fca19d432687410c1e189c45a85a1105220ec18c88430a1e5094279484394aa3154589483b8c0e19cc2b18567076120a62948b388f97181c33985670ac60d641d8411d85660af43dc825704a6181c339822d0ace3f9404782f30d7a189c08e865521060e2c8308f2328ea207a08ec5fb10f20d848308357084a047440f8e6104ee3c1a3dcc6071fca19cc2b182bd0d16003438487b90cf220a43e582c527c62b1a414c08f0c0e3f943398563057a1a2c006870905661d0c3dc8679039e0b145218a3d07923c8a3e5c70922011ee63dc8b191696315452c47b98bd644043b5c2c515690c5e03383168e874b4c923831780da0982159c7090c0e19cc2b182bd0ad2159c33a808f05e20bd4149829505664b4c25c838b0ed6061c1f0805906c20d541ad87290c9a4dcc18483170bfa065c4a684768e832d645a58a5900e642aa159c743057a0bd43848607001a19cc2b1868b0ace023c15987b90302055c3a0813d0f96207c60647b98c0e19d424686070ce60af404785630d160bd417882950f724b7c33c856524ae0a4c2b3818701964bc40df874110520b14966482f858a26fa414cee104fa39923dcc2bd20e6061c06592f107e50ace3a182bd0e12181c3398569011e0acc3dc8569057a0acc17a800d0ac61a2c0c087cb057a0bd40c0856905660bc42b18567181a207c3a0817d007a173c1d8891f06b24dcc23b481f8fca47a459e47e581be2c341e38b088f970af45248a5914aa17ac52792f1014e0f247d88a4a8f731d0c4cd87431fca271c7f389ce8e87181c33a848d0e851dc67358e710b8a39e23a1c2bd0c0e19cc3a192f105e20bd40659317014e055c7f2950d011e0f8498f8eeb1c1a1c2415e800d1ad23c6c42c837d039d1d0e3a18eea8ed74b4c1f54743857a181c00687090ce6158c34588590a050476033811d08ed1d061db83bb25a65512394c0a725e11c2615e8fe5035e0a4c38443a38cba0b045f58b7d150207d41d146fb8582303a365c67916b118de31486368d33129c2528f628c6f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17e48a382fb1476268416082cd1c451b2ea1e81d08bdf132432e861f286e1cba2f5c4410876124c39c42fba4160bea2a7d1af0e5e143419e88b48887117444594ee88470b0c2114351890e44a2116c7090eed06be32e83ef0c3606bc31e41d180e602cc00682b9011e181c0e886cb1662295432d861d07de08b445a84cb0d5a1b9c3968271033206845a3859322de13b423c9456845b189c39390cb109a2d1a0e8c08f00e602cc0e88a7b17f2100416086fd21421bac3e2827103422f94393904917d90746047807303a22a940fa822d185a189c39390cb109a308a116c62307de197426591c30d5a1bf4396829f0ff604c460a848d290d0746311808f00e60fbc16094cb0ece1ef4a2681d1045a132c65781f103ea07dc4d48a6f14860db41668b52845b0fbc54c83e703ea32bc24684c922de30720e8c62307de0b042a7865d0c4e1c9c865850d03a207ec26486ad0eb23f2c53141d185820fbc30390ed00ba199c31e8487171901ce059800d011e0a1416e81d10cde01cc11691d104da1b9c37786670e6a10042468350880329ec8768bf886a3199c1f786230ff60d448768c14845b01cc00681d10cde11e498182dd050a02cc3038401045a3fac31290a90bd60fbc31184431482553431e44438cba132c444422d888608b4540444387de188c1a886e704d90d4632e86670d5a13242ae84cb03f6426c1a88a9e8803003416e91d1001a074433782850166110c2f7862706a211e413686ef0e6a1a2c1f787fb0802123441b468b97d63f9c5be45ef888601cc32e81d1050a02cc13686ed0dde1bc486c8735091a17bc5f9828d0e5e2faa2f7c3ef0c461fec63e85ee8b8716fc2e14597857e108a221d43d00e50d46303852306a246047d585b722fd01ce0e88479001a4c0c17482dd050a02cc15c808f00e63fac312868b215246d42cb85bb116a110c5988ab923962c8c0db83ef0e0d110e45a8443149a2ac40db824b1bcd110e45a83ef0c3e110c382824b149606dc383c31d18e64d12382c8b5036e379a221c3ef155e09b420086ed0a1a51ca039c073050a02cc00682b9011e1c1c32d8705168e2cc4221861d07de09b484f88b48e0f074414280b3001a0ae459b826d0dde1cd43fd848d16851c16383807303a211e414280b3001a0ae432d8705149a2cb430e808d088609b445a86ed0dce1bbc265871b0d821ab4813815107da54fc58d4707801a0ae43838b188e131cd43fd47078166003415c8b0b0e0b4c0c142861b07de196c13686e7035f321c3564073811e003415c80b303a201cc14984d5035e4c0c60b8a4880e711e47f38a59149a295432d83ef0c36132478186ad087e1d640398fca83a31c1c00682dd0c0e19c42b1868b052645bc0d7930305721c243828741033e1c2c0e84741961e2924385c1a11bc51c16384870722de181c33887051be2003416e85630d160a4c0d7930305d20ae43a08743228207ec385876a8e87296464d8b4a8e831c248b786070ce21c146f885fb07da003416e85630d164c0c0598741228219745f5863d0c46320c356474185821c1a385c80523ee4bc2384c00d26060baca4394031af51c1e006930305ba0bac70e9403290d14a60fd8487158e092c5c6418f8032063a281c5030a511c1630386fb8df619c2380d40301b91bee2b3846e8deb27344d1919f14151b3e5cf8acd14d239ec5c946bd83e60f243c445eb94f20cfc51d45298bd62962272c1451b9d10160bc812e8747033403743999bb237240a28d4087273a1478484af1e0d099e30e86f50539032e06580cd05ed06560ca8209031f005c13340b38c520e4c12983a30732063c30380b3011a0f24202865124161aca202c08d26061aca129c1af25060a4c86540b38c0e18a40c783a3093602cc15e92b30a520e4c1298c171725094e1cc8253287a0e8a1ccc08f04a60e8c30383930c5210145c689e5073255ec33390ed173d10163148253031e023c1d1839303ea126c32e8fe7143255ec61184e50f220f9c160840489cb163424d83e1177a12541e08fc70b4e0da46878b9484a718a43038529031e0e4c1d1800d0572023c129808d0d79094e1c983a30c52003415c8b0f21f21434865825309c91af67f38b4707921ace6a093c71c61139660b8b0e831f18a400682b90c0e1394359818f27c11ace314800d0c0e1aca272c629001a181c27286b388a6194417585ed891a1302272c3a30c0e139423c84870ce245bc5bf856728be232a272c00d09ca159c337901089cb1acc1d1862909ca110c3c885ed0d7a277c7f38a0a8d7b18a4abd82c129f517b62c0860724f2017405986ff17621c6c81344e587ea1acc1d186290c0e1af4abd86cf0df6023427292790dfe1bf4380866710621b0431e859b02a217b479f954089cb18a4abd800d057213941608c0689cb0fd4314860709c91bee1fa8629001a0ae430384e516fd1b3e7f390f90a1e2e0235ec3a30d7a3f9c4ef46bd87ea18a400682b90c0e282c272c4e502a61f22359c3a30c52003415c808f0c0e2e0c7f3818f18051a8618c91808ceb01040f0806e8b87029c8a84529a416139e98186508803181c865864d050a10fca3c43a387460e4c314838b83f6181c7d381cf061a32641c543a3872607ec314800d0572181c86e84531f4e1434328828505ba4c0c95983a314923f2c874826c8747132432e826d0dda) (ReplayFast.packedGroup 6 0x27ba26bc03709ad1ce603687388e87019c03184648e830d942a3873980d2119238cc12d052d1c4e03692488e1707ac05d470980ca44da35bcdcd1c1e052c69a45178a2e144c5c541138d6e044a383c35706711c169a8816e8df713242658c20831b06340d646ef8b3644d2376ce531df209f476146d182424d42365c57d0b02557234cc57d255e49d226ec8b5166a40d45a440bfa27e0d941d140b7816e02fa26bc03b09b9044e6d881131b95031e35f89de816f030c05b40bf816e031c05f8d4e83bb0ecc1ab81dc89a3134450d8513142d134628b95a0819313448794077819201dc26b92248747151c29f81e7297507762dd83b707660dac19b418b834e00840c5922c818301040ee806e80e31a6403840bb807a0e8a05bc0b7017a03146af40b79a9a030474040b5816e02ec05a46bf87920f1c4ed40bb818202ec69740b59a9e02d46c740b7817a031405b8d308d6f04540888db48c7b0d9423345ef814603722a7c5b92921013e2e092d9009e2b12294c20d03f5137601a8d8c89af4e5c05644d5823e4d42221c21d04423612206c12102110e263048faa87073a8412c92f0863f07dc2a8409b872a026c35b831e870325e41b2918a86ff4704011437b858a26ca1b7c08d1355076614581b703b10d461a8836f1afa0dec6b8436f86fa0dfc7a943519ea235d41c08f66867b30441cb83911b550c8642c8eea85f714fc1ac9005281d0a360848166850f114c26242538c1222c20e8c8330f79073e14383dd07be1e5c2e7825d05ed06be3338f8305823f5a0cfc58b1d49001e01e8006810b01fc042824282a7036c2ee836307c901ce97b84551175011e0958460801b0a2c2a440058c0e003415c8073000a18943289165087e011c266859322de11e40a9860507da464c276819901675464138408f87de0d42023c607011e02cc002862500e619448659165008d065600e80170411037e0ca8576808f21bc230914b25f1001600682b90c0e0744002804701be296458c85811fce02342438b4b0b2645bc2468b4324020f241c440df808e0fbc00281d100e6003415c865b0c36037c246916f035e121c587819f099250da0d7c08f001a0ae403981d1000a011c1f780df035e1c64303848d0ce215948b782fb0c36196c64181cf286e067a0e7c48d22de4fdc18a86070ce2159417d8e27051a409c1868805163e500ca3d41af8c0e1234338856522de0bec3898731033e121c1468409100a10fc8fe93c7098d067e524854f161d037e0e880470716196c1f7800500e6003415c93e10e4e22d48df8005001a0ae403981d1008e0e2c9f08727116a132c2c984cd161a121c527861b0cb61b4438c88d1204e2acc58e911503fe0c8418594a0808f003415c8005016629340e8808f16163f9c0468b2d099a164c8b7804703e207cc5588b0b091a44541f080df1c6201246ba4047800a02cc00682b9166e01cc5268b0b1fce2cb439388b50c3245bc2c9808d090e07440478607091a2cac1e48046800b0744059819f0b0207d40028479090e45bc0d78b730342232c1388149157506be0e881cf033e0fbc303808f001a001423c86710aca45bc17d81f5058232bc2648c7f10160b7c166852918e900163038073039e094c0d785fb067a00120d7c651241606ba129c6070166074400281cf033e01cc1298fe708460dbc3289165091a45bc405891708862b621b7c5fb067b181c24686fa84a7181c0598005033e023c246867122de15942b382fb16e6232c3858131279a094a0cfc0050166023c0cf8a5d090e0a36303848d27ee19c48b783150aca07ec17d8c0a833f00140cf913d03f5067e0e7861b07de001432e80730992135462c86ad0f1a1efc373872d0ece09c40cc828d081a11e40cf850d09ae13720cfd3f70c0e19c42b48563105601cc059808f067a1944865916508ba0dbc297887d030a0e0c52d819f28990e0e08e84c286df20ac1c18543224251ec0f0860307fa0dbc0cb8022881b19740e7861b051a0fbc26486ad0dce09c43c687670c0e001405983210c7a135c19ec5fb0c4e44841c1428d8992121c1868320839f001432e81d100e602cc0e78a8114d20fbc2bf8487227a07ec264830d064210343078733219643647ee41cf800a0744039808f039e0a3489e80750c0e0bec5c98487091a38ea146c3ef1fce43e42f7850d067a2e6a0e7c0b3051900160598005039e2a04146c28d0d15073e00281d100e6181c0e786bf0dda303c30f86ca8ddb189c393883721951b2e1f7865d099617bc3568c070dce1cb42c9916f04e211e40cc8b89107e103235fc1cf03ea0fbc00280750cba01cc059847f24021ccc39687370e36199c3789279053e09b409886230d5a132c35f85fb0c4e3e7c5e48fc717351afe303865122ca51fc230812104ee31b20e7c3ef000a19740398a8d08fe1104900872d039e1afc307861f21962a7c286872706a207ea35fc6ad17ea132c0fd8727153d001632e81d100e6181c00283ef0c360e2c36586ed0d5a1e3c3df86bf0c7a121c0e746ed8992132c0fd872715091afe1f7865d0bf6189c54282c1237e513437e8a6b2a7e0a721c5c47f0876475490040058d960012023c3870d661afc3e080f92416481483d87ef0d310016318800d071645bc23c80730e4e011c26a81d1016620d453c84cb000a45ca1c5c0b3011e181c365838b0c1e)) (q (ReplayFast.packedGroup 6 0x44e4877848f08e5127e26b81271faa03cc0b540b9809e0bb44558881091e127c9c480b89103013c16f82ed02da034c2478880895b129c71e449f9866127c74984a11ed1127e24f84ad1d3122ce2be939324e5181e3038468915717040278361248d136626c82c51361013e02788a7a41632223f2c22102710d762b38f8c8443368c10e82211b31013e02787e5114e0d942e093cf28b601a409085470c5e123c1ae866d0cde22ac27648b19f1a3e3c056c373015907e61d481f90431026e747809b1d2122ae8c39262914f1f9445383610b822f2a453d20b0ffd22568fb911702e1059640f816525aa1ffa41bd581145d20d603e8f8c8fcb1e7c027416582ca1e22027c5c1009e1f94668909319223494842911725aa4e2c422404f906a013c41b836526c520de41b8835112a4d2488b4895809e20d49e78127106120de0278835279e049c422475b8eb60bda027c895009e20d441b81270ffd20de9a493b50ffd013e44a88352692013c6608836912b20d42e08fa31db120d641a88950c960bdc002938b1137482c71d48958fca1f2c41a800527160bdc98187fe906b0b843f28629009e0fd490587ff0c8a20c441a88449123184c94c488f890e3382444c9631f1d136615f84d88ec71d8c7c743b58b660ed220dc59124a50fde267841a86d70dac1fb405f86c2017a441c57f290921ae15282f68383070445a48358c0a03c441a404f809e21ac7fd80e690d7013c096886b279e11a41b087fe90d71f94027864b0ffd1f962e08fa307c1013e02780e68fbf547c335436783ce065a1aed19326ba10f215ac35d26e1013eabe92d50b820fd47d190112a024fdc2b3836707c2220c88b937d00ce4d24314954b05ee0af40b082cd087a0cd4393804f0f960ad4435404fa5f61f7c63885c107c21ffc15a884d0fca013c91148839f4640442b383f525aa220c4448671110217c40aa812b264610f2444c5c107c22114095937b279e1f2a441d0110ace5404aa582ba91034b54422486b9e16398c13d8ede82733bbc72882771dc903f615381390c09000600080fc90cb445c42248639e16398c13b8f4290bb3da491e8ef690b3399478682771e89202e546824b15dd1d66244848713d1145e4298517057e2d7228bc8531609073628b81cc8e833f540b54713a75605da11fc5630ad208fa2b0cee91e52171479043cfa7661ada122c0cf22cd07766a58e971afa051473a41cd839a2e3a0b2c1450ee1031e4d989e30d46271a03bd20b00ed02e60638f6680f3036425d8ed680ef452c2e0807700f202e4751934d2372059442e40b980ee46e405c8077048a0b4489591b90da2547203cc077024207749e281dd00f2091603b80b901a20484988810883bb01dc8e89133079e216203bc0b901a601da03cc4c308bd01de03b80b92296170403c81dd23ee21720eec07700f21704441914b0e821ffa03cc0b900ee158412291170ac220c203bcea30172189403b914b0e0e474415e81dd0b8201e423c8883000a0b2c19e871280f344cc2b680b923a20774165847300f24e140a145618eb20b9c8e881dd0ac20b9c34685fb0d1e15b443547598b82218c05c81dd226615b4068812b222e061c25b8472867b0cf44328c1083bb02e40ee82d124864d34992816e89ff474422f41dd915e0772122c24501aa130a0eec18108bd02e605c88810f7617ec2e081dd10163e820eed14b017213fc89688810f7617e42dd81dd0e861d62440c0b91102170489687390e860982440d14b0172170422f87430e822204444880b0ffd22269f894a30985220605c85c110c7452c3a0934b0ffd0ffe346868f0bf60ffa424c8490d1913fe05c924308be1d0c168934d0302537409084fe8fc71f8c72f485d83ba202e1b084b51015212634785fd23cd135e24788448367147c38782608357001415d40c98e1e3b5a05cc6251092474416580c90b823fac42e81ab115e0b9c1e782e30226452c11882df000a08d475188830e0e0af423c8863016a123c24d8d8302ee1b2405c80b509ae383470883c326da0e444f181b31d9903261ae919329824d1c30480c8909347440d582e7108906ae0d591d110920b2c4404883896a0f82440c005091e12d43ff864b10f70aec17c4849908a06ae8e8885d226615ac2b18ea30c4a0564095928f10f60d94322804701e212dc16582e1030a4fdc0a18891003250cc0d5884890f72174899856d23a21894172864f0bea0564903886b896e11ba431c9db136a27244fc857f15ad2176431885d096e313c002886a90e336fc0a28d3290d7474416582ba90c71e7c42ed13310b315b4239485783d21c62426ce611db609ec783484986a20c844ce404f8fca07dc02748459af638ea421ca45036e2a7241fc263004520ee9d982f6906f1e2440f814b0f9520d603c82a7028520ce7428e4904f639fa418cdd91c76051c6e4482d85ba313a3b5cdd90ed63c9a415ce5d1c9e09d472a4829859e098240fcd611b0217146ba446780b2015423348118e320bda3ffc7ff1bf5202e3f784668fff38fc2e28e308f973d9c77a85c51ee91ee61b083ea8f3f00142474061819a01823cbc52f00dd1e267fa8e828ed7051c6e047598f3e02a42b3801b156d103600b840c879f05841e7471393f227b4a4989c8881b10340b446bf8e261c621bfd419057504d696f813506fd031e35f80c70786) (ReplayFast.packedGroup 6 0x313a1cad1f7081a44720d9c00525aa097c88b82df0ac1048607680c9025622ac59f870f0b9e0be416481aa819303b416681b301da0b2416682bd025603241b2870f08c20484093839502d247dc1cc4705a4e61eac7c192c117c2524c5a14395800a04c426991170e0a35ec2be8394819304ac3b980c924160014247876a81931dcc06480ed05ba26223b9d2d501da058c064812b0ee60be409682930e1e11844bc92708ee7001407682c901920b744d2870f0ee6263c3dc87fe8e0b201460d43958cd61eac7c18667053a2d0c9608b3c819303241ca812701da0b24002878910ba134e6098489131d0e56076812b0e0a190c32482dd072a482c62787ff1e0224f4269439581da1c1416e829302c63fec3878979072a1e263ff8a368ee31dc43c48145103d1c1607682c9000a04ac43d4529965628e45a144ff8e0a05b226ac2bb1c1103b609584ff025a190c32480ed025614a427f810926060334174800509aa22540958561891e1ada27fc12b09fe0bca294c12b05ea13fe0028361a83a240415d410982da13540b740ed82d6042407680eb29610c4e36894dc825704ac22f41358c0222a4a58412b826a192c095817d05d60b94177829312f247441b088ab0bca36b428e85cf000e42bc49c80150026252443985b106260b149aa809512d614a47734361826a0bbc00282e50c96011c9bd930306c22cfc48087ff131d04d609a82c9026a0b9c27f845e872b3c842b08f1d072a367227fc4ff0c7b22ac02344ff9326001409a82d1008e4dec1b287cb131d04d64c9812b02fa13fc82d8135070618f41b2853d12b90e0e2d88881112e247c2f3413589fe0e0c09e812b259604d441e863c826b04ac2f288970bce0bb409a8a3f05610e0e1c1845e912f159c2b685de870713fc0be898d02ae330c1c1883d0086244c4a488f7114a0b0424b8896870704ac2f2838305da09744bc851d038a13dc4f7cef91cae09ec764498d89fe00140be812b2596224c4f7494fa59625ca27fc4ff131a253a3e5d37b0f95253e22f894f134a22040be8f9f02ae147c4af4989934a3e7a4a7ca35027a117c51a8cc31312253c78a8efd04ee3962520c5fd0c9d253e002937b146a04c44c4817326ee3c644a791430f6a1b040a64a3f8c06385a51ed191165628e624b8b1c89a7496408484d30ae2005c4334989931228d409e82ed26f6263c3e5c48f0f9524e6020823d127128de60a8bdb092e2ed251ac98908be27be4d289b3891e11c24d2c5f50bf6193a4cace5d1e0a09ec76a4395872a2ed24c9c361008d263e60a8bdb18261a6c59e498d86ca011a49cc9391226252447b872b10e52626002845e843f087c6fb49878ace15b4a1c498188962eaa4abce9512ae39ca4bdc359266e19d24b8c44b26b125ae0f281a692b711042258b7891db23b44e0407192d601c44ad496b80e23a52294cf0f1d5614a46b245358a6a14cc0374967916e149c18349639cce129473b496187624f041d943138b624d4c18946418c8e1904302495b9d32128c7494957828a35e24a9c0051d75253e54682c1149d252e0de93d8928b3dbc73184191eb9250e1618fc8927f57142a44937945a24ce16089d2925b04cc5fe4927abb2281248ec44117fd246e225844115bd245610082c726fd0c261ad8355061112ce2c584b2921f177417c490bab8630e2484d51713ad23f657a8ab515ce2bca470c8e1145d22b637e85eb8eba1be223dc3c908f617aa3e6c47b08961f323a8c751096112862508c28893b127425444ab91261932254ce971ede12947b944a1915a3a542548e92893b127474c84ab1ee1127624e84a11d2923e64fd8fc7135d23ce518813313b123b609989b091cf159c2b685e291c32b9c4eb48dd94d222fc58c48d999425182389cb07057e2d7a03ed1f701264f1c03e83b684a30944061871291ab30545738b3c919f233c6eb4443973e0f045e7421f888637b410f8d8691a72b3415f8b18919f371c0a28d3e919b0b240b548cb8ad6159466285de8d0749e47cd868289e33d7c7bb84f11dc123262d99570917f162c0fa8550916f16c41dd48ab86ca0d842f248a198623f0c6134377800a0dda1bfc57111523e321bbc37f0c0217cc15d86290dc20ddcabc489ba1424e32440c03d00860eca1bfc88106fe116422b86e110e922060d5804f0532022c9058e3c90c7022c71e425b8f060a6c0fa899884ab095412d806e8b07160c2bd480596823f34576437f86fe0014247950a86ff00141bf848f100a06ac22c86450c96001424786292a02498c92b82a305ee4e2c4314805a84240422c3c4891f3a46740fd45059f361d4a26bcc4324d612ce2c181fa88130064450437f809e10fc28285870356482c3c58005091e18a424486690f621cc42598a8717063f9c40284091806024c1f687c900fa0dfa259c4890532135c0b984b28b0f013c0028c1308fe123c44d4505800a123c0278c71186e2e7c2c486690f661c6c5cf8c151f4656245e744d7a432135c3d887ab0dd63e0c34089bf04da0b1caa344d785920bdc14294d1243112ce90c87b50d3a022c259405d8b0e0172044c9eb0112287a117c2c116ad02e6877822e809f02e4002804f24160bb44558ebb095b38c42568dd880c300f403040cb8196211224fc505187511ce13b8e0681974ecc41840b9a1be013c16f82ed05d2034c05c80cb093e))) (q (q (ReplayFast.packedGroup 6 0x16f42fd815388ee04ec9d3816f036a4d42003c00702a608fc5f984cb17fe2fe43778baf166e0c16a9187b316fa558c540423f82a608fc59a8bad0b4e227c53f423f8f96054e182823f000e03245af8bd518620c7430f84cb0302054c19c84271d210ce61f7865d186e1b9c366423f8192001c182823f0e0a30b2184d4ad0f6108fe184857d091219a43d9871b165208fc58c430986121c1419c442788f2051c0a584c31cde4eb46b943398afa06040a986230912548c2e387b30aba156c6948cbb1a122e6c38d8551072251f2184c70517910c160038305061203245e6833918550c26182800701920c2459388b5063a125c32d818102a61cac55e82cd084d0c26383849706121c1c81687bd1f32125c16090f11e8a0b3457c47078dde227c5384305800e04ac45a865b01920c14591872b157222d4591831d011606041668153084f3cdc19dc3ef084d0c16003812b06090ce624b8309863a06040a98f5e860b15f445a84cb0c3656920a9c70706760c1419c882106121312095c2c12afd001e064815302562cdc003892c884712248138a80800f04ac5ff8b3717f2122493987ab0cce43c457182cd000d04ae3e58b3517ee2b9c5fd82c10256108c57048058a5e2692211c42316f504ae166812a8847108c53f47cb8f96464459847cb8ee61f2c24492730f661c6c5d98b0a8f970b049084773a3222c6a0a9c15301911b9e5ea8ba30e36409c555423f89122f620e8d5ad17a1054e0e8823f16be054c1668b070cba0af43c186fd1216188c3b983ef18b2309a11fc1d1047e2d6493a87b10dd61b9c9cc8b5c8dcf188c3b9848907de1f1c5a5423f82a60af4abf41d182a60b3415e823f0dce2c9ca2687bf0eba0744acf8b5a83a32c9c3b983ef03a11ee68788a448f132b4c5df83ef03ee132465746e7a7de186c80f87bd0c36196c91085c987de1e3211fc2cd057a08fcad3861b203e1ef434b85c90d5b3e7452a45c9857a48420a9c6ad02a6242c31185c9164e2d6c2d38497051619fca5c87be8b932b9c1608bd10f4e2a9a0a9c6ad02a61b9c5ac8b5d05161722373c6ad030204cc311854924ea1eac33385c70aba0a7c098816b02da4b948fb8c6f028a30f20a9d19102a514268c1945282a7054c8e9902c82a72c8c592857d09120fbc22287de825714240c0941d0c4e1e2426281532606191c08480cf23ee173c09583550276462c9d345098c4e133c8ba87b903021174373925900c205ac17b8131050a4c5414e40078ee6189c0c084cf283a001c26287b902a6042432380cf0b9e0d548c58509277e53720a9c2f702a619523dcc181098a189c8ba865107ca033c08440078302001c3c4c6490b070aec1794007a416116c22e81810dce018417b828505264d7c00387ff0986308c23c85828dcf49640b746ad87de1e243b986230f721ab40e8cb5f0cb60742356c6230f7219743e58c2709921ab4373915904e11f2e24b82c11e891e263118773100a188c3c4881f0f962d2a40fc6590c46125c8168d290f1a1ef23c4c6232322207c3c48c22903f15f4405d513057633ca402c8050f962c7a402d19117821f2e24487c683a3188c5af81d116911ee65ea8b27058253820e8c1d120591e2626485c68ee7189c30491810a4650c439391750a9f07940c545298b1249aa064c0c9115e3aea158c13d056114662fe865089cb132c3eb42b185920ae415885f721010fee63c878e819303241cac2c9027a253a183cf251cb6105c79540c992a6032211fc4891fbd06f612c90170f2a06c4286823f1d410326064839516862cac4528b4109ca2a2424486650f563e0c8168b1d014e0db4212947507aa52cc24785f50c0617ec1fd890312ce0c1c0de922c89cb0e545a18b2b0c362d0455984890cca1eac7c184f729d10e561ca8bdf0a9e306a1cad19117c203243118ebb18e20fbca4987c709ee301c123c5b304b24d52064c0c9048e0b3460d8c150afa2d0c15e93e715dd091e06482bd048e2cf45958b410b36186ca71424781920af41238c1317be186c81087bd1f320b348788aec849b2354103424781920b3412640c99d76091c06483951835032627280c90c3a091c28c877326ce46442948bb716791dce14980a70b860bbc08440c98192306c272cc131682166c27240c9848e03245f08c0f0e0b188c26585c78cb20fbc6894395982a303c265857d17c2188cad240c9848e032459e83e70b42227c54340c9848e1464064850d07290326064859b0afa187493292bb296628f228cc24d168630545778c0f10161a8a126c61d0e0a2cf48a38ae8848f093428c85c70b721dcc60d8b410c3a166c16093d729be07c486382468ee70a142e4d4d124e9146628c85c7982a304c8c88b3c8a33093428c8bdf18362d042a7c2c12809146606487730a322f846388c0707de188c3e345198b3618742be86270a9e49d41ca92bb0f66143451e876f2316499493b832d09a725347cf43958b3618742be9275257628f43d9876f0b92171c12483bd0a310936269870518362d04576839504991c1627b84890e091dce313860924fd15864388dca871b0e3481f40c98192117a282c6230f1d139644f8a8a881b0b0c2828782872b166c8f741b38ea63e6c4a141358c860bda064c8af019104ae6e184e51a6d04862ff85f9026903b62478864819304ac07680c902420b7c0d983952416) (ReplayFast.packedGroup 6 0x25c18c822b0db650a2050cb5f157a009c45a8b17166a186c5ab857f03462d7c55e8027116a2d5c0c088c3058a06dc10e83d907a602842e786550a1a07fc3bd421d858a0db401388b5036e060446184c503fe50a43d684dd063214349ff887d2b9e4ef440b81e30ffd07fe3b6869f0ef2295a0d1cb5b088a144c7b287a90f421e643b78f830439009e58b802716ae0f5c8e38b491fce295a013cb35058a009c5ad844525e604ae2f587be8007001c3a78002803f3a246b481451cd9000e00380c9003e000a084c425065a010c1668ea7129a07fc4a5401f814e060416681090b05000e0048003121621041e240038192060400480c9000e007c0a783d7077a18c401380030142130423c81a30caa4e3c2868f9f026204ac5838ae1110a2b2c57f8af91c6e41ac14e857f0dfe428484e876f0f8a1d942e586870636107c1338a45068a1cfa095c13103ee0a8437f86d3213a1eb40958c2a83470a141088887067e25ba0a7c2c10e25028625a947b08ba03cc9d682bb0d6d007e0648181000e032400f8293014207ac43d40a18526209c4d28f9f01e60282095cb9911a22a7200fc0c9000e009c262888110fa4ffc4e8801f1f9e028615d8e1280c316dc193852d292d009e2db86272922009c1ec83d30b9e028432a938f0a5e3e7c037931d080a058415d8060814316dc3139491096a237c4028fa0804f0db40c085b70c4e52441db84c50762028443e845b065a173c29789a525c606ec2694009800e1d3c0648007001204ac0138b3707de12241eb8181098a296421f951f1f39009e0958007019200241eb8181098a068c23c93f3033651d40508357004e1194294812d125a162433487b30da655fc15e850315d60e6a095c007019200248c885b107ae0604262807d27e6066c0508357004e1194217812728ea028401386ab07ae060426285b1056a068c23c843f0732058c71188530cca1ec43d5875d1f0618e434082770fc62ab2013c3d703021314440882711260e0a004c007019204ac0048b5917f20604abf82bd057e2c040538ea702122e7c552813129de09240134009825603240038009163212242be86690f6a1b040a78ea714b204c40468150829f15f424486690f661b4c58c8abf11a22962004c009091249cc3d5866721e22b8c75387d3150100260048ea702620ce40a7402783ea009ca2443398916188c82387ab0cce0a7c2ae85c6829f29a408fc48924e607d484a4009829e122c31181810afa01d493987b10f56199c87883ef2afe04cca5680090f8e0af428b8afb02622bd4313816b0c121c9c08f9258829f0ce4566412b800e03240a7818102562cc431183cb1572029c166816f14aa03ec1f78f9d0f621cf4045920d08490f2e59886230b520b1404586870f7a1a5c356412b830204ac16083cb15ba029c166810916ee0bdc53d8401049207d4a0643cb83ee1224935858916ed053e8c880c90302001c1c786d90c3a12249089273057a0b143d987ab0f6a2ac438d876f1f061b04753952720f62c2c526813126a21264046814f021e1d241e5953080c316dc313949103020bcc17a8211052a1924084845b00c11b6630d857d07de202a355c6110c362cca10ed443043a4082004c5c70aba1542003c0070806001c00480c88c6b4de453f455b95ce2eaa004cd8900110e3618686ab0e6a4732189c31d22e1002e32e921280130e340058b0717aa2d7c5d1871300121bfc3c1400986d219740fb8aab0b1a0024717946d04922282005c38d0cb6002c59a8b27157a2c5c30d849706d20b14395944d116a0fbc24387c10f7e1cc439e831328a62d6a189d007169238bc52b400b8016074418984f9aba62fea189c313078b2b9c581400b8dde0af40058bad15c22dec1b481f70f061bfc369955317d201448fc8a7e80171bbc15e800b27de0f14a2687c10f7a3e64a5495630f710f1656981f70f1243c402886ff14e20664904400b96da002c565438d9b120e342ad8abf166e2ca458c83c516ba2e1c3d88f9d14b10f161b485ab0c4618d445a84cb063a06dc27c8767078a296231ac8c70b5a189c1298a590dbe2d2a2adc55b1562294c585455b8ab618d42c4848b0db2125c10186690a2e1b9e5a687aa8db31bdc55746358c362c545848aad058a1cac2228489092e22d490a8f7323ae3dc42d68635096a15e47be455b8ab6162437782bd0dce2c6c55883690e0a22d40db86d903e62932382c89d0b5a189c1298a4d0dbe2cb2373c6ef057a1b9c3e7944c8ddf0604a0e81cf1182209c22d88750bce4d7c1cd46e7ab4e2abc16286e7116a06dc37787051f3a292a382c61b0f661ec43d5909d0e623e0c27c91a3082a1a1a377c30b061a436c58f46e7913216b4313825314962c7c36fc1f32a75156ead38b0b16122ab430d8497058a1a1c3de86971f3a29221c6cd89071914a60998ba08407080c36f8664871b156c1c68ae31586122c4068a3a871b156c2948baf071a2df2294c1f7058614a411f8489101a2972294cb61091214a22adc3390ab604ac0998b048ab70ce40c0812b111a2b3434a84890b120af433481cf0f6223046d094ad08b62bec29385e6884f01bc43a8632871b0afc11f4339857e55fa189c2c30017513400587bc847f122c1c640078192001c45781811f0e0b44abd823f0ada16f42fd8743062611da11fc1811f0e0b44abd84c50ada)) (q (ReplayFast.packedGroup 6 0x2ebc3d9871b0541074615d82f080c7018410e8253029e02cc031828d03a1018e030821d04a6053c0598063051b0ce48164063843a2f4422482c9043a126c5b6848114e2018c046845f192d094e059814f187208be10e84490ff61cd43d186f8837b0f048478fc6829f06cc10e40b380c2087424d83950166053c0de904b175a2cd4160863520b908b6161889b0f0506f60a780b3072a018410e92190f563e0c3b981a9892a41520a7c21d072a02cc0d984930c3606f4146822d045e0874249861b081a06cc0a78b99159606a416682590b661d9c9aa82bb14ce1ba45c8878705e1053e2d38369029e0b3412c85b326aa0e0c1a08a9d1282307a0a7c49315f2150439187c1029e1a42117c253043908b6116828d154608bc3d3428d843a124c30d822d16ae094c45a80a7863a029a129c51d0632029a116c38b043906f6030821d072a02cc0d984930c36196c593840d15a60e2c5e682590b664d545df84c902fd06ce0d992188167018410e80b317fe2ebc1ca8b37037a2fcc26585a3060906f624189310c4e06f45fc85ad04a62fac1808a80837b01845d792750f661c6c2118b7c83530b340de40b3872a0874059828d035230c4265822c8353265c31385ad220a094c0d48c2705764404555428d80c202cc5ea821d186e0f1c248829e816708741e583d50906196422083ef0ff602cc398873503321ec41468051233a187c61043d58c4e16b4a4882530366161a1e5c3cb043a120c36e87fb154a1cc43d891428797018432c821d07962f3c1ea8bc907f7132c30f817e87ab244424186270b5a094c5e08a7306030c048ce43cb843a06cc93a43838a821c8438f87690e2e405c0de8fc710850d0654e8fc717310c0e2a08fc7153d0a863498b7c853f126c638891d053b1d443fd419f8b3a55ca053c7fb0e762bda030c74f00c20a740cf80a7043a126c1ca82a108be0a7c181844b1af20234ade43038936117c5bc808d1afe35e46a084a5263e354214fc3cb1501029e14f821d072a126c053838307aa184424d845f06820fec561891b011a3f9c56c84cd06050fee8a386bd16150f562a48b3316f216040fa808d079220547f38ad515be2f9c0cc84250b26182c9ae84ec8707575c53e429f950201d410e849b08be57741c18b7c833f018414e829f043a067c1e583950576126caba813107aa02345bd88bf16150f561508d6887970e5453e8ae71499067e030819f053f087424d83952bba0a7a14ec061043a0a7424d845f09264a8a14ec06105390a7e24d845f05763c9214ec21d09360a7422f829e87070234181429f88fe11041ca829f1a420c3a181c303280635e2181c36d08ee17d42fd947f1c690a7e5d08b5d155202340fa87fb1fce163456a872d184a066433385930c164074276829f060654fa14ec21d072a0aec14e849b2aea500c0988d69070623745d14383811a16c41ca836d00ea2aac52c85890aa245f40f881f7057a15dc52382590e510a761ca821d0936029c14e43419662451c56e433986721efa18fc65d243e2e82187cd1d243d0a7610e849b2aea04c414e8bff17f22cdc571857d063d0a7614e8b5f18722c1c22488ad0d610a7624186650f621eac3ae8667061e1ac414e8b04861f2d7414ec4490df106ce8c187fa80c308741c1806080c7500c8fe806280c30184002819f843a126caba8131027a500c05381b3053a29ec56e8bf7033e2cc214ec6cb053a29fc5bd86bd15c10a76241829d0f661b4c1a0830f0aa207d451d4341949a2c2c4688ab08367124c30d83cb036610eca7e83d4814f029c166834108490f5615d83d5228e359c522808d15950f5658b8a5711a22af20d9cb5703662bfa1e5c4930c36120c33281fd0f563e0c333867f0ab216a414f8ab884f34c7c71d4061843a0db4002839505760e0c0308b3717fe2a045fc865d03ea120c93a858b0f62310c2a886eb026211dc1f683fd01ee09b413c83fa870700141ca82bb054216c4002836d093655d41c183d5123e0fc40ab910a8707126c1b6840107050f1643a82f087070014aba848f29664c741e286b680c30184212821d0936029c1668341a8ea0d5420f4061872a00140308383043a126caba940305760f2c24794b3263a0d04033806d062e14dc2fa85fb0d6e085c4af864c80c3087424d80052aea16dc030862729220f2a20fc7ef274213fa200c03d008622da1e5c21d093611fc247931d29660f14254870f10c90f162fa817d008e0e82116cc3107de187c1164383918e265c4c282d311190d0624d8c7107de1bec3118339045a1ec4646866a845b2d7c32e822c86731cc43fd432d812602549e380d32a06006c00c806700ca17942d694330a890a862d8807c850706dc16285a10996186c150878d268a1bcc20f8282864f188c62c431b8b1e178a150c5a9058a470c386429daa1e450c52e428d8f6a19a42a6877684cf4e8c32a421d872a000a031c093012a47dc00b8063051907fea62872c83471b4c4684109908a4b540ee40a183ea07dc521409795ce2992013c4c903420d02001c0c9000600262468181000f521c98e94031089000e003874f0012000c00380c9004e2c5c0538181059a3a9c52b8131011a1094a3a810907a6121c27f80690b863fe412493d903e25124ac986d4804f002400180c9000e2d7c55e85a9004e22d40508a57058a06dc0f993f30336) (q (ReplayFast.packedGroup 6 0x4b540c8815701d9064601b816f0132058c176808125aa384a0b1c03705ee018417883d501320e6c0bc88ab08d104de1108eef1d8208946cd409980c2020401b931d080a10d404c8181091e4dec71d409980860bdc12c8ceb064a21d201bc3fd006e026416f9072813300dc1fe808102c20564030859121fe12342f694ff098641c445584552b46111c1ef842712c900de030808102c20ff498e82cd02b200dc09b82df079e08c404c846d07ed04de11d859105f20c040df81910326020ca7f90711f46568c99a942081071644336846d114615dc0e285b100da01941f1403781024c7401b82df1c2500de030808102c20ff498e80050b22056417c8ebb02c6010c200813702760dfc9ae8e3d106621146de8083094a19b4236841b269200dc0fc828e88373b7413d8e008803445c9d6934900e1058e03083fd000a3aec040815902c216440b184352b4622ac234867108da22dc99c808287fb0ff416f84011c25103637081bc88034c7404043fd81020b240ac887a87170ddc79d40839066118c253884c81030184040825904be22c404140ad828a3a6a041c08101060b9c176825f04b201847098fd50159059e01f895912a9020e04080d307160b7c04181668717313c7ea816881030184040818102fa0e2a0e3c29d1156181a0dfc1c7037d0fee2b490e087ab06043148377271e10e432a804310790e2e7c68f8f11ce55b4a10432d8982127475d408180c2020407343018bc617942d6955a81030204905806106020e2a040c2f7059a0be403083c10b22001433683d52992131419683df0102020e7ea8398810305a421a88510246020c04043d5878201841ea8fd52b1e0e621eac169086a1c741e5408181020fda1e5c005078f01c475d43c185ee0be416482ba8717239c7c641c78c66071a180c30107310d0e1a183491e990e0e376827704ea39321a0c62902550c7e1bf959111110c3e1fa8435086e18bc3c943059faa482c928915b086905c66da8de904fa37fa056cf8f1f1a02b40b843039f1a0dfc4c34301906a446a161c435086e18bc19a42b19faa313a150cfd5263a05a214fc3a90aed0a762f885f5086d0a367018dbf029234ca059c0cf02be02ca01bc42d21f5000601b86c50d8e1ae400086a6816702cc21a4253a3761c62117c97b0a0213a2116cd3b028a371205dc325017502ce1d580b2837b116422b806e835314b43cb414f80ae015414b412d8a9233dcaea412b81f203dc90580fe81670d541f440a7825a1182031c3552741018610e80b3080602cc0538063000a04ac03082b1166501860318005014e04ac5fe8063000a029c0308bab0b4e227c53e412b80c602cc15880a700c2018c002812b051a2eba095c06300c2029c059812b092a2cdc540865d16fa0da424d868b0b1a3f1c0fa814f0e2a51ac5f9412b814e018c05980050b2211fc0d48c5f0f821f0c38d869d02560ef4258895b1f8e4902095d079025506a623f849b16fa57740de8a808257169c09583c1161608b4561412b8936117c09540b3843a02cc0538063000a15240d482d120fa44ac5998adf14fa165c5bc41a9843a02cc0538063000a01845d58549078e2ff424a849b255902ce318849b08be029c03080b3175226040d48f6307922d820d4c49b07c102ce05380b300c218c424d845f07c204ae2258f6281670f1c8f840a780c608740598061014e08bc2018005092215241e3807709360f842208f60814f018c002821d014e02cc09581a90a9104ae0318005043a126c22f80a701660184095844909360f847b183c7088504ae10e8449016604ac62f40a780c60ac40318005043a02cc24d8061014e11fc0a787fb07de1ccc396871b1f060a74129865b0c36317c5c7802714c90a765978fc703f5094e5c98b1909920c7a0a7c5ad0b2214848e3860b2b820d6c7d540a780c6001410e80b3014e1fec399871b029e2e5c7e38a9a829f1fec3968f830e661c8c38d8c5f06062e6a053c21d0166124405340b380c602cc002821d0936018422f8441000a41f4ac2814f05a2100c8bd849b07c201c4175828b1e11053e5928bc50cba0fea059c0b300c2087403180050882126c22f814f16de2dac32d847f061d053e0308063043a0014220849b08be12040a787fb0e6e1bc414e82530c2a0fbc594865d243e3c0c13884cb1782066420d8bc8853b1fec39b86f10e5a3e0c5e98b250cb6186c249875304da2b440bf8285059a0964a9b8c80829f120424d845f07c2053c5e784410a92094e32d830e829f126c22f83c908823d8a059c2c900c60ae48528fc52051018e03180b3029e22bc10584f8829f018c03080b3029e087412982d1053a100c90c87b10eba152435786f8853b42a414e820b0b3a0f1c34c85131666145424188b303ae49d43da86c10f56199c3d886eb0cb243c48e183ed1242248c24d89b304da09c4098815102ea0a24106914e853b2fbc1058ebe84a722bc031414f843a2eb424188af17560b4420190a917522e9c4c08c568167018c059814f2b0a094c10e8491080630ac053c61f014d094e10e81a989220f1c23f8441053902ce0318061029e0874168820b215247445938bc717a21974265861302fd018e03080b300c606a410e8bad17fe2fec62f87bf0eba2fec4b886f8835301840598063072a094c10e92190f563e0c0d4828d8ab62c6a129c21d2432) (ReplayFast.packedGroup 6 0x2b9c4fd415fab36274a0aed1fd012a034ca0982f682b70124418414582b609dc13a8d451c820514722415b82b609ec6ae8e7d028a39a20adce471a8e051472141598c2e1874518415788fe4e220a7c06b00da0a5a096cfa90ce104a62f2924d0bc5035e98e8844814b035c052412585ce0b7c627410986de279a081c99b135e2b9c4d540fd95ce271a041c8ed058a23ca030c549145a2b9c4e940378c5210d414e8437008618dc1d0401780c2020c1a08037002e0bac7094083872a00dc00b8129052e07940ef81ed010601b417782e505d60184abe83211e32140ca799417060a384a068c979086d020e00b803701a201840a791170605005e04180170212020c01b804923ee500c0ad4083810612340418017006e00141294083802e020c030845306820ddc7094083802e03f408491f7002e020c08480fd806e005c42b80fd244e4c0c23c84b50bca1ffc1ca812c810700dc0419413222d020e01b9303010605b207ec03704a6005e01b806101fa131408186290526529c01f89590422005c95083552551005e00b806101fa040c0028179294d040e01b80171ff6056407e85ed0206005c0928216820703f42f6816681fb005c03080fd02be5294030801701fa057c21a871d078d03f600b813d01fa06ac00b8157006d03f601b815d00c255f400b8ffb02060584080829703d2493c11e82f503ca059c15c8ebb1c7a388c07e8c350a05059e01b80610206040414b801702c207a40b34125872a0aea081c037002e3fec0b7808385ba384a00bc06102ba005c1cc8fd52896020a00bc15d00c2005c3148102802f05741cc815d02fa0184abe80371faa4534092816b086a233400b829705c60b340f6821b0ee21794038824c82fb00dc0b6816905ba0ac20bcc16102cf0e540b1c2bb05e90576ac7806082b705b416e876a82b30ba470941579ff6384a091c5b304aa1aea081c06102560e62076cfd5263a482c07c806b061d02ce13e8ec681030e0c4f740638f0a217c32a403780c600dc0c0808101664c749d9848d108902ce03080b301bf034c1cc40b39faa3ebc0414081806e018c040931d1c26060416f8360810300dc0c0806301660b7c3a08080816700dc0c0806105e60b3470980839faa03e4150920b02564a340418434806f00dc031809985da4c7c709403780c600dc03080df013202cc0b082f31c7a04f415d800501da0184abe8063006e037c04c80b302c20bcc41d8845027a00fc0808e230576001475d866f1c7a01c445d80fd1d36145c18f83e081fb129471a40b380c6018401b80df1c260b7c0b7838b1c7a026475d80b301db013c09140b3816601c204dce891e56129c7914099873220c43cf91f7278e3aec04c809a81bf3f5407c931d1f5e3f02040c39918ba05b2031c0ed01fa0bc400280df0102060401b806100c6013c0918e3c80c702040c0806101da001407e82f101be00dc0818f8f1f461e440aa866d086a0c949ae80630746055c42c410381da02040c080051d76037c01b83e1020638f20abc7ff02471524099808a820738c42518e3481fb03b40408179030201840ac815b05c203f414e95a306ae181a07ec35d0ce503b607e813d01da074207ec06101ce02040c0848e81db02040ac81812af2018206fd31f010102ee1168dd481374f1c038408181360f0405d8845091a02041e082f901360bdc00282c9006e0184abe804f0a92235460284ac81030f042f682f7013602ec1cc816100c210d41e082f9108a19bc71e8005006e037c98680ed01023aea076c23908da0a7c1f040df87960f0205dc09b05f20f0400282f7059200dc030957d0176037c9e391f7098619b4a01809302d2005c0c7842b2796322430240dfa3ee013c2a488d508024f1c04cc41102d238f47188103020248a425394db013102ee05d93c7098902ee00293c7078d026e1e082f7000a0b3498e8fd500c205a4095920b0c5e10d4091815d078d0266733809b1b21020e3178122810320cc252841b1b7900de01b80810106055417980612afa0bdc12e8259007e040443a809901760ae40028fd502760dfc75d80df103612b206fc32d00e211b41de85dd06b64b3c89f95cb01d902ee09e82ba813309740b3408380c20264041825d04be02ec0bc82ed21020a744bc95a28177020c12c825d013200dc040806105e605bcaed8ceb05724c7405d80fd0b6200142c8842d08520d5c10d83ad0662232c27180df0a8a182c30240fd81320014030957d0102020c01b825919d60bcc15c931d0b62576ca0e85912b4619c4236837f076215dc1de85dd2b964074076ce230a0603b4469808d0d6503b61628c1711f902ee21a84050175020e04c80050b2200dc03082f7073605e40e38671010622ac9b24083810200dc17880990b2201841cd82f702f2071c3388005057205f488b83f52afa055c21a843726ba17f42fc862f119203b403692dd01fa1644a738083060103f62c888c906323aec42c89950a06145c07e83e30b62178428687e511fa058cae688d282c719f422595cd11222b2207ec5e5109a06e42518ebd027208346bc40ed808605f40bc885f06ea0d542f24099806e0204030809901da010c216842906ae058c12e825904be21d443c81bd174a0bcc0b785b107560eb415d88cb299a03f42c7860c81db00dc0b1825904be03b40cd88b881db058c040825f0132))))) (q (q (q (ReplayFast.packedGroup 6 0x529c1fa83d906da4a9c7cf85cf01d208ec7ed92db108e160a010c11d098a11e410c83f50386071c07680d5002e06d480c829f06e210d414e84371c7e0d5431783e5066a13440328021034e50ba0e3c219038604741fa84c508f23e7c3fc86650f563e0c00b83f5254e071c1928548838f187433287b3077a166c45994e504920af415d82f7002e0fd47cf92a7027e457c21a831907560ea480d81c6864b2b9c0459089144108ee074901922be3f6a10cc11d098a11e410c823b173e543c3d886eb2732152206ac39908ee035499d4219802e11e410c81c3823a13143b094a706aa3f5400b81c302f706d40bd90190731070e26281c3023908ee5cf83bd294e005c1c087b303861c6c0da8bcf100e308c30483d08387005c3b08355294e0fd41ec92a71f3e173c7ed9018823b047424d821d08f20c9420f84250b3606340e19273047619fa212ca030a92194c891441f898a06d407c841f0ca638f220fc47906e21954142847918110dc62be83bd0a1a0dc2192c49b043a0474192841e88474f1c1cc441f831a13141de8479053e49cc2cd87b129ca22cc37582bd04920bdc1c1c28504d90c9626283d907a6047423c85cf271e3e7c1e983d90b9e1954286849b043a0ef4192857d06e355843bf86970cc90c961b890590809047624d821d023a0c92067c0cf226d0c9623c82fd843228b208ec49b043a047423c89eb141216241f7862305fa19541c185230601047624d821d098a11e408e81a988f20c9208ec3d907a6173c9c78f9f07a60f642e786550936087432c905914124c74097811d035214e43118c8d0df619a420dc7b108270fbc3c744058caa4c7409788bb02d721ac17c4035806a05aa200c035299909ce01a827287fb00d432043f7806a24d21f5c03523b10f8e01a91a487c300d49ca43d5806a498a1e8c03524ad0f3e01a9002879700d483343c7806a4e92078c03501e108de01a8236878300d496743ad806a443a072c03501c90e8e01a8576874315f4ab0439b8b161624534438b829e504c1f2438393d6289c2c484e48703543c5cf415f82be08b21bfc9c9026627da1bbc5690ade177a1bac4e90ffd0dc6499822c86df006c010837110cd0d8638883d086bb0db4a2e435ba8a6460c3324325864a28c21abc34127ba080c2ac899f13b654ec4f8434193ce56cc50d4325941228cc4f583218a12411a18fca310eaa0c6e5188a2f135628144fb86e722850c260798a32860b2b045b08b6707de0a0a181c9f11fce267a180c589135e287c4fd8587011a0c341b4898285cb2b9c58942b1a4e61ec432c85990a26104a05cc49b043902be0578035019a02e2150ca05205a27da14fc017145609fe5ce89e4843328cc10c857d0af507060e08afa83871efc3de87310d2e49cc0e141c78da642740e38929134e278c46889bc83af075c8a7423b8f621cc43d9871b037a08ec4fb945313d9094e1b6949c849b49cc3d58f83031a408211ec0df0ffd08ee24b902713b908e65d083c317a5036e5988a5501b622d2116ca03145655fc4e94225aafe2762110d02328cd086e0418159204108661458a3083f30a2c5e841d993ce0f0c4fb41cf858227520e5d39913ed071e4f389c111a226aa0e1ca0728a628ba0dec9a1092e267a0c6c6110c362812090c36d20c6098c10c411b806a11ac8ec41198bee1462079c9f9140e270c3958a24817f02fc4f5407b806a01ea06dc309228502fe50f95b3146501ae1a981ce809b01ac02640a5858a076203ac18d04fd01b61e7876a80d3182c05f404d80da0e0201ac5710bfe11bc0e385f90bfe00d402c804d00d212dc354923e809b00d4026807480d300d465381c7037a010c020803f099e01a203ac1c7037a010c020803f0bf217fc26684cf0d52119c64a89251226245c48c85111a36335a026c1c7006a06f40218041007e17e42ff84cf0d52013425a8069992a25d2026c0350bfe17e4354805500b2071c23284c4806b33d402682ed009a0ba403a8069006a071c98580db040d01d6034804d191200d40e3856b0ae217cc671919706b20ec403a93070242029203ac5f90bfe10cc2b5868900ea03240fc404d9912086c0264069991200d40e385f90bfe117c99583571faa10f2026c069191200d40e3856b0aca17840268cbd194634ac6968d1f094a3282034c1c7099e133429f8c890ad617e42b285e31b5e01a42ff86010be603cca5840db9a5632f42528d1e809b071c46c8d2b1a2a129c65e40358936088425c84b5045a338c06d8c89009a0f7427d887524360464985811b006901361108225191100d667181c7193200ac267804d261a2f740e18035192a072c5f794990d4908b60e38221191208942b2856b0bc20f7494d80690ae217fc0798476844b12d42b585710bfe3f54986847717ba323c07983bb0369088645384c51912086e9768cc6842f114c1bb4211861a286201ac03518c2334a08cc119199e32ca01ac03b006a318a0fcc8771a55079606a93270ae50746249849511e9071e2fc85ff0c0217cc64481c7191217e42f984e68233046408b8caa838f4b54a5841bf80b2014c1f541b9802206e20b0c16113ed06f602c8057253506e602a80f483274bc446441918b5e04a20c7c4fd0a7d05f66b68eb3041a3bba0bcd1c9073105b679e84af1e8105ae2e9916a816720ac13b80b282cf16bc18d41619392) (ReplayFast.packedGroup 6 0x66c8e389d081b709641638810818f170401d84b52372028424d847900564d1c063867b0c3a036c04182db1cba3d147468f3d1e6a0444062834702ee249c364849706c1036e21f825920f2036c2f285790a1a4ada063c739096a046c09a91cf2296058c12480c6826b11e409a892682c722ac0c841358b1219a43d8865907de23cc2d7914b0d1e04d48df88b4826b0af4a49411ba25a23ca06dc25920f217942c7850d0681028603e844f007601f422d845d0142036c2298077023604d45be8ae32a1e1ecc36988d1150104d603b83ef087e11e4095c9eb2a3e543a08dc453087e11e493987b10f561cc47c191ff2b6d036e095803b00fa4aac14c845d08b6114c227808b0142036c4178a2c81b711e45168a03087e279432c80db07de18742c4811b0aaa1f5a08dc3ef0c3a1a1c3df87310e7a101c803821081b70fbc4df828314410286163888b12e60bd409a82f70c92046a03ec03b08a602e401d807d2296197c05082bd07e6117422d888b02c50286050803b08a601f48a584792ad2089450440a1825600ec03e914b08a6197c050407d8076114c05c812b0076114c32f807d23a201dc15e822c80fb00ec22e845b00fa222c229847901b613640e08a090996188c46986590836411a06dc65f007601f422e845b11160b6c90584d4814324dc116407d8076114c05c812b0076197c22984790f16058c15e807d059e01dc06d80a124d501f632f803b02c6114c01589d1096a0b6c1ae82db057a01f4304812b0076197c015934708a612d415d82f90c960e2427585630ad23fc412091f71e560594329808b2afe2fe203ec12b0076116c22984b508f201f431291d11fd201dc15e89d30142135a03ec65f05760be417a85cf057a0b6c0bd85bf00fa17ba0bdc47902f6188c30e8a0882f7197c11694e5060227aa0a9c3ef04d104ae01d845d08b612d421f847910ea179c5a2864b05ee0be409582a3075a0fb425987de825700ec22e845b10ea12d42f3864b05f2197c15d411d836e3b72085c86d2b52008a079c58f075e148487f853311c502ee13382f8812f271c09989e680d700144d5403b891a00ea025c3ef064d00ee01d800b0806131401d800b24860b44abd957d1f0e4d342fd856d02a5009605d8097119d002e02584c50076452c23c912d0016009428d80cf00d60f7c82d8095057a23b449380d501e611144ab406b82be23b406a892705a601aa067c2cb10910096262803b0016012c896914b08f211b401280cf0b5e416c06a88ed057a102409880f302160e8c1e38208821715e42c79111116a271c69389ce81e727dc4ea823f13cd033e0128131225a452c0da90191892057c47680cf01ab275c0998a2e819f249c2be806b057e4442035c8b505622752012d12d258e00941f292a1282605aa012c317029e05aa005c4c5009600ec896914b27aa189489991d1036a15b407c82bd059600ac035846b2032009485989c313ae289450384cb0c3e0fbc005406b88ee17d49c7806b0c9900968e882cb22664f540da912d229611e42359019081242cc0af857d0cd21ec4375802507ca0d8c067402580ce019418880250a86033e1c18654812f105c20a8db880d70794416404b898a00ec1e983d924de4d3486b914b225a0b2c99f802b066e28a201dc017004301ac025803b0042131406a8a2f13d203cc1ef83f50cb62384076828b012e27e41de8479275a033c48a89ad13861634812808d03e61c5461e952c81e703b4145838b1c0d0356035804b0076008426283bd07ae1e444f48a2b145e20dc512857f2ac21e043be87690eba3e0ca44948104ea4bca035c04b0076196c0108479140e28bc1f784451a3a07fca29404b898a012c314812b0ec20d540d494a7023a05ea025c4c5004200ec02583df07ba0f5c03585cf0caa4e1c48782bb058e03ca025c4c5004200ec06a81b5021603e432d89e913f228ac50383ef0c3a125c6dd8e33190a1b3420c804a81ab131401083bd08f20f4c1ec85cf0caa4e3c2868f9f20b24c74202812f00de160c29c82bd13ae27a42af8a1c812f11dc4b9895126760b742b0403b804228ca015d44f06dd008600b802b098a00841ee83f501aa070c2628021005606a41eb8479026200ec04b80fd077a162482387b30e3605848128102812f071c58a880d012d071e1eb83bd0b12071c2c486690f661c6c81289aa838f3f64592403b898a0f5c06783f5007624549819161086a10dc317897d0ff236f46f982a504fa388a06ac0d5061d070e2628021005606a423c8a31073606f6361866883530f5c1ee83df0b9e4e1c1d287610caa0cd42ee80bf82d6513a015c0b9035202fc262802107ae00ac981842308f2033c71e81c3122a06f418f86c3228500ae0d480bf098a00841eb83dd093611e401581c3007633dc10c41c3924e125c0b0403b82d617542ed81c2805711e40e3836f06660c4410c88011ee23c3474c8f5f1eaa0d0c2ee803b00560d1477b4219940a08644ea81cf2afd08664b982c7063d071e23c81c7100238f42ee85d70ba2038c0b583f6838f033c09889e70b123f644ea8915063d06a605f81a8838711b420087f881ab3f5406a40bf8936087401084c507ae0f741ef85cf00d64e1c32a850d0a62243c05f82bb057a0b1c0e185870f563e0ca2689ff2b6627720e1c65906060c1205fc6550a1a02fa08ec76106aa)) (q (ReplayFast.packedGroup 6 0x3c048820503ea004c02b81a70022005c0a1805501ea1644021803f00b20af409282db053616d42d782270dfe15140c8916f1fca182ca5e83bd08f2056417093db070e00940bd4205802e1f82096c05500a600440078057038e081412c85b3059a02440a181f1025a230c2058005117a03d414b828b07320a3425c818683e3218442d8005043504b60e3812d132e00140998990825b0814166812d000a204a096c05500a60814166812d030e00f412c80410b6609042ba8011001e050c15e804304622f0c1128953101e1254341412d807a096402085b3048215d42b48011001e0814166814303e208c4246812c83e3096401e80410b6609042b490ff03e2081415e800504222432118c8c315ce262a0f2c03d007e0792116c043007e3dc45508f5e844b00f401f81690fd9086e4118ae710a902760298059013a0f9210ac043007e2512109c05500a6015c02c8819059a2232108c0430a3a25bc265804511d624ac3ba87c1289908262d9812a840b010401e952883cb05a43f841c78b5e16d401e805704b20b3c8a841b787fa0bfa0d1c6210b4906767c78141027e0db42d8858f07460f8c35a82050656042c12288b682db0fd431487c881df03bc41f814282972d445154147ab0e199209cd58724c1043e1b693f30b620f8487f41078b7e1d3207dc16d1d1903e620083f680a301444a98a1301f2273407d82d3137103ee07c89cd00a2268c07d943d142903ee7f58eba81f3254c50989a300a203e44dc92750f66068c4ef40f992a6268c4ef815700a2254c5099275011a1ed436082c70fee25cc098815080a33aec0028a0f00a2282c4d18a131f3a1ecc369871b0912162c3fa87f313be123c04692952b66223c1868385033a154c1b48213069e42ec9fb810f062a03e471340519346284c7ce87b30912436c028830b033208544ef40e181f63a0c070813881f703ec0a58ef281f7005c77b80fb0822105c72881071bf503ee07d8ef7094a005c4fe843f028e37ec0e38eba81c337ec070925082ab0d8c33a41479faa37ea07dc0fb1bf503a60748155235103ee0db814b1bf603ec0a381b90075052e9058dfa81f703ec09c41479d063bd40b98dfb028e052c7758e6b1ac23fec07180170eb506de7ea8e5082733bac17582e1027102ee6bf80bb1aa104766bf80bb894a35e2037c185030601ba036c5dd098d01162298629008a43742fa8ca50caa01b42f283dd07be173a036c0bb08a6011432a81e90c5243742fa8ca5052a00ec47f806c8177114c05d404588a6149c29d811d008a1d84a53879303ca03a40db41e588a6079429d853d0a4e20e426088fb0cad07961eb84bc836f46a401d4045823a14ec29e852708a60114ac584c50f3a23fa08ec4530dc902ee0e1835280fb189400d8dee80db195417784c680bf1d1463d401b836e0b4416782cb00fa017c476801b0c76117c05d93a300da452c7f640bb80be006c75d807d08be0b7c173910a80db515408e809a80370b4416782cb00be01f40e782df05ce02ec39c874304c2082406a801b00da049c9f8406d839e0b3c02f807d01761d0c39c826105ce0b4416582df0412035400d806c8177073c17381fe80bf01f40e782e305be0b4416782cb05ce02ec02f803b03c9017e002845d00ee116c43a805f145502ee03e81b7039e0b8c16f82d1059e0b2c17382bd0176147c3878211105102ee31280bb0ca21954304850d22161bd2108c005049225a412d86ff21421b4c3db87590422287462181fa8423467462089ac80fb4a2c108807c813704cc511407da1ae0b3c18b92f5036e0b7c16882e70492452c04d89b90d46283202fc62500fa44cc2b681ff098611bc22e85f500bd08468a581cf05a20b2c31690d70422146a10cc5bb257e3e82108c3f505ce07fc2288afd005630ea104c5af1a0242020f2c0bb098d06de16581e505be0b4416782cb09de08c44d881b71d9d07fe01d84c083cb452c45a41cf85a20b2c0e787e083bf04cc43f41cf85a20b3c12487dd0b6a1a8c40141c7a6063cea0e1c03f2119070615c953482fb01d48fb817c836b245483c83a7079506a601d84be82f7005c4ee41658a9606bc2f4416391fe21d42f1415f88ae085c22c83c482b341bc16d40c788a2115443a40a9807612d406d845508a221d447385e7014211e41fa847725aa031c0548135a44e05aa063c45508a221d447383f508ee40642f3850d07f6197c2d99079018e15e42c788f30056102409a860d02b205841ab842d1c620e4471640a985b602a20acc43d01e20cd49b0890500fe090209ac8750576541a095c3fb0481036e23c865f014200ec00d80db0e861ce409582fd053246e409a92d51b7a38f4045871908e6093209ac1590cbe25cc15e94e5053d04ae067912d0e3209840b5411b83be508a06dc01b007612d421f91b9014211e406d867b0c3a249c03092730f621eac3ae8f83205a086c9608161039e0d749778639024e09dc6de40db8cbe23cc03b912d02bd031e16380a9a44e0bda00dc01b0076031c963843f08f228241f7812a8037028401d8739018e036c21f84790c3a006c054837b242a1be2054c73901b611e482387ab1f060c84adb401b8142279c050803b0e72031c06d85890eaa4b1c3a184b50cbe11e4334811b003602a41f8831a82371eac7c187b10e621d5421f8a052346513418689f71436) (q (ReplayFast.packedGroup 6 0x10340118295032217dc12c801106523fb429d82e305d243441598045082202641bb82af221618c427b8f111d0e3c4c7558ec91e2e045c062802903a600e4a57402384ba097c206862921a2096404c8655270e174c2ec8023006a0bcc32a955b02320acc07f82a90802065c00a40ff83560bca01ac0050132008c17982bb025a008e12f825d081a19540a2938704b2556c29d81190c5243441598f3b0f0a03fc08082db024a00d40cb802312c900fe01f81590ca902ce05989948443275400289d6843f11cc6de417182e2087c6f6827b1b6d087e13b82751b65034630185fd01a20efa10ac45b0a6e19520d6c629042e1942064c3650ce902f620481ad22de0aea02fce13263e3a24795805f094a482c792405fa41606fc10a83071e4a396c744811100a2032421a821f1e464cc49e38f1b1ad20d2405e805e843f085472d8f25060e0444062834d00bd086e00b8050842b3f54709416f85be05ba109c6270c5e11920e8d57d00ee07420c5c523031508460c081be840b15fc110950e83a306040e884c0840712e401d41ff834226ba0f8d20b263e1312095c14507b6028c1da8fff0255079625b80da835f005c4d8415f82be085c22b84590c960044969809c80a70504029418b8c12189c8ba872721ba50c48c08293031500b601685ad035e01940b1402d8b5a0f7401641df82d21794263825f04ba00920e8c1812afa01dc01d41cf87ea039c23b84b511cd04a602a8128838f0c0c4ed41c384be05120e0c489081d067625b80a081cb03948a6400f801e0672077c00f01dd06fe00781fe80df003c03741a9801e06a2054c00f0151057e007815e8217003c08540f3801e03ca091c00f0245031e00780c68057003c0154021801e00820b1c00f02c5036e00780da8017003c005403b801e00ea050c00f014106e6007836e835f003c21341a7801e14d20c8c00f0955061e007825480e7003c0394169801e0d4a0acc00f103505160078892825b003c4b94125801e25b204ec00f0bcd0166007895080af003c49d4055801e23fa029c00f11dd010e00788e88083003c46f403f801e22ea01ec00f11150096007887c8047003c4364015801e21a2009c00f004500462e7800f802e00443f6800f03210046440800f807a005c01280150022003c00990910285004e01e801300a60164a3d83e4807b00fc2468025804a00540098053008600f402c80410fba0ee45e183e48083009402088130912015402b805300b2206437b87e680830054009805300b24d341f24025807e005401292ca807f004c0df4015802600540df40258936004c0298059027a009200ac49b0026014c02c80150592009600181c307ea12d47d083e4802b0054008800f02861ebc02a805700a601640088015001e050c16588190026202415e9211102500560098015007e009425c809d05c219da012c01500aa014c012403f802a004c02c93a1002a010c01f849b097612e421a821d10261fc42448214802b014c00780910081004e00a84890025005609681250936011410e8015028a12ec25c82150fe105160968015008600f4883833d03021fb2092c159024a05a4021812d007a441c19180150fe21fb4116934b06790496029805502b204940a24169825a00540ac8043007a00fc21a910709760cf43f64159825a060400a412d80aa014c00a8025802e061a00ac013004a122400a4025808600f42d8836d077500560968053008600f401f9327004a00540ac8761086a06e456d81a7051e236a0acc015004a126c0ac8013043a1fb43f8816900861474401831d037238aa00ac0250936056400a821d064500560128159025a04c400980430ec20054472880f0b1204f47ec88bc802b0564096804307ea00fc21e862f0c1e10d421f801500b20c442238013035e04f440187e70b12213c95b8c190ff906be57382d8834f1fb4483813d02662262012c1590372009471e81d101e90646021803d067905a6101880e82b3049402a805300ae016440c941d057a0494096813d118e004c478858902b2252424181312222084a0a2c0570289056624d812d024a056410e8045132204cc09e88c682b3049402a805700a6051602c8818825b049402a805300ae01640968819025a004c2448013007a1f648a187ab1f0606bc34087e1122a1f72096c03d007e05a2092d2c7028a049424d928b008600f4883905b025a0af40098011001e050c11287e1038e1f7411f87e6828b049424d928b20b604b483b85fb27aa16bc2da8011001e015c02c92c7039e050c09484b908e104b616b8002824b015402981250806061a092c97f03864f542da8043007a00fc092816903ca0144401880f0892312c51487ec824b004400792c70806050a07ac0c900a101060dc8398804b0154021803f00b21b8423484348027014c0078013004a001415c81c1210202442f885f50082123402b8055052e005c00880f500a6010c02c818712ee3aec59f8c4f05f201c4156808188da0f02020c0170572001402a805300ae0a5c246818705e5009600983951025004e00980050049004e0098813080608c44cb4025802e204a009c12d002620740f8882310aa16d4145833f1095004e029800f0122081402b8055052e004400b814301ea010401e803f0026020401282ed024a087c0ef4125857e1f72012c041007e05142b0401380a6) (ReplayFast.packedGroup 6 0x31dc71885c50175021e0e68e3e80f301e404f80af096e4b5471d4079803211e47d180b5015e170403c845508a2027c9769011010e15d49fb94a7090e005c04c80ef030a01bc3ff80c903ce065c00a8096816b4fdc7d183f519f210d492284bc815f027c0df92d5015e032c9d68844815f027ca018017015e027c261846d091a06fc96a8019294e126c20880b50f22384c06f8237055201f206fc5c106ba25849d88374816b0e3c05a83b326ba38c471e8e2909320d1c3a587110faa0f32057c09f098611b42468479037e0064a5392d50b82384c06b80af226e02c43ff84e90b72100403e40d79c7a38c40ec80d7072e362a06bc9f9015715f40de409f87ea039c23b85670ada027c01d920b00f60e6204fc3f508ee159c2e080e71f3e0064a5384b719f20a7421a82fb019602640f887fe8033005c2e0809f091a0fd40498f9f0a36035c00c91c9019602643ff80ab0a1a037a055c50d235203ac04c83f5012611dc1b98f9f015615b42ba851b01d21d840b6933504821b3a074d1cf00b20b84096401981ae005c2e0809f08f212341fa80931f3e146c06591c900160a1c11e843f0a1a00645d18ba10c2e15f495b40198afe38c411c83c300322f5206fca33040a27ea06bc0170b82027c23c848d07ea024c7cf84770ada15d406591c901ae03a40058287047a115486780eb036e05e471880df1c0e47dc1e180f303f103a606b80170b82027c23c83f501263e7c23b83730ada15d406591c9015602640748e31078603ce90886f7057a090c4da40e9802e170404f809307ea47242468f9f0196035c4fc83c31c61035e2e08017013e123404989e924220af4160812d138d027e7d180e701d248e404f9018812703a491c81be803b152408f89aa8033185c95b4005802e001406b806b01fa0062002c06b0032035c14887cd2b56007433d800500c205842c885b106da0e8c0819503003636b41fd808d06c635e49958d40803b01ac00c80d70522184433d8005079215fcad587cd0fa2058404987a508f60074aec409380d60a44ad5860b0b261204137401d8f22285a00cc0190cf2001400b88f28033006407f867900d6452c89680f3035e349c45a401990de005c33c806b1eda005c00286790056452c2c9860b1fca50cc00c801d0812024c07b839905c2418482d941081ff19e40798017138d03ce099806a81c716044e0819f13ed03662498a0480d7005c035865f0442035e15c805e80d7035c00b806a81af035c2c6808d01b2005c0fa829915aa066480e94bd06be00ac18840d981ae001400b8fe71435035e002801713cd01de03b81be81a7114c0df40bf8e5a1cc47c187b1231d021604286548177026407040ad85d6017a04dc065023502062a4808b1001012606c8cee803f026c45a401b803e482c069801b0132211200fc01b00460264196401b802e0964040846d003e384c00d85db0baa1004056401b84b2026400d804901024ec405d8051003e12b205dc099007602a406593f301fe27e2040c0d3003e02641cc4049802e012415c82df003e020471140ad8baa02fc1e040818046006c12c80828093384c00fc2590132005c905803b00a201c49d180490102007a00dc01b20b5007e04c80230176255c00f810912c60ba4056408181324b5401d80231d763fec04c92d500e2176c2ea80e301020bcc00b846d01f1020604c80710bb6175404082ad002e0fda05fc19507ed02060388081093902f601182f681730334060408fa3fa023c070931f1c260ae471d8e1301e635040a48dc9017a3794106899c811f034c04c80d703b902160b481a907be0f740084013804605a423c84c109860f7c009403582d2011414a8293006a0154a054035852a01540ef401388ba0514a10801308b611bc00889a48027001425b80a127aa12d422d845d008a02e40428013006a438c5194035830e0fc41b6870b019a4ec40218034810b011405c84b701424f5425a845b087e2d142f2850d26be149c042801301420114871819b066e02fc0dc408597462ffc0478c26802712dc05093d5008a02e4519845d096a482c25b80a108b610fc02280b90026034c5a285e5140e28744f4850d011d004e70888cf08d6049470f809d0c8a18fc0a283eb01e21024484802b0026095c2d98084824b0a9415d4117807602ec028411181b6130a080c2c10c3a059207fc2590046097c07f80c7135a270c5178a0703e616ac04a8759143a27a4a60838d061a023462640ff8132131407f905b0036059a07fca330b1e043c8e3907901fe031c18440ff8b1e043c4fc91c7144a10fc2f2850d01fe11540a98a0681ff2d142f288ab0b1e043c83c80f5034e11940e780b10e0103d60c181850132069c2f240f381e605cc07a80f302e621140798173263a077207ad40302b503ce24382791d2d022604489ae80fb0aec02f4035934a11da011c07d004500a62fb8a408047008c04c825f04ba00a401a879e80a719742824015802a014a033c74701e50136033804c819712d410140c585e202641794063881a018a000c111000101b632d8282807304541284023804602640654023804609740148127038600fc4d2889725aa11d2011c099005219542ee84a104be097401a802301e900d6012803b00da1952014c2e900bd008e12e825f0c52103401180110a764dcc0148355086500a6314825f04ba)))) (q (q (ReplayFast.packedGroup 6 0x1652016c0051439008600280891465007e00f802d00421522016c0e1003e010c01680190092092c4d0402d9406414c0164049936e447c493404381c2007c0218005225a052a021c48906b5007e002801f258e035200fd2c700864a2c8a5801f124e025c578950f0a1a1ecc2f2909d225a0f5c476837906fd010e9458a0513ce543c3d8914b295a288a01bc4530c52034c0c18185015a0fe401b80630caa0d64082852f22b5001ea1d8005800e0012004c3ef00a5001e004848d011e001a01dc01902f5001e246800680631f042c09266805b04cc4e9401d891202ac010820700d628bc241801d005a28c482b87bd0d2e450c4d5402d80d628bc0108207090626ac8a187b30da600b44e088d113cd00b67f4862d006100760168a31003a2754165806b145e49d43d9876f0042081c4d580310c5a4d6c7f480e2806301ac51792750f621cc401082070ff6281200ec06b145e15f401082070b8204e44e08fe90bf618b4502849113ee3e7c098801c805b008410380d914221e445118f8f026200840358207145e120c2be866100be1d5402785bf13561d8c084811d233100860358021146228bc016919113a900b651792750f6a1b043d88731005a03b44f387591c76032c71881d91f1e04c40a6815102e60df4107803a805b49d43da86c1004228c42be859b140a06348c682bd09120fbc09687df026210fc0a68173037d00868a58a23099621bc517857d0cc61ecc3d8909d000200640108a0513ee0fbc02985bb269a0864937836d13aa0b5406587db076d00868a58a230996006450283ef06f2014c4e0911f13a900060008076803300641fa8017005a00840498031086a529c0158001037e02d404c818503060b8417580cb00aa17941ac867505860feca1187db07e100c6839802100f900b602f800101ce032c1fa84770ada159c00c803b0132178c17082eb005a529c02a402d800200841fa80e708ee146c065856d0ace006401d80990bc6005c49b82e12392388a010c019002e414c3d7802d01ce04b402c82e1004100b600c81bf002e00b409f8019235202d2016c05f002e024c00c90530f5e00840c1843500020a640658099294e02b40168359030a19d415280b2805b17940404019802e00041fa845308a200b414c87af006218bc9058065012604fc0a0843d120a098c1ea860d0086006406591c700c1010e04c806f015a14940dd81a503dd00c601680010062482c0324031808610c4016829908a600041fa92d5027e00c48088057003212ec04c80ad11ce022c0068e048033130c9d6801901162b6a018d2d5005a000406584b700620182021c02d08a2114c00b800107ea482c032814100920fac1ea80ef05564fdc06284b72826010c17a406585320fd40738477025a016406584b70ace15b416f88e700f6022c467404988a600b43d7860d24161154000804900ce018614c886280930fd400b8093087a00b4905829908a2000419a93f7019612dc431803188aa11440638135013900b6228801707ea00ac016862d0f76452c346851b066a2bf4ad183ce805b005c015845508a2114c1fa80310092031c0e78093087a00b419a912100ce4fcc306807f01de0f52016c049002e031c0e78093006211542288453005a3f0c2b385910c1a4044a0180f107aa032c25b8143013a01fc29580dd01a1012600b845300020182018c01700564d1c22980010c1e18bc0188049127e152409982e5116a022c2d08065126e1a1a032c8b500d21522024c45508a2031c0249011019612dc04e93eb05f248ec09140498ace15b4473942102c601240f6890e806310b4317860f002e00ac9a3845508a2114c000803100e60af416d82df00f2066c0e785b30252019489b8083019640442ba8cdd2841020e04e81e1041101e649f854902660b9445a808b0b421a1c034c7c10f7a436434b91452a1e2d1c0348b5680e710c4229800100aa031c17b84bb096e239c80840558a9204cc0458858806310b4317845508a2114c00b800105ba0ba401889370106066c0e785b303261c240944031a6060b74711401987ba0f7c808856d0aea159c9fb8fa307ea02d422a8055006200642fe8633248a10f2018c56d0aea0064a10815506cd006603980c103c6127c2fe8196800300c422885c100f2159c80880cb091a027c00c94a7010e02bc05c8000815f159c2b18791170a4dc41d8853f00fe0dac21684df07aa01f409e80ee8003170403c85672022032c01884b70032529c04f8087280602dc96a845508a2158c2468479093610447188e13015e02ec26f84e11c520d1c066923b09d2151c08980c9039220cc0bb80011b7903361fa821307d60aea05dc60d0a7e45dc45182130a16005c19780ee815f01fc09d80d6810f027c03c85670062404422a84510196006404380af0173027c03c856700624b5480884b708aa1144065848d08f20064a538e13017205bc06b40b9a27208d4066803d29b902be5c28235019a02e402180b2810f027c03c856700624b5480880cb0ffd00c603c85672022032c246809f0032529c1fa8cf9086a483c01d92ed006202643ff4031a5da4df42b185690b820d642a3822f1efe079c070819700fa04fc0a0810b270238f47188d411bca37cc0188d8a80f3027c00c94a70b820fd4057937d00f233e414e8437086a02d406592ed26ba506c0c7808725da) (ReplayFast.packedGroup 6 0x196c00a8089205a1efc1f7833b0e7a316421080590d4200b201fc2570146041a01ec00700c6002c3148459042e115c062864901ca388c1628067007a02b417a402f800e018c030861d005e451c033402f805e002c321864900c201240038063058250f402e8057048e00b2017c061000e018c00580c5042e00bc024943d00ae008c31e80bc805f0184062800b042e00fc033800700c60b0422e845b003e12ec25b8f45011201fc2df8253009e0ad48fb802e807f001c4208062801700fc314800b0ca2182401680450ca9002e005800700c60b0403080af294a00fe035800700c600fc028806900f3016430c84cb0cb605fa01fc00b057a001c03180790caa046404082f7035207ac01f82c1058a01840338201056e416498e812e810305a402b8183030a026432a850d0232002c15e806900b2001c03182c1058a01840338201056e0124a1181b10cea1dec10a8767005a1d5c3974079815a06fa005c06900b2001c031865b00f21954056808100d602cc249800b00a1020603c865526e602148b080190101021603c862926e610da03cc0850a6e00b4286800700c601a402c86190cb601e404e806b07de009c0244085810a0274035800700c6196c03480590caa4e3c05880b3816e1a42058c06b0a1a001c03186190996196c249808900a23e841b68f9f037e032c0c2896107de0c649178764813b1954286800700c601a402c85a10c3218a43288609005a02c480f408580d201641428295002202142868647238a019c04e829507a2529204ec03d0a1a001c031806900b2168430c806b013a1a14810808900ae16c4095409d8f821ef484e8f990f2a005405180b2810b001c031806900b2186432d809d0c121934314806b010a015c81080b7a9561efa059c107009249e4030409d850a001c031806900b2168430c865b005a02cc035808500ae408428787c10f7e427486391c309e61074140408580220a540348059000e018c042809d00a20f6c249804f002a1a443928540816700b49b98011052a0a140348059000e018c31480b300ae021404e805107b6013c00a8233009102ce30c90210f7e49f421b4069800e018c0348655050a187405b8061058202cc1f7806b23c2006400a80510b4e125434391f30f7d02de0248069000e018c30e86270c9a1824016865b016e01ac1f78026816f0124034865526e6001c03191e1002a169c67c80af016e125400c8050815f001c03182bd058a02bc1008066816f189c034864d0c1200b40d0800700c6187432a82850d0e09ac3df40b38c4e01a43268609005a132400380630c3a1954142865b18b24f243df81b12042441402b40b18f8243648d7804880f30a14855804880d3148c01680458a1a43e4024400780f24274804804500ae01a4033859f2296016400386212ab24f9427a81a300ca00b428683190c4a4aac8e88ea30c12193c03082bd002a46d40fb822b073a13c203cc06900ce1bfc03c8051016a02c203cc0790dfe01a403380b1a1e2018203cc7a1008a015c16592ab215201946228058800b126c00240698b7a41fc7f58082808b4b1c9ea80828017002c2604015802a0144034847d008a02c44fd81fd13da166c8bc87b50d821eac7c187b10dd61cc43d9876f0afa1fac3f490570d0201e4098826d04e205340a881750512129c25283a10b9a07041a5820d03ad02c6034801500a201148bc87b101620b2c85489f3295a4acc4f64045816627d405892c713f601143d58f830d0226d412381c6816700544fb95ab01661be2022c01500a201a423e804481670054028806908fa1e6c34b80448163272400a805100d211f41bf80b113f63fac0a389b4816301a48c889c8808b01a48a1899e802b01a405887b10f561ed43758f830d8201144fa80b3016a27ec9608681057a26d40e58201016e114c0ce845d08b627b401e94ad125e4fdc4f99255002902de0df8173015a0464244948b056d02d61658002816701144fa80b10f56199c7c189c906fe45cc4fd80031fd60af43c189b4808b02c43d58f830f6643643d8865901660dfc009804502d227b405083ef0c465672059d2c713f61a044da81b513b6163c4cf870313e102c67ce899e813f126c00c821c80131324004407785821d7c84d4071802e281200fc03d05ed000e24d92b3003e1a340388002803f416c959801f00ae47441ff809f01b5007e0e880770132474400f4077a56601da057d1612a36457a049c2cb00e321248968071269a18ac312862d012608440c086d129ba504c057409380e21894049809f8132007a049c071269a02c431690590bfa18ac3128093055e02bc8da82e91ff6504c09b911700ce036c42240938ade1a3a038c6251d76033c04982cb041618b482c809f00e244b40594071a0b6189431686bf2826053c9a683e900e102ce10580930c5a416404f82cb0c5602be057816a813f0b2c31591b305d6447c04f40af9fda02ca055c3f500f5027e0e280b281270b2c8d6408f8cb2470a002c00502ad022600290e280fb001403e4087800a052a005c0050015020e00280d4810300144d9407f800a1d6203dc005296501e6002957880e7001471b406b800a281a034c00513f1019e00289c280cb00145174063800a28ca030c00513ad01660028a2480af00145154055800a0aea029c005091d013e00289e8809300144d64043800a)) (q (ReplayFast.packedGroup 6 0xe450f400b800a001c0048131004a26bc7ce87b30e3601444f588f906da0234241876f0da600741e488d111060e144e2850d06160f8c0c480348013001c00289af1f3a1ecc38d805113d623e43d887311f1e1fec504400580fa001c02892190f563e0c30e86810022001464e90890cfe169c00a836d057a001c02892190f621bac0048201007e0f8c04a800b0036099409f82b68017001c0d980508013001c90c87b10e621fec004400580220af4028800724321eac7c186810f621bac3d990d9000a124c24a8015001626644db8021001e26ec11194c3235e2704142850d009a1952005c051092a00541b6800724321ec40088023011e0fb40054023892a005401f82bd025a0504048836d07c6080409f8493000e48643d886eb00360074011805b140200bc0b6402380461e444d0822913fd008e50b8229134d006e00a82bd0036011401c81db00461e444f18a170dae269a011c17b021a26844ff808d23ba068466d401180a2001c90c87ab1f061874002952f128e00541f6807a8017014c2374009937a1e444db4007800e00240414007809e008c003859b002204b4163800a8023017c09f82a9054a0124a01808d0012008c032828b1ada0b140338d63229a02b401388450e32045a003c009006200b4003855706d2005401e804900160234163807502ba319a003c031005a161401180070ac6012400882bd058a019c03a8043034247dc66c4011800e01242b18031005a132400d80230c3a3e2c03382c702fa010a003c007008e004403340318036008c01c8041008e01cc00540218b8200c2006c0210019004e009800c803f007c006404d82be0032007c00f0019011e0da800c808b41d4006401b80360032021c915001901067e1800c807b16c400640398b1e003201ac5c1008500c60188035003202ac966403580522712017c2a7005d00c601489c5001a019c4db857d0c36124c02884890cd61eac7c19021057a0034033857d091219ac3da86c1007500a60499050804f07a404d400d802e00c4013800d005211f40808a2c8063009c014847d16aa003451680270052187424d808b08fa02fc844867f07ce3b8c3c887fb140500be132862907ea0efc83188d702410036013802908fa44b44df800d0a924744165814713a50036014849b0c6256ac00688250df100ae1f792b4805300a410d802b005e274c0188019140500c6013869b292628b415e8002805f00ac10d802f016a28b414c8031137e0b142d489a9004e3e743d58f8301161a12018c027058e26a42c58f9d0af61ec414286eb018a09c40d08a190c121c9c0d68a21295a280a017c02b04fe009a015c09f043500a62448027802e015a012c9d9117e26ba011c00700c5008600f80138026126c2e093d5003605a407080a11d2e030c01a8f0b03aa00e408a914302ee1ecc3d586c90e363e0c371824f0d0200844f580231689007e014801500320094013801f090a543c3d587b51f061b04015802f006228242d3901f057a01f401dc12d02624c740a68e3b02e6036a018d0770126249a017c60f0c2241dc504402baa1e1ec424286590c2a11141f7878f1a46079468e40298032007c013802507ae4fcc087819b23ee163c088935d2a1e0d443d884b70eba00a4ada830d2b062682014c9ff03f61ea4a16808d0899009e012801f005200640134029a7e6043c0cd91f70b1e4d7402488c50059009e013806b000e018c00a902d0f821c8c1b48089005200b400380630cb6132481687bd0c221722014c00700c6169c8e38fc30a420ef41cf831926ea141c2f8936f04b248aa013c06b000e018c00a902d0f7e1cf40448026804b0094027402786260162012c01f004a27ac83b8093012d009632c8611004a043c0cd85790b1e0c6433189e10f661ec4264909d2ace278c198841302f5009600a80250f563e0c816803a804b3e744ce401f93ce007c51880651356543c00d848b0f661eac38d8f830046239c2f2850d09b6286c2c780f5015243fc80882a080470ef41eb8f910029007e83b809313aa000c15e85af20de01c434a80648023018c2d4800b8022002c033800700c60b14004804900ca184480f87bf0dd6431c052822300b23f0c01640118036002e033800700c60b14004804900ca184402b80872042160407087c10f7e02643b7875d0b9a0ef414586f9087e06a4028839305c603ea004c05f00120044005821700a2007c1638054803f001c031806b0926186c15e80670b520ce43434009800e004400f82db000e018c005845300d6007c030804903ea116c87680770dfe1bf400a86d3001200b4015804f0c12062c19b93471f2e0d740cc80410a7213aa00fc04900220b1c033800b08a6116c00f804900d60fbc00380630c36196c013806d005a01648c094310c4e153c393401f80220b1c033800b08a601ac1f7800700c6186c32d864b004e01b4016872700b10046005800700c6196c30e803d00d646e4008863f0c8a192c1b282730092008c22e83ef004e05c401681e10e4e01bc00f955a8047002c008804906ca143401e806b004a014400380630492008c02b859b006210ea012c0a7008e0bda008c00b0022482c7114011805e001c03182c500ce0804005803d237201ac21f8045007e004401482b725aa087a008c00700c60a4c3218025002201440268078808b001c031806b0c3a) (q (ReplayFast.packedGroup 3 0x24002800300020b8402f4001800e00140008008800f001400680068013001c0028009003a007a004c07d000a001c0098659001249d43d5800b141212240158d23190e4c7c050400b801600260028009006600da004c0050032001c00280130afa19640048a1f1412198c26483ef256a1eaa004c0090017001c00280130afa198c3da86c10f563e0c24492c1057a00ea004c005000e004c32c92750f6200244e7804b139500268c88006800b0014014807c800b001400389af1f3a1ec43758009033209c2004c007000a26bc7ce87b30e3601444f588f9011a0db400481312806009409f800b007a017c6ac80f903fe) (ReplayFast.packedGroup 0 0x2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33971 : (runProg 6 (evenMask 217) (s33971,get4 s33971 0) p33971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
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
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h26 h27 h30 h42 h64 h78 h86 h90 h91 h96 h102 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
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
  have u10 := (R u42 (R u26 (R u14 Z459 14) 26) 42)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u42 (R u26 Z2956 26) 42) 57)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s33971 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4102 u15 15),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1064 117),(R Z5024 u15 15),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u42 Z2138 42),Z5838,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2943 121),(R Z7123 u10 10),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4245,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u27 (R Z1364 u25 25) 27),(R Z5164 u86 86),(R u27 (R Z1364 u25 25) 27),(R u27 (R Z1364 u25 25) 27)⟩,⟨(R u14 Z2363 14),(R Z6149 u10 10),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R Z3233 u64 64),Z7428,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z526,Z4538,Z526,Z526⟩,⟨(R u65 Z1692 65),Z5309,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,(R (R Z6625 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3595,Z7697,Z3595,Z3595⟩⟩,⟨⟨(R u96 Z794 96),Z4717,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1942,(R Z5688 u102 102),Z1942,Z1942⟩,⟨(R u53 Z2757 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4134 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1137,(R Z5047 u15 15),Z1137,Z1137⟩,⟨Z2210,Z5856,Z2210,Z2210⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7143 u10 10),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z316,Z4394,Z316,Z316⟩,⟨(R Z1473 u25 25),(R Z5187 u86 86),(R Z1473 u25 25),(R Z1473 u25 25)⟩,⟨Z2458,Z6238,Z2458,Z2458⟩,⟨Z3341,Z7494,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z581 68),Z4609,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1788,Z5537,Z1788,Z1788⟩,⟨Z2693,(R (R Z6687 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3683,(R (R Z7756 u30 30) u111 111),Z3683,Z3683⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z4912 u15 15) u86 86),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z2000,(R Z5706 u102 102),Z2000,Z2000⟩,⟨(R u53 Z2817 53),(R Z7006 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4167 u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1178,(R Z5068 u86 86),Z1178,Z1178⟩,⟨(R u42 Z2243 42),Z5962,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3087,Z7175,Z3087,Z3087⟩⟩,⟨⟨(R u4 Z347 4),Z4414,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u27 Z1566 27),(R Z5247 u102 102),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6354,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3456,(R (R Z7577 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u109 Z645 109),Z4664,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u4 Z1825 4),Z5570,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2714,(R (R (R Z6747 u10 10) u64 64) u128 128),Z2714,Z2714⟩,⟨Z3722,(R (R Z7790 u64 64) u128 128),Z3722,Z3722⟩⟩,⟨⟨Z966,(R Z4934 u15 15),Z966,Z966⟩,⟨Z2032,Z5742,Z2032,Z2032⟩,⟨Z2859,(R (R Z7058 u10 10) u30 30),Z2859,Z2859⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4188 u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1231 u86 86),(R (R Z5133 u86 86) u102 102),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R Z2290 u106 106),(R Z6062 u30 30),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3179 u58 58) u64 64),(R (R Z7282 u64 64) u128 128),(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4501 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1635 96),Z5283,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2598,Z6474,Z2598,Z2598⟩,⟨Z3545,(R (R (R Z7631 u64 64) u111 111) u128 128),Z3545,Z3545⟩⟩,⟨⟨Z743,Z4693,Z743,Z743⟩,⟨(R u68 Z1862 68),(R Z5654 u102 102),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3782,(R Z7834 u111 111),Z3782,Z3782⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4996 u15 15) u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2077 u102 102),Z5801,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R Z2907 u128 128),(R Z7088 u10 10),(R Z2907 u128 128),(R Z2907 u128 128)⟩,(R Z4068 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4108 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1070 u86 86),(R Z5028 u15 15),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R u42 (R Z2159 u10 10) 42) u58 58),Z5843,(R (R u42 (R Z2159 u10 10) 42) u58 58),(R (R u42 (R Z2159 u10 10) 42) u58 58)⟩,⟨(R u121 Z2974 121),(R (R Z7128 u10 10) u30 30),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z237 14),Z4249,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R u27 (R u26 Z1397 26) 27),(R Z5175 u86 86),(R u27 (R u26 Z1397 26) 27),(R u27 (R u26 Z1397 26) 27)⟩,⟨(R u42 (R u14 Z2367 14) 42),(R (R (R Z6166 u10 10) u64 64) u128 128),(R u42 (R u14 Z2367 14) 42),(R u42 (R u14 Z2367 14) 42)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z7452 u30 30) u64 64) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z543 u91 91),Z4545,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1706,(R Z5521 u102 102),Z1706,Z1706⟩,⟨Z2663,(R (R Z6649 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3633,(R (R Z7726 u64 64) u128 128),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z817 1),Z4722,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1948,(R Z5692 u102 102),Z1948,Z1948⟩,⟨(R u53 Z2761 53),(R (R Z6898 u10 10) u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3832⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4143 u86 86) u102 102),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1153,(R Z5051 u15 15),Z1153,Z1153⟩,⟨Z2217,Z5863,Z2217,Z2217⟩,⟨(R u121 Z3028 121),(R (R (R Z7151 u10 10) u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z328,Z4398,Z328,Z328⟩,⟨Z1481,(R Z5191 u86 86),Z1481,Z1481⟩,⟨Z2465,Z6302,Z2465,Z2465⟩,⟨Z3355,Z7514,Z3355,Z3355⟩⟩,⟨⟨(R u68 Z589 68),Z4614,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1799,Z5541,Z1799,Z1799⟩,⟨Z2698,(R (R (R Z6705 u64 64) u111 111) u128 128),Z2698,Z2698⟩,⟨Z3691,(R (R Z7766 u30 30) u111 111),Z3691,Z3691⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z4917 u15 15) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2009,Z5721,Z2009,Z2009⟩,⟨(R u53 Z2821 53),(R Z7013 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4171 u86 86),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1182,(R (R Z5103 u86 86) u102 102),Z1182,Z1182⟩,⟨Z2248,(R Z5990 u30 30),Z2248,Z2248⟩,⟨Z3094,(R (R Z7201 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u68 Z361 68),(R Z4469 u102 102),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1582 96),(R Z5253 u102 102),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6377,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3472,(R Z7588 u30 30),Z3472,Z3472⟩⟩,⟨⟨(R u14 Z661 14),Z4672,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u4 Z1833 4),Z5575,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2718,(R (R Z6763 u64 64) u128 128),Z2718,Z2718⟩,⟨Z3750,Z7797,Z3750,Z3750⟩⟩,⟨⟨Z970,(R Z4968 u15 15),Z970,Z970⟩,⟨Z2044,Z5746,Z2044,Z2044⟩,⟨(R Z2881 u64 64),(R (R (R Z7067 u10 10) u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z3926 u102 102)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4210,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R u26 (R (R Z1309 u10 10) u25 25) 26) u30 30),(R (R Z5137 u86 86) u102 102),(R (R u26 (R (R Z1309 u10 10) u25 25) 26) u30 30),(R (R u26 (R (R Z1309 u10 10) u25 25) 26) u30 30)⟩,⟨(R Z2294 u106 106),Z6082,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3183 u30 30) u58 58),Z7323,(R (R Z3183 u30 30) u58 58),(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4506 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1643 96),Z5294,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2609,Z6514,Z2609,Z2609⟩,⟨Z3564,(R (R Z7649 u30 30) u111 111),Z3564,Z3564⟩⟩,⟨⟨(R Z753 u111 111),Z4698,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u53 Z1874 53),(R Z5659 u102 102),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2741 117),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3787,(R (R (R Z7841 u64 64) u111 111) u128 128),Z3787,Z3787⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z5000 u15 15) u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2081,Z5805,Z2081,Z2081⟩,⟨(R u57 Z2920 57),(R Z7096 u10 10),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4077 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4113 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1099,(R Z5039 u15 15),Z1099,Z1099⟩,⟨Z2189,Z5847,Z2189,Z2189⟩,⟨(R u57 Z3000 57),(R (R (R Z7134 u10 10) u30 30) u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4374 u102 102),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u26 Z1410 26),(R Z5179 u86 86),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2406,Z6190,Z2406,Z2406⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7473 u64 64) u128 128),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z551 4),Z4552,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5527 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2668,(R Z6662 u111 111),Z2668,Z2668⟩,⟨Z3647,(R Z7735 u30 30),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z849 65),Z4728,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1982,(R Z5696 u102 102),Z1982,Z1982⟩,⟨(R u117 Z2781 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4153 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1160,(R Z5055 u15 15),Z1160,Z1160⟩,⟨Z2225,Z5868,Z2225,Z2225⟩,⟨Z3052,(R (R (R Z7162 u10 10) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z333,Z4402,Z333,Z333⟩,⟨(R Z1496 u125 125),Z5226,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2475 u64 64),Z6326,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3382,Z7533,Z3382,Z3382⟩⟩,⟨⟨Z599,Z4620,Z599,Z599⟩,⟨Z1808,Z5555,Z1808,Z1808⟩,⟨Z2703,Z6725,Z2703,Z2703⟩,⟨Z3710,Z7772,Z3710,Z3710⟩⟩,⟨⟨Z917,(R Z4923 u15 15),Z917,Z917⟩,⟨(R Z2024 u111 111),Z5732,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2835 117),(R Z7038 u10 10),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4177 u86 86),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1208 u32 32),(R Z5109 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2273,Z6006,Z2273,Z2273⟩,⟨(R Z3101 u128 128),(R (R Z7237 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4486 u102 102),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1589 96),Z5265,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6410 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3530,Z7597,Z3530,Z3530⟩⟩,⟨⟨(R (R u14 (R Z677 u10 10) 14) u30 30),Z4678,(R (R u14 (R Z677 u10 10) 14) u30 30),(R (R u14 (R Z677 u10 10) 14) u30 30)⟩,⟨(R u4 Z1838 4),Z5579,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3759,(R (R Z7807 u64 64) u128 128),Z3759,Z3759⟩⟩,⟨⟨(R u4 Z984 4),(R Z4974 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2055,Z5750,Z2055,Z2055⟩,⟨Z2891,(R Z7075 u10 10),Z2891,Z2891⟩,Z3959⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4226,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R (R u26 (R (R Z1313 u10 10) u25 25) 26) u30 30) u58 58),(R Z5146 u86 86),(R (R (R u26 (R (R Z1313 u10 10) u25 25) 26) u30 30) u58 58),(R (R (R u26 (R (R Z1313 u10 10) u25 25) 26) u30 30) u58 58)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R Z6118 u10 10),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7387 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4512 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5298,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2623,(R Z6562 u30 30),Z2623,Z2623⟩,⟨Z3570,(R (R Z7677 u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨(R Z757 u111 111),Z4705,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5673 u102 102),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2747 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3801,(R (R (R Z7847 u64 64) u111 111) u128 128),Z3801,Z3801⟩⟩,⟨⟨Z1023,(R Z5006 u15 15),Z1023,Z1023⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5809,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z2930 121),(R Z7105 u10 10),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4088 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4120 u15 15),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1130,(R Z5043 u15 15),Z1130,Z1130⟩,⟨Z2198,Z5851,Z2198,Z2198⟩,⟨(R u57 Z3010 57),(R Z7139 u10 10),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z302 u15 15),Z4380,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1447,(R Z5183 u86 86),Z1447,Z1447⟩,⟨(R (R Z2423 u15 15) u45 45),Z6214,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3333,(R (R (R Z7487 u64 64) u111 111) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u4 Z566 4),Z4604,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1765,(R Z5531 u102 102),Z1765,Z1765⟩,⟨Z2680,(R Z6678 u111 111),Z2680,Z2680⟩,⟨Z3674,(R (R (R Z7740 u30 30) u64 64) u128 128),Z3674,Z3674⟩⟩,⟨⟨Z864,(R (R Z4904 u15 15) u86 86),Z864,Z864⟩,⟨Z1988,(R Z5700 u102 102),Z1988,Z1988⟩,⟨(R u53 Z2807 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4162 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1166,(R Z5062 u86 86),Z1166,Z1166⟩,⟨Z2239,Z5872,Z2239,Z2239⟩,⟨(R (R Z3075 u58 58) u64 64),(R Z7168 u10 10),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4408,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1530 96),Z5231,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2495,Z6342,Z2495,Z2495⟩,⟨Z3422,(R (R Z7545 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨Z639,Z4656,Z639,Z639⟩,⟨Z1816,Z5566,Z1816,Z1816⟩,⟨Z2707,(R Z6742 u10 10),Z2707,Z2707⟩,⟨Z3716,Z7783,Z3716,Z3716⟩⟩,⟨⟨Z944,(R Z4930 u15 15),Z944,Z944⟩,⟨(R Z2028 u111 111),Z5737,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2845 117),(R Z7046 u10 10),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4182 u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1217 96),(R Z5114 u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2278,(R (R Z6026 u64 64) u128 128),Z2278,Z2278⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7254 u30 30) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4493 u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1599,Z5279,Z1599,Z1599⟩,⟨(R Z2581 u58 58),Z6442,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3538,(R (R Z7617 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨Z734,Z4686,Z734,Z734⟩,⟨(R u68 Z1854 68),Z5583,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3775,(R (R Z7822 u64 64) u128 128),Z3775,Z3775⟩⟩,⟨⟨(R u4 Z990 4),(R Z4978 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2065,Z5797,Z2065,Z2065⟩,⟨Z2898,(R (R (R Z7081 u10 10) u64 64) u128 128),Z2898,Z2898⟩,(R (R Z4052 u15 15) u86 86)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4234,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u27 Z1348 27),(R Z5160 u86 86),(R u27 Z1348 27),(R u27 Z1348 27)⟩,⟨Z2348,(R (R Z6129 u10 10) u30 30),Z2348,Z2348⟩,⟨(R Z3209 u125 125),(R (R Z7397 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4529,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5305,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2639,Z6585,Z2639,Z2639⟩,⟨Z3589,(R Z7688 u30 30),Z3589,Z3589⟩⟩,⟨⟨(R u96 Z790 96),Z4712,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1933,(R Z5677 u102 102),Z1933,Z1933⟩,⟨Z2753,(R (R Z6877 u64 64) u128 128),Z2753,Z2753⟩,Z3809⟩,⟨⟨(R u53 Z1041 53),(R Z5010 u15 15),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 Z2125 121),Z5813,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),(R Z7112 u10 10),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4097 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4104 u15 15),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1065 117),(R Z5025 u15 15),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u42 Z2141 42),Z5839,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u121 Z2944 121),(R Z7124 u10 10),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4246,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u27 (R Z1367 u25 25) 27),(R Z5172 u86 86),(R u27 (R Z1367 u25 25) 27),(R u27 (R Z1367 u25 25) 27)⟩,⟨(R u14 Z2364 14),(R Z6153 u10 10),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R Z3234 u64 64),(R (R Z7433 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z532,Z4540,Z532,Z532⟩,⟨(R u65 Z1694 65),Z5310,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2660,(R (R Z6626 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3596,Z7700,Z3596,Z3596⟩⟩,⟨⟨(R u96 Z803 96),Z4718,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1945,(R Z5689 u102 102),Z1945,Z1945⟩,⟨(R u53 Z2758 53),(R Z6886 u10 10),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4136 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1143,(R Z5048 u15 15),Z1143,Z1143⟩,⟨Z2212,Z5859,Z2212,Z2212⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7144 u10 10) u64 64) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z317,Z4395,Z317,Z317⟩,⟨Z1474,(R Z5188 u86 86),Z1474,Z1474⟩,⟨Z2459,(R Z6254 u30 30),Z2459,Z2459⟩,⟨Z3351,(R (R Z7500 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z583 68),Z4611,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1789,Z5538,Z1789,Z1789⟩,⟨Z2694,(R (R Z6697 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3684,(R (R (R Z7758 u30 30) u64 64) u128 128),Z3684,Z3684⟩⟩,⟨⟨Z887,(R (R Z4914 u15 15) u86 86),Z887,Z887⟩,⟨Z2001,(R Z5707 u102 102),Z2001,Z2001⟩,⟨(R u53 Z2818 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3863⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4168 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1179,(R Z5069 u86 86),Z1179,Z1179⟩,⟨(R u42 Z2244 42),Z5966,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3088,Z7179,Z3088,Z3088⟩⟩,⟨⟨(R u4 Z351 4),Z4416,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1568,(R Z5249 u102 102),Z1568,Z1568⟩,⟨(R (R Z2504 u111 111) u128 128),Z6358,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3458,(R Z7578 u30 30),Z3458,Z3458⟩⟩,⟨⟨(R Z646 u78 78),Z4665,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u4 Z1827 4),Z5571,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2715,Z6750,Z2715,Z2715⟩,⟨Z3725,(R (R Z7793 u64 64) u128 128),Z3725,Z3725⟩⟩,⟨⟨(R Z967 u91 91),(R Z4935 u15 15),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2033,Z5743,Z2033,Z2033⟩,⟨Z2865,(R Z7059 u10 10),Z2865,Z2865⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4198,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1279 121),(R (R Z5134 u86 86) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2291 u106 106),Z6074,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R Z7289 u64 64) u128 128),(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4502 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1637 96),Z5284,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2602,(R (R Z6490 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3548,Z7638,Z3548,Z3548⟩⟩,⟨⟨Z745,Z4694,Z745,Z745⟩,⟨(R u68 Z1863 68),(R Z5656 u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2737 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3783,(R (R Z7836 u64 64) u128 128),Z3783,Z3783⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4997 u15 15) u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2078 u102 102),Z5802,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z2909 u128 128),(R Z7091 u10 10),(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R (R Z4073 u15 15) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4109 u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,(R Z5036 u15 15),Z1082,Z1082⟩,⟨(R (R u42 (R Z2160 u10 10) 42) u58 58),Z5844,(R (R u42 (R Z2160 u10 10) 42) u58 58),(R (R u42 (R Z2160 u10 10) 42) u58 58)⟩,⟨(R u121 Z2977 121),(R (R Z7129 u10 10) u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z243 14),Z4250,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u27 (R u26 Z1398 26) 27),(R Z5176 u86 86),(R u27 (R u26 Z1398 26) 27),(R u27 (R u26 Z1398 26) 27)⟩,⟨(R u14 Z2368 14),Z6174,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7453,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z544 u91 91),Z4546,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1712,(R Z5523 u102 102),Z1712,Z1712⟩,⟨Z2665,(R (R Z6650 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3639,(R (R Z7729 u64 64) u128 128),Z3639,Z3639⟩⟩,⟨⟨(R u65 Z840 65),Z4724,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1949,(R Z5693 u102 102),Z1949,Z1949⟩,⟨(R u53 Z2762 53),(R (R (R Z6900 u10 10) u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4144 u86 86) u102 102),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1155,(R Z5052 u15 15),Z1155,Z1155⟩,⟨Z2219,Z5864,Z2219,Z2219⟩,⟨(R u121 Z3036 121),(R (R Z7155 u10 10) u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z329,Z4399,Z329,Z329⟩,⟨Z1485,(R Z5192 u86 86),Z1485,Z1485⟩,⟨Z2467,Z6306,Z2467,Z2467⟩,⟨Z3357,(R Z7522 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z590 68),Z4616,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1802,Z5552,Z1802,Z1802⟩,⟨Z2699,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2699,Z2699⟩,⟨Z3692,(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),Z3692,Z3692⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4918 u15 15) u86 86),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2010,Z5722,Z2010,Z2010⟩,⟨(R u53 Z2822 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4172 u86 86),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1186,(R Z5104 u86 86),Z1186,Z1186⟩,⟨(R u42 Z2254 42),Z5994,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3098,(R Z7205 u30 30),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z365 68),(R Z4470 u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1583 96),(R Z5256 u102 102),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6394,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3495,(R Z7589 u30 30),Z3495,Z3495⟩⟩,⟨⟨(R u14 Z667 14),Z4673,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u4 Z1834 4),Z5576,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3754,(R Z7800 u111 111),Z3754,Z3754⟩⟩,⟨⟨(R u4 Z973 4),(R Z4970 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2046,Z5747,Z2046,Z2046⟩,⟨Z2882,(R Z7071 u10 10),Z2882,Z2882⟩,Z3930⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4217,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R (R u26 (R Z1310 u25 25) 26) u30 30) u58 58),(R Z5141 u86 86),(R (R (R u26 (R Z1310 u25 25) 26) u30 30) u58 58),(R (R (R u26 (R Z1310 u25 25) 26) u30 30) u58 58)⟩,⟨(R u109 Z2328 109),(R (R Z6098 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R Z7342 u64 64) u128 128),(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4508 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1644 96),Z5295,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2610,(R (R Z6529 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3566,(R (R (R Z7651 u30 30) u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨(R Z754 u111 111),Z4701,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u117 Z1909 117),(R Z5660 u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2742 117),Z6852,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3789,(R (R Z7842 u64 64) u128 128),Z3789,Z3789⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z5001 u15 15) u102 102),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2082 u102 102),Z5806,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2921 57),(R (R Z7097 u10 10) u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4079 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4116 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1100 u30 30),(R Z5040 u15 15),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2191,Z5848,Z2191,Z2191⟩,⟨(R u57 Z3001 57),(R (R (R (R Z7136 u10 10) u30 30) u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R Z279 u78 78) u86 86) u102 102),(R Z4376 u102 102),(R (R (R Z279 u78 78) u86 86) u102 102),(R (R (R Z279 u78 78) u86 86) u102 102)⟩,⟨(R u96 Z1438 96),(R Z5180 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2407,(R Z6194 u30 30),Z2407,Z2407⟩,⟨Z3317,(R (R Z7478 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z554 4),Z4596,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1762 u106 106),(R Z5528 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2671,(R (R Z6669 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3651,(R Z7736 u30 30),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z851 65),Z4729,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1983,(R Z5697 u102 102),Z1983,Z1983⟩,⟨(R u117 Z2784 117),Z6946,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4154 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1161,(R Z5056 u15 15),Z1161,Z1161⟩,⟨(R Z2236 u111 111),Z5869,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3072,(R (R Z7164 u10 10) u111 111),Z3072,Z3072⟩⟩,⟨⟨Z334,Z4403,Z334,Z334⟩,⟨(R Z1497 u125 125),Z5228,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2477 u64 64),Z6330,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3385,(R (R Z7538 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u14 Z607 14),Z4650,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1813,Z5556,Z1813,Z1813⟩,⟨Z2704,(R Z6737 u10 10),Z2704,Z2704⟩,⟨Z3712,Z7774,Z3712,Z3712⟩⟩,⟨⟨(R u27 Z926 27),(R (R Z4925 u15 15) u102 102),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R Z2025 u111 111),Z5733,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2836 117),(R Z7040 u10 10),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4178 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1213 96),(R Z5110 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2274,(R Z6018 u111 111),Z2274,Z2274⟩,⟨Z3102,(R Z7238 u30 30),Z3102,Z3102⟩⟩,⟨⟨(R u68 Z372 68),(R Z4488 u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1593,Z5266,Z1593,Z1593⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6422,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3531,Z7603,Z3531,Z3531⟩⟩,⟨⟨(R (R u14 (R Z678 u10 10) 14) u30 30),Z4681,(R (R u14 (R Z678 u10 10) 14) u30 30),(R (R u14 (R Z678 u10 10) 14) u30 30)⟩,⟨(R u68 Z1848 68),Z5580,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),(R Z6796 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3760,(R (R Z7814 u64 64) u128 128),Z3760,Z3760⟩⟩,⟨⟨(R u4 Z986 4),(R Z4975 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2061,Z5751,Z2061,Z2061⟩,⟨Z2892,(R Z7076 u10 10),Z2892,Z2892⟩,Z3966⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4228,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R (R (R u26 (R Z1314 u10 10) 26) u30 30) u58 58),(R Z5147 u86 86),(R (R (R u26 (R Z1314 u10 10) 26) u30 30) u58 58),(R (R (R u26 (R Z1314 u10 10) 26) u30 30) u58 58)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z6119 u10 10),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7391 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4517,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5300,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2634,(R (R (R Z6565 u30 30) u64 64) u128 128),Z2634,Z2634⟩,⟨Z3574,(R (R Z7681 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨Z758,Z4706,Z758,Z758⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5674 u102 102),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2748 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3803,(R (R (R Z7850 u64 64) u111 111) u128 128),Z3803,Z3803⟩⟩,⟨⟨(R u53 Z1027 53),(R Z5007 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5810,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z2932 121),(R (R (R Z7106 u10 10) u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4093 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4122 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1132,(R Z5044 u15 15),Z1132,Z1132⟩,⟨Z2200,Z5852,Z2200,Z2200⟩,⟨(R u57 Z3011 57),(R Z7140 u10 10),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z303 u15 15),Z4385,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R (R Z1469 u25 25) u30 30),(R Z5184 u86 86),(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨Z2454,Z6218,Z2454,Z2454⟩,⟨Z3335,(R (R Z7488 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u68 Z574 68),Z4605,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1773,Z5533,Z1773,Z1773⟩,⟨Z2681,Z6682,Z2681,Z2681⟩,⟨Z3675,(R (R (R Z7747 u30 30) u64 64) u128 128),Z3675,Z3675⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z4907 u15 15) u86 86),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1990,(R Z5701 u102 102),Z1990,Z1990⟩,⟨(R u53 Z2808 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4164 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1172,(R Z5064 u86 86),Z1172,Z1172⟩,⟨(R Z2240 u111 111),Z5954,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3076 u58 58),(R (R (R Z7169 u10 10) u64 64) u128 128),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u4 Z341 4),Z4410,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),Z5232,(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2498,(R (R Z6345 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3430,(R (R Z7556 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R u109 Z640 109),Z4658,(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1817,Z5567,Z1817,Z1817⟩,⟨Z2709,(R Z6743 u10 10),Z2709,Z2709⟩,⟨Z3718,(R Z7784 u111 111),Z3718,Z3718⟩⟩,⟨⟨Z947,(R Z4931 u15 15),Z947,Z947⟩,⟨(R Z2029 u111 111),Z5738,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2846 117),(R (R Z7050 u10 10) u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4184 u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1218,(R (R Z5127 u86 86) u102 102),Z1218,Z1218⟩,⟨Z2285,Z6042,Z2285,Z2285⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7256 u30 30) u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4494 u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1605 u91 91),Z5280,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2582 u58 58),(R (R Z6446 u64 64) u128 128),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3539,(R (R Z7622 u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨Z737,Z4689,Z737,Z737⟩,⟨(R u68 Z1857 68),Z5584,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),(R Z6808 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3776,(R Z7824 u111 111),Z3776,Z3776⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4991 u15 15) u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2066,Z5798,Z2066,Z2066⟩,⟨Z2901,(R Z7082 u10 10),Z2901,Z2901⟩,(R Z4054 u15 15)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4238,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u27 Z1349 27),(R Z5161 u86 86),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R u42 Z2359 42),(R (R Z6130 u10 10) u30 30),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3211,(R (R Z7410 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z493,Z4530,Z493,Z493⟩,⟨(R u1 Z1663 1),Z5306,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,Z6594,Z2646,Z2646⟩,⟨Z3591,(R Z7689 u30 30),Z3591,Z3591⟩⟩,⟨⟨Z791,Z4713,Z791,Z791⟩,⟨Z1935,(R Z5678 u102 102),Z1935,Z1935⟩,⟨(R u53 Z2754 53),(R Z6878 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3823⟩,⟨⟨(R u53 Z1043 53),(R Z5011 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5814,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2937 121),(R (R (R Z7117 u10 10) u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4098 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4105 u15 15),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1067 117),(R Z5026 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u42 Z2147 42),Z5840,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7125 u10 10) u111 111),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u65 Z218 65),Z4247,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1394,(R Z5173 u86 86),Z1394,Z1394⟩,⟨(R u42 Z2365 42),(R (R Z6157 u10 10) u111 111),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R Z3235 u64 64),(R (R Z7443 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z540 u91 91),Z4542,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u65 Z1698 65),Z5311,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,Z6634,Z2661,Z2661⟩,⟨Z3613,(R (R Z7704 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨(R u96 Z804 96),Z4720,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1946,(R Z5690 u102 102),Z1946,Z1946⟩,⟨(R u53 Z2759 53),(R Z6888 u10 10),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3830⟩⟩,⟨⟨⟨Z35,(R (R Z4141 u86 86) u102 102),Z35,Z35⟩,⟨Z1146,(R Z5049 u15 15),Z1146,Z1146⟩,⟨Z2213,Z5861,Z2213,Z2213⟩,⟨(R u121 Z3026 121),(R Z7145 u10 10),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z321,Z4396,Z321,Z321⟩,⟨Z1476,(R Z5189 u86 86),Z1476,Z1476⟩,⟨Z2461,Z6294,Z2461,Z2461⟩,⟨Z3352,(R Z7512 u30 30),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z586 68),Z4612,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1796,Z5539,Z1796,Z1796⟩,⟨Z2696,(R (R Z6698 u64 64) u128 128),Z2696,Z2696⟩,⟨Z3686,(R (R (R Z7762 u30 30) u64 64) u128 128),Z3686,Z3686⟩⟩,⟨⟨Z894,(R (R Z4915 u15 15) u86 86),Z894,Z894⟩,⟨Z2004,Z5718,Z2004,Z2004⟩,⟨(R u53 Z2819 53),Z7009,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3864⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4169 u86 86),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1180,(R Z5071 u86 86),Z1180,Z1180⟩,⟨(R u42 Z2245 42),Z5974,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3092,Z7189,Z3092,Z3092⟩⟩,⟨⟨(R u4 Z352 4),Z4418,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u27 Z1571 27),(R Z5251 u102 102),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z6362 u30 30),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3469,Z7579,Z3469,Z3469⟩⟩,⟨⟨(R u14 Z654 14),Z4666,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u4 Z1828 4),Z5572,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2716,Z6751,Z2716,Z2716⟩,⟨Z3727,(R (R (R Z7795 u64 64) u111 111) u128 128),Z3727,Z3727⟩⟩,⟨⟨(R Z968 u91 91),(R Z4936 u15 15),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2034,Z5744,Z2034,Z2034⟩,⟨Z2878,(R Z7063 u10 10),Z2878,Z2878⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4200,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1280 121),(R (R Z5135 u86 86) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2292 u106 106),Z6077,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R (R Z3181 u30 30) u58 58) u64 64),(R (R (R Z7291 u64 64) u111 111) u128 128),(R (R (R Z3181 u30 30) u58 58) u64 64),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4504 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1638 96),Z5292,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2607,(R Z6494 u30 30),Z2607,Z2607⟩,⟨Z3550,(R (R Z7642 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨Z748,Z4696,Z748,Z748⟩,⟨(R u68 Z1864 68),(R Z5657 u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2738 117),(R Z6839 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3784,(R Z7837 u111 111),Z3784,Z3784⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z4998 u15 15) u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2079 u102 102),Z5803,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R Z2910 u128 128),(R (R (R Z7094 u10 10) u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩,(R (R Z4074 u15 15) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4110 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,(R Z5037 u15 15),Z1088,Z1088⟩,⟨(R (R u42 (R Z2161 u10 10) 42) u58 58),Z5845,(R (R u42 (R Z2161 u10 10) 42) u58 58),(R (R u42 (R Z2161 u10 10) 42) u58 58)⟩,⟨(R (R Z2998 u90 90) u106 106),(R (R Z7131 u10 10) u30 30),(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R u14 Z248 14),Z4252,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u27 Z1403 27),(R Z5177 u86 86),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u109 Z2377 109),Z6178,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R Z7460 u64 64) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z545 u91 91),Z4548,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u42 Z1729 42),(R Z5525 u102 102),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2666,Z6654,Z2666,Z2666⟩,⟨Z3642,(R (R (R Z7731 u64 64) u111 111) u128 128),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z843 65),Z4725,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1950,(R Z5694 u102 102),Z1950,Z1950⟩,⟨(R u53 Z2763 53),Z6910,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4145 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1156,(R Z5053 u15 15),Z1156,Z1156⟩,⟨Z2223,Z5865,Z2223,Z2223⟩,⟨(R u121 Z3037 121),(R (R (R Z7157 u10 10) u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z330,Z4400,Z330,Z330⟩,⟨Z1487,(R Z5223 u102 102),Z1487,Z1487⟩,⟨Z2469,Z6318,Z2469,Z2469⟩,⟨Z3359,(R (R (R Z7530 u30 30) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z592 68),Z4617,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1803,Z5553,Z1803,Z1803⟩,⟨Z2700,(R (R Z6710 u64 64) u128 128),Z2700,Z2700⟩,⟨Z3707,(R (R (R Z7768 u30 30) u64 64) u128 128),Z3707,Z3707⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z4919 u15 15) u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2016,Z5723,Z2016,Z2016⟩,⟨(R u117 Z2833 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4173 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1203 u32 32),(R Z5106 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u42 Z2255 42),Z5999,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R Z3099 u128 128),(R Z7217 u30 30),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4477 u102 102),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1587 96),(R Z5257 u102 102),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6398 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3517,(R Z7590 u30 30),Z3517,Z3517⟩⟩,⟨⟨(R (R u14 (R Z675 u10 10) 14) u30 30),Z4674,(R (R u14 (R Z675 u10 10) 14) u30 30),(R (R u14 (R Z675 u10 10) 14) u30 30)⟩,⟨(R u4 Z1836 4),Z5577,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),Z6781,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3756,(R (R Z7802 u64 64) u128 128),Z3756,Z3756⟩⟩,⟨⟨(R u4 Z980 4),(R Z4972 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2052,Z5748,Z2052,Z2052⟩,⟨(R Z2883 u64 64),(R (R Z7072 u10 10) u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3938⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4218,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R (R u26 (R (R Z1311 u10 10) u25 25) 26) u30 30) u58 58),(R Z5142 u86 86),(R (R (R u26 (R (R Z1311 u10 10) u25 25) 26) u30 30) u58 58),(R (R (R u26 (R (R Z1311 u10 10) u25 25) 26) u30 30) u58 58)⟩,⟨(R u109 Z2330 109),(R Z6101 u10 10),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3203,(R (R (R Z7361 u30 30) u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z428 65),(R Z4509 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1646 96),Z5296,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2611,(R (R Z6530 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3568,Z7652,Z3568,Z3568⟩⟩,⟨⟨(R Z755 u111 111),Z4702,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5661 u102 102),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2744 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3792,(R Z7843 u111 111),Z3792,Z3792⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5003 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2083,Z5807,Z2083,Z2083⟩,⟨(R u57 Z2926 57),(R Z7098 u10 10),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4080 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4117 u15 15),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1101 u30 30),(R Z5041 u15 15),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2194,Z5849,Z2194,Z2194⟩,⟨(R u57 Z3002 57),(R Z7137 u10 10),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),Z4377,(R (R (R Z280 u78 78) u86 86) u102 102),(R (R (R Z280 u78 78) u86 86) u102 102)⟩,⟨(R u96 Z1439 96),(R Z5181 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2409,Z6206,Z2409,Z2409⟩,⟨Z3325,(R (R Z7482 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u4 Z563 4),Z4597,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5529 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2672,(R (R Z6670 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3671,(R (R Z7738 u30 30) u111 111),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z854 65),Z4730,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1984,(R Z5698 u102 102),Z1984,Z1984⟩,⟨(R (R Z2805 u86 86) u102 102),Z6953,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4155 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1163,(R Z5059 u86 86),Z1163,Z1163⟩,⟨(R Z2237 u111 111),Z5870,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R (R Z7166 u10 10) u64 64) u128 128),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4404,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1498 u125 125),Z5229,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2491,Z6334,Z2491,Z2491⟩,⟨Z3388,Z7540,Z3388,Z3388⟩⟩,⟨⟨Z637,Z4652,Z637,Z637⟩,⟨Z1814,Z5557,Z1814,Z1814⟩,⟨Z2705,(R (R Z6738 u10 10) u30 30),Z2705,Z2705⟩,⟨Z3713,(R (R Z7775 u64 64) u128 128),Z3713,Z3713⟩⟩,⟨⟨(R u27 Z932 27),(R Z4926 u15 15),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨Z2026,Z5734,Z2026,Z2026⟩,⟨(R u117 Z2843 117),(R Z7042 u10 10),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4180 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1215,(R Z5111 u86 86),Z1215,Z1215⟩,⟨Z2275,Z6022,Z2275,Z2275⟩,⟨(R Z3103 u128 128),(R (R Z7247 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4489 u102 102),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1594,Z5267,Z1594,Z1594⟩,⟨Z2560,Z6425,Z2560,Z2560⟩,⟨Z3533,(R (R Z7604 u64 64) u128 128),Z3533,Z3533⟩⟩,⟨⟨Z732,Z4682,Z732,Z732⟩,⟨(R u68 Z1851 68),Z5581,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2726 53),Z6798,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3762,(R (R (R Z7816 u64 64) u111 111) u128 128),Z3762,Z3762⟩⟩,⟨⟨(R u4 Z987 4),(R Z4976 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2062,Z5752,Z2062,Z2062⟩,⟨Z2895,(R Z7077 u10 10),Z2895,Z2895⟩,Z3970⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4230,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u27 Z1346 27),(R Z5158 u86 86),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6121 u10 10),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7394 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4520,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5302,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2635,(R (R (R Z6566 u30 30) u64 64) u128 128),Z2635,Z2635⟩,⟨Z3575,(R (R Z7684 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨(R u14 Z773 14),Z4708,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1929,(R Z5675 u102 102),Z1929,Z1929⟩,⟨(R u117 Z2751 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3806,(R (R Z7851 u64 64) u128 128),Z3806,Z3806⟩⟩,⟨⟨(R u53 Z1032 53),(R Z5008 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5811,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2933 121),(R (R Z7108 u10 10) u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4095 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4124 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,(R Z5045 u15 15),Z1134,Z1134⟩,⟨Z2204,Z5853,Z2204,Z2204⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7141 u10 10),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z304,Z4388,Z304,Z304⟩,⟨(R (R Z1470 u25 25) u30 30),(R Z5185 u86 86),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨Z2455,(R Z6222 u111 111),Z2455,Z2455⟩,⟨Z3337,(R Z7491 u30 30),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z577 68),Z4606,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1782,Z5535,Z1782,Z1782⟩,⟨Z2690,(R (R Z6685 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3677,(R (R Z7751 u30 30) u111 111),Z3677,Z3677⟩⟩,⟨⟨Z877,(R (R (R Z4909 u15 15) u86 86) u102 102),Z877,Z877⟩,⟨Z1995,(R Z5702 u102 102),Z1995,Z1995⟩,⟨(R u53 Z2809 53),(R (R Z6998 u30 30) u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4165 u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1176,(R Z5066 u86 86),Z1176,Z1176⟩,⟨(R Z2241 u111 111),(R Z5957 u10 10),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3078 u58 58) u64 64),(R (R (R (R Z7171 u10 10) u64 64) u111 111) u128 128),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z345 4),Z4412,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1553,Z5233,Z1553,Z1553⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z6346 u64 64) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3454,(R (R Z7560 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨(R u109 Z641 109),Z4660,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1818,Z5568,Z1818,Z1818⟩,⟨Z2710,(R Z6744 u10 10),Z2710,Z2710⟩,⟨Z3719,(R (R Z7786 u64 64) u128 128),Z3719,Z3719⟩⟩,⟨⟨Z956,(R Z4932 u15 15),Z956,Z956⟩,⟨Z2030,Z5739,Z2030,Z2030⟩,⟨(R u117 Z2847 117),(R (R (R Z7052 u10 10) u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4185 u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1226 96),(R (R Z5129 u86 86) u102 102),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2287,Z6046,Z2287,Z2287⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7264 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z384,(R Z4497 u102 102),Z384,Z384⟩,⟨(R u96 Z1633 96),Z5281,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2585 u58 58),(R Z6454 u30 30),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3540,(R (R Z7626 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z739,Z4690,Z739,Z739⟩,⟨(R u68 Z1859 68),Z5585,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),Z6809,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3778,(R (R Z7829 u64 64) u128 128),Z3778,Z3778⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4993 u15 15) u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2073,Z5799,Z2073,Z2073⟩,⟨Z2904,(R (R Z7085 u10 10) u30 30),Z2904,Z2904⟩,(R Z4056 u15 15)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4242,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u27 Z1358 27),(R Z5162 u86 86),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u42 Z2360 42),(R (R Z6131 u10 10) u30 30),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3231,Z7414,Z3231,Z3231⟩⟩,⟨⟨(R Z515 u15 15),Z4533,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u1 Z1666 1),Z5307,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2647,(R (R Z6597 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3593,(R (R Z7694 u30 30) u111 111),Z3593,Z3593⟩⟩,⟨⟨(R u96 Z792 96),Z4714,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1937,(R Z5679 u102 102),Z1937,Z1937⟩,⟨(R u53 Z2755 53),(R (R Z6880 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3826⟩,⟨⟨Z1044,(R Z5022 u15 15),Z1044,Z1044⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5815,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2938 121),(R (R Z7118 u10 10) u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4100 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4106 u15 15),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1069 117),(R Z5027 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R u42 Z2157 42) u58 58),Z5842,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R u121 Z2973 121),(R (R (R Z7127 u10 10) u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4248,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u27 (R u26 Z1396 26) 27),(R Z5174 u86 86),(R u27 (R u26 Z1396 26) 27),(R u27 (R u26 Z1396 26) 27)⟩,⟨(R u42 (R u14 Z2366 14) 42),(R (R (R Z6165 u10 10) u64 64) u128 128),(R u42 (R u14 Z2366 14) 42),(R u42 (R u14 Z2366 14) 42)⟩,⟨Z3237,(R Z7444 u30 30),Z3237,Z3237⟩⟩,⟨⟨Z541,Z4544,Z541,Z541⟩,⟨(R u65 Z1700 65),Z5312,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2662,(R Z6642 u111 111),Z2662,Z2662⟩,⟨Z3620,(R (R Z7722 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R Z806 u78 78),Z4721,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1947,(R Z5691 u102 102),Z1947,Z1947⟩,⟨(R u53 Z2760 53),(R Z6892 u10 10),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3831⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4142 u86 86) u102 102),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1151,(R Z5050 u15 15),Z1151,Z1151⟩,⟨Z2215,Z5862,Z2215,Z2215⟩,⟨(R u121 Z3027 121),(R Z7148 u10 10),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z327,Z4397,Z327,Z327⟩,⟨Z1479,(R Z5190 u86 86),Z1479,Z1479⟩,⟨Z2463,Z6298,Z2463,Z2463⟩,⟨Z3353,Z7513,Z3353,Z3353⟩⟩,⟨⟨(R u68 Z587 68),Z4613,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1797,Z5540,Z1797,Z1797⟩,⟨Z2697,(R Z6702 u111 111),Z2697,Z2697⟩,⟨Z3690,(R (R (R Z7765 u30 30) u64 64) u128 128),Z3690,Z3690⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z4916 u15 15) u86 86),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2007,Z5720,Z2007,Z2007⟩,⟨(R u53 Z2820 53),Z7010,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4170 u86 86),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1181,(R Z5072 u86 86),Z1181,Z1181⟩,⟨(R u42 Z2246 42),Z5978,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3093,Z7193,Z3093,Z3093⟩⟩,⟨⟨(R u4 Z353 4),Z4420,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1581 96),(R Z5252 u102 102),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2506 u128 128),Z6366,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3471,(R (R Z7587 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u14 Z656 14),Z4670,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u4 Z1831 4),Z5573,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2717,Z6755,Z2717,Z2717⟩,⟨Z3729,(R (R Z7796 u64 64) u128 128),Z3729,Z3729⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4967 u15 15) u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2038,Z5745,Z2038,Z2038⟩,⟨(R Z2880 u64 64),(R (R Z7065 u10 10) u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z3903 u86 86)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4206 u102 102),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5136 u86 86) u102 102),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2293,Z6078,Z2293,Z2293⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7306 u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4505 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1640 96),Z5293,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2608,Z6498,Z2608,Z2608⟩,⟨Z3563,(R Z7643 u30 30),Z3563,Z3563⟩⟩,⟨⟨Z752,Z4697,Z752,Z752⟩,⟨Z1871,(R Z5658 u102 102),Z1871,Z1871⟩,⟨(R u117 Z2740 117),(R (R Z6845 u30 30) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3786,(R (R Z7839 u64 64) u128 128),Z3786,Z3786⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z4999 u15 15) u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2080 u102 102),Z5804,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z2911 u128 128),(R Z7095 u10 10),(R Z2911 u128 128),(R Z2911 u128 128)⟩,(R (R Z4076 u15 15) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4112 u15 15),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1098 u30 30),(R Z5038 u15 15),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R u42 (R Z2162 u10 10) 42) u58 58),Z5846,(R (R u42 (R Z2162 u10 10) 42) u58 58),(R (R u42 (R Z2162 u10 10) 42) u58 58)⟩,⟨Z2999,(R (R Z7133 u10 10) u30 30),Z2999,Z2999⟩⟩,⟨⟨Z251,(R Z4373 u102 102),Z251,Z251⟩,⟨(R u27 Z1404 27),(R Z5178 u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),Z6182,(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z7467 u64 64) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z546,Z4549,Z546,Z546⟩,⟨Z1735,(R Z5526 u102 102),Z1735,Z1735⟩,⟨Z2667,(R Z6661 u111 111),Z2667,Z2667⟩,⟨Z3645,(R Z7733 u30 30),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z845 65),Z4726,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,(R Z5695 u102 102),Z1977,Z1977⟩,⟨(R u117 Z2780 117),Z6940,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4147 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1158,(R Z5054 u15 15),Z1158,Z1158⟩,⟨Z2224,Z5867,Z2224,Z2224⟩,⟨(R u121 Z3039 121),(R (R Z7160 u10 10) u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z332,Z4401,Z332,Z332⟩,⟨(R Z1495 u125 125),Z5224,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2472,Z6322,Z2472,Z2472⟩,⟨Z3373,Z7531,Z3373,Z3373⟩⟩,⟨⟨Z595,Z4618,Z595,Z595⟩,⟨Z1805,Z5554,Z1805,Z1805⟩,⟨Z2701,Z6716,Z2701,Z2701⟩,⟨Z3708,Z7771,Z3708,Z3708⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R (R Z4920 u15 15) u86 86),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z2022,Z5724,Z2022,Z2022⟩,⟨(R u117 Z2834 117),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4174 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1207 u32 32),(R Z5108 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2267,Z6002,Z2267,Z2267⟩,⟨(R Z3100 u128 128),(R (R Z7226 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4485 u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1588 96),Z5261,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6406,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3527,(R (R (R Z7596 u30 30) u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4677,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u4 Z1837 4),Z5578,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2723 53),Z6787,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3758,(R Z7805 u111 111),Z3758,Z3758⟩⟩,⟨⟨(R u4 Z982 4),(R Z4973 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2053,Z5749,Z2053,Z2053⟩,⟨(R Z2885 u64 64),(R Z7073 u10 10),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3950⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4219,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R u26 (R (R Z1312 u10 10) u25 25) 26) u58 58),(R Z5144 u86 86),(R (R u26 (R (R Z1312 u10 10) u25 25) 26) u58 58),(R (R u26 (R (R Z1312 u10 10) u25 25) 26) u58 58)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z6109 u10 10),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3204,(R (R Z7382 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u65 Z430 65),(R Z4510 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1649 96),Z5297,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2613,(R Z6534 u30 30),Z2613,Z2613⟩,⟨Z3569,(R (R Z7659 u64 64) u128 128),Z3569,Z3569⟩⟩,⟨⟨(R Z756 u111 111),Z4704,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u117 Z1913 117),(R Z5662 u102 102),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),Z6856,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3799,(R (R Z7845 u64 64) u128 128),Z3799,Z3799⟩⟩,⟨⟨Z1018,(R Z5005 u15 15),Z1018,Z1018⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5808,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u58 58),(R Z7099 u10 10),(R (R u57 (R Z2929 u25 25) 57) u58 58),(R (R u57 (R Z2929 u25 25) 57) u58 58)⟩,(R Z4085 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4118 u15 15),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,(R Z5042 u15 15),Z1129,Z1129⟩,⟨Z2196,Z5850,Z2196,Z2196⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7138 u10 10),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z281,Z4378,Z281,Z281⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5182 u86 86),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2418,Z6210,Z2418,Z2418⟩,⟨Z3331,(R (R Z7485 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z564 4),Z4600,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5530 u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2677,Z6674,Z2677,Z2677⟩,⟨Z3672,(R Z7739 u30 30),Z3672,Z3672⟩⟩,⟨⟨Z859,Z4732,Z859,Z859⟩,⟨Z1986,(R Z5699 u102 102),Z1986,Z1986⟩,⟨Z2806,Z6965,Z2806,Z2806⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4161 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1165,(R (R Z5061 u86 86) u102 102),Z1165,Z1165⟩,⟨(R Z2238 u111 111),Z5871,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R Z7167 u10 10) u111 111),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z4406,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1499 u125 125),Z5230,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2493,(R Z6338 u111 111),Z2493,Z2493⟩,⟨Z3390,Z7542,Z3390,Z3390⟩⟩,⟨⟨(R u109 Z638 109),Z4653,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1815,Z5558,Z1815,Z1815⟩,⟨Z2706,(R Z6739 u10 10),Z2706,Z2706⟩,⟨Z3715,(R Z7779 u111 111),Z3715,Z3715⟩⟩,⟨⟨(R u27 Z935 27),(R Z4928 u15 15),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z2027 u111 111),Z5736,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2844 117),(R Z7044 u10 10),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4181 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1216 96),(R Z5113 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2276,(R (R Z6025 u64 64) u128 128),Z2276,Z2276⟩,⟨(R Z3104 u128 128),(R Z7248 u30 30),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4490 u102 102),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1595,Z5278,Z1595,Z1595⟩,⟨Z2576,Z6430,Z2576,Z2576⟩,⟨Z3534,Z7614,Z3534,Z3534⟩⟩,⟨⟨Z733,Z4685,Z733,Z733⟩,⟨(R u68 Z1853 68),Z5582,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),Z6800,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3763,(R (R Z7817 u64 64) u128 128),Z3763,Z3763⟩⟩,⟨⟨(R u4 Z989 4),(R Z4977 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2064,Z5796,Z2064,Z2064⟩,⟨Z2897,(R (R Z7079 u10 10) u111 111),Z2897,Z2897⟩,(R (R Z4050 u15 15) u86 86)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4233,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u27 Z1347 27),(R Z5159 u86 86),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R Z6122 u10 10),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R (R Z7396 u64 64) u111 111) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4528,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5303,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2636,Z6581,Z2636,Z2636⟩,⟨Z3577,(R (R (R Z7686 u64 64) u111 111) u128 128),Z3577,Z3577⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4710,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1931,(R Z5676 u102 102),Z1931,Z1931⟩,⟨(R (R u117 Z2752 117) u125 125),Z6874,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3808,(R (R (R Z7852 u64 64) u111 111) u128 128),Z3808,Z3808⟩⟩,⟨⟨(R u53 Z1038 53),(R Z5009 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2123 121),Z5812,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),(R Z7109 u10 10),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4096 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4133 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1135,(R Z5046 u15 15),Z1135,Z1135⟩,⟨Z2207,Z5855,Z2207,Z2207⟩,⟨(R u57 Z3013 57),(R (R Z7142 u10 10) u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z315,Z4393,Z315,Z315⟩,⟨(R (R Z1472 u25 25) u30 30),(R Z5186 u86 86),(R (R Z1472 u25 25) u30 30),(R (R Z1472 u25 25) u30 30)⟩,⟨Z2456,(R (R Z6230 u64 64) u128 128),Z2456,Z2456⟩,⟨Z3339,Z7492,Z3339,Z3339⟩⟩,⟨⟨(R u68 Z580 68),Z4608,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1787,Z5536,Z1787,Z1787⟩,⟨Z2692,(R (R Z6686 u64 64) u128 128),Z2692,Z2692⟩,⟨Z3682,(R (R (R Z7753 u30 30) u64 64) u128 128),Z3682,Z3682⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z4910 u15 15) u86 86),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1998,(R Z5704 u102 102),Z1998,Z1998⟩,⟨(R u53 Z2810 53),(R (R (R Z7000 u30 30) u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4166 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1177,(R Z5067 u86 86),Z1177,Z1177⟩,⟨Z2242,(R Z5958 u10 10),Z2242,Z2242⟩,⟨Z3086,(R (R (R Z7172 u10 10) u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z346 4),Z4413,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u27 Z1564 27),Z5234,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2502 u111 111),Z6350,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3455,(R (R Z7563 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R u109 Z644 109),Z4662,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u4 Z1822 4),Z5569,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2713,(R (R Z6745 u10 10) u111 111),Z2713,Z2713⟩,⟨Z3721,Z7789,Z3721,Z3721⟩⟩,⟨⟨(R Z964 u91 91),(R Z4933 u15 15),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2031,Z5741,Z2031,Z2031⟩,⟨(R u117 Z2848 117),(R Z7057 u10 10),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4186 u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1228 96),(R (R Z5131 u86 86) u102 102),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2289 u106 106),Z6054,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3158,(R (R Z7271 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u1 Z398 1),(R Z4498 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1634 96),Z5282,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2597,Z6470,Z2597,Z2597⟩,⟨Z3543,(R (R Z7629 u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨Z742,Z4692,Z742,Z742⟩,⟨(R u68 Z1860 68),Z5586,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),Z6823,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3780,(R (R (R Z7831 u64 64) u111 111) u128 128),Z3780,Z3780⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4995 u15 15) u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2076,Z5800,Z2076,Z2076⟩,⟨(R Z2906 u128 128),(R Z7086 u10 10),(R Z2906 u128 128),(R Z2906 u128 128)⟩,(R Z4066 u15 15)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4244,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u27 (R Z1363 u25 25) 27),(R Z5163 u86 86),(R u27 (R Z1363 u25 25) 27),(R u27 (R Z1363 u25 25) 27)⟩,⟨(R u42 (R u14 Z2361 14) 42),(R Z6133 u10 10),(R u42 (R u14 Z2361 14) 42),(R u42 (R u14 Z2361 14) 42)⟩,⟨(R Z3232 u64 64),(R (R Z7422 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z523,Z4534,Z523,Z523⟩,⟨(R u65 Z1689 65),Z5308,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,(R (R Z6598 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3594,(R (R (R Z7696 u30 30) u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨Z793,Z4716,Z793,Z793⟩,⟨Z1939,(R Z5687 u102 102),Z1939,Z1939⟩,⟨(R u53 Z2756 53),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3827⟩,⟨⟨(R u117 Z1062 117),(R Z5023 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u42 Z2137 42),Z5816,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u121 Z2942 121),(R Z7119 u10 10),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4101 u15 15)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33971 ok33971)
