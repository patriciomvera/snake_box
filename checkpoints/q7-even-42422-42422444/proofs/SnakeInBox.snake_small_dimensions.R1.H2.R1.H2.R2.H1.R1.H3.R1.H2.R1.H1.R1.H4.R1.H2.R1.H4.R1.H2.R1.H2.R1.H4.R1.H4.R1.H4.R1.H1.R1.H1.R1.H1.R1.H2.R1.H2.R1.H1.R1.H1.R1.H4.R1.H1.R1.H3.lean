import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s18477 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14227767348) (lf 57349) (lf 57349)) (node (lf 4362592303) (lf 666607516339306504) (lf 4362592303) (lf 4362592303)) (lf 136355080093896) (lf 3375457)) (node (node (lf 918828892453707908) (lf 16643981412) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 114912455598217) (lf 936845484885409814) (lf 114912455598217) (lf 114912455598217)) (lf 974931) (lf 864776894657298443)) (node (node (lf 1843357) (lf 112156897542196) (lf 1843357) (lf 1843357)) (lf 15034097864) (lf 7449862207) (lf 116554944118795)) (node (node (lf 8707709976289488486540) (lf 8633977051981774651456) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 137453719216338) (lf 3195179) (lf 981901273039798296))) (node (node (node (lf 872488965) (lf 109963645616186) (lf 872488965) (lf 872488965)) (node (lf 13624713411) (lf 1044909887320539144) (lf 13624713411) (lf 13624713411)) (lf 131407411765419) (lf 3539307)) (node (node (lf 1812127763) (lf 8043618180232095678508) (lf 1812127763) (lf 1812127763)) (node (lf 99739700883462732043010058) (lf 882806693175001126) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1859795) (lf 16643981319)) (node (node (lf 15235113123) (lf 126450683117620) (lf 15235113123) (lf 15235113123)) (lf 102762974708232082422267924) (lf 3482023) (lf 1008892084880637976)) (node (node (lf 12886352044) (lf 8634112159970596012096) (lf 12886352044) (lf 12886352044)) (lf 1576312652513886286) (lf 3522871) (lf 119857237147676))) (node (node (node (lf 11074183301) (lf 136352327729216) (lf 11074183301) (lf 11074183301)) (node (lf 112713432342661) (lf 666609716973174796) (lf 112713432342661) (lf 112713432342661)) (lf 15906726093) (lf 3449251)) (node (node (lf 116558702747794) (lf 9150539918246993887276) (lf 116558702747794) (lf 116558702747794)) (node (lf 12249124497688531386436) (lf 107764488110142) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16712130791) (lf 112155286732811)) (node (node (lf 10847144912193109417990) (lf 8633995060882726027318) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 2015442) (lf 3211535) (lf 16643981336)) (node (node (lf 34638307581975) (lf 981896875664425036) (lf 34638307581975) (lf 34638307581975)) (lf 7181492323) (lf 3195205) (lf 8043645193033766928412))) (node (node (node (lf 13422895236) (lf 123159530176596) (lf 13422895236) (lf 13422895236)) (node (lf 57729259987013) (lf 7674593213570546450452) (lf 57729259987013) (lf 57729259987013)) (lf 7449944145) (lf 3473791)) (node (node (lf 10404368996933625331722) (lf 1116992771199516724) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 5436465223) (lf 1044949469739221054) (lf 5436465223) (lf 5436465223)) (lf 9445854497302812360888) (lf 918839882200645643)) (node (node (lf 24741897609229) (lf 1116992771199893558) (lf 24741897609229) (lf 24741897609229)) (lf 16711885013) (lf 3162395) (lf 954865381221548056)) (node (node (lf 1414164371814629402) (lf 1053965465221365856) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 131407143526567) (lf 3375445) (lf 102266124582956)))) (node (node (node (node (lf 286739) (lf 15435874356) (lf 286739) (lf 286739)) (node (lf 21475369022) (lf 101164197068808) (lf 21475369022) (lf 21475369022)) (lf 16644907208) (lf 3514795)) (node (node (lf 90119) (lf 918828887084269612) (lf 90119) (lf 90119)) (node (lf 128107668971721) (lf 936845484885409818) (lf 128107668971721) (lf 128107668971721)) (lf 679987) (lf 981870486713761803)) (node (node (lf 2617548835) (lf 116554944118836) (lf 2617548835) (lf 2617548835)) (lf 1745107) (lf 210014103650366) (lf 119853479051275)) (node (node (lf 3288719399) (lf 8633995066380284166208) (lf 3288719399) (lf 3288719399)) (lf 14832853205) (lf 3440941) (lf 1008926169741606936))) (node (node (node (lf 1409392645) (lf 123157785346106) (lf 1409392645) (lf 1409392645)) (node (lf 1017928978064244931) (lf 666609712409772044) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 9224435015574619766954) (lf 3441009)) (node (node (lf 29139004465171) (lf 864785693166534700) (lf 29139004465171) (lf 29139004465171)) (node (lf 129207314768067) (lf 972878685722574886) (lf 129207314768067) (lf 129207314768067)) (lf 991349) (lf 837764092583575563)) (node (node (lf 55528894275589) (lf 7379535399074901999670) (lf 55528894275589) (lf 55528894275589)) (lf 121510599237781) (lf 3178761) (lf 426008)) (node (node (lf 3557187619) (lf 9150539933640156676168) (lf 3557187619) (lf 3557187619)) (lf 193520556818520) (lf 3473723) (lf 128653330300956))) (node (node (node (lf 188423) (lf 123158724870216) (lf 188423) (lf 188423)) (node (lf 918844288368394372) (lf 76969974906892) (lf 918844288368394372) (lf 918844288368394372)) (lf 1957999) (lf 3187075)) (node (node (lf 10256632912558071889926) (lf 9150566939844758159404) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12249124497688531337228) (lf 107764488126532) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 16577781943) (lf 136347495333899)) (node (node (lf 126456052375714) (lf 954863183272247350) (lf 126456052375714) (lf 126456052375714)) (lf 53332287332377) (lf 3195157) (lf 1053936877918584856)) (node (node (lf 101167352135846) (lf 1117004865827799116) (lf 101167352135846) (lf 101167352135846)) (lf 15772442819) (lf 3227975) (lf 918820092602056732))) (node (node (node (lf 614411) (lf 136353669906516) (lf 614411) (lf 614411)) (node (lf 44535120453641) (lf 936849887495585812) (lf 44535120453641) (lf 44535120453641)) (lf 7315726385) (lf 196619)) (node (node (lf 1279038238836817932) (lf 1116994970222805044) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7449731147) (lf 7969930296323065118788) (lf 7449731147) (lf 7449731147)) (lf 2056411) (lf 954873077803057163)) (node (node (lf 11068532859376786292772) (lf 864793389747929146) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 136904298930389) (lf 3391773) (lf 105559827677208)) (node (node (lf 137451571470506) (lf 1117021358502264932) (lf 137451571470506) (lf 137451571470506)) (lf 1108013067185963174) (lf 3490133) (lf 116559775957036)))) (node (node (node (node (lf 1204357) (lf 112162400469046) (lf 1204357) (lf 1204357)) (node (lf 12953559217) (lf 1044936277747367944) (lf 12953559217) (lf 12953559217)) (lf 61030076604459) (lf 3457381)) (node (node (lf 3288473613) (lf 1053936877918650412) (lf 3288473613) (lf 3288473613)) (node (lf 1044953874766045380) (lf 7674638258362913259556) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 2007219) (lf 11543085067)) (node (node (lf 11208532131) (lf 1008926169741606964) (lf 11208532131) (lf 11208532131)) (lf 1794259) (lf 141303889002688) (lf 1117015860944044043)) (node (node (lf 4228243495) (lf 9150539929242110165056) (lf 4228243495) (lf 4228243495)) (lf 15101305037) (lf 3178801) (lf 128649974808600))) (node (node (node (lf 4630814725) (lf 109964048269376) (lf 4630814725) (lf 4630814725)) (node (lf 55531042054213) (lf 6493920523659648335884) (lf 55531042054213) (lf 55531042054213)) (lf 7315742797) (lf 3359091)) (node (node (lf 46732801155093) (lf 900814490185564204) (lf 46732801155093) (lf 46732801155093)) (node (lf 128657491845314) (lf 7674728331454972461094) (lf 128657491845314) (lf 128657491845314)) (lf 2040053) (lf 94564711235595)) (node (node (lf 94569074278532) (lf 864791190724673590) (lf 94569074278532) (lf 94569074278532)) (lf 9002984002601856041108) (lf 3293449) (lf 13422362648)) (node (node (lf 12550824099) (lf 9150593976835685220424) (lf 12550824099) (lf 12550824099)) (lf 15101272273) (lf 3375425) (lf 85768618278940))) (node (node (node (lf 40133852274697) (lf 136352864600136) (lf 40133852274697) (lf 40133852274697)) (node (lf 12027628456416746422278) (lf 1071933684510310412) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 909391) (lf 3416479)) (node (node (lf 13745439023113) (lf 1053936877919043628) (lf 13745439023113) (lf 13745439023113)) (node (lf 130306155323589) (lf 127555697705030) (lf 130306155323589) (lf 130306155323589)) (lf 1693419988264583272) (lf 864793387331960843)) (node (node (lf 129204227498147) (lf 981884781036519478) (lf 129204227498147) (lf 129204227498147)) (lf 66526963769417) (lf 3211543) (lf 109955995041816)) (node (node (lf 136902151184567) (lf 1008922871475208276) (lf 136902151184567) (lf 136902151184567)) (lf 107598678076773038304280612) (lf 3195211) (lf 8265123215508996046876))) (node (node (node (lf 81000833945388945089052676) (lf 128657491050586) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 48933703852101) (lf 7674755343157132083220) (lf 48933703852101) (lf 48933703852101)) (lf 1657385143260479536) (lf 123151744958475)) (node (node (lf 156132597465100) (lf 105559827677236) (lf 156132597465100) (lf 156132597465100)) (node (lf 5436448841) (lf 8560262142076933308496) (lf 5436448841) (lf 5436448841)) (lf 2056381) (lf 954875276826345483)) (node (node (lf 97318390292645) (lf 9150503897146556252218) (lf 97318390292645) (lf 97318390292645)) (lf 1794139) (lf 3522845) (lf 954873077803057176)) (node (node (lf 12685107373) (lf 138000118136858) (lf 12685107373) (lf 12685107373)) (lf 7047274597) (lf 3359067) (lf 126455380754476)))) (node (node (node (node (lf 1597587) (lf 12214632502) (lf 1597587) (lf 1597587)) (node (lf 17248559281) (lf 7969876220142187741192) (lf 17248559281) (lf 17248559281)) (lf 13355938164705535279146) (lf 3391851)) (node (node (lf 5436219409) (lf 8043600165833586163756) (lf 5436219409) (lf 5436219409)) (node (lf 1044953874766045320) (lf 828755801064947750) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 2023603) (lf 13690830859)) (node (node (lf 11476983971) (lf 123152013983796) (lf 11476983971) (lf 11476983971)) (lf 1744981) (lf 3260675) (lf 10469212184)) (node (node (lf 11215908654132681342992) (lf 1008911876358930496) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14832738461) (lf 3473717) (lf 102265050841116))) (node (node (node (lf 13221568645) (lf 123158187999296) (lf 13221568645) (lf 13221568645)) (node (lf 97926681079912863791333380) (lf 666609715362562060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 892973) (lf 3252619)) (node (node (lf 117108525670547) (lf 8043735273822407524396) (lf 117108525670547) (lf 117108525670547)) (node (lf 42336231399437) (lf 7969930285327948841008) (lf 42336231399437) (lf 42336231399437)) (lf 8121147447) (lf 100059182432267)) (node (node (lf 1368103) (lf 8633977046484216512566) (lf 1368103) (lf 1368103)) (lf 1769682) (lf 3244301) (lf 15033171992)) (node (node (lf 1387172460461703188) (lf 8043735291414593568844) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 6913040483) (lf 3506497) (lf 7822257242551085383708))) (node (node (node (lf 1122436) (lf 13691027532) (lf 1122436) (lf 1122436)) (node (lf 12027736546106338197510) (lf 7674593209172499939340) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1958122) (lf 3539325)) (node (node (lf 1261056275853262868) (lf 954863182198259764) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 8707854109071898132620) (lf 1071984267011932264) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 141303956185273) (lf 102261292744715)) (node (node (lf 128655344099490) (lf 8634085132875273601078) (lf 128655344099490) (lf 128655344099490)) (lf 12691792317210304249880) (lf 3326231) (lf 981884780365135896)) (node (node (lf 16644571321) (lf 1008926170010091610) (lf 16644571321) (lf 16644571321)) (lf 61029942616103) (lf 3457357) (lf 9150593952646429409308))) (node (node (node (lf 112711552966797) (lf 128657893703776) (lf 112711552966797) (lf 112711552966797)) (node (lf 57729259970569) (lf 8560262109091584475156) (lf 57729259970569) (lf 57729259970569)) (lf 974965) (lf 774704900767711243)) (node (node (lf 12684861581) (lf 1008916274136809524) (lf 12684861581) (lf 12684861581)) (lf 123709085556937) (lf 1941725) (lf 1053954470104891403)) (node (node (lf 130304007577741) (lf 9150566947541339553850) (lf 130304007577741) (lf 130304007577741)) (lf 1558297154224275482) (lf 3260711) (lf 1117002666804314136)) (node (node (lf 12684992669) (lf 936845487368699952) (lf 12684992669) (lf 12684992669)) (lf 8121032805) (lf 3490139) (lf 12482723892))))) (node (node (node (node (node (lf 155653) (lf 14630469684) (lf 155653) (lf 155653)) (node (lf 4228341815) (lf 7674512142180183867400) (lf 4228341815) (lf 4228341815)) (lf 16644907238) (lf 3408225)) (node (node (lf 139275) (lf 128658296356966) (lf 139275) (lf 139275)) (node (lf 128107668906181) (lf 12348538902) (lf 128107668906181) (lf 128107668906181)) (lf 974899) (lf 900805692213133323)) (node (node (lf 15101075613) (lf 1053954470104891444) (lf 15101075613) (lf 15101075613)) (lf 1728595) (lf 210014640652382) (lf 1053958868151468043)) (node (node (lf 8707709974640019669132) (lf 9150485886046581620800) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 137453719216330) (lf 3309867) (lf 1008922871206674456))) (node (node (node (lf 1409359877) (lf 112162668904506) (lf 1409359877) (lf 1409359877)) (node (lf 14161584323) (lf 7969930263337716285448) (lf 14161584323) (lf 14161584323)) (lf 9224444023324234498250) (lf 3285391)) (node (node (lf 12013707411) (lf 7379562415175108132908) (lf 12013707411) (lf 12013707411)) (node (lf 99740291179273090748661770) (lf 101166210400294) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1859763) (lf 16643981323)) (node (node (lf 1351717) (lf 128649974808628) (lf 1351717) (lf 1351717)) (lf 12544308434414017740820) (lf 3514795) (lf 85768618082328)) (node (node (lf 1466419) (lf 918844281857867848) (lf 1466419) (lf 1466419)) (lf 1843297) (lf 3359035) (lf 123155772080156))) (node (node (node (lf 13221666949) (lf 112163608428616) (lf 13221666949) (lf 13221666949)) (node (lf 117111747289221) (lf 8559955859918876213260) (lf 117111747289221) (lf 117111747289221)) (lf 15906726061) (lf 3473785)) (node (node (lf 116558232961156) (lf 8265123224305089069100) (lf 116558232961156) (lf 116558232961156)) (node (lf 12248998395249496195084) (lf 12348604478) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 2040055) (lf 116553870114827)) (node (node (lf 127005875298467) (lf 9150503894947532996662) (lf 127005875298467) (lf 127005875298467)) (lf 1777753) (lf 3244303) (lf 954857684640038936)) (node (node (lf 11437512784544503578662) (lf 1008918473428697164) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15772475619) (lf 3342661) (lf 864776897073512476))) (node (node (node (lf 106507) (lf 14227898452) (lf 106507) (lf 106507)) (node (lf 40136939708425) (lf 7674611227969055965204) (lf 40136939708425) (lf 40136939708425)) (lf 7449944113) (lf 3506559)) (node (node (lf 10404369013426299748362) (lf 900822184887795764) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 6376005711) (lf 936856480001867844) (lf 6376005711) (lf 6376005711)) (lf 9445854497302812229816) (lf 981890277923356683)) (node (node (lf 26941055082509) (lf 8634112154473037873206) (lf 26941055082509) (lf 26941055082509)) (lf 15101272265) (lf 3195163) (lf 1116994970222805016)) (node (node (lf 1414164371814563866) (lf 1117015860944076896) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 135805726941351) (lf 3391829) (lf 105564659515436)))) (node (node (node (node (lf 548883) (lf 15704342580) (lf 548883) (lf 548883)) (node (lf 21475369008) (lf 882806691161735176) (lf 21475369008) (lf 21475369008)) (lf 1925227) (lf 3539297)) (node (node (lf 385035) (lf 954857684640104492) (lf 385035) (lf 385035)) (node (lf 119311039013001) (lf 828753601907441700) (lf 119311039013001) (lf 119311039013001)) (lf 13651122103079349665842) (lf 1008892084880637963)) (node (node (lf 2885984291) (lf 1035944469373550644) (lf 2885984291) (lf 2885984291)) (lf 14698586323) (lf 17249018081) (lf 1053962166686400523)) (node (node (lf 4228259887) (lf 8043735284817523802176) (lf 4228259887) (lf 4228259887)) (lf 14832853197) (lf 3457325) (lf 119853479051288))) (node (node (node (lf 2483134469) (lf 12483067962) (lf 2483134469) (lf 2483134469)) (node (lf 1613893) (lf 6051198665889813790732) (lf 1613893) (lf 1613893)) (lf 1941613) (lf 3457393)) (node (node (lf 46732801122323) (lf 8633941012189639344172) (lf 46732801122323) (lf 46732801122323)) (node (lf 119860459299010) (lf 101166210596902) (lf 119860459299010) (lf 119860459299010)) (lf 958565) (lf 864785690750451723)) (node (node (lf 10773348923200854310916) (lf 7822257256844736544822) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 119311307415701) (lf 3211529) (lf 12214255640)) (node (node (lf 3557187603) (lf 8265123239698251857992) (lf 3557187603) (lf 3557187603)) (lf 193520556818512) (lf 3506491) (lf 9150359765465805717532))) (node (node (node (lf 319495) (lf 13422592072) (lf 319495) (lf 319495)) (node (lf 954873085387358340) (lf 909804095509053452) (lf 954873085387358340) (lf 954873085387358340)) (lf 7449960551) (lf 3219847)) (node (node (lf 1252013892092182534) (lf 1008900881242652716) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 114912724082885) (lf 936856486981271620) (lf 114912724082885) (lf 114912724082885)) (lf 2023607) (lf 954863182198259723)) (node (node (lf 1400875) (lf 8634031089679745056822) (lf 1400875) (lf 1400875)) (lf 66526426865737) (lf 3277077) (lf 1116987273641295896)) (node (node (lf 1107986675685277862) (lf 8265123246295321624660) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 15772442787) (lf 3260743) (lf 9150503880653881835548))) (node (node (node (lf 1155085) (lf 123159932829786) (lf 1155085) (lf 1155085)) (node (lf 57730333745223) (lf 7674728321559367811092) (lf 57730333745223) (lf 57730333745223)) (lf 7315529777) (lf 105557411430411)) (node (node (lf 156132597514260) (lf 900825483422728244) (lf 156132597514260) (lf 156132597514260)) (node (lf 6375989319) (lf 8560226106682844512324) (lf 6375989319) (lf 6375989319)) (lf 2056379) (lf 981894675969933323)) (node (node (lf 11068532859376786292748) (lf 9150449853951027707962) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 136903762026697) (lf 3440925) (lf 1053947873035026456)) (node (node (lf 1126003273486450858) (lf 9150639029324633423974) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 1108016365787996326) (lf 3539285) (lf 119858310889516)))) (node (node (node (node (lf 1335429) (lf 116560447045686) (lf 1335429) (lf 1335429)) (node (lf 12953526449) (lf 936823494652968968) (lf 12953526449) (lf 12953526449)) (lf 58830516477995) (lf 3506533)) (node (node (lf 5435957261) (lf 1116987273641361452) (lf 5435957261) (lf 5435957261)) (node (lf 972891882211803272) (lf 936849888569327652) (lf 972891882211803272) (lf 972891882211803272)) (lf 2056439) (lf 425995)) (node (node (lf 11476967587) (lf 119853479051316) (lf 11476967587) (lf 11476967587)) (lf 1728707) (lf 3195139) (lf 128649974808587)) (node (node (lf 1450033) (lf 981890278594658368) (lf 1450033) (lf 1450033)) (lf 15101304989) (lf 3375413) (lf 1117021358502264856))) (node (node (node (lf 9463472261) (lf 112163071557696) (lf 9463472261) (lf 9463472261)) (node (lf 55531042086981) (lf 828743704692031500) (lf 55531042086981) (lf 55531042086981)) (lf 7315742765) (lf 3391859)) (node (node (lf 29139004465157) (lf 8265060173910305767468) (lf 29139004465157) (lf 29139004465157)) (node (lf 1679437) (lf 7969930279830390702118) (lf 1679437) (lf 1679437)) (lf 2007253) (lf 1053936877918584839)) (node (node (lf 11074289796) (lf 9150449851752004452406) (lf 11074289796) (lf 11074289796)) (lf 9003002017000365523092) (lf 3326217) (lf 13690830872)) (node (node (lf 12550824083) (lf 1117002666804543560) (lf 12550824083) (lf 12550824083)) (lf 17248821457) (lf 3408193) (lf 1116978477548339228))) (node (node (node (lf 9739988966106397196292) (lf 116561923440716) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 98531217785703672605851654) (lf 7231862344203410636812) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 909359) (lf 3441021)) (node (node (lf 48929945346069) (lf 1116987273641754668) (lf 48929945346069) (lf 48929945346069)) (node (lf 114912724033677) (lf 972891881070067792) (lf 114912724033677) (lf 114912724033677)) (lf 1693419988264583256) (lf 918836583665713163)) (node (node (lf 129205167038635) (lf 8634058111277509328950) (lf 129205167038635) (lf 129205167038635)) (lf 53332287234073) (lf 3227927) (lf 123151745187864)) (node (node (lf 12886417590) (lf 1035944469373681748) (lf 12886417590) (lf 12886417590)) (lf 107598678076771388835266596) (lf 3244363) (lf 981870487385358364))) (node (node (node (lf 81000834017446539126980612) (lf 136354072559706) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57729796874309) (lf 7969930269934786052116) (lf 57729796874309) (lf 57729796874309)) (lf 1657385143260282928) (lf 6711083019)) (node (node (lf 10537312397) (lf 1035933474257109044) (lf 10537312397) (lf 10537312397)) (node (lf 6510223437) (lf 8781623070961850581072) (lf 6510223437) (lf 6510223437)) (lf 2105581) (lf 981896874993221643)) (node (node (lf 130304007577771) (lf 8043735281518988918842) (lf 130304007577771) (lf 130304007577771)) (lf 52232909905947) (lf 3178789) (lf 1008916274136809496)) (node (node (lf 12685107357) (lf 138002265882650) (lf 12685107357) (lf 12685107357)) (lf 66527500755045) (lf 3391835) (lf 128654404042796)))) (node (node (node (node (lf 1597603) (lf 126456051843126) (lf 1597603) (lf 1597603)) (node (lf 4765294659) (lf 8560172030501967134728) (lf 4765294659) (lf 4765294659)) (lf 13355929156955920744490) (lf 3441003)) (node (node (lf 1204243) (lf 819749696892747820) (lf 1204243) (lf 1204243)) (node (lf 8560262142083443753096) (lf 828759099599880230) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2056419) (lf 14630469643)) (node (node (lf 12013854883) (lf 1035951066443415604) (lf 12013854883) (lf 12013854883)) (lf 48933972254741) (lf 3293443) (lf 837755296490422296)) (node (node (lf 12886352044) (lf 8634085138372831739968) (lf 12886352044) (lf 12886352044)) (lf 6510338139) (lf 3522869) (lf 109961632350236))) (node (node (node (lf 10000375941) (lf 12885721152) (lf 10000375941) (lf 10000375941)) (node (lf 117111478853827) (lf 7453151215494289850380) (lf 117111478853827) (lf 117111478853827)) (lf 7315693645) (lf 3375481)) (node (node (lf 117108525670533) (lf 8265096202707324796972) (lf 117108525670533) (lf 117108525670533)) (node (lf 59928820162629) (lf 8560226095687728234544) (lf 59928820162629) (lf 59928820162629)) (lf 974951) (lf 102258474123275)) (node (node (lf 10846928735012479320070) (lf 9150485880549023481910) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 16510550226) (lf 3293453) (lf 819224)) (node (node (lf 11363716796102272647188) (lf 8265096220299510841420) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 7181475939) (lf 3522881) (lf 837755299309240348))) (node (node (node (lf 13422895236) (lf 126457528238156) (lf 13422895236) (lf 13422895236)) (node (lf 1646665) (lf 7674638245168773726220) (lf 1646665) (lf 1646665)) (lf 1958118) (lf 3359103)) (node (node (lf 1261056275853246472) (lf 1008906378532012084) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 8707854107422429315212) (lf 936856480001851454) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141303956054201) (lf 1053944574500093963)) (node (node (lf 1417261) (lf 9150593966940080570422) (lf 1417261) (lf 1417261)) (lf 12691900403601361141784) (lf 3424537) (lf 100062269456408)) (node (node (lf 1531963) (lf 8486511200076538052698) (lf 1531963) (lf 1531963)) (lf 57731273252903) (lf 3490125) (lf 1035913683048103964))) (node (node (node (lf 94568470126724) (lf 136354475212896) (lf 94568470126724) (lf 94568470126724)) (node (lf 48933703852041) (lf 936838887815544854) (lf 48933703852041) (lf 48933703852041)) (lf 958563) (lf 85765396856843)) (node (node (lf 14832345229) (lf 109957874253876) (lf 14832345229) (lf 14832345229)) (lf 123159329734856) (lf 1941693) (lf 1117004865827602443)) (node (node (lf 6936768500368374268044) (lf 8043681241621995257920) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1558297154224209946) (lf 3309863) (lf 954875276826345496)) (node (node (lf 35738356244535) (lf 138002669437008) (lf 35738356244535) (lf 35738356244535)) (lf 7047258185) (lf 3539291) (lf 12885426228))))) (node (node (node (node (node (lf 286725) (lf 15033172020) (lf 286725) (lf 286725)) (node (lf 1581121) (lf 8559955857719852957704) (lf 1581121) (lf 1581121)) (lf 15638249672) (lf 3440993)) (node (node (lf 385041) (lf 136354877866086) (lf 385041) (lf 385041)) (node (lf 119310502109321) (lf 114361557975062) (lf 119310502109321) (lf 119310502109321)) (lf 811091) (lf 918820090991050763)) (node (node (lf 15033958556) (lf 1117004865827602484) (lf 15033958556) (lf 15033958556)) (lf 6107603027) (lf 210014640652350) (lf 1117009263874179083)) (node (node (lf 8707709976289488437388) (lf 8043699256020504772672) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 137453652033738) (lf 3375405) (lf 116554944118808))) (node (node (node (lf 2483101701) (lf 116560715481146) (lf 2483101701) (lf 2483101701)) (node (lf 15235326147) (lf 8560226073697495678984) (lf 15235326147) (lf 15235326147)) (lf 9224444023324234498218) (lf 3375473)) (node (node (lf 14161191059) (lf 7822284272944942678060) (lf 14161191059) (lf 14161191059)) (node (lf 120410282221763) (lf 909828290939273254) (lf 120410282221763) (lf 120410282221763)) (lf 1728691) (lf 94561490010123)) (node (node (lf 55528894275619) (lf 136347495727156) (lf 55528894275619) (lf 55528894275619)) (lf 12544308436063486509076) (lf 3547567) (lf 1116978477548142616)) (node (node (lf 3691421747) (lf 9150503904843137646664) (lf 3691421747) (lf 3691421747)) (lf 53332690018385) (lf 3391803) (lf 10469802012))) (node (node (node (lf 13221798021) (lf 116561655005256) (lf 13221798021) (lf 13221798021)) (node (lf 954875284611965122) (lf 8781316788803793485836) (lf 954875284611965122) (lf 954875284611965122)) (lf 15906480301) (lf 3506553)) (node (node (lf 954848892909928580) (lf 981879283478380588) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12249124497688531386380) (lf 114361557975102) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16712130743) (lf 119852807651339)) (node (node (lf 12215181474) (lf 8043735279319965663286) (lf 12215181474) (lf 12215181474)) (lf 53332287332425) (lf 3293455) (lf 1008900880973791256)) (node (node (lf 11437512784544503578646) (lf 9150593979034708475980) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15504007363) (lf 3162439) (lf 9150449837458353291292))) (node (node (node (lf 221195) (lf 126458065109076) (lf 221195) (lf 221195)) (node (lf 48933703852103) (lf 7674638249566820237332) (lf 48933703852103) (lf 48933703852103)) (lf 7449747505) (lf 3539327)) (node (node (lf 1286173) (lf 954865381221548084) (lf 1286173) (lf 1286173)) (node (lf 5302214727) (lf 972885277557702724) (lf 5302214727) (lf 5302214727)) (lf 9187586568371679461560) (lf 1008911876090232843)) (node (node (lf 59926672416781) (lf 9150639002936354357302) (lf 59926672416781) (lf 59926672416781)) (lf 16711950553) (lf 3277083) (lf 954868679756480536)) (node (node (lf 1414162721943142426) (lf 9150639026026098540640) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1108016365787996386) (lf 3424597) (lf 109962706092076)))) (node (node (node (node (lf 548899) (lf 16643981364) (lf 548899) (lf 548899)) (node (lf 106115557171377) (lf 101164197134344) (lf 106115557171377) (lf 106115557171377)) (lf 61030076801099) (lf 3391845)) (node (node (lf 9961593105863934033926) (lf 94564711301164) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 128107132035209) (lf 7674593222366639472676) (lf 128107132035209) (lf 128107132035209)) (lf 2023669) (lf 85768618082315)) (node (node (lf 2886000675) (lf 1053958868151468084) (lf 2886000675) (lf 2886000675)) (lf 14295916739) (lf 17249018049) (lf 123152013983755)) (node (node (lf 3154468903) (lf 954868680830386240) (lf 3154468903) (lf 3154468903)) (lf 14832853149) (lf 3506477) (lf 1117012562409111576))) (node (node (node (lf 4630618117) (lf 128655343566906) (lf 4630618117) (lf 4630618117)) (node (lf 46734412161093) (lf 6124985642184786214924) (lf 46734412161093) (lf 46734412161093)) (lf 893035) (lf 3482023)) (node (node (lf 29139004497941) (lf 9150449846254446313516) (lf 29139004497941) (lf 29139004497941)) (node (lf 128656552321218) (lf 1044936279760633894) (lf 128656552321218) (lf 128656552321218)) (lf 958549) (lf 918828887084204043)) (node (node (lf 94569074278532) (lf 837769592960401462) (lf 94569074278532) (lf 94569074278532)) (lf 9003002018649834406084) (lf 3227913) (lf 12482723864)) (node (node (lf 3959873587) (lf 981894676641169480) (lf 3959873587) (lf 3959873587)) (lf 193520556769360) (lf 3522875) (lf 837755296490618908))) (node (node (node (lf 581639) (lf 126457259802696) (lf 581639) (lf 581639)) (node (lf 954875284410613892) (lf 936825693675929612) (lf 954875284410613892) (lf 954875284410613892)) (lf 909419) (lf 3375485)) (node (node (lf 1252030384833748998) (lf 8634085127377715462188) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 114912724082829) (lf 1044942878038360132) (lf 114912724082829) (lf 114912724082829)) (lf 2039929) (lf 981884780365135883)) (node (node (lf 90067113590792198824411146) (lf 9150539923744552026166) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 48933972287513) (lf 3326229) (lf 102258474123288)) (node (node (lf 135252279746738) (lf 981901273710936148) (lf 135252279746738) (lf 135252279746738)) (lf 57731139018789) (lf 3293511) (lf 954848889621086236))) (node (node (node (lf 42334217805837) (lf 14630551642) (lf 42334217805837) (lf 42334217805837)) (node (lf 48933166964745) (lf 936830091722801172) (lf 48933166964745) (lf 48933166964745)) (lf 7047094321) (lf 116553869885451)) (node (node (lf 156132597514252) (lf 954868679756480564) (lf 156132597514252) (lf 156132597514252)) (node (lf 1712209) (lf 972891874627551302) (lf 1712209) (lf 1712209)) (lf 25502318700) (lf 109957874253835)) (node (node (lf 11068532857727317475340) (lf 900822186766958650) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 136904298930377) (lf 3473693) (lf 1116998268757737496)) (node (node (lf 137451504287914) (lf 138001058529300) (lf 137451504287914) (lf 137451504287914)) (lf 1108016365720846502) (lf 3178841) (lf 123156845821996)))) (node (node (node (node (lf 1597573) (lf 119858981978166) (lf 1597573) (lf 1597573)) (node (lf 141300197695665) (lf 882780298453483528) (lf 141300197695665) (lf 141300197695665)) (lf 13355938164705535475786) (lf 3424615)) (node (node (lf 3288473609) (lf 7084369473998944649260) (lf 3288473609) (lf 3288473609)) (node (lf 1044949476249731208) (lf 1044936279626416164) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2023651) (lf 12885426187)) (node (node (lf 12013838499) (lf 1053962166686400564) (lf 12013838499) (lf 12013838499)) (lf 1728659) (lf 3227907) (lf 136347495727115)) (node (node (lf 4362477615) (lf 8634058116775067467840) (lf 4362477615) (lf 4362477615)) (lf 14832804045) (lf 3391797) (lf 94568469331996))) (node (node (node (lf 10000343173) (lf 116561118134336) (lf 10000343173) (lf 10000343173)) (node (lf 55531042021381) (lf 666609714825691148) (lf 55531042021381) (lf 55531042021381)) (lf 893029) (lf 3424627)) (node (node (lf 46732801187861) (lf 918828888695078956) (lf 46732801187861) (lf 46732801187861)) (node (lf 44535388921925) (lf 7674638261661448142890) (lf 44535388921925) (lf 44535388921925)) (lf 991351) (lf 1053936877918584843)) (node (node (lf 94569074278532) (lf 8265042165009354391606) (lf 94569074278532) (lf 94569074278532)) (lf 9003002018649834291348) (lf 3178765) (lf 14227767320)) (node (node (lf 837769598262853778) (lf 8634112164368642523208) (lf 837769598262853778) (lf 837769598262853778)) (lf 1153045214430691536) (lf 3440961) (lf 819740900799725596))) (node (node (node (lf 79791760533807327459983364) (lf 119860458373196) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12027736542807803314182) (lf 7969732107153134878732) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7449960551) (lf 3473789)) (node (node (lf 48929945346057) (lf 9150638997438796218412) (lf 48929945346057) (lf 48929945346057)) (node (lf 130306155323533) (lf 1044949475108126800) (lf 130306155323533) (lf 130306155323533)) (lf 1693419988130267224) (lf 954865381221548043)) (node (node (lf 102266125508770) (lf 9150566945342316298294) (lf 102266125508770) (lf 102266125508770)) (lf 66526963769369) (lf 3277079) (lf 6711312408)) (node (node (lf 16644513974) (lf 1053958868151599188) (lf 16644513974) (lf 16644513974)) (lf 107598678076773038304034852) (lf 3375437) (lf 9150566931048665137180))) (node (node (node (lf 112710479093893) (lf 15033204832) (lf 112710479093893) (lf 112710479093893)) (node (lf 44535120437257) (lf 8560226080294565445652) (lf 44535120437257) (lf 44535120437257)) (lf 1657385142991847472) (lf 128649974185995)) (node (node (lf 12684861589) (lf 1053947873035026484) (lf 12684861589) (lf 12684861589)) (node (lf 6510223433) (lf 8781695128555888640080) (lf 6510223433) (lf 6510223433)) (lf 2105565) (lf 1008918473160097803)) (node (node (lf 97318390243469) (lf 9150539925943575281722) (lf 97318390243469) (lf 97318390243469)) (lf 52232909840411) (lf 3195173) (lf 109957874253848)) (node (node (lf 12953559213) (lf 134702523793446) (lf 12953559213) (lf 12953559213)) (lf 8121032807) (lf 3440987) (lf 136350985551916)))) (node (node (node (node (lf 106663500726404) (lf 128655075131446) (lf 106663500726404) (lf 106663500726404)) (node (lf 5033730115) (lf 936823494653034504) (lf 5033730115) (lf 5033730115)) (lf 131407546245291) (lf 3457387)) (node (node (lf 1543675923) (lf 8633895976193365557292) (lf 1543675923) (lf 1543675923)) (node (lf 1663051) (lf 7674638259462424887334) (lf 1663051) (lf 1663051)) (lf 2056403) (lf 15033171979)) (node (node (lf 15235080355) (lf 1053965465221333044) (lf 15235080355) (lf 15235080355)) (lf 12544308436063486623812) (lf 3318163) (lf 864776894657298456)) (node (node (lf 1450156) (lf 1035933474257403968) (lf 1450156) (lf 1450156)) (lf 6510338127) (lf 3359031) (lf 112160655638556))) (node (node (node (lf 11074117765) (lf 126456722931776) (lf 11074117765) (lf 11074117765)) (node (lf 117111747289283) (lf 7674512144379207122956) (lf 117111747289283) (lf 117111747289283)) (lf 7315693613) (lf 3408249)) (node (node (lf 85771907383428) (lf 954857685714108460) (lf 85771907383428) (lf 85771907383428)) (node (lf 44535388872717) (lf 8560262124484747264048) (lf 44535388872717) (lf 44535388872717)) (lf 974903) (lf 105557411659787)) (node (node (lf 10847144907794593103878) (lf 8265060179407863906358) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 16510550226) (lf 3326221) (lf 15435874328)) (node (node (lf 1387172460461588500) (lf 9150539935839179931724) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 6778806339) (lf 3547567) (lf 9150422815860589019164))) (node (node (node (lf 13422895236) (lf 128656551526476) (lf 13422895236) (lf 13422895236)) (node (lf 44535120453701) (lf 7674584206371291693076) (lf 44535120453701) (lf 44535120453701)) (lf 7449976937) (lf 3383707)) (node (node (lf 50031738724379) (lf 100062269456436) (lf 50031738724379) (lf 50031738724379)) (node (lf 8707854109071898083468) (lf 114354578571326) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 136904835801273) (lf 1116994970222804999)) (node (node (lf 26941055131685) (lf 1035927976699265078) (lf 26941055131685) (lf 26941055131685)) (lf 15101272277) (lf 3490073) (lf 1053942375476805656)) (node (node (lf 34638576050203) (lf 1053962166686482522) (lf 34638576050203) (lf 34638576050203)) (lf 108203214782563847118798886) (lf 3244369) (lf 1053928081826021404))) (node (node (node (lf 112160656171140) (lf 15435874404) (lf 112160656171140) (lf 112160656171140)) (node (lf 57729796874249) (lf 101166210138134) (lf 57729796874249) (lf 57729796874249)) (lf 958547) (lf 819740897712504843)) (node (node (lf 990895282651824268) (lf 1117002666804314164) (lf 990895282651824268) (lf 990895282651824268)) (lf 14027423944) (lf 9445858999802391134396) (lf 981901273039798283)) (node (node (lf 8707709976289488486564) (lf 900825485301841984) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1558295504352788506) (lf 3326247) (lf 1008918473160097816)) (node (node (lf 4362592315) (lf 1130534363923857512) (lf 4362592315) (lf 4362592315)) (lf 8121032777) (lf 3211615) (lf 13422362676))))) (node (node (node (node (node (lf 548869) (lf 819252) (lf 548869) (lf 548869)) (node (lf 175926223028272) (lf 828753600028393480) (lf 175926223028272) (lf 175926223028272)) (lf 136355080093896) (lf 3490145)) (node (node (lf 647185) (lf 136355146301546) (lf 647185) (lf 647185)) (node (lf 128106595131529) (lf 101166210138138) (lf 128106595131529) (lf 128106595131529)) (lf 811059) (lf 954848888546885643)) (node (node (lf 1335331) (lf 1008922871206674484) (lf 1335331) (lf 1335331)) (lf 5704933395) (lf 210014640521278) (lf 1008926169741606923)) (node (node (lf 3288719403) (lf 918839883811356736) (lf 3288719403) (lf 3288719403)) (lf 15101305051) (lf 3391789) (lf 1117009263874179096))) (node (node (node (lf 4630585349) (lf 119859250413626) (lf 4630585349) (lf 4630585349)) (node (lf 15235375299) (lf 666609712141336588) (lf 15235375299) (lf 15235375299)) (lf 9224444023324234301610) (lf 3408241)) (node (node (lf 1220629) (lf 8043645201829859950636) (lf 1220629) (lf 1220629)) (node (lf 129207314784459) (lf 936849888703545382) (lf 129207314784459) (lf 129207314784459)) (lf 9224480056518695862450) (lf 819749693805658123)) (node (node (lf 55528894341157) (lf 1117021358502264884) (lf 55528894341157) (lf 55528894341157)) (lf 117112149942421) (lf 3383707) (lf 11543085080)) (node (node (lf 3959857203) (lf 954873078876897352) (lf 3959857203) (lf 3959857203)) (lf 1585320401457315920) (lf 3440955) (lf 126454307012636))) (node (node (node (lf 73735) (lf 119860189937736) (lf 73735) (lf 73735)) (node (lf 7822338331541218279556) (lf 765688905285713932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 130307833036972) (lf 3539321)) (node (node (lf 116558702747780) (lf 8634058105779951190060) (lf 116558702747780) (lf 116558702747780)) (node (lf 12249124496039062568972) (lf 118759604551742) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2023655) (lf 6711312395)) (node (node (lf 15436406946) (lf 8265096208204882935862) (lf 15436406946) (lf 15436406946)) (lf 66526963769429) (lf 3178773) (lf 94564711235608)) (node (node (lf 101717107957927) (lf 1053954470105088076) (lf 101717107957927) (lf 101717107957927)) (lf 15504007331) (lf 3211591) (lf 900805694092541980))) (node (node (node (lf 352267) (lf 128657088397396) (lf 352267) (lf 352267)) (node (lf 57729796874311) (lf 882806691967041556) (lf 57729796874311) (lf 57729796874311)) (lf 7315726417) (lf 196615)) (node (node (lf 15944730714125) (lf 981886979388424244) (lf 15944730714125) (lf 15944730714125)) (node (lf 6375989323) (lf 1044942872669372484) (lf 6375989323) (lf 6375989323)) (lf 2056427) (lf 1053947873035026443)) (node (node (lf 59926403915789) (lf 7822284280641524072506) (lf 59926403915789) (lf 59926403915789)) (lf 16711885001) (lf 3375389) (lf 981890277923356696)) (node (node (lf 137451571470514) (lf 1117019159478976612) (lf 137451571470514) (lf 137451571470514)) (lf 9076870068535266394278) (lf 3473749) (lf 112161729380396)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109963377180726) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953559225) (lf 936849886690279432) (lf 12953559225) (lf 12953559225)) (lf 61030076801067) (lf 3424613)) (node (node (lf 1140957193) (lf 1035922479140732972) (lf 1140957193) (lf 1140957193)) (node (lf 128107668906121) (lf 828759099465662500) (lf 128107668906121) (lf 128107668906121)) (lf 2007251) (lf 1053928081825431563)) (node (node (lf 3422904355) (lf 1117009263874179124) (lf 3422904355) (lf 3422904355)) (lf 14295916691) (lf 17248821441) (lf 1053965465221333003)) (node (node (lf 4228243499) (lf 8634031095177303195712) (lf 4228243499) (lf 4228243499)) (lf 15101305045) (lf 3522861) (lf 123152013983768))) (node (node (node (lf 4630683653) (lf 136351925076026) (lf 4630683653) (lf 4630683653)) (node (lf 55530505183301) (lf 6272559594774731063308) (lf 55530505183301) (lf 55530505183301)) (lf 7315742821) (lf 3506545)) (node (node (lf 46731190542357) (lf 8265042159511796252716) (lf 46731190542357) (lf 46731190542357)) (node (lf 128657491853515) (lf 1071957877524906022) (lf 128657491853515) (lf 128657491853515)) (lf 958517) (lf 1008900880973791243)) (node (node (lf 11544076450) (lf 9150422830154240180278) (lf 11544076450) (lf 11544076450)) (lf 9003002018649834406036) (lf 3260681) (lf 12885426200)) (node (node (lf 12550856883) (lf 1008916274405441608) (lf 12550856883) (lf 12550856883)) (lf 15101305041) (lf 3350935) (lf 864776894657495068))) (node (node (node (lf 1122313) (lf 128656283091016) (lf 1122313) (lf 1122313)) (node (lf 954875284611965060) (lf 76972122390540) (lf 954875284611965060) (lf 954875284611965060)) (lf 909415) (lf 3391869)) (node (node (lf 1252030384766599174) (lf 9150593961442522431532) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 112713566560397) (lf 114361557975110) (lf 112713566560397) (lf 112713566560397)) (lf 13872496543863466164312) (lf 1008906378532012043)) (node (node (lf 90068884478223274941366282) (lf 8265123229802647207990) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 66526426865689) (lf 3162391) (lf 105557411659800)) (node (node (lf 135252279746726) (lf 9150566961834990714964) (lf 135252279746726) (lf 135252279746726)) (lf 107598678076773038304280644) (lf 3342663) (lf 9150539909450900865052))) (node (node (node (lf 80999653353768227677749252) (lf 126458467762266) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57729259986953) (lf 1044916484390305812) (lf 57729259986953) (lf 57729259986953)) (lf 1657385143260479568) (lf 119852807421963)) (node (node (lf 1279038238836817932) (lf 981890277923356724) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 53331750395977) (lf 1044949469739221062) (lf 53331750395977) (lf 53331750395977)) (lf 2056429) (lf 1053952271081603083)) (node (node (lf 11068532859376786243596) (lf 9150485882748046737466) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 1117015867454554312) (lf 3490077) (lf 918844280247222296)) (node (node (lf 12953559227) (lf 936830094205911060) (lf 12953559227) (lf 12953559227)) (lf 1908841) (lf 3342681) (lf 11543543852)))) (node (node (node (node (lf 1335443) (lf 123157516910646) (lf 1335443) (lf 1335443)) (node (lf 17248559289) (lf 7674728314962298044424) (lf 17248559289) (lf 17248559289)) (lf 13355938164705535475754) (lf 3359083)) (node (node (lf 5435957257) (lf 7822239236948668891180) (lf 5435957257) (lf 5435957257)) (node (lf 1044953874296242312) (lf 7969930278730879074340) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 2023635) (lf 13690830855)) (node (node (lf 15235063971) (lf 1117012562409111604) (lf 15235063971) (lf 15235063971)) (lf 14698569875) (lf 3252619) (lf 1117021358502264843)) (node (node (lf 4362477613) (lf 9150566950839874437184) (lf 4362477613) (lf 4362477613)) (lf 14832803997) (lf 3424565) (lf 10469408796))) (node (node (node (lf 11074084997) (lf 119859653066816) (lf 11074084997) (lf 11074084997)) (node (lf 97926090784102505085681668) (lf 7231790286609372577804) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 893005) (lf 3506547)) (node (node (lf 83418980732527781374738436) (lf 8633995055385167888428) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 44535388921869) (lf 936845484885524528) (lf 44535388921869) (lf 44535388921869)) (lf 8121147495) (lf 1116987273641295883)) (node (node (lf 11544076420) (lf 900819987743703094) (lf 11544076420) (lf 11544076420)) (lf 16510550226) (lf 3195149) (lf 14630469656)) (node (node (lf 1387172460461703204) (lf 9150639012831959007304) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1859683) (lf 3473729) (lf 9150404801462079504412))) (node (node (node (lf 9740205138888510980100) (lf 123158993305676) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12027736546106405347334) (lf 828753600296828940) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 16040935654) (lf 3506557)) (node (node (lf 48929945329673) (lf 900819985864507444) (lf 48929945329673) (lf 48929945329673)) (node (lf 8117504253868195217548) (lf 1044953873154637912) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136905775456441) (lf 981886979388424203)) (node (node (lf 128654404575394) (lf 1008906378800791606) (lf 128654404575394) (lf 128654404575394)) (lf 66526426767385) (lf 3293463) (lf 136347495333912)) (node (node (lf 136352328261814) (lf 1117009263874310228) (lf 136352328261814) (lf 136352328261814)) (lf 1892455) (lf 3440973) (lf 1008892085149630492))) (node (node (node (lf 112711552835717) (lf 126458870415456) (lf 112711552835717) (lf 112711552835717)) (node (lf 48933166948361) (lf 8781587009179482718228) (lf 48933166948361) (lf 48933166948361)) (lf 1657384043480219696) (lf 10469212171)) (node (node (lf 14832345237) (lf 1116998268757737524) (lf 14832345237) (lf 14832345237)) (node (lf 101553310987325458780586000) (lf 8781695132953935151192) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2105533) (lf 112156897542155)) (node (node (lf 103915728511117) (lf 981886980059775034) (lf 103915728511117) (lf 103915728511117)) (lf 1558297154224275530) (lf 3162407) (lf 1053952271081603096)) (node (node (lf 12953559197) (lf 138001058676774) (lf 12953559197) (lf 12953559197)) (lf 7047274569) (lf 3473755) (lf 12214255668)))) (node (node (node (node (lf 1089541) (lf 136351656640566) (lf 1089541) (lf 1089541)) (node (lf 5033746499) (lf 972852292208869384) (lf 5033746499) (lf 5033746499)) (lf 131407411962059) (lf 3506539)) (node (node (lf 1812111379) (lf 9150404810258172526636) (lf 1812111379) (lf 1812111379)) (node (lf 58829979623499) (lf 101166210334758) (lf 58829979623499) (lf 58829979623499)) (lf 2056371) (lf 819211)) (node (node (lf 12013887651) (lf 1117015860944044084) (lf 12013887651) (lf 12013887651)) (lf 12544308436063486623764) (lf 3449251) (lf 981870486713761816)) (node (node (lf 1573041) (lf 1053947873035321408) (lf 1573041) (lf 1573041)) (lf 6376087631) (lf 3424567) (lf 116558702215196))) (node (node (node (lf 13221601413) (lf 128655746220096) (lf 13221601413) (lf 13221601413)) (node (lf 117111747322053) (lf 7969660049559096819724) (lf 117111747322053) (lf 117111747322053)) (lf 7315497005) (lf 3424633)) (node (node (lf 954848892909928580) (lf 8634031084182186917932) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 59928551661581) (lf 8781623053369664536624) (lf 59928551661581) (lf 59928551661581)) (lf 7986798647) (lf 109955995041803)) (node (node (lf 10847144912192639614982) (lf 918834386253217846) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 2015448) (lf 3162383) (lf 15704342552)) (node (node (lf 1499191) (lf 8265123241897275113548) (lf 1499191) (lf 1499191)) (lf 6778806307) (lf 3178821) (lf 7822284264148849655836))) (node (node (node (lf 1638537) (lf 119860995244116) (lf 1638537) (lf 1638537)) (node (lf 48933166964805) (lf 828753600833699860) (lf 48933166964805) (lf 48933166964805)) (lf 7449976913) (lf 3408255)) (node (node (lf 10404224881745549475850) (lf 1035927976698888244) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 5436465227) (lf 972891874627551294) (lf 5436465227) (lf 5436465227)) (lf 9445854497302812360920) (lf 1116994970222805003)) (node (node (lf 26941055131661) (lf 1053942375477182518) (lf 26941055131661) (lf 26941055131661)) (lf 14564368585) (lf 3522841) (lf 864793387331960856)) (node (node (lf 1414164371814629418) (lf 1117012562409193562) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 131407277777063) (lf 3342673) (lf 11543150636))) (node (node (node (lf 112161729912964) (lf 15704342628) (lf 112161729912964) (lf 112161729912964)) (node (lf 119311039013061) (lf 936839987327189014) (lf 119311039013061) (lf 119311039013061)) (lf 974947) (lf 837755296490422283)) (node (node (lf 1581213) (lf 1008918473160097844) (lf 1581213) (lf 1581213)) (lf 15034097868) (lf 7986864191) (lf 1008922871206674443)) (node (node (lf 8707655931444491223180) (lf 8486403099391829803072) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1126020867820241098) (lf 3162411) (lf 112156897542168)) (node (node (lf 4362592311) (lf 5460866824533992112136) (lf 4362592311) (lf 4362592311)) (lf 136904835915977) (lf 3318163) (lf 13690830900))))))
set_option maxRecDepth 524288 in
private def p18477 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x88e1128223094d19062a780ca8c73149c28146358ca6094e30383a6839f176c329413182b604c20e4c1c90932073a067c0cf0aa6094a2d1c4b90b450536033814c8bff06442ff462d80c62e22272c4b109c914c60208b3487a7018c2984057808e015a029c04700a501560238054854712ac1e940df80ca037a09dc04b027501ce0318072829f019c0a740e180ca0382071c06501c50956026825484a70134129406f80c601ba12cc06905450946026825084af013412c4141809a095a09fc04b027d04f6025813c819f012c0a040498092033a066c04901990a8603482a080e3018c03841bb895e06ea0dcc4af037106f625781bc864312b41904325895a0c92191c4ad06450c7e256831e836f12bc0db44d18952134226ac4a909a90c76256831c87ab12ac1ea43cf89560f3a1e8c4ab07a118762588b228c2b190431a460f8c8218522cfc6410b3d156e320855a8c13190430745bd8ca2193a2c3c6510b0d15a632885688a2b18e428a45bb8b7a16ea2d6c5bd0b59166e2de859a8b1f16f42c745718b7a15c22afc5bd0abd181e30486068bf318242fc45e98c1217a22edc6090bb515be304856e8c2f18b430e45d98c5a1762308c62d0c2117be32e86168b5f16bc2f745df8b5e177a2e1c5af0b85170632585c08aeb192c2ba44ed8cb213b2329c65709d9193e32784ec8c6f1954276451b8ca613b2245c6370915003e28d800e8a33146400745158a2a003a29fc04b0a7d2d9e2578b668a4713042914b3780822cda212c4e70849079e27581e689bf12c426f432f89660cba1c0c4e9070110a62738428870713a41c1437f89d20dfa19ac4b306690cc62598330865b12cc196433389660cca213c4e7084d108e273842289c312c427044e38962138a0f6c4eb03d907a627581e8870b13a41c244978072125a5bac3c90039162e316858a96470d9c5914649873e145a2b0c6490ac12d76031809102c600ac037457b801e2dd42bd463380320932311c01b0499152e01b805c80c300e403045418c46152a046c08d0ba2150229fc18d0a7d174632585d08bff01942ff46198c32194432f85028007070400145ff8142070428b4579881a18c2298c02100e5127627584e702b2006c27482b089270ec418040098ca218cc2454005892612741a04003808e000c2ff857b027600240028b5c8007011c29885570005144e007808d0af2144a2c1c5ff0b05173e2d785ce825b044c0964b8d8a8202325c5cb7904152e26023808f00de01545c3c52d0a7105360ee814c970b019c0a64b6f89522dba5c1c1fd040d2e060ac818296ff197c2d2c6510b492d860208b6096fb177c2d7853c8a77160c2ff853a96f700dc02c4b798c7e16d25bbc11902b12dd62ff851a96e713445b8c4ed0c7a19443274035806a0162269c4a9060a0d3c2694b6f896a13425b6c017002204ca5b5c65f0be719442f9463f8c8218fa2a2c5450119178e32885e296d312bc0d381b896cf069c0db4b65835a080c0f045498a92192c29545a38952069c0f085a30cba18ec2684581829e02342bc85808aff19242bf4883889a220a296c6390a59032e02480ca8a2f012428b4b638cba168a589c4af036e165c268405b806a016a29bc64b0a6d18c624584ed162618c25adc5270a0d173632585808193012c06445438a8602322e4c6390b91154e2bd85ff0b990326086813c8007014c00180c88a2f02342a185170aa6033a03dc0f300f5153e324854e8acb188c2b2457796b615da5b0c11102652d7e32485768ac7192c2b145c58c9217122bcc64b0a8115562aa86230af12d7606480530a9e2d6e324852896b3192c2a4451d8a3a15ea5abc03300b1164632f81378ca21862097c12f002604da29fc10d027506660cc808d0b22192429f407b807601ea315c4710a4314843154b1f80722c7a32dc5050a4f196c293864d8c9a13b2583c4b5160d1686259823f072a0cb2292c5250b41047608d811d094d148e258836b07fe137a269c31f0bd2134c291864496ab037407545978c7a16563288594875713b41d585970c9d2d4e26284b10a1a07442714b518c0e148c2dc8208969f149c32d8b4d897a141a2cec5b10cba16725a5c5e30b2f1944301451f8b2e082428f85b4969306e4593c4ed164e165a5a3c4a909a518d631a848a968b15ac2f2c6410bc91576291855c826301040984b438bf218242d54b418bc217c632e85f0967f15ac59ec6410b2d2cee0fb84fc96730e9c31f86410c092cde05180bc966b02f400b813283d713ac0f881ea966713ac0f544e589861392598c1f509f90006003800300020b8413282510196172c597c6230aa92cb621a8b2b89560f54594c4ed0c1e2c9e3208652964b045408b84a69647130c26f4b218516016a19dc49509420cea456c39b0755125e142805a876722b40f8896a850f0a1c02e433f8426067a19cc33f092e0ce21d7c3b3075e13f258ec22116392c7e140805a963b0b2c1554b1b89da081c32786510b652c661cc81f909f92c5e1cc84fc962b13b42f88b138cba1932588c11902a92c3e218829f08312c3625484d107a218f4306c6510c192c2e276858b0c5a1952584c29f06f92c1e2688b058a0a2c0e31d8b018cba196a57fc4a90972134a187c30d061e007257ec439032e11da57dc1ad03f6077a0b4c197087205a2267c4a9099d2be617882f51389) (ReplayFast.packedGroup 6 0xc1418e4b038a062c0c5a34b85814e2ffa247cc3f07591236247848d0681084e5c28583042533de10583ad0c0e16e267ac09d019533561cb8cd499e7065c1054cf199e209d413c8aee99e32b8c13e8ae699df10d42764ced872e2faa675c02901ce02da674c39519ab0c241994c4984ce335210acc4908dd01ce0b18072841b08541064ce7821204ea672c59b0379338e2688ce18b2e06e21eac43d024e06f42cc83d4819306340644cdf8612307266ec1af03cd31f663e8b6899b70e542a94cd9890606e266bc63d0b2a31da66ac261142d000e0c8800299a716540de4cd1872a2faa667c26d15a133361318aca999712d42814cc9888a01e416e4cc78c7a33162ca81b69903320426a4cc3824e10f41ea4cc19592283265fc51f16d12b261348275159132f62948cbb8b8a09425d3cba700e1324626281d119210fae6108599036d0a1e1f4828707d5308e611860084a7094c2834cb9889e140a129c2530cc532de10385bb0cc9181659e8604996b0e3427e452f98c62da2003c52f0b9609a4128800700a932ce0d78cb183e2079a657c21b04be0942656c39706590176019805c99570b3c11082aa995304740a24b1783e62c5a071c37501c5107e0218249049a0cac14c4227883e089c1564ca78c6e185c20a47b18c2e17da3aac1ef18511c8e3aa87b10e4602c43e647b1815a02d43c247558eaa1ec40578908994b18f430683ce994713ac0f784fc99430c2426584a6993f0fe45b74b318a1e2cc2606c36b0b410c861188c0d0642121424482a30b3206e2606c5e70bd618442cd8c0c98cf0eec1e74c2f8902120c6334619885a0e6c61784850902186420a4c2f873610b46178c9a859318dc2ec82c8993b132c19b4c01967a182460081b899370e6c1bb418183f2111403c81808c6700443194c9983fe0822638c4af18e1325e5038aa104c62a8a64ac6090c51324e2608c918a1a1382647c51b191b2cf40db4c8b85e211ba271c36709c5322661f83a8990f301c6354c8586ca138a2f4c5e90639122e2f4848a99070e6416c4c818c7a16545b44c7f837231f62cd8647168d31ee1e885998c22166263cc1a5015a06e263bc1a5037131d605380fc98e7131c19e4bff871e2ffa583c4a904062c1a607cc0f09d931c65938b6698df0a7c20a4c6d816206e46318c6b869231a6182831e98cf0c7c632c1b918c7166c2f54c6186160dfa62fc6370a4211ba315c62b0c6d317631b8611079d316e5e2841688e718dc290847298b310dc32945458b36151262bc1a7169131561cd837889c7130c2714c53860a2f665ec851a98a3301c18e45458c8e13420b3c86310a608bc4224121895e16542de81670379047e08f8121094d084e03381870a89066e109819a989f12ec2824c21886a3082626c3bb0545312e2388c498a42190a623ca3f01aa289a622c50b09860d940e984e29887008415b807085430dd415040418082030a620cb8700dd30fe30386528caf00bc32b454984ee0c6c2a48054987b02740508a288a93152405b4c3b808a04ca61cc045003930de0858161170930d61e284c9094d30ce20b8c3182962cca617c5f90cc617dc30b844d082a30b623f8502848f0d741b1824698572cf42da4c29835e2cca613c80d184b0fe44034c239602140a610c3b907a1307e28684fc983b0e3c19640c7896a134a060c0c70022030260dc5690c05306621a864c982f0c2c2d04c158c2e1062609c4ad0c6d304617a83ac981f15c40774c0d8376121c151424f895e18da122c245002a093a605c6370a4211da604c1a50b3606da603c5e90ca530161cd83a898070e24185832e975f10bc5d74c01890e0f3a5ffc30906ba0cba20cc42d08312ff6185833297f707f40f14bf9886e146a5fbc437176d2fd6265834097e7132c0e64bf186120cc25f7c1a503fe07125f6c6370c2e106a5f5c309065d2fa62d38b3d16d12f9e0a981ea8833113420c4be587160a9c1bf4be3871a0e025f0c5ef0ba90dee1cd837a97bf17a43228b4697bb01940348bad060a2f6e2fa8bd98bca0c7a5ebc4b5168d2f5631e8b4697a70bcc21b82c4979f2f3c0dc4bd181760cca5e7c483168d2f361888380979707c427e4bc996f208220b5c19702d52f1e05a80ee978b185c31b4bc382a610925e0c5f906f92efe2b884ec83cb19340d38b6303c92ef60d381e49777044c0ab4bb780d2018c5db4baf80d2019c5d74bb996e22d1a5dbc2f305892ed6032806301d92ece2fa8bb18c7e2d1a5d7c3bb08352eb6182837c975717642b64ba9807e01f25d3c5370b8d2e9604b808f012a296a5d1c03300f90ebe22282da850f0f0c22c417980720a1a0bbc093005a0af4039407b973a01ec079803b02f205dc08280c709660eba5d0c28b00bd2dd61e58b74973b01ec079803b02f201f4063839509662e725cfc3b105f503ee07d819f173b086410884fc8aa70c2419642d582f20b5209fc553027d2e6e00b80bc841b083427e4b99804209d415e8055172f2e1c0384b95888210a25c9c39509f92e4622d8459078610a25c7c35f061216825c4c21b04a1154e2a98140966b0f0c1f44b23834e077a32ec2bd00e119660658b2f0a3115f65b1864c84ab04f42be85cf04a9195e18d80b68cab04ec0df81d285ab0b5403f417f8142032a0bdc17f09f605ea328c4350b79193e22084fc8c9713b4112c5bb0411)) (q (ReplayFast.packedGroup 6 0x2c46354db5834a2d222f3c5d90bcd2f7e1a5822d17be30fa06fc0df0aca146259ccb39168d36ce226846e98ab0c1462a4db185e611ba6d7c1f303cd2dc62548b709b5b07cc6d5c1e71b5306c40d9801c969312bc5a442db85620b6a584c64d0be22c226d3c4b518fd369614f8c9a9b470a7c30c44d586a6123a10ac21509a936861e084551865364e6c984169b3f10b46a94d9d8a4e332a6cdc1a3036d32de65b8504961f11346c98b0e9b330a7c6188bc49897312c5b74d97872e36061848d809b2b2fb40ff8cb6993719342f886370c2e326c242841b1b27052c0f44b1382462c4a692c44d082a11fc2824c75895e36420ddc3111a4905b6257851b0c6e2cf42c581bb02da01ac63a4c35897230d26c8c5bd1b1f16cc1054cff89d600740d88cfe9b1b058c0de477786aa0d443bb4b0d998a23344f0812707f212d45864d8b8612360a662c439086a2342586cb6f161a18f42438cc49b130e6c5ad4bbf895e2efa5dec4eb177935c60938d709b0f049c3f64d85815a34b26c1c3610f6136061b0832c92ab23246ac89549aff049c6044d7d824e1fd268bc4a91a2d2ee62548bb89af7049c3f54d7989462cca5dec1af177935c628d8b3d0c1206ec6b882a28b0b0694056858501dd35de02182489aeb029c63b4d738952328268bcc350a36120c68b4d718456029c1994c7b98f606f2604c4af181135be0ff8b1a9adb064c1054613887a16f22f4cc670bd2184a6b5c1270fc535a65948c669acf02c418f4b1789d62c5a6b2c30518a12f560d2800917a9358e0588cea9ac30d1c4ab4d5f824e3512190c34d064131966328324839706bc3aa84c503a233ec0e54d5d8b3206f26adc4b51869331e1888c9c98a312b46284aff998e2bfa6acc127199306940db42c7846610c425686530a3633242ed8609058e05846424ce599ca13b26abc1ef183d353e2178d4e981330242764d5583de33726a9cd53087a10ec45b4d5391a210fc4e34d51824e32126a7c433086222d26a6c347016a33aa6a5c1ff0c9535262cc81ba99d730bc6754d2d83fe34b222fc0b5185e117a18bc3170701351e0358184896f10ec25b4c35895e2ee2332c4eb035e30d2112c2250cc935161dd842f16520f42663c1a5198d329e1dd842f194d350e26384a6979713ac5e54d2396d206e40d2892c8f8f03743e3445f9a462d1a1d3c50308be0e9a6a0cd3f135e0d5c3c74d3f86a20d543ba4bd19802146a5d8c39504862f422d3c5a7096a2ec269ec1f5183d34ee25484ab124934660ff8d189a73005c0ac4d1b886a346a69bc019002a030a69ac0b1037134ce25a84d29a6312c428584fc98af12841f24b8b97162d1a269c0b109a52fb625e81ff0a091ec626183368d3312bc62b459796d2165c5b7437d8d3211ec23e841b0f620df234cc64d17da17c434c4bb382b2006c1584b41896a0d1c5d98b4099d72d1c31e85950bc633aa697c489063d34b628f8c7699b316f428d863d167a33642684c07980e0c8a695c615034632c2694c62708dd349e17a846e997312ec65c4d2589860d9c19b4d2399a618f25a0c30519350c5618a84a6863b0c145d68b41063918062f886009a4302bc2694d1f802a04ca60fc4b1183d11ae1d6846b0415347617c836d0769346e1fc8b7099af335c57f4ce1834a02d46708afe9a332f2457f4d17967a06e268ac4a9095a243a627c44f189d344e1fc8d118b7a18f45b74721816202d43904bc5883210b45e24d0d864a318c0de4d0b895633262178cc899d70c7c24481b899930eec5f64c0f895a02d46074ca1896a2ee264fc43513d12dc65b884d487d70fc41f544b787e612da003c097000d32162178d0c989b0bb46854c49813e33aa039c02b00e530861378c488c33113430c4bbd8966328232ec0930cb92e660498b98829b063c0a6462d804218b25dbc38d070527ce1c48d008293046c0a449f187323322386c42f18991c161f88c208dff07fc5a646ed871a2f321e9c08f07a51276032806913e6019c24e89f08dd3142c6424699890a0df22a9c35f0aa51a4e03280671779161659f81b889e70bcc1d340ed8ae203b2162c6930d3212bc215806900c61bb431b8d11095e10ac31b8d130b0a13e427982ed076a0d7434c82f1085601a403185d9058e1ba416284af0a3618fc37f42c584660b1237fc701193e1c12376c699085619ce5db85d9049d1626093816c858b0d0c034806306c61bb4178822d058a175c2f28325016219ca2c2c69909f210ac034806300ce1c3c22186af0e1a049c0b685890b0a163459e85f10bb60b1c11582330dfe0c2c19980a703790c2e032806906060c2c1be87069a2701a40338419085612bc5e246e986da0da437682330dd134462ec82c48d331a64257842b0dee11043898bc500d2019c20c46999a221a4422286989a2310ac0338063024e05b42c784af09d905260e381489a1f128c1f44d0d84663132682c42d086e10d44e349e787f634121fbc3fb07ee0ff44f34d0b84d233c24dac44f089a26d2684c85107ea2132683c84b1a0b0ff44404843846608c44214c4180423102681c109032204ea680c30b070133fe253822319fb0f1c00e4cfb8232055a620c08f1882014a67cc4c707c9177613882bd005a024c170821b195e171c2e485c10bba08dc1a482f68a2701940508512994b10ec1e744b7896e0ee465284d0987f) (ReplayFast.packedGroup 6 0x12b46d784a5034606bc4b084bd17c6277c1828c9b0af222520b6c1690f1205b4467891f1b5e049c0d78c0912b50b1e0d284bd0c29084e226841682db17a40b487890956215c0b688931192146c2f28c6b0e9505b642b81690bd21e2425584ed0b3636bc0d181af06f20c84255830509da166c0f983bb042618c41cc8c9b112a12f4208816d11c1084e19082c70425215e6d784a517c51e2621e842f11a91d261cd8b4f0bc116462268dbb0b22105a2f4c169121e07cc46081270396302466e894c87d72df417b4379924e35644b24321887a12ac48b8b2712a9084e4828d591285061e0c3821285af12e45ea423d8e1a0c6c0de41cb887a10bc45f416f86f2164a0b4c2d710ea0b5c0b7891d02d2072c4ac88cd024e10f40d284ab191d05a616b816f1336233448e81f3024e10f425586371812162c4ac88a302d105be0b786ed09560b5c0f9823d0642230c459829f089a329a190c3971b0208ac21784ab03e6193431b85ef0c221c340938911161e23fa11ec42f095619342f78dbd095610bc31b86110c9a17bc19081af137608f44888d51137d0c8621784ab0c6e146c3088b3d06420fac64282c7024e24421f5c8ff1ab224f2190c749120d08f62558d9910ad05be37682d703e605bc0e5823d0fda1434217832107d6049c286842f0956146c6af8c8d07de0fec0d2861d12690fae1dd842f0956236c4838753097a0c1432686310bd217bc0d188f91b4218741ff891a864324444a78321024e069430e83eb07fe276a190c9110f1226ac4e5812701620c820b7c2d70fda0e6416b883902de049c402416f889a10bc255816f194d17a621783fb04620d342f44749917635644a344d58c121c1216bc2d703961d2426a892312be1e440d286ed047a277463689d4915b029c5a444d58e920b5c0e5850d096222dc376823d09aa201a11ec50d09620e5c651823d088d135625785bd0cbe07cc456839b09aa36ec4a448ad92a21e2c6e589cc91570e5c438474985ae143425886ed11ea234445684ab0986072c286851b167a17944558749122a0e5c1b08d8109be2fac11583ef014e30023a4cc6b0e9124564a58d59117d240e0d28d3491eb202c468c42f03e6377245bc42b162e353a456c42b162e354a455c9531ab2231a11ec3990962130c5c7830906c236045d884df17d608f420280b919fd21c61b08bea8dff0ffc30e44738e520eae1a4880085af07cc37682d71b3e0eac23988710dfe368c43f46ff8736271c48084af0b7a193432f85ef0dfe24fc0d78b3302961134453cc2d082d21c66cf88c513ba270448984af1b6d11ce0f9899f130e264c6d284af11e10b1e14f82c6875712ac16b8d9f0dda07cc45384730736377443888b705e60eaa438c4ab09da163c2cd8871024e05a40a58d9b166521c62de860312060bcc45644738dda0b5c4538d9f0fd621c4255844d08e60bcc42a48a79b3e229c1cd84ab03e637746e383aa914f12ac6cf8985132a23bc45381271ba218dc1f783fb0c2225ec3868c850c3a08ac4c584f51b011996179848e89ab113444a42d785ae0e6466286ed0cca135449188d1095e22aa26ac6ed03e60e6466282d70cca23d42268915111a12bc44a84d5171e22f248ac1f30732331447a844d032e225448a83611baa2faa48acc75121123d6462891311d7065c63a4665898612c40f9899f132623c41cd844d095e16f444a865f131a36ec65c830906c236045f580b9017624c44ce866519fd22561cd84ad0b7a364c32f8c2c85af12ac66282d7112a0e6c4758ddf0b7a197c37f8625113923ae16b84ab1157065c6628d90912b1bb444a87ea914b0d24058851b16921794697489585ae12ac0f98399198a1bb427688950b1e24540938c0902d2254c451c14b18512256255844d194e05bc093880285af12ac66286ed11d6229c455839b07760b5c452897f112a18960d78dae85af11341cc81f3171e0d846c08beb0176228c11e82d71b521892475c4ab073233143768c95073623ac6ef88f50ed602c46434ddf83e633146eec4ab077611346c9c64d0bde364a4bfc305073612f46dd865f0012068c6d748eb8732331447588f5131e049c5c78d81130208ac1fd8b2a91d712ac2618399096207cc2268835171e0c241b08d8117d602e405d823d1b5233fc31282d711d625fc1f88d5e992b12ac4ca876711de11340938c951316349e0588ce4992b2e3c6c0897b04560fec16b8c9518cd0b5e1fd8d2682df0a740cb84ab09da163c0b7806b02d218dc308870d082208ac16b84729bab0e640f98d81017637540f34ddb8b7a37662d98cf2998b10b466242a384560a8a611cc23075105b6093816c9baf0eec20b4dd5847a36a226ac8b109aa1d1a57ec19715fa16dc1034dd3992a11da16bc2ed05ad135617a84d49ba312bc4538d5f1325373e1048c2b985606e26e6c22b1b011d263a48d590eb931861cb8c609b9702c46da4dc985e6302a6a2c4ab1a890b0617882c09a1b02c46864dc785e62622582cb05168d16de29085b69b8b065c41a4c4b889a312a2e3cb590b8d11ce0cb847286f317c41bc4dc38026005c061462f8c0e18ba6e0c03f01f936fe0cb84709b7b22cc58788c2986702c45a449bb93962c3c4dd46258c4e189409b8b010a0611fc6194dbb889a12f42814db9897a113431c4db7832e0bcc22684729b3b0e6c2268d9c98d7))) (q (q (ReplayFast.packedGroup 6 0x2c44804bf38e521cd405a871897df002c1284bdb860a2f6c1bb4be38ff635ac41d4bd584d2097450d4b0988622c225e6c3091a852f262548b1a97870bcc1d64bb7816a2d225d9c0ad1a2d2ec625a865a974f12ac6534b19888a2c62464c1a711912dfe1f7826f19e12df624c8d0e96ab28ac1e68a36870b0c241ae833c861b07bc0f442db86220e1211fcc0d047e0c3416d4b4f83e236aa5a2c15303e201f40c14b41835602a40dc493583fa24d43c4492187f20fd44904545897215146644b3b9b0e21d20dbc487036d17b62e285ec85fb0b3417e4b29831204f258ac3a305fd2c3e1698ba8961b024c4b082b7174d2c161dc8c5c82cb025c0b24b03885e35a246dc4b911b528361a783f90ee927e61fc89a692ab1f3c05887b2805f00bc4aa49e9897a080c32d49e5872a26124f1c3fb0af32bac2bc8ae8810300ec04049df854e2eda0d4c1a903711f6e1fc87da93b70e6c665430f872e0c3a330cbff071e0d74021832c8a4f080c0d681de86670e5c19940cf87b606440674505811e015a23cc42d08f2185c20a8d2508f6149a23cc6610c6e11e428249d7845e32924e5c4ad0b7926ee4dd888107e222124e3c8811afa20324ddc3f907ea21f24dbc02100dd26ae05080e0933b047c0aa499580420152458c439086a22c20f0c1ad03c1262e0338065148d188e0fc84430c29114608c8144873b11441ce8502826b0114311813491ff142c47f48c1815e0c923a2c3c507d117f62fe8745068e1d0a45dc8c1119e0d243a545fd86aa0d3c45d43a1874203842b185fc930b139c2208c1e861f0c3c196497f895234420ccc09905c6066228fc0450a3d25ee285836d09bd146610e80310a3125961758cae92c30b9410f82508a93008c2a449558436097c18d823692a7108422c4935926a16ca48fc3c3123d251e0d38da6927b02641054423853a108a49ac5a5034e0782499c35511a924be1318aea924f0e5c59d492596523292491c91f02a635e248fc443178515ee084857b1a0524761c88d1c800f0b8400348ff898623fa1d7c079075d246e2178dd6922b10845d94911885e319a039c09100e524361c38bcc862f0e3418b4907895e34ea0b2c275004e0152090c90702ca04846c749078b7a146c2d98b3d1b1a082a309c4ab0c2523fe1b284de91f302d45b448f596aa2cfc5b448db9792134246ac0ad18fd234618280af119b0c7c5a28b54919330ac3c448c787362d321f6c42516220fb245fc4a517e50f8e1f184a6916f0c1419148af89920fa2456c1a710ad229e0ae82069123052c5914315898e0c5242bc1fd03c11976016865c8a3f088400e43738a3e06da004c5a500120dcc0f04793895e34523c8c4bd17dd1e260fe82088c63077439645078c62141a3bbc26704fa28323a9c4b516091c3625a8b028a0f25ac101893283c707f42838b7f03c51ad61cb830f003a02e419746b380f2320a0f2c4af03c9030e02180c28c6307fc0fe892e8c2b0e4c698460d8146029425343af87320eba2bcc4dd1595105e4fc8c0a882707f43fc4411895a2eb421b8b14881b049c63d43e78956344a1dfc4c707cd0de60a5837882c7058c6204379853a106a14bc363052d0b5e09387e885471834694423d87260ed211ac10101bd076e260850b06da072e1ff84de836707fc0b4c527189d037e06f8daf094a12640b4416d872e0cba0b4c343067904de18481b081bf037c09b89e1119610cc0b48d7313c504de06f8169026e27a40b683550f2105b606f813702d2076c4f441379b5e12940b680df026e0e5c11e83431a7e2fac19680bb046904de6d78cc5035e068c0b684a901be1bb409b83471b3a273209bc1b303960e6c18284b509522d1c5a0863d0c7604dc0048b0108261034453423d82da076e25a8cc51771072e4848c35129106ce462843312a230d448941b1834a22b461a416d81be05a44698925095e10cc6d784a5035e25845f189df073636e206fc0df02da24740b488b682db037c6d781b30362068c252816d072e072c1bc8343065e0cb405380bb0456076c3868745003a0d5c11d88ae83b705b46d784a5072e0de41a1832f01760cb40e580df0ea636b41ab823b11f1072e0b480df1b5e247c252816d072e10bc46781a3077623220b6c1db0396037c6d781af047a072c0b680df0c6108f6217823d1afe251a0edc0df1009072e20b816c81bf36bc0d981b1094a05a446880df072e072c1a1832f065a02ec0ed8777046b08ec6d441db8f2600741a9823b136d072e6d788d10396076c0d781a3198a12ac276859b036e049c30a41db8396037c1cb88d11b5e12940b48789054623520e5c8d1095605a449385791121037e4688daf035e05b406f8347121a072c4a58d7f117d037e6d781af02da234425a84ab01ca076c47a88570822231c35a86b3117e227418282d7168e0ef41df863d0bc617cc61f831f18aa08d405580de8e1b049c6a4870c915b0d0c456832e919312ac6b848b7961a2792451c4c7094e22561e28cfc847b10bc25581270a362cf4304823c8c6322ec1a78744866b029c19a4615986a22722f4c4ab1a3515e621e8ca086f30de420bc4ab085e3282208c43d095632821bcc1690f1205b41cb8309101a1fd4151c4ab024e146c3048b3d037a06dc053848705460cca19ac22b06690c861af8bea82db05a40f9816d13c6234c4eb89e90866) (ReplayFast.packedGroup 6 0x77c0fc81f100a202443a6871b0ead024604880db11d2031c47340db91a21c6c48b4091921e1c6c472405183c202b446485a71b0a080402889750daa25cc25a8b471b4e2e2c31e863b0c8a12240d585690be62c042ae80f101b20244324851719960ba41bb40518402361405688c919d630bc36f896f12f231a42f085eb1602157c2cd80db01b22d0402886490a2e140c1748bda8b4f02b43a7871d041225e42d985e318d107863af8725016a07842d380dd0f011d7e3af8787128e1d823afcceb0f1a1d8c63481a701ba17845b188568e9f02b438e897511ea273a38ec2090b6616d42ca863f179d0ff61fe8b708a5f14bc63443b386ba0d940ef81f503f21c740f8815b076623bc47688f70e9e031e05780c687671c743af899713220ecc468876c8ebf1c7425a87af0ece1d943af8305016a23323d7c0ad18fa33ac4b3471d8f821efc3e287af1a661c723d6c71b0f591c963928955015e02b448747258f0e1c9405a875696b707f43268b5b16c6120c42b4b658afa2d9212ac0ad04aa12245a44b55834e30ca5a6c4ad095e2002515c43510b1101620284e08b4f169c456471b94562f5a2aacceb03c307843dc80b10e35078605a80ad0ec1077e0fa81f9121a04120c7c191031e2a62064c1e103be05fc2aa80c89637080c5a64b1185ea0bc44df4a3d887236fa4ffc9ff14792bb61338bd495cb12cc5e64213885a084a2abc4e70aad0036170800c8c47139c3114995811e2652282c0210a091d162638744948b034c67a491d8a16247229fc0f30a7d0a2e145805a9317018c4c546618612198250cc1f5170116462168590936f10b46924589895a2c9a163c4af058d108621e858884ef057c4db427188422eea0e6c1cd143209b4132825f142d07360e68a4504ee09c450e4a4595c609ec50a41cd839a2b92521ccc1159d290605d80b9112928fe254851a866312a431b85bd0c2218f4268847f09060f3c5a4822b014e0cc251ec0df1473111458b4a37889e317a129c39b04a528d61ff8c9294670dac60b4a31886e36c2517c4ad18a509562568254866f131c19b4a2d888a2f2a515cb790f1107360e68aec93d7113422789ea9223110c58842a3886a11341518910865b0e541964a2981ea083c0824a27865617fa2c0c0670b01287e1ae83388fe33574382466586c22d4a2fec4370cc911be2568bd8866f0c2419b4345868a17f423787e88b3b16740e1446f88de1f941ff87f093ff110458b491b897223562548b7288df0fbc23787ee8e870c445f2446f886a12b422786510c4e197c23783a5197117f61d185fc868b0d141a98742836f12bc31b84ed0c22166c0db83d0914b0d545eb484386aa356a3f0c5bb0f111ace2de86318b661e22300c4af1a4d173625788a482cf17340b388588bff010c69b824a82cf059c2e6822d1095173642181668aef143c6514559889a246a2a4c09f0a910a8617382a08aaf110c69e453f807601f228ec39b18450ea61d4860106ed144e2148cab03050f8e1fb8d0887bf110c0a981f103050f6e21b897e867f12bc58d42ad84663292144c313067909560578bd883db006400a80bc83bb2a1453480d1141d073650c8275143d066e1e1840082f313140e64171834a23520aec44302a610a20a0c441088a037a09fc4450d65047608e81468237110c0c2411985620ab41c58380819f0f841f140cd996233ec0f6404987ae0502001ca390006289a006c25d1711000e0018a3d05c20124516817913fe28a451a80970bfd000e08c8a35144e003452180030512311a001c049145a070406685570a3a012451681c10006340c29f8095145628bc5188171033900360248a2d0236289c51a8a3903820f6c13780cf001a04fa08dca4105d628e208cc25513fd012612a8049148a27fc28985768093289c08c8145037e09544ff8a33145230f45208a350336012208cc111023228bc08d8a2903da28d451981dd067e28bc5158a3102f605743f0419b8aa215642e685cf07be041c0888119145628bc0a6815b02ba066c51843df828e0f5c1ef8a3914860bac13781408aef28d452086310aee14045224631946a28a408d81190c6228ba2bbc14707be290c51c8145037e0f5c51b8a3f13fe09bc52082eb144e15dc0a04a3f9486016424b803716aa1cea51bca3f148228e41758a37144d18c60f68630946f051c0a283d707be06fc51c8a43019a09ac2ac85cf0281144e5198c470a26290c19f8a3108ca28f4144c2890925144e23185128aef172c59780cc85bf0b7c10e825884ab15dc19c4179945a31045188a3902f2290c2bb8a3f187e28f458f8a37043609ac1ed818916f628ac08482548aef05e45218ba118ce28f20bcca390aee05e451345779466144e19f8a30827b15dc02b400b80160034065855502790a361118c3882f331d45168189009a05e451b821b16f6016402f8a2b003e0a340848a3d05c202642898a2898eb31d452283df028e004c02c4c75988228c402f828d08ca28f2633cc4108da28c262ac09700ad310619f8a32987f0fbc1768343185a0a4402f4c2d8072016250ccc2d143209a45744c2d84ba098c511478386ae0d443c149d1869e0d544e84c2b93320d1c4c64c2983fa2092606cc0d1262080c4b44c0d83fe07f449648bb93221f1405a88f68bfb17f445d4a3b947629c415c8a3c94770af415a8a3a9813)) (q (ReplayFast.packedGroup 6 0x140e26781fb026e0d3c3df81fb06aa0d5c25c81370a06207626886470fe716ec64c4503899e26044cd8b8f066e1d4c4c489a10456140a3dfc98f0f5307fc46d4503896e267a267c137085a25fa0fdc503103a140c39f81fb0a0604dc25c84cf0c7a16544058c790f5107ee497883f026e12e426786470b7618f42d285950a06202c48181fb0f7e219a0fdccc90fe607ec41647bf826e12e4267863d0b2a140c405892f0f7e037a497c503125e202a4bcc43510fd24be41f81370972133c31e85950c8e16ec4978d0516e120fe281883e8ec310b42de4757833e06122a9c35d15ad140e09b8502847f28cc11f4495892a154a193c3650ead09de0478276814b0c9c052462f83e218ba194c0650ec103de07b832901810486257812082f307440bc48fb8956146a2bdc04b0af508fe1ca823e82e312e40b8454981ae152228cc44316890ebe034851886f310d4216895e8307060c1bc83ae8ef71d6c05687b48ec7088c021824c8eab08c4117877a8ca3065c5c141758ec6194209bc13707f20d8c40c413782ea25e41cb86b5171e0cdc6828137124105d60ba875512f20fe4254887f11f616f432f844d17da040c41d417587f2133461388fb186901fe0ba807e92fb37143f4497992f230923edc3f50fb525e626689bb12f20cdc35a497986c60fe443187a5103223ec4b3475587f21d5244ec9d513c235343ee47f795060354504449f83fe1fda248c491093d0fce41d83f3107910ce219889b085e2272219c433087a257a4b9c3471ae525b605a8c6492cf06945db49558892276a1c2cbff03da0e123a6c4450e9924de5c28cd692672dfc6108a1504e628723bbc777141e09bc567492989720694058834f18fd248e1ab834b0f091ad626681de814b0294061423b84761ad208fc11f02f9246e1c384fc823b22fc08e48af86120d023aac9d10e751c8639088608e1b35ec401433786be0cda20fc41f0529168e1cb84a114820cba2a9c4a106810e16330838489a712d41cd8b3888c319841ae83858492337a1b1c3f9099a077c23084cb06c612d41c28cc710da1cec2698d2110c5134e26689bb099a077c230836307de1e9439d839309a6218c2a983210cc208ec520855d0d69134e25a846106c6331c43684cd09a6309a230c46110e915760a188ae88c313342ae81df1056309c39d8355034e12d46d384610b46029c436886306be300a230c4b507361c342308b388abb189443a87550f49119e233855c8eab246c2668c2712521d54491843911f6054c3f74929899a309c6a68863124613ac266842b087210dc3f7885903e214443a649238e760d545d9491b90ea1e942668c271056069c48bc4b512661cea47dc42d10fd238e0d38bb70f49228e0f8892286270c4c45147c7834a2c4a234c1d515ad1176234845d1b291efe6ba8bfe8ea70d7466f45a3869e1efa198c85103be245c3a988e30b46246c47183310b4724dc47d82030b4627cc3e348e391c625b248bc1df0ea6245c4b78b6f0c8a181c4f98103135a255460289ae922f25bc48b40dd81ba2d923a9c75311fa24ec4d989a9086a372c3bc47cf816a338a3a9c753134e27e44b747538ea60fe44b787538f9e24dc47d82031252259c3a9492991f6165c05887748ea730d422e87528f9f25b449487cf123710d448d496f886a25fa453c399114d1f1e3e389ac92cf28344fc49278956317246bc4b3124d0cc61fc833111ad238e471833186120cc24aac9b31a7e26ba4a3c437086a268a497ccc9024624966b68184830707e40c1491792da26cc4be83b3126d23de0cf817c8f9f1f3c4b748f584661dba476c29f174d23960568cbe91a3081c0a58193030123362228d3c914f07e403c80fc87db0f0c1f647d583ee0e644c247cf87f225b20c1c44500f2060a317c1531af20572154c1f318c20aa46d545b796ea129a2d0ccf30b6e28f229dc62f1461058622184fc829b2d441d6410b8a7e03cc05e80c1014a1682015c02b02c2042c037853b02991f0628684e2846f086c11b47af896a1eba3dfc0b118f91ee62188c6e8f672cbc00347b187122ff20fdc1fb114e2bea3d7c43507f223522b4c1a50ad106160fc8079088a06123d6c43b077224923c6c32b01851e1e0218dc08edb1db4512892f15dd127e2518499093e129465483e888532674214476d989a2bb451045898b1206e42448c068ecf10dc6454765967620123b1c46108da2afa0efc1df13ce21423b0c06300d2292a23cc44d08f11d7e3fa819710811d5e18887b0831b0cac060414f821a06340a743bf895e02d4672433b86760efa3a7c2bb056a10523a6c4b317251c760f78b32807300e4126471b87c6100456b465195e6118c55c4225844a313a2cec59d041119266318c688be712ac32845e189562c0a2d3cb4306f515a625c8ce28abf12a466c43318952346c21a8343066115762348cf68aab0d1c634405183ea07e402881048a0710b45b843b383f6236a1bbcb7916dd0ba621b8b2683c302c446441df87f2341a062c019002a03120d5c1ab087620ca0d5c437130d05be25a8ce281b723dc06d83f911e1036e4bf843511e1014602883430671024606e8090818f10dc5db409182de2da202bc25b00ad014619c81df03f207c41b2835d0766014404880c70faa1c943e7852f0f79031e38d85550f7102463d687b280a30ecc1b2835d06c6) (q (ReplayFast.packedGroup 6 0x16545b185b311a22c8a2c4c4ad0b111e3e25e82031b11134605684d118f112de2578c5b090e2d22231c363103211760ff845d1792118c25b47878a0e1ebc606478583fe203a3bfc013173514661a485188eeb16542f181b90912359a0aec1b102b91dc62168137189518be317883a8edf1f3c02a41898312339a26ac43509a9060e21784ab0bc2351431b822b0246185c0c14509895e10b422684790b7a193432f8b630a120dd4456476b895e33923b3c54f0b8a0bac3aecbef0195006641882251099004600880188eab113c2d0474b89ee13d407e44e395460bac555440589c61012317c1970fdd165e274838b119914666028b4b18d1112e2258c5e8a0712bc40344d1967e03c225cc0050e9907266288485124d047626284b1023a0722251c73304661cd2189c3130e4d10a63d580ad0e95109617d8ae887eb22fc5fa4179835e05e205dc39701761e1c19943f389561eb21f4c43513010d3e0d78be68627049c394430f889a202a11dc39709920c841af80bb14820fa40a1823a82c3139c0b042a99a8a202a11dc23b061d06c600d8d1e82e30e5c15480bb0f0e1ec209cc1a317cd031e153862e802f12e43e38015869e216400a813712fe341400ac017018e10dc09c8015069e12a40b888431a961d6a0b8c4a91a96255a063c34f100d005e0638015086e005c5ff80a7069e157c5ff80a7071e0c240d88b490eaa068c1254017869e25fc1b18016818f031c09b897f1a0a031e21b834f002a04e44bf83ef018e005c40c896707ea274c28188f4802f0fbc25488dd0972005c49040c787de12a43da84b90fb6005e0ff842511e900560e2834f002a04dc4cf843112fd00560e2834f11e200543e18769015a005c4cc835502e22ecc498843f06c622a464082ab12d1005e0e2834f0f8623c43b480ad002a12cc5ff866109a21dbc05e8969002e028c18983f30b2d00560e2834f11e21f0c00a8137133e10c4214898c802b031c0e2834f0f86263447880b519d630ac268851917ce0054251890d02b913460e2834f115210fc2af83631b6a24c2063c1c5069e1f0c4b488f1034e031c4c643b384660c8a1a7c34f06c625ba1a7c3f90eba204425c84a909a218f42de875d1022071441981fb116a1ffc1a782ab0766208a3aec3f90ed5140e22481ff096d11fe254850308fe317238ec71d12311d561b1895c8e3b1e3c3eb8c7912ad16de22182c087b710d41ed4599824e01b452944d38efe1e14116877489231d543b8438586ba0e12214c0b50abd0f6e21b89008217139c214403b8076042a1a7c43b0f3a214c1a78810838b12441fc8491038a04dc1b183ef099a26ec2cc8875052f218c4c38972838b124408183f90192124409b81ad07b607144c3882b11c6218a0e2c0c9092204dc1f784cd07be07145d1829703bd0aae28c81c50ede00543d8815d09462f9a0aec2ab02b912464c3897e835b12cc0d643db899a309c4b783da88a3054c18643db984a0f6c48041ad89ce110c46d413986c625fa064c0c906c606b2064c4d3035a0fe409b83ef0b3204e409b83c307de131c45a849107d211446b9875d0e3a03244154139916a040c09c45998922092a09cc13707860fbc263849107d2114438e81388a4b166466144d3899a26ec0d6442383ee24e2160c7670582112421144b789522ec21ecc2f509a50d3e25c84b6867710dc21c88b2838b146401f83de8387143c48d41ad896a22d446a40c9895213b42d685251ae612d410180c90cb504e625484ed0b5a14946b984b5105620643d280dd040627a443689f301930d0c22483ef035a070c0e2813907b2032419d834f10c9144e27385b682a305442894979885a25e24c7c2f30e6501fe01e807e931310dc4e14987886e28aa4c2c439086a1fba3d6c2330f5914ee29d8bc293030fec1e74959886a25624b1c42d193d135626a851a884f064c6a344258892196a1e4c425084e0f24155476f8a3200ec1ef42f185e21dba1eec3b907b925761fa895c92b310e44654941887613b247ac3c319f1234e2558b04818b0cac062481d887210d446947718ee223d43ba40c5818a20723a3c439086a1d1a16ec30105b924e62748cb4836710dc0d9477d95f21df23fbc7f7158d24ce21b84351391193e273864e923713a448d4229855e08a245ac439086e10d445a477788021dda497c457125d07065428ac503822a9a497c9b515b123ee20488fa8627139c1e1831506260072125c4e707862b9200cc01904952146497873e8efb269417989b08ee725fc428476f8ede0bcc3b942f185ea0bc43be482d905a281a497c7390e66368c39b49038eee0cc247dc51f0661236e1c78b30907f2aa406a8a7c905b2a8c1348aa6903b010c12547cf80460084001476d92661db23dfcccf1421147e28f87bf04fa09cc50547bf942209d456647778eee1efa2d1ca430b463334507417582ea2bdc55e846515e11efe5088ad504d22b422d1cac904ba282a28fcad5141e09e456543cf895a18dc3088231079e121462841818b462ef209fc185030227c409f8113008a088428f8dad1a711dae21d897e86f304dc2548b6f0c7e0de428d475d9ac22522281c4d10c7e23ea267c0a7114d12de0d287ce866f025c02a41fb83f6133c281875d06ae0d3c1aa8939129625645c78753066e25041158963096e257a281c4cf026e12e4281881d0ed5) (ReplayFast.packedGroup 6 0x2aa40008a5f140e008c01b80530a52153c5228a7c8053000452f8029013e2a1a014c00114be00a401b8aa7014202fc55480d30072281c4ca852b16b202dc18c862d02b6062c159813502b6067404d4039954e02fc55480d30002297c0148037007202dc2a685af018900e606880a1044201c41598319007101c65538aa305c202fc55480d30126000452f802900e214f42ef807505ed034e1328aa281a302fc55480a1154e000452f8029006e2a9415b80d1140e034c12d806081a7000452f8029025a2a9a068c27b031502fe553800114be00a401b80bf140e034455282b7105a062a068c007014102fe24b80a1954e2a8455187db0cb9026e5038a8b006e058c54d408d811a0b3c5d4800119da0b3c110803f04990236167803f044200dc123808d05fa034a046c03f059e08841af824c800f001c142827f1546281c55380d114f9001e0038aa705962e7a003c00700c2281a003c093011a2a8c0008a5f005200dc00380550a8214ac29b8a8701ce3124038831905660912046c2ed15460994408882c810f000452f80e7013e14a42b080e080e70dc458e404d84422c741658c03007101260008a5f013e0bac01b83a106e22c74550802d92ca171c32b40018672000402680d7006a00b4550804301ca00045438a7d006e0124555817f0aa2158c4d5837106ea2c745524049814200dc3208aa7140e008404780370a6a14a46218071132a2a94159827b0442091c554402d805a023c039402d81ca00041d18011155200b4145805b154e2a8c12d82e107d500b60728037140e2e641d88aa6802329f401685cb00222a8a016c037011900464b28aaa800300dc008825b0002012455080bf02e603940af82b3059a295c0168aa314fa021c03881570a69021e0088001006e096c0b980e502be0acc05f82cd14ae0124550802d0316281c551828b155229f4043809b195d062e4ca808f172d057e17f8000817f29f4552801104b600dc05f8aa281af03cc52b40498002004413f8281009102fe4b0809b811a172a024ca0715462aa406b82fe80032a9c53e8833154601245548aa70022096c01b800100ba14a401a8337140d01762e2854f0eb90126553801104b6017401b80491542010c1428a071546057c05f809b14fa1ecc065415f940e2a8c01b80f314ae26542948a7d02af1d9c555404980e60174060803701ca03cc0af4011806e0044550805b140e01244218aa68093055c0088aa100b6281c0138aa3009205de29485c509c62e22024c03713ee01220abc05b02ad05ce02e80c082bf2e6452b41578022325a069c2f1154d004600880d281af00dc16982cb14ae011c552401180ba0042069c05d0185034601b8007011b2cbc046405d80ba0ce2062c35900eb0e94555405d86be0172039c035140d017603a8aa700e60d8402e407380ea2a9c1958aa100e60c6401b805b140e009c0b2852b0b8208dc551405d86562a841a180a7006e0af415d8a5700ba281c13a87511a2e1de203ac07505fd01ee2f6835a80eb2a8c03a8cdb00ea2aa401b82d30596295c5528b1f00f502360bf8a8680f7011c503407585660c6401b89f705160cac5038aa1004e2a8c64b82370b8614cc024c99500aa295c04a807b1535011e136821f05ca32f44ca40378092281c41f804714ae01245038037154e01d412d827f1546138c550821b04a2173c299850480eb00dc2498aa6809300dc5538ba1009200d452f40499552034c53e4047806e2a9c02380f314be01241598075059a0b4c5528aa1043a0234503805d1642096c5548aa305ca00bc65d85be811b011c079815714bd0126024803705fe2a9a024c04701e6297c01b8aa707622aa406b8048808f2d5c5038047006e2a9c5878aa113ee2a1c5558a9f14fa01940688a5f00f614fc54d82b3059a02540c58aa5043a0b9c04682a080932d5c5034037809200dc5ab8a7d018a281c41f80d114be01361ae80c0809300dc5ab8aa3018a29f45438065153e0414170804d006e0bb44fb8a07105a025c0688a5f173a2a6c232818b155e150c22d85c90091031601b80f314be0314503815781a229f2062cb57006f055c53e80371542281c41f80d114be0cac06280c101fe067a0abc037185a2a82096caa5161a2a8a062c037154230b4176882d018a039452b8037154230b45038021153604b45458b5d170e3152096c0c501ca295c01b8aa1185a281c0108a9b01260114282852b0a6e09dc0378a9902b604b2062c037154230b45038a9b08da2ab40ab828314fa03440628a5e82af30b441f8a06806f00dc039c25b04ea017c503403794ae00dc0398833140e011c049806313ea27dc54f819d02b605dc29b819f043208445c68a7d107e063c068817314be03dc27e4073806e281c54d8a570f860af429c85d307a601cc232815b02be2a2c5578a99022609c40ab8aa508160b7a01bca5700b200dc545828f155a0f3455182bd005a086c11c85dd8f8e16fa147c05f051e1774554484d96ae295a1f5c2bd07d61972421c1650a5200362e2800d154520ce1708aa29023125c55445dd8bba2a8a3edc5390b9200323e3c5c500191f0e29685048f6312ac60c44bf897e07fc2278cb68f3f1e7c40080ad0e691eb6226842d18b514260fe8508884f16ec2b8820b084e03c214fc29f08f11eae257864a8f3b12bc21b864a8b27229c0538b690b26))))) (q (q (q (ReplayFast.packedGroup 6 0x1b639d85e90e8100de04080370e760244399843b0e5212ac68b874110e2130c1b084f517e2137c11583ef17a100de39d80910e6610ec39480e10e8201b404080d70e7a290401b8019045e0fec1ea85e118021c9c39f85d70c5216da01bc73b01221ccc06b873d0a460ffc286808d006d020639d80910e6610ec394873509461622036c0c101c21d0404887330e7601b41b4835f0656006417882fb045e278a036c0e10e821cec06080910e66035c39e806d03da1ca40408739131e03742918019045e03c206ec50d01b903c66bb84248103130421d84ab03b6039c00c822f17a101b606085310e321ccc394873b0e4e011c040806d14aa0d7c1958019045e1662070c73b01221ccc21d8d728123024439787290e760384075c0750e4d038604880dd8e5e1cec25584350c96352c0fe872b0e5a06bc1a781eb0e7e052c1dd87ac812303d43a087290e7612ac0488727008e10f4276859b01ba356439540dd8e5205e4078409181ea1d0428680eb0e321ca439d84ab03ea165c39b80910e7e10bc1dd84ed0a36166c06e872b02f22d4c3968b6906c22fca06ec7290e7612ac06e82c70e5a0c14275874d0e69024607a87410b2e1cdc0fa844501d61c6439d84e713ca00b439a8bf30e720c141cd80910e5610d407040918e5205e4048872c81eb1ebc39d40eb8e7603ac3ea87af0e8103ae394873b0e7e10bc0758047046a03c6638872c81d703ac081873881d71cec39f83bb0306111439d873f085e0e6425583ef026e1d046488597017e1cac39b878f0e59039e1f783fb12f60062070c9670e51035e1f8843b09560d841848a3711a60bcc1158c1d0e71034e3248c7681a3102c3b840cb83e605c2062c3c70ab902fe2758d56816f110c0a840a1887205aa04fc0ad01d5008e21c83fc8033008c41880b7003202840fe86251041008e05b87fd0142027c258850d03ee1cc408181790cca21244108845034e31b4058884700462d2205bc80f016e02fc3f240b7816e20c44078019013e143406287310ffa069425780a1097a080c410884b1b16059c42280b10dda211c06583bb08a2213a065c305091622da062c0a1013e12c451c8203104102fe39884390ffa0694050809f1692372c05388ab108902de3c280198e62027c3fe80a1017e02dc422839706c20c241978665014e20c46e781a71042060400c40b7817e02dc42480a101960d243fe80b1013e14bc63588210bd605e42dd8209106102fe3fe80b71092028440780c5108a02fc065c6ed108d03166c5809e817f1d2463540b7814202dc0818830816f1cc405080b703e620843fe80f517fe078442240b7813e0284002861508561eac3fe40a1814202dc40787fd017e20c43cd8731015a232441081af017e20c43cd80ad119220845df80f1024232c43f240bf813e02fc1b2879b0ffa031442280b5017e0d0c04f88490e62146442382551162165c4a340c5817e0d8404f40bf813e2d4c40780b78ffa1e6c39880ad034a2d24050c4351095027e42581df086a1dca04dc36316dd025e1e087b8812710dc29085d90c22275c11783b70581023611d81d2810f2e9c62f82b5124d01fe21a898880fb13b42d68b5b10ae2fec1cf8489021e2c242c0407b895e10e43294075887a23aa039c439082d01c653484dd14e5017639287af0e4501560fa816080a702b43ec404d872228b2024c0b50b11011e189873a8073271c54a403786c21392019c93d075900be216844d042900b61c88d30804710ac49c4011805a0044011896e805b004401181a10c5e04bc0ec8a8f17c60ddc105402987220e4c00a402380220fe441d83f908c500460d0812f0ebe271c0ec8a8e801b06dc1544007889e220a000caa3000e2a9410f82e514fa00440008257001a15442e882590816008c1eb845680472a8c0038aa5043e0b9453e80110002095c00685510ba2096422a8aae801b003453e40018002297c04e80370b962cbc06540118002297c53e8007154a2a8c172803705660044553802315420ae452b8029192e2e242e58b2f19e900a60008a5f013a001c55282e5006e00cc5d18b2101ca2aa412f865700ba151a011ca7d00222a9c1598aa30046295c0148c2d140d00a60038aa5006e00bc0238aa8804729f40088aa70566001c5528aa305ca000452f803713ea27dc0148a9b163e281c0118095005a2aa4017c27f173d00b6136805500ba14a2014cb0f007e0b5407d40118566001c55282b7056a295c5508ba901ca2a1c0008a5f013a001c552800d0aa2158c0708375155500360008a5f006e33d2003c0110052295c00382cd07620bfa003caa7000e2a8401b800d0a5205940168a06801b001c0068aa0805b2134014c0110002297c0148ba100a500a60358a07011e281c0038aa1000200dc5518c9702ee1dba003c011011a001c52b40118022295c01480331552000452f8aa3005a01f415982cd059e2a9c0178aa0805b2aac5548aa30002297c543809f0022295c01b80e5005a0234550402995562a1c0088a571552281c01c8029012a2a9c54d82cd00fe2a8c136804d01ca2c54024404d8002297c01b8b0f002a2a8418d807b12c900be2ee802e8053281c04b803880232aa40008a5f006e0044503808f154609b44ca8a8701ce1524043802900e62a82008caa9000201c40268011154101c60008a5f00a700a40738a868073) (ReplayFast.packedGroup 6 0x12b42be407d82d62fda03cc07902b6020c044808b00ca01a403386ed02e205dc37286f50e0e20a421b8bfb00fa16ac23e8bc082ef0194034806300ce05f42ea8bd302fe1b820b8c1f90dda01e4032806900ce05c4383818f02ee1c3a0c7c1f9031d05c60b8818f82a607a20b8c06902e21bcc30c86f8831707f4369418380ca019c37086d1086e06060f286bc82ff1b4c37985a717f505f6032806716c605f43718bfb0dad05f62f8806500d20dea0bbc4190c3e17e45d68d8b10c105c60b881570e1505c6032806906f617dc2ec8bf682a329242808a508253018c03380a108722c2a074c58b0141027e04f86a3017f0d9419c409f817e03a435183390252054404f83610cd9027e0a8817100d201941bd83390a1a12c4032806900c617dc2fd85d90ae216b404f869306c21a1c36a89ff17a61bc20b9c3670671054619c834300ca01a45d68bdd0bee185c0a88729015e19ec0b986c10faa202c5d786c682e70ce41a1806900ca0c7411683670d7d05460348065175a17d42f28c6b006d04a619c83430a1a12c403186c50cde0d841b386fd0dd60b1405881290dae05e4366815109a21bcc58b868882a301a4031817c82532fa434940e9817e1c44383833906860d8440288610ce202c45ee40bf82a200dc094817906720d0c28684b100ca018c0b982c5017e108c1c5817706ce05fc05780e90ad62cf42f288c1063e12240dc86bf045a1b020bfc06900c619ec3418685016205f6177822d064a179c161417780ca018c40286cf0b0a1a2a0b9c12902f20ce428684b106c2018c36186cb058a1344211868682530ce428684b1025205cc0bb83610da905de35d806500c6303c16284230cfd05ce21c84370d52165c369412986721434258806500c605cc16284230252201433d83670e521afc05780f1183603ba094c06500c6019c34985a90b5617642b78bc70d162fdc0f28439025105ce19c817306c221820b9c33902e21a4c2d485d917ee0d843498b6300ca019c37881e50f62165c21c86b082e30ce41b086c282db30542d4416b8bb631620abc06900c6019c5e98be10831054636484af02ae1adc0b584ed0b1e05420b5c4390d6d055e25781570baa17645b186370d261b7c0b586fb08761c520b5c0c7085a1c5a0abc4af0e2201a4031806717a61bec0ab8bc50e2d055e0328067018e1b7c0f284350e290546031806708421c52094c6850b2e19e208fc4cd00210456257848e81bb037440240bb817604541958338822b02dc08740bb97fe041405bc309016e131c1a040b79b1604b40ea8397016e0c240af805101fa01e405d816d0666125c5ff8d8b05f61ddc0a840bb872e014405b8bff1b1612cc0b08511061202dc199815f072e014407e8079096605840b6849717fe362c096821705f611442038902816f362c09680b703aa04a205bc0bb022a00141848cad023e02e437680b6825304b40af8d8b00b602ec08a833107ee1c6c20087be816f04b402883090966131c12580b70369047e08a80bb02be016c6c5812d01fe075c0fd80370a0e1fda08ac30901760cf424c8dae81770454195835d1b1601441cb815f0966047c0b280ba823f05840a9830d0a2102ee08a830900a202ec6d58d8b02be0d7408f877d05f60cac0288309017602e4376812908ae101c4f583e315e904a644a8228823f057c1ae82fb025a057c6c5805b06561ebc08f884a822b0cac1ae815f00b6362c0968129022a111417d8331023f07540ab4115800a0e5c195835d00a2057c18480bb00b602e46c5812d0966059417d811f112a045410688fa823f04b46c5815f0662057c1ae832b02ca0bec02d8d8b080e1db208ac12d00a20c2425984c715ca06d408a811e82cb0c044f8412986560d74028815f072e016c0538d8b025a12cc09481d703f6141c5608a0902ca098c5614165930624ec69688fc816f2c941e580b682c7075456a415f86be0ce20abc4090a3d05461f18401125d04d607f8510825b132c45741298a220582090c76d0031043e3a9810481f7131c14440f58a4a3562078c353182103ae15684850765039e2168dca80832db402040e18956140a06ecb691051035e1188d0c815702c42c4409391361ebc44f40918982072a046c1f902c10206216844a80d712bc19f8c7109da064c09185ad112205f2023c79f015e02c43cb40378e760244399843b006e0f9c3a040378e7600dc04880810946178439f87350e6610ec39484ab0cd2199c59589270252011c0928589077a2fcc05a80ab0a2a188c29c8739131e37245ae82c8806f024439d808109461cd4399843b0e5216240408bf3014e1cec0488733087612ac01b834307de128c26180e709be1ce44c782c900d61d2a040c0370686024439987290e7601b406b873d098202041f784df0a1a0374075872e81031cec048873300da035c39e843b095618dc04084f909ea0e3c1c4852310a2024c00c40818e760244399843b0956023403684ed0102011c09180e10bc21cfc2ab82ab0e5e1f8439640e19b9a01b2046c03706861cec048873308761ca41cb8d8b0e820fe42af833508fd020639d80910e6610ec0db872880db03d43a0403780da1cec0488733087612ac3298607098600dc1fd80e700321ce4279839b03761cda01bc73b01221ccc2558037014e02045ff85fd0e71020639d80910e6610ec39a84a30391)) (q (ReplayFast.packedGroup 6 0x230c01b800b0152173445c839717d60c246cb80a7008602e469688c91132228406f81af0a2504fe3f5803710da04fc2468019001607e4078850b072623fc05b83ef10be0d3400284fd08560f3a09fc13f10da03c4262800b03b624744bd83ef016e217c42a83f310dd04fe0788205188901ae0fe806a81e3059443940b383260bb409f40a9886a10e4462407984620062025c42d019500b61e7885e801701e441b802d0016239c3c4815d0b6500b600587a1005a25dc0fe88e50f1500b625784350d66209a005c7a101e201e44018837034a12f40ff8d851a5a3264112859d06e602cc05485b50b62012c084859f16021e445f6802d08a6002a078c0f1102904e60f881e881e303c465987ea81e301e407888ef00d212ac48940f181e210e425785bd0b6633cc03c899281e301e403a8836809b12340264079827235540b580f110e604e404d863d06c617cc4bb812d034e01e20b5c0f110e604e404d863d02bb17cc48940f1806e04e40e887c102d6200c19c83430032217c0ae80770c0603c20b5c6650273059409c887282cb1ebc436413986720d940b9801906720d0c1b08139100a1f444a78861034a25b411889d882730ce41b0816510061e840b9801906720d0c07881390c0601dc4a2416586720d840b9801906861ca438f87810eb206944b682310f150576374886a82af1ebc41d845d0f5105461078c1e8117113c25d851b0cb617cc62f86390c1e189c1ee84710322022a043c3bb010d04f62578d4a827331e430280f08253227440540ef8be610e445e40ed86961e0a046c3930119014e0298804807304bc01c40e987b62bfc21b893e81af133423440cb96921224237402d805a196204fc02d0af5022e0168198801f00b40074089805a145a041c4c908b20f9203ec43d036d01ee38680d680f327343e980b502dd01de058877480d310e46ed406784b604f2032c139176d018e25684ec805b00b43d7869e805b027c03380690cd600b405686bc805b019c032806301de027c03486bd0ade027c016806900f61aaa034c089005a1a42033c0790cf601e404f8681095e00b40948678805b01f403b86a3010600b4033886100d2159c2f8830b1b0501a65da808280cf1c1c032806900c62eb42fd8571178e2012016c0770d36019c351850b010612c40328069005a022c0288161071e1044380408b80ca018c0768150805b032c2fd857100a2110c351849d00ca018c016808b178e1b02065c06500d22eb4028808b88861a8c28584b1093a0584016838f0de1019e03b806500d2019c045861f0bf2032c074842d06f903a603b806900ce342c384408b80ee01a4033808b0832032e03280690e162eb450f8702811701a403385f108321ec4389408380f201a403380cb0bee185c04184190d1d020e06585f90116020a065c6a300ee01e4344806500d22eb46c58686810701e433e844300fa1a2c04f868100ee1a8c24e85ab0cc6020c5f681f102a6112401683c8811701dc03c8689019617e404540cb80ca01a45d6812d0d0d022e2d5834f010501f603b8079013e0194034808b0d021a241bd80cb0bf619f42d68083035e01f45f3868e80fb01e403b807d0d11022e0328069176a159c2f8837b0ae201dc0a0870880fb01a430c407780ee1d0c074809f01161b845fb84370bb201f20a8c4ab128103a60328067011603a45da856716c62fec2b685d90ae201dc034806317a6050437b80c70db105062558cee81d3022c03b807900d2018c07480c70d0a1a34255843b039e2f4a074c0790cfe020c2d2863081171a8c193869c80ef01dc03c806900ce022c347816d0105022e032806900ce022c5da856d0ace185c5b1841917f61b6a045c09f00ca019c36886e7085a0602041c079013e0194033867f17f61a0203bc6a300f212740f880770106022c3878387058a34c2045c07900d2019c20c86210ae22ed433b4083811610b40ab80830d09022e34786f9176a2eac5fb408380d2019c5da856d0ae2185c041407d849e1af203bc31107160dfc3518079093a07c42228d3100ee1a3c3878bb50ae2182c03e86ef01e219d203ec15f0e0612b427684350e2501de15286a3071612740f884451a6201a4033842d083217bc5a78077169a193203bc077088a0e2c11f824305b901e6351809f02021a7403c815100fa022c34d80cb00ca01a435381410d71032e0ff806500d20dec5b588c68117189404540a18162218203ec08b0c4a022c03c80df13be0544065807d10c21abc36784ad0676065c6b7407d81421a9435684af00f90286034806300ce03a421c80a10b1a176c5e9824f0d8103a6031806701d1054603c808b01be1aac37281510dc6277c370843f0ce61af20a8c6e500f21aac35e806500d2050603d85f906f5022e03c80650d2a022435489350d4902266ec806300ce161c0504083883611ec276407980f20ca404180791315020e0448083122a01e4032806302a2293a044c08300f202240fc832907320504032806300ce291c07e8153056234dc110823f02c9022603c808301120abc1ef88a3044e0572044c0790651020e041838d070212946584083810601e4032806300ce0ca452382a712a62944524850109fe113403280670db6078c37340839b1601e403280630306020c524818b00ca018c17982ff1499020e03280670dea20a4430843717f6) (ReplayFast.packedGroup 6 0x94613d801880170e04005424f8706002a123c38d0015090e188800a847f13a400540cd838e03320e4c435039108ee2618404847312ac26a42378892247c1874097878212ec04b83051a56186a109c8050136084c11ac435045d084e4028b8f00320bd4483863506a601b2085cc310425008e263830908820f0c011810a84630fec00c406b80d606d207ac0f5039905fe40288290eca31c2049c1a71b6a024a004c00902fd08be0048880808700240214039801200e2029c00900a508b60048884845300244e34227801210a2112c0091af9088e004877c84430024499421f8012207210cc00913d5085e00488ba842b00244b54211801226f2107c009128508360048904840700244e241fb80121f2a0fac00911d107b600488e083cb002448741e3801225320f0c00910f5076600486a0839f002446741cd8012256a0e5c00912e1071600489748387002436e41bb80121f120dac0090f7906b6004882e834f0024449419d80121fd20ccc0091019062e004884082cb00243db4157801221a2078c51b167a0592068c009110d0326004896281670c5c00540a98722057204dc39b016500561c880f080131ebc00488190152026c00a81230952201c6648987164d00260648d55001103263d780a910b200240ab881906c625fc45a843101a1026e04d80c78dda002a04dc0c717ae191430387af0152216404d839b09e5031e04d87af06aa1cea054c0c717ae18fc51f80c701522f5a063c09b0f5e0d441a3818b003102a631d8b010012026c4bc8985018e228c4aa800a8013026c3d780a90012218c1a38d4d19d635cc3d280a70192229c4c240c98f5e002414b809a801304b405487af105603240cc863d0b2a2da40538397064200220ccc09b0f5e229439d40c981521ebc41581a70136245c3d240b38e86002a04dc0b301921ebc40388750f4a066404d8d551055026e04d863d0b2a1ebc47c8b69170a218a0ccc7af0192026c323883b03321f84415419981921334008809b0c7a1ebc254876101a30d3c43f40b38192026c31f87af099a12a440381b5002202cc5fc88588167026c32185210c7a16541b187af02ca20ac1a7887f12f236cc05980d0819303240cc87af099a06ec0d68009100e06740738b8f0182075402389ec837706640dac7af020621d20cec1c502461ebc254881910b20ba466440c983321ebc0048807103203245c7819c835b1ebc43a419d90c624a401b41998f5e055c40c418b971e218a0c3c2db001503360668b7683070b8c0c34181845a00620bfc9750d32243a0bec5bb00c505de257864c82e307c447b40e7888a0e44073416f864e002a023c04717e505b60e68293003105962678b68811b12340464055891a01520b0c48d0ec50576246864e826f123418a410b891a042a094c48d13fd047e2468a2c81e312342bb40ef891a0a32067c48d019d03b62468b1881d3123430640e7891a2cc206bc48d044502e624684fc815b123425340439b6a207a017c1c716f900a616b8862804706b405d40178716002a004c0170012047a00bc0090176002400c8923002e237400480191246005c47880191246346200bc0171ac6252468c8834802f2f5c323875b0fe61da2004c0190152002400b87af124612d401187471771008e3d7892317ae18f46b9807701dd005e00c801706ae00da00bc017001202a45eb863d126e16543d784a90b7a12341c7850f085610cc2bb84e71a46235c3bd401780321ebc00489f30016350400b80231195005e5eb86450c0e3012004c0a90f5e0064004801700520054091802f06a2255c35a8544805f005409187af09522f5c31e80e90b7900a600b87af001202a400c8d4117ae00a431e85950e3900a61ec800b00520e5468040298f5e1c8c0178bd70c7a16542f18043063e1554181800b17ca04dc014402f8f5e255c3eb8ce110c100a6076831105ea00bc5f28128802f00243d784cd1a82077c20480d7016e0dba004c103005204dc0548009002e15a40568036802f00a41bc4009826e1ebc3da87dd034a2dbc31e863b1602005c24685a5096a143c0fa84a9088a01340e187bb00162c1c58d82030a4e103c0044029891a143c0fa87af0032110c0d6816103860e4400584b500521f345ef87c88053123428781f502c200a409181ad01521ebc2668019017225240ef854481730d2c22f40a98f5e201a021c90918ee2522016c4c509c1002e021802d00160acc0788339068602a400c836101720bbc17d886d045e0fec1228578817300b4078833906c200dc0058343015202e400c894f100a21840d280b1045a3192016c0bf01e1002e0ae816501e2002c3ea803701ce10d4054801907f60ce41a1802c81cf02e4489895113ba039c4e6416b8b4600620b2c0a900320ce41a1815d13720fa44e0415d9b1603c205cc86d001603c402180b902ba010c25583390686002c08188550bfa21aa0aec399027f001446640b9886a04bc38680b90086002c08180f100860744054801905f62c4454940b98e1a03c40218c9107de002c3ea800c815305cc0784043906e200c436804319e6184c2d94043806e04fc021800b016e21b40548861016210d42f980ab0ed616cc1198123124a26fa054c043001602dc01b885f086a173203dc3530031010e462803701e2010c1a1836706c2006403d88b88087123407884c3027e))) (q (q (ReplayFast.packedGroup 6 0x24e00b811e811f089c07f8061001a1c82045c493067101fe0608a6880db02fc004406b872204fc0044061900e00240b9800d100201e4030806586720d0c0e44061801205cc02a405d801a370a02ac231100d011605088048087023c02b4039801200140a8402384b6097c50e4019803209bc1308267142900660118a1b00322882018caef04c62892011c27104d22b9a008c0090022143419c8179068620a42978699047e10ac030401193320044414869903fa01fc2c9895880232664256801112b2376c465401183e606bc25680110c6e2d2430b848702162f9c4f04011885a0d3c4f0400f841221e43c481ff10520d3c40b4009801a00240cc400b8c6e146c30885e501d50026008800f001604a40188008801f00e402a800b095e08d431b8617001e07bc068802300c900c6018800f044e08d40214031801e00446aa81ac8023002c11a805d0d31002e00580c902ad002e00780110206002c004c2350d3220a400480cb069201b2008c039046a055c05d81ac801f003c00881990116085c11a8699014500460cc808b001e085c11a86990061003e0458199095e08d40078011008a13b42cd8092801f048c0088199001e022c11a8045088602dc028806a816f0664257823509da055c0078443016a01260288426801f003c0c54031808a0852007c235011602dc0ab80db03320344073844d095a13b42cd80b5037a18dc30b857101e207f410081c3176e01245a081a9096e121c0188415043a0ebc00785650b0630dc2418bc701c618e2078c4ad0cb6120c5db40e781a206d40fd81fd0a1211e400b829d049d02de0ab80b7035a036e0228038817b0c8c0dc84870e9d02de11a808b095a146c6098b3d0c2e02dc0dd88f901b502de06887610cbe07f44db829f053a061a045c0b70116039c11a8199017a071403680ab046608ba05ec199016e02f40fe879c816f02f404580e7016e084410681cb11920326058806c817b022c0738235106a085406d80bb96aa01b2045c18b011602ec11a8197067e07f40d640bb811607d40f286510b7608d403140b780221e4c05b823501e2066205bc08b0359028e01c821481272d9c09481bc80c307dc12380b8808b011402ac15302710116006806101a203240f88199008a0152032c05d1691018606480d1045e12ac31b8617077606bc0f8810a80ab20d40f1842d0279011600584ad0c9a17bc0cc8045016a2d24011806501a100e6045803880a708ac2c4404582ca04f40dd4039833a00e40cc84390ed6049c1174039801a0172011c4870346042a00ac14b096d00366c5815f03be362c09681d50072362c00a802302be01b405b800d045e014c115804519a207842f08b3700f60344125871a808b003402980450072362c00a815f05f6088c1248ad501f61002029c0391b16057c036801506120cb40f48bf08073362c0cc800d024608bc01c8203036d00e601c8023016e00342988ce88073362c09681d51b1604b4117802302be02dc00a8199001a01b4195854b060200e40ee4015804602dc006853117fd003600a8023016e0144006850f09720812006cd8b004602dc0cc800d045e057c096806d007310d412b80531b6a0732011cd8b02be04b42048038802b02ec0968d8b03ae0054117800d02be008c2f080d109ce024c02a87530cc2018405e84010336028c09b40939b160034117815f025a024a011cd8b002a0034117815f025a008c049cbff00ab095c07a4023802a04b46c581d700460034117815f0612029c5138257031e018463984008047362c006822f02be1d4c66a80a704ae063a00ac22b001a057c6c5810f011604b40eb80190f0e2b0a006c00d1b1602ec008400d834e04040b18015088a0b443a9800d19d100560b1815f002a0762006c0a71b16057c096821f045e024c0e7800c802b058c08082cb05a6362c0d3815f025a083c5ff8055002a1dfc0ea8023143204d2107c15f0602058a0d3c16302be069c081830083b31d4c18041a79b1602dc008410182c6057c17d8d8b025a083c05d81d901b6040457e81a683b3362c3a9822b17fe029c10181d9045d083e0b1815f1b160bec1ae846101f601520e7c21f0086084a049c06d0956194c0498607024e201403d83ac81eb201407a81ce840b057c1c242039b1608820b1c1631b16057c20441639b1604b40b141ed940629d41358a6c83d30bec11181e7950a2b4c06a805b141d07662558bd0831f073c1ea8804826b08a40ef8409152904a60da80b50389022e07f808a8073075401c410183da07fc06d40e780160672045c01100170404045824703e6079c252800a8117022c09a8128811708bc0c780d1089a022c47682028117034411783bb03e60e6c6d181e902961644659820e80ab143c0458391080626ec0ec80e700aa086422b89fc83b308b41178227033208943f8408b845e08844dd826d03b2056c255822d040a022a136c227045e08b41dc8221137608bc0ce840d0331097624884d2844f2e1408180bf00b9024e0d38227012509461f789bb12f6131440d83f1103101860308b1f14220ec456b826d15a1018656a8061142209442a9401984ba0062133c2670031098e131801884d309a400c426d84da0062138c275003109be13e801884d709bc00c426584d60062130c2730031097e130801884b709e400c4259869a006212bc2f50031) (ReplayFast.packedGroup 6 0x4e00080d50026006c0388298802700340018013010a08f40604013801a018400980d5169a0204013809d14460fbc068887500fe21da06ac0350005005e00b817081a7005c4be40cd802e06aa064c0170ead030e00b8be2801325ec00440a583b6002204ec6ff0011025648e8008810b0db4004408186ce0022039c4df001101c626c800880df142c0044067898a002202ec4c30011015e260800880ab005c4cf4053802e20ea027c0171069010e00b88f2807b005c478403b87fe0022015c0170341009600b883880431374004401f802e1f8a00dc4db0011004e05d809d0012006c009801f000613144bd802d153a2adc0c881bf01ca03cc5d28a5b004a0084294852b16be14dc681813b00de2a440838130804b2e9452d802100ad004e004801f003600140018001006e004c04e84c5038e25ec01d8ab709b60dac06080f701e628a407280b9174a296c5448daf007a2ad40158024807b24440664013802e00040e98009002e007c002804f0006000426281c70026035c14c841f09b6063407681a080270024027801f002500965b08a90803f002400183ff003e009402e814680772ae406a8a80804b002400084dd156600dc06a8a7e803f00241ff83ef0036007c0128cd30c4e11dc23a843501a500964048807086a374c382401f802e00040128109003e15cc2ba8b5f0a56015c0428654803f005c084802507de006c00f812b02b60684039401f87de006c21a84ab1815006e00d803b003e06fc04e403b801200340018367006e010454b80d514f5009e30e8008803f025401280670311006e00680031b860024001801f0456006c0c980050002009c26b83ff007605240b0805500c200dc0608185130a02aa01dc0950075009e001801f00360254013803b951a009402b852b0a6e03040728b5d01e62962013c1470012005c260800303260014027800103a6030405280c3038e02b431983c3030a0a644bc897d0686032c02a401f8012013c00980090036007c04a8003000213741ff814715622a3401380570a5614dc06080e516ba00ec52c401f9b86000a00dc0410005004e1b3829a80070324006807102b6012409180bb14ca004c06d8a03012a04cc61d801f007a29ac001805700aa0184295853707a601bc15f83be802701240098b7b1405004e024811314c60444530801b0026038c53880bb14ca01c40ad80c900a60fbc00689ef010229ac12682b3059e000c3e783d3170e010a071c00901762994024807102b6032402983ff07de00344f7829d01b6280c0d880e30026045c088811314c2298c0408a6b049a2e5422b800714ed020604a80270102015a071c0c90092036c50180bb14ca025414e807102b604cc61d801f007a29ac0018a3b07a614e4296805681b72dec0244081821a14a42bf8b5f029e020459440498012032402983ff08b6012453b80d3889e21f2024c009002e0324029800d00c201c41ff83ef13de012403f883c8093005c21a800b00fe216c3ab84450f4e01240a04071802e0024064805300e20fbc00689ef03422994317812f14ba2f8c21a897d032e002c3ef83450fce24746c3405380a6034c00488ff10e9034e0048053001a03241b3886301a229ca029c00d019210d402a806100120d9c029829081a30d2401b40c98012032453a800d00e2018412c803681930fbc53681ed04ca097c539849714d502fe00b862e8177005c0cf40af802e074a02cc4e701d9015640080090e5201541a480af15be0d9c02c8adc815f005c3fd8055013a0e8c0fe802d0c4a1fe2048c017093e1fea02ac017001200044028729016a0244400825900aa201c05780790f2e0a8c405862303421f7c0cb8ab909ba2aea048c009013a06fc1b6850b012209445a6880700fe202205bc8ff001102be00480e5015e03040388a74816b005c3fd409f8012142c1c883b4813b005c0e9800080b3002400084dd15c2097c1358adb092e284a000c03700b200040ee81e7144e05aa03dc25900f6218202cc0090002283c54280d506ce2b4a016c017020900064fd80010142005c004805f006a2d5c082874b005a0ffc08e4001806a2dec02c8c2d14d22a145498013003e2b2c04e8acf028a086c0008ac50382027a051c86100f22184402804504b23192030c06110c5023e12b814c80eb05bc004406980a202a2030c017106a12ac0348061086a352a034c017106a12ac3d8843500d217bc32587e918520d3c09c806b829615644334061802e20d446c87b1028201d42f787e1112e24ac09c814b02a615644a54039802e20d4614834f1025005e0048173002e0034036886110c610d403083390686023a00bc01700c202c401b4017801201ac0e880a3087210d405a889b08560ce403580610686034c45a8017007102d60048339000a10ac69e834300c210b421b8435016a034c00b8986816b002403581d100c20ce41a180b5002e14bc63485eb0b3606e40d1895f17ce24b205ac00900d6074449f40a386720d0c065806080ff10d451b406b801201ac286823a80d7002451a806106720d0c03f843500d6023e12b811480d70024047807f086a324c1f78a3501fe018419c8343001a030401b80a300f2095453383d50f2a1e8c03582448147002400686e910c101fe004807f0dd221d203fc009146a095c03080ff0f4a003443180b5011601fa050c6e90011)) (q (ReplayFast.packedGroup 6 0x440018001001e111401d8007003a00dc09180b10b9a007c0268017002a21e200fc01d006e1734058809501c5002e0068b4d07de007c01b802102b6008c25d800b10b21a5c42e81250d32317c3158639096e02640c1400b8016304c031851b1692317c43f86170b36179424480bc804721f4005885a803f003400f4021801a02c400fc85310c6021c4334019801a0354001801d007600dc0df8b4d003202c4432803902d100660068021001e048c00c8003003a00dc5a683ef001a018400f8b550016208a010c00d001e048c00c8003003a00dc5a6800101920184023802116aa1e62010c25509da0d242cd80510152037200fc03100a500760068037001e048c21a897900a6218c00c80b10061006e05a80050b42113c404400f801a003c00183ef00361fa4400807d10c5006e0078037003602d400f80b108721daa00dc00f006e028c3ef80b1130a1daa007c00d00060fbc0078801100e08e45968809007601e2007c00f006e000c00083ef003625e44c380590059006e00681b70c02218a007c0030002003c0468979000a006c300803680370034431823910c9003e00680030002011c3b5897900d2261a004c44f046e2022001c0370006002405880d5095e003c00681bf009e218c21a87b10d66192c2f78825007206bc03581ea801f00340018009016212bc01f8439086a22f2004c0d50012003c009c4130169003e31280b70059002605b802d016e201400780090026094c0634013816e201417682570102009c02d8298801f003400180b700262002004c4bb000a2022001c00901aa32cc0014009801e017400d80090042020400e4021801a0eac402401d801e017400d8009100a00740018021004600344004023895a1fe423386b28043003453c80c1000a02ec22d804105fe05d200ec00f0169006e00780b500ba0074007801b0ff10076006834300f601bc039401b83fa003c05b808f1009000e006800f169a006c21a8003009e376c445401b807a223421c8197001a00f45a68d90800700340078003086a006c1f8801d100a0d2406a80db01a20084105401d8012021405280670086237c00e82f9013d006e001801b001a003c5a68435100a0d2428d846f028217cc3048485090216ec301865f07a20e74061834908de0c1c28d855b041600cc32580d9032a07fc044401d801a00740cb888b1112223c25681b2803b00340ff84bf040e05f44854003816e0034007880504ae0c04001401b80ba0022007c0b7001a003c027801b0692032c03b8c2f0c06197c0258435074e015404d80cc8037003c0124011801a0182007c00d016e017400d8861003a0d0c03980d50046003c21a80110059003e0ad84f7095e05dc2de8b4901ca17bc2d984870346042c0074023967625643b5401d801a02dc00d886100ee16cc06584390096003e00787ec8037003406a801d0042006c03040218b72181c60283ad0486095c0408c9c803b00341a480608037173403b808a8033110c0a9801680270d24022400180e20002002c001000a008419c400580020ce400d8005004e124a002c001067201b4009801b000a009c016824707320e5c1a180e680270ce40368005005a015c00984fb03e603e400c83ed19f212841e28023005e007408c82d8803b00ac00e402f8002006c013402380020ce400d80228033000419c801b0032008e013805e8033000419c806d000a004c06a802d03e600bc00c84f1019e0c2427d80c502aa2e4414e845900360074013802306060d0c12280eb0485006602b82868027000406a83390036004c05c84e70936020a009c00100da00b400c80d500ae13bc0098745038e035c00ec2950141004e036802d0032004c215801d000a01b401b800d01c205fc2de85b301b6082461487890b9a1fe200ec00500da00b402b8b3501bd00665ab803501f9004e00080d5038e0014036802d0026037c59983c3083a33e2009c0d5028610ac19c806d005a00141a18013003a00345a6802319120e6c0594013801a03540098bf500ae315a009c00106720d0c00d800501aa004c00c8b4d038e13bc21583e1019e0c0c041815d007e31441158295013900fe02780d31b210066215801906062d3405740198002071c277812f00ae02b402483c3052a090422340138672029c009803f0f1a0a5400c40af8b7a11bc2d9804f01a6082a01fc4ef00ae12540744005800201b401680050c4a02ba002c00d00020ce4036802d003600fc00280ec807f000403680af005a07e402b80bb01e20014319802f018a035c077801d007e046c0ac817a81e30ce4040805f0141012602480f104ce09bc50040f1940a09a453740eb81360ea2073cb4d116a039c1cd8c8881cf21846b2809d145d010602080c881cb01bc40280e38d3220a206dc0b5009e030c30040d5815e0002068c1970fbd028e21c89cb1bb10286000816d0042048204ec25d00f20604604400187ea0002045c60308d5000619c8081014200044028817034a00dc43a800d0145016e5ab80350e95000619c8081000100ae00682448003095c0458000804725640bf4013801a000e00980030bfe004c01580010042000c02d8023013900c6464882a8057004c00185ff005600da011c0230061027650b8aeb04d62b8a03fc859024e1f9a015c06100560964574402b818201840b3825900f227c401580bf1571) (q (ReplayFast.packedGroup 3 0x244009834f009a202c3ff809700e90026006844f097610d45a6865a800b001c4028807001a000c000800700161f7c05a8b4d07de10d400786b3000a1fe44048009097614ec28e80930ffd003e00684728017001c00183ef0035001e0068003001e001c0088015006e261400b800b10c5005e00682d700f202aa00ac00d006e0fbc01d8985002a0b5c2e680950ec9005606187ef0eaa21f2008c00d000e00dc5a6800f0006004401d8029001e01fc45a800307de02c4011844f07e602fc3154011801a018401b80b104b2261c0654007801a001c00e8061006e002e05882590195001e00780030076007400c80070016) (ReplayFast.packedGroup 1 0x1a000c003800b0fbe20041f78005100e000401d807900c90006006800110022d34404844f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18477 : (runProg 6 (evenMask 217) (s18477,get4 s18477 0) p18477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h76 h79 h80 h84 h90 h99 h107 h114 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s18477 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u63 Z1562 63),(R Z6741 u99 99),(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R (R Z2713 u114 114) u120 120),Z3758⟩,⟨⟨(R Z298 u69 69),(R (R (R Z5181 u20 20) u84 84) u114 114),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1857,(R Z7243 u75 75),Z1857,Z1857⟩,(R u57 Z2940 57),Z4071⟩,⟨⟨(R u80 (R u79 Z788 79) 80),(R (R Z5367 u90 90) u114 114),(R u80 (R u79 Z788 79) 80),(R u80 (R u79 Z788 79) 80)⟩,(R (R (R Z2081 u72 72) u103 103) u120 120),(R u63 Z3231 63),(R Z4567 u114 114)⟩,⟨⟨Z1126,Z5594,Z1126,Z1126⟩,(R (R Z2344 u77 77) u111 111),Z3519,(R Z4860 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5103 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z1692 65),(R Z6867 u99 99),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2761,Z3809⟩,⟨⟨(R u1 Z398 1),Z5227,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1893,(R Z7589 u28 28),Z1893,Z1893⟩,(R u121 Z2961 121),(R (R Z4181 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),(R (R Z5403 u90 90) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2160,Z3335,(R Z4744 u76 76)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5643,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,(R (R Z2423 u15 15) u43 43),Z3579,(R (R Z4913 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5125 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1751,(R Z6898 u111 111),Z1751,Z1751⟩,(R u126 Z2806 126),Z3861⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5275,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1945 u46 46),(R (R Z7733 u28 28) u95 95),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z3046 121),(R Z4271 u90 90)⟩,⟨⟨(R Z942 u20 20),Z5460,(R Z942 u20 20),(R Z942 u20 20)⟩,(R (R u107 (R (R Z2241 u75 75) u99 99) 107) u111 111),Z3384,(R (R (R Z4766 u20 20) u76 76) u84 84)⟩,⟨⟨Z1358,(R Z5726 u114 114),Z1358,Z1358⟩,(R u57 Z2518 57),Z3633,Z4983⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z5150 u20 20) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1821,Z7102,Z1821,Z1821⟩,(R u56 Z2884 56),Z3884⟩,⟨⟨(R Z621 u15 15),(R Z5325 u90 90),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u7 Z1984 7),(R Z7789 u95 95),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3119,Z4427⟩,⟨⟨Z1082,(R Z5497 u114 114),Z1082,Z1082⟩,(R u107 Z2271 107),Z3441,(R Z4816 u76 76)⟩,⟨⟨(R (R Z1470 u30 30) u61 61),(R Z5839 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2652,Z3707,(R (R Z5059 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z6839 u28 28) u95 95),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R (R (R Z2718 u84 84) u114 114) u120 120),Z3763⟩,⟨⟨(R u7 Z307 7),(R Z5197 u90 90),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1861,(R Z7348 u77 77),Z1861,Z1861⟩,(R u57 Z2947 57),Z4091⟩,⟨⟨(R u1 Z814 1),(R (R Z5376 u90 90) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 (R u107 Z2112 107) 121),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4627 u114 114)⟩,⟨⟨(R u7 Z1135 7),Z5604,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2380 126),Z3530,(R Z4876 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5108 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1706 u99 99),(R Z6885 u77 77),(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z2770,Z3828⟩,⟨⟨Z446,(R Z5241 u114 114),Z446,Z446⟩,⟨Z1914,(R Z7593 u28 28),Z1914,Z1914⟩,(R u62 (R u57 Z2966 57) 62),Z4199⟩,⟨⟨Z884,Z5419,Z884,Z884⟩,Z2175,Z3351,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90)⟩,⟨⟨(R u57 Z1244 57),Z5670,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3594,(R (R Z4917 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5131 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1761 u114 114),(R (R Z6923 u77 77) u95 95),(R Z1761 u114 114),(R Z1761 u114 114)⟩,Z2825,Z3866⟩,⟨⟨(R Z514 u15 15),Z5290,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1950 u46 46),(R (R Z7741 u28 28) u99 99),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u121 Z3059 121),(R Z4307 u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5467 u114 114),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2255,Z3413,(R Z4780 u76 76)⟩,⟨⟨(R (R Z1388 u75 75) u95 95),(R Z5741 u114 114),(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,(R u121 Z2550 121),Z3645,(R Z5006 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5155 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1825,(R Z7132 u28 28),Z1825,Z1825⟩,(R u56 Z2891 56),(R (R (R Z3979 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z5338 u90 90),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R u7 Z1993 7),Z7808,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z3156 121) 126),Z4475⟩,⟨⟨(R Z1098 u30 30),(R Z5515 u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2280,Z3452,(R (R Z4832 u76 76) u114 114)⟩,⟨⟨(R (R Z1497 u77 77) u95 95),(R Z5858 u114 114),(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,(R Z2663 u99 99),Z3713,(R (R Z5063 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5091 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 Z1646 80),(R Z6846 u28 28),(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2735,Z3780⟩,⟨⟨(R u7 Z337 7),(R Z5204 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1865 u99 99),Z7517,(R Z1865 u99 99),(R Z1865 u99 99)⟩,(R u121 Z2953 121),(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z5390 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 (R u107 Z2121 107) 121),(R (R Z3315 u120 120) u127 127),Z4667⟩,⟨⟨(R u7 Z1146 7),Z5615,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2388 126),Z3545,(R (R Z4890 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5115 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1726,Z6890,Z1726,Z1726⟩,(R u62 Z2780 62),Z3833⟩,⟨⟨Z456,(R Z5252 u114 114),Z456,Z456⟩,⟨(R (R Z1923 u69 69) u103 103),Z7607,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4231 u114 114)⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5437 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,Z2186,Z3357,(R (R (R Z4756 u20 20) u76 76) u84 84)⟩,⟨⟨(R u121 Z1279 121),Z5691,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u80 Z2498 80),Z3614,(R (R Z4946 u90 90) u114 114)⟩⟩,⟨⟨⟨Z159,(R (R Z5136 u20 20) u84 84),Z159,Z159⟩,⟨(R Z1787 u43 43),(R Z6931 u77 77),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u63 (R u56 Z2833 56) 63),Z3875⟩,⟨⟨Z548,(R Z5299 u114 114),Z548,Z548⟩,⟨Z1962,(R (R Z7752 u28 28) u99 99),Z1962,Z1962⟩,(R (R Z3093 u28 28) u64 64),Z4371⟩,⟨⟨Z1056,(R Z5482 u114 114),Z1056,Z1056⟩,Z2259,Z3424,(R (R Z4787 u76 76) u90 90)⟩,⟨⟨Z1427,(R Z5768 u114 114),Z1427,Z1427⟩,Z2582,Z3663,Z5029⟩⟩,⟨⟨⟨Z269,(R (R Z5168 u20 20) u84 84),Z269,Z269⟩,⟨Z1829,Z7158,Z1829,Z1829⟩,(R (R u56 Z2900 56) u64 64),(R Z4023 u76 76)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z5346 u90 90) u114 114),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u56 Z2042 56),Z7844,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u126 Z3199 126),Z4515⟩,⟨⟨Z1103,Z5540,Z1103,Z1103⟩,Z2295,Z3458,(R Z4839 u76 76)⟩,⟨⟨(R u126 Z1535 126),(R Z6248 u77 77),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u56 Z2667 56),Z3733,(R (R Z5068 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5096 u20 20) u84 84) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u80 Z1652 80),Z6859,(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R Z2743 u61 61),Z3803⟩,⟨⟨(R u7 Z344 7),Z5214,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1869 u99 99),(R Z7568 u28 28),(R Z1869 u99 99),(R Z1869 u99 99)⟩,(R u121 Z2957 121),(R (R Z4147 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),(R (R Z5397 u90 90) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2136,Z3323,(R (R (R Z4733 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z1203 u20 20),(R Z5632 u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u126 Z2394 126),Z3568,(R (R Z4907 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5120 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1735,(R Z6894 u99 99),Z1735,Z1735⟩,(R u62 (R u56 Z2787 56) 62),Z3854⟩,⟨⟨Z473,Z5269,Z473,Z473⟩,⟨Z1931,Z7723,Z1931,Z1931⟩,(R u57 Z3022 57),(R Z4255 u90 90)⟩,⟨⟨Z917,Z5450,Z917,Z917⟩,(R (R u107 (R (R Z2237 u75 75) u99 99) 107) u111 111),Z3375,(R (R (R Z4761 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),Z5709,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u57 Z2509 57),Z3618,Z4969⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R Z5142 u20 20) u84 84) u114 114),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R Z1791 u43 43),Z6966,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),Z3879⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5317 u90 90),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1974,(R Z7768 u28 28),Z1974,Z1974⟩,Z3115,(R Z4399 u114 114)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z5490,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,(R Z2264 u43 43),Z3430,(R Z4805 u76 76)⟩,⟨⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5817 u114 114),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2620,Z3675,Z5040⟩⟩,⟨⟨⟨Z293,(R (R Z5174 u20 20) u84 84),Z293,Z293⟩,⟨Z1834,Z7168,Z1834,Z1834⟩,(R u57 Z2933 57),Z4055⟩,⟨⟨(R u80 Z692 80),(R Z5356 u90 90),(R u80 Z692 80),(R u80 Z692 80)⟩,Z2067,(R u126 Z3207 126),Z4539⟩,⟨⟨Z1118,Z5564,Z1118,Z1118⟩,(R (R Z2318 u46 46) u61 61),Z3503,(R Z4847 u76 76)⟩,⟨⟨(R u126 Z1546 126),Z6513,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u56 Z2677 56),Z3739,(R (R (R Z5074 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u63 Z1566 63),Z6743,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),Z3759⟩,⟨⟨(R u7 Z302 7),(R (R Z5183 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1858,(R (R (R Z7248 u28 28) u75 75) u95 95),Z1858,Z1858⟩,(R u57 Z2941 57),Z4075⟩,⟨⟨(R u80 Z800 80),(R Z5369 u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,Z2083,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4575⟩,⟨⟨Z1127,Z5596,Z1127,Z1127⟩,(R (R Z2345 u77 77) u111 111),Z3524,(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5104 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z1694 65),Z6874,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2766,Z3823⟩,⟨⟨(R u65 Z421 65),Z5235,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1894,(R (R Z7590 u28 28) u99 99),Z1894,Z1894⟩,(R u121 Z2962 121),(R (R Z4183 u20 20) u84 84)⟩,⟨⟨Z864,(R (R Z5404 u90 90) u114 114),Z864,Z864⟩,(R Z2161 u46 46),Z3337,(R (R Z4745 u76 76) u114 114)⟩,⟨⟨Z1235,(R Z5657 u114 114),Z1235,Z1235⟩,Z2454,Z3589,(R (R Z4914 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5127 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1756,Z6899,Z1756,Z1756⟩,(R u126 Z2807 126),Z3862⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5285,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1946 u46 46),(R (R (R Z7734 u28 28) u95 95) u99 99),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u121 (R u107 Z3047 107) 121),(R Z4275 u90 90)⟩,⟨⟨Z958,Z5462,Z958,Z958⟩,Z2242,Z3385,(R Z4774 u76 76)⟩,⟨⟨(R Z1363 u28 28),(R Z5732 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2544 121),Z3641,(R Z4985 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5151 u20 20) u84 84) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1822,Z7113,Z1822,Z1822⟩,(R u56 Z2885 56),Z3885⟩,⟨⟨(R Z625 u15 15),(R Z5328 u90 90),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u7 Z1986 7),(R Z7798 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3120,Z4439⟩,⟨⟨Z1088,Z5499,Z1088,Z1088⟩,(R u107 Z2273 107),Z3443,(R Z4824 u76 76)⟩,⟨⟨(R (R Z1471 u30 30) u61 61),(R Z5841 u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2657,Z3708,(R (R Z5060 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z6840 u28 28),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,Z2719,Z3764⟩,⟨⟨(R u7 Z309 7),(R Z5198 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1862,(R Z7491 u28 28),Z1862,Z1862⟩,(R (R u57 Z2948 57) u61 61),Z4095⟩,⟨⟨(R u1 Z817 1),(R Z5377 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 Z2115 121),(R u126 Z3302 126),Z4635⟩,⟨⟨(R u7 Z1137 7),Z5609,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u126 Z2382 126),Z3531,(R (R Z4877 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5109 u20 20) u84 84) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1712,Z6887,Z1712,Z1712⟩,Z2772,Z3829⟩,⟨⟨Z450,Z5243,Z450,Z450⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R Z7594 u28 28) u111 111),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u62 (R u57 Z2970 57) 62),Z4203⟩,⟨⟨(R Z887 u20 20),Z5421,(R Z887 u20 20),(R Z887 u20 20)⟩,Z2177,Z3352,(R (R (R Z4753 u20 20) u76 76) u84 84)⟩,⟨⟨(R u57 Z1245 57),Z5680,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3595,Z4935⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5132 u20 20) u84 84) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1762 u114 114),(R Z6926 u77 77),(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u56 Z2826 56),Z3868⟩,⟨⟨(R (R Z515 u15 15) u43 43),(R Z5292 u114 114),(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1951,(R Z7743 u28 28),Z1951,Z1951⟩,(R u121 (R u107 Z3060 107) 121),Z4331⟩,⟨⟨Z1023,Z5469,Z1023,Z1023⟩,Z2256,Z3417,(R Z4782 u76 76)⟩,⟨⟨(R Z1389 u95 95),Z5761,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u121 Z2551 121),Z3647,Z5010⟩⟩,⟨⟨⟨Z247,(R (R Z5165 u20 20) u84 84),Z247,Z247⟩,⟨Z1826,Z7147,Z1826,Z1826⟩,(R u56 Z2894 56),(R Z3999 u76 76)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5340 u90 90),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u7 Z1995 7),Z7810,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z3157 121) 126),Z4483⟩,⟨⟨(R Z1100 u30 30),Z5519,(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2282,Z3454,(R Z4834 u76 76)⟩,⟨⟨(R Z1498 u77 77),Z5864,(R Z1498 u77 77),(R Z1498 u77 77)⟩,(R Z2664 u99 99),Z3715,(R (R Z5065 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5092 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 Z1649 80),(R Z6851 u95 95),(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2738,Z3782⟩,⟨⟨(R u7 Z338 7),(R Z5206 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1866 u99 99),(R Z7526 u28 28),(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u121 Z2954 121),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨(R u65 Z843 65),(R (R Z5391 u90 90) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 (R u107 Z2123 107) 121),Z3319,(R Z4679 u114 114)⟩,⟨⟨Z1182,(R Z5626 u114 114),Z1182,Z1182⟩,(R u126 Z2390 126),Z3563,(R Z4899 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5116 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1729,(R Z6891 u28 28),Z1729,Z1729⟩,(R u62 Z2781 62),Z3835⟩,⟨⟨Z457,Z5261,Z457,Z457⟩,⟨Z1924,Z7623,Z1924,Z1924⟩,(R u126 (R u121 Z2997 121) 126),Z4237⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z5441,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,Z2187,Z3359,(R (R (R Z4757 u20 20) u76 76) u84 84)⟩,⟨⟨(R u121 Z1280 121),(R Z5696 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u80 Z2500 80),Z3615,(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5138 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1788,Z6951,Z1788,Z1788⟩,(R u63 (R u56 Z2834 56) 63),Z3876⟩,⟨⟨Z550,(R Z5301 u114 114),Z550,Z550⟩,⟨Z1963,(R Z7759 u28 28),Z1963,Z1963⟩,(R (R Z3094 u28 28) u64 64),Z4379⟩,⟨⟨Z1058,Z5484,Z1058,Z1058⟩,Z2260,Z3425,(R (R Z4792 u76 76) u90 90)⟩,⟨⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5774 u114 114),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2585,Z3665,(R Z5030 u114 114)⟩⟩,⟨⟨⟨Z270,(R (R Z5170 u20 20) u84 84),Z270,Z270⟩,⟨Z1830,Z7163,Z1830,Z1830⟩,(R (R u56 Z2902 56) u64 64),(R (R Z4027 u76 76) u114 114)⟩,⟨⟨(R u80 Z689 80),(R Z5347 u90 90),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u56 Z2044 56),Z7845,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u126 Z3201 126),Z4523⟩,⟨⟨Z1106,Z5543,Z1106,Z1106⟩,Z2308,Z3488,(R Z4842 u76 76)⟩,⟨⟨(R u126 Z1536 126),(R Z6272 u77 77),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2668,Z3735,(R (R Z5069 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5097 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z1663 1),Z6861,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2744 u61 61),Z3805⟩,⟨⟨Z387,(R Z5216 u114 114),Z387,Z387⟩,⟨Z1870,(R Z7578 u28 28),Z1870,Z1870⟩,(R u121 Z2958 121),(R (R Z4159 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5398 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2151,Z3325,(R Z4737 u76 76)⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z5634,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,(R u63 Z2404 63),Z3570,(R (R Z4909 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5121 u20 20) u84 84) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1740,Z6895,Z1740,Z1740⟩,(R u62 Z2789 62),Z3858⟩,⟨⟨Z484,Z5270,Z484,Z484⟩,⟨Z1936,Z7725,Z1936,Z1936⟩,(R u63 (R u57 Z3029 57) 63),(R Z4259 u90 90)⟩,⟨⟨(R Z938 u20 20),Z5452,(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R u107 (R Z2238 u75 75) 107) u111 111),Z3378,(R (R (R (R Z4762 u20 20) u76 76) u84 84) u114 114)⟩,⟨⟨(R Z1312 u28 28),Z5710,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u57 Z2512 57),Z3619,(R Z4973 u114 114)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z5143 u20 20) u84 84),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1818,Z6987,Z1818,Z1818⟩,(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),Z3880⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5320 u90 90),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1975,(R Z7771 u95 95),Z1975,Z1975⟩,Z3116,Z4407⟩,⟨⟨Z1076,Z5492,Z1076,Z1076⟩,(R Z2266 u43 43),Z3434,(R (R Z4807 u76 76) u114 114)⟩,⟨⟨Z1447,Z5818,Z1447,Z1447⟩,Z2623,Z3677,(R Z5042 u114 114)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5176 u20 20) u84 84),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1836,(R Z7210 u75 75),Z1836,Z1836⟩,(R u57 Z2935 57),(R Z4059 u90 90)⟩,⟨⟨(R u80 Z693 80),(R (R Z5357 u90 90) u114 114),(R u80 Z693 80),(R u80 Z693 80)⟩,(R (R Z2077 u103 103) u120 120),(R u126 Z3208 126),Z4547⟩,⟨⟨Z1123,Z5590,Z1123,Z1123⟩,(R (R Z2319 u46 46) u61 61),Z3505,(R Z4849 u76 76)⟩,⟨⟨Z1554,(R Z6552 u28 28),Z1554,Z1554⟩,(R u56 Z2678 56),Z3741,(R (R (R Z5075 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1606,Z6746,Z1606,Z1606⟩,(R (R (R Z2715 u84 84) u114 114) u120 120),Z3760⟩,⟨⟨(R u7 Z305 7),(R (R Z5185 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1859,(R (R Z7252 u28 28) u75 75),Z1859,Z1859⟩,(R u57 Z2945 57),Z4079⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R Z5371 u90 90),(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,(R u57 Z2089 57),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4583⟩,⟨⟨Z1128,Z5600,Z1128,Z1128⟩,(R (R Z2347 u77 77) u111 111),Z3527,(R (R Z4862 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5105 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z1695 65),Z6876,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2767,Z3826⟩,⟨⟨(R u65 Z422 65),Z5237,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1902,(R Z7591 u28 28),Z1902,Z1902⟩,(R u121 Z2963 121),(R Z4191 u90 90)⟩,⟨⟨Z873,(R (R Z5406 u90 90) u114 114),Z873,Z873⟩,(R Z2162 u46 46),Z3339,(R Z4749 u76 76)⟩,⟨⟨(R u57 Z1239 57),Z5661,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2459,Z3591,(R (R (R Z4915 u20 20) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5128 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1759 u114 114),Z6900,(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u126 Z2818 126),Z3863⟩,⟨⟨(R Z491 u90 90),(R Z5286 u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1948 u46 46),(R (R Z7736 u28 28) u95 95),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z3048 121),(R Z4283 u90 90)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5465,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,Z2253,Z3388,(R Z4777 u76 76)⟩,⟨⟨(R Z1364 u28 28),Z5736,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2547 121),Z3642,Z4989⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5152 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1823,Z7123,Z1823,Z1823⟩,(R u56 Z2888 56),Z3886⟩,⟨⟨Z652,(R Z5330 u90 90),Z652,Z652⟩,⟨(R u7 Z1990 7),(R Z7799 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3121,Z4443⟩,⟨⟨Z1092,Z5504,Z1092,Z1092⟩,(R u107 Z2274 107),Z3446,(R Z4828 u76 76)⟩,⟨⟨(R (R Z1472 u30 30) u61 61),Z5848,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2660 u99 99),Z3710,(R (R Z5061 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1643,(R (R Z6841 u28 28) u99 99),Z1643,Z1643⟩,Z2731,Z3776⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z5202 u90 90) u114 114),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1863,Z7496,Z1863,Z1863⟩,(R u121 Z2949 121),(R Z4099 u114 114)⟩,⟨⟨(R u1 Z823 1),(R Z5378 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2117 121),(R u126 Z3303 126),(R Z4651 u114 114)⟩,⟨⟨(R u7 Z1141 7),(R Z5611 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2384 126),Z3533,(R Z4881 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5111 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1723,Z6888,Z1723,Z1723⟩,(R u62 (R u56 Z2774 56) 62),Z3830⟩,⟨⟨Z452,Z5245,Z452,Z452⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z7595 u28 28),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u62 (R u57 Z2971 57) 62),Z4211⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5425 u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2183,Z3353,(R (R (R Z4754 u20 20) u76 76) u84 84)⟩,⟨⟨(R u57 Z1248 57),(R Z5681 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3596,(R Z4938 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5133 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1763 u114 114),(R Z6927 u77 77),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u63 (R u56 Z2827 56) 63),Z3873⟩,⟨⟨(R (R Z518 u15 15) u43 43),Z5294,(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨Z1954,(R Z7746 u28 28),Z1954,Z1954⟩,Z3071,Z4339⟩,⟨⟨Z1044,Z5471,Z1044,Z1044⟩,Z2257,Z3420,(R (R Z4785 u76 76) u90 90)⟩,⟨⟨(R (R Z1390 u75 75) u95 95),(R Z5762 u114 114),(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,Z2576,Z3649,(R Z5015 u114 114)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5166 u20 20) u84 84) u114 114),Z267,Z267⟩,⟨Z1827,(R Z7153 u99 99),Z1827,Z1827⟩,(R u56 Z2897 56),(R Z4011 u76 76)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5342 u90 90),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z2030,(R Z7823 u99 99),Z2030,Z2030⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z4491 u114 114)⟩,⟨⟨(R Z1101 u30 30),(R Z5526 u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2285,Z3455,(R Z4836 u76 76)⟩,⟨⟨(R (R Z1499 u77 77) u95 95),(R Z6132 u28 28),(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,(R Z2665 u99 99),Z3725,(R (R Z5066 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5094 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1650,(R Z6856 u99 99),Z1650,Z1650⟩,(R Z2740 u61 61),Z3787⟩,⟨⟨(R u7 Z340 7),Z5209,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1867 u99 99),(R Z7529 u28 28),(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u121 Z2955 121),(R (R Z4139 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z5393 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 (R u107 Z2125 107) 121),Z3321,(R Z4687 u114 114)⟩,⟨⟨(R u56 Z1191 56),Z5628,(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R u126 Z2391 126),Z3564,(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5117 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1732,(R Z6892 u95 95),Z1732,Z1732⟩,(R u62 (R u56 Z2783 56) 62),Z3837⟩,⟨⟨Z459,(R Z5262 u114 114),Z459,Z459⟩,⟨Z1925,Z7638,Z1925,Z1925⟩,(R u63 (R u57 Z3019 57) 63),Z4239⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z5447,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,Z2188,Z3372,(R (R (R Z4758 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z1282 u90 90),Z5698,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R Z2501 u111 111),Z3616,(R Z4960 u114 114)⟩⟩,⟨⟨⟨Z163,(R (R Z5140 u20 20) u84 84),Z163,Z163⟩,⟨(R Z1789 u43 43),Z6955,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u63 Z2836 63),Z3877⟩,⟨⟨Z555,Z5308,Z555,Z555⟩,⟨Z1966,(R Z7761 u28 28),Z1966,Z1966⟩,(R (R Z3097 u28 28) u64 64),Z4383⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5486,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2261,Z3427,(R (R (R Z4793 u76 76) u90 90) u114 114)⟩,⟨⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5775 u114 114),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2586,Z3671,Z5034⟩⟩,⟨⟨⟨Z291,(R (R (R Z5172 u20 20) u84 84) u114 114),Z291,Z291⟩,⟨Z1831,Z7165,Z1831,Z1831⟩,(R (R u56 Z2903 56) u64 64),(R Z4035 u76 76)⟩,⟨⟨(R u80 Z690 80),(R Z5348 u90 90),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u56 Z2047 56),Z7848,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u126 Z3202 126),Z4527⟩,⟨⟨Z1114,Z5549,Z1114,Z1114⟩,Z2310,Z3489,(R (R Z4843 u76 76) u114 114)⟩,⟨⟨(R u126 Z1541 126),(R Z6410 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u56 Z2671 56),Z3737,(R (R Z5071 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5098 u20 20) u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u1 Z1666 1),(R Z6864 u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2749,Z3806⟩,⟨⟨(R u1 Z389 1),Z5218,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1871,Z7583,Z1871,Z1871⟩,(R u121 Z2959 121),(R (R Z4163 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5399 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2157 u46 46),Z3326,(R Z4738 u76 76)⟩,⟨⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R Z5638 u114 114),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,(R u63 Z2409 63),Z3572,(R (R Z4910 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5122 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1743,Z6896,Z1743,Z1743⟩,(R u62 Z2790 62),Z3859⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5271 u114 114),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1937,Z7728,Z1937,Z1937⟩,(R u63 (R u57 Z3031 57) 63),(R Z4263 u90 90)⟩,⟨⟨(R Z940 u20 20),Z5457,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u107 (R (R Z2239 u75 75) u99 99) 107),Z3380,(R (R (R Z4763 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),Z5715,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u57 Z2515 57),Z3620,Z4977⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z5144 u20 20) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1819,Z7090,Z1819,Z1819⟩,(R u56 Z2879 56),Z3881⟩,⟨⟨Z609,(R (R Z5321 u90 90) u114 114),Z609,Z609⟩,⟨Z1976,(R (R Z7777 u95 95) u99 99),Z1976,Z1976⟩,Z3117,Z4413⟩,⟨⟨Z1077,(R Z5494 u114 114),Z1077,Z1077⟩,(R u107 Z2269 107),Z3437,(R Z4809 u76 76)⟩,⟨⟨Z1461,(R Z5824 u114 114),Z1461,Z1461⟩,Z2635,Z3691,(R Z5043 u114 114)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R Z5178 u20 20) u84 84) u114 114),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1837,(R (R Z7217 u28 28) u75 75),Z1837,Z1837⟩,(R u57 Z2936 57),Z4063⟩,⟨⟨(R Z703 u77 77),(R Z5361 u90 90),(R Z703 u77 77),(R Z703 u77 77)⟩,(R (R (R Z2079 u72 72) u103 103) u120 120),(R u126 Z3210 126),Z4559⟩,⟨⟨Z1124,(R Z5592 u114 114),Z1124,Z1124⟩,(R (R Z2320 u46 46) u61 61),Z3506,(R Z4852 u76 76)⟩,⟨⟨(R u63 Z1557 63),Z6712,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u56 Z2683 56),Z3752,(R (R (R Z5076 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z5082 u20 20) u84 84) u90 90) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6808 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2717 u84 84) u120 120),Z3762⟩,⟨⟨(R u7 Z306 7),(R (R Z5188 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1860,(R (R Z7322 u28 28) u77 77),Z1860,Z1860⟩,(R u57 Z2946 57),Z4083⟩,⟨⟨Z811,(R Z5375 u90 90),Z811,Z811⟩,(R u57 Z2093 57),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4623⟩,⟨⟨(R u7 Z1132 7),(R Z5602 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2377 126),Z3528,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5107 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z1704 65),(R Z6884 u75 75),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2769,Z3827⟩,⟨⟨Z440,Z5239,Z440,Z440⟩,⟨Z1905,(R Z7592 u28 28),Z1905,Z1905⟩,(R u121 Z2964 121),Z4195⟩,⟨⟨Z882,(R Z5413 u90 90),Z882,Z882⟩,Z2171,Z3341,(R (R (R Z4751 u20 20) u76 76) u84 84)⟩,⟨⟨(R u57 Z1242 57),(R Z5666 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2475 u46 46) u64 64),Z3593,(R (R Z4916 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5130 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1760,(R Z6920 u77 77),Z1760,Z1760⟩,(R (R Z2821 u114 114) u120 120),Z3864⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5288,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1949 u46 46),(R (R Z7737 u28 28) u95 95),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 (R u107 Z3058 107) 121),(R (R Z4291 u90 90) u114 114)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5466,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,Z2254,Z3412,(R (R Z4778 u76 76) u114 114)⟩,⟨⟨Z1369,(R Z5739 u114 114),Z1369,Z1369⟩,(R u121 Z2548 121),Z3644,(R Z4996 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5153 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1824,(R Z7129 u28 28),Z1824,Z1824⟩,(R u56 Z2890 56),(R (R (R Z3977 u20 20) u76 76) u84 84)⟩,⟨⟨Z657,(R Z5332 u90 90),Z657,Z657⟩,⟨(R u7 Z1992 7),(R Z7801 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z3155 121) 126),Z4455⟩,⟨⟨Z1095,Z5511,Z1095,Z1095⟩,(R u107 Z2276 107),Z3451,(R Z4830 u76 76)⟩,⟨⟨(R (R Z1496 u77 77) u95 95),(R Z5855 u114 114),(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,Z2661,Z3712,(R (R Z5062 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5090 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z1644 80),(R Z6843 u28 28),(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2732,Z3778⟩,⟨⟨(R u7 Z335 7),(R Z5203 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1864,(R Z7512 u28 28),Z1864,Z1864⟩,(R u121 Z2952 121),Z4107⟩,⟨⟨(R u1 Z828 1),(R Z5380 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,(R u121 Z2119 121),(R u126 Z3306 126),Z4659⟩,⟨⟨(R u7 Z1143 7),Z5613,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2386 126),Z3534,(R (R Z4883 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5113 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1724,Z6889,Z1724,Z1724⟩,(R u62 Z2777 62),Z3831⟩,⟨⟨Z453,Z5251,Z453,Z453⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z7596 u28 28),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R u62 (R u57 Z2972 57) 62),Z4227⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z5429,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,Z2185,Z3355,(R (R (R Z4755 u20 20) u76 76) u84 84)⟩,⟨⟨(R u121 Z1274 121),(R Z5687 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u80 Z2495 80),Z3613,(R Z4939 u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5134 u20 20) u84 84),Z141,Z141⟩,⟨(R Z1764 u114 114),(R (R Z6929 u77 77) u111 111),(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R u63 (R u56 Z2830 56) 63),Z3874⟩,⟨⟨(R (R Z519 u15 15) u43 43),Z5296,(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨Z1957,(R (R Z7749 u28 28) u99 99),Z1957,Z1957⟩,(R Z3092 u64 64),Z4343⟩,⟨⟨Z1046,Z5481,Z1046,Z1046⟩,Z2258,Z3422,(R (R Z4786 u76 76) u90 90)⟩,⟨⟨(R (R Z1392 u75 75) u95 95),Z5766,(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,Z2581,Z3651,Z5019⟩⟩,⟨⟨⟨Z268,(R (R Z5167 u20 20) u84 84),Z268,Z268⟩,⟨Z1828,(R Z7156 u99 99),Z1828,Z1828⟩,(R (R u56 Z2899 56) u64 64),(R Z4019 u76 76)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5344 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z2041,(R Z7825 u99 99),Z2041,Z2041⟩,(R u126 Z3197 126),Z4499⟩,⟨⟨(R Z1102 u30 30),Z5530,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R Z2294 u76 76),Z3456,(R Z4838 u76 76)⟩,⟨⟨(R u126 Z1530 126),Z6149,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2666,Z3732,(R (R (R Z5067 u20 20) u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5095 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u80 Z1651 80),Z6858,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R Z2741 u61 61),Z3801⟩,⟨⟨(R u7 Z341 7),Z5212,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1868 u99 99),Z7557,(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R u121 Z2956 121),(R (R Z4145 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z5395 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2128 121),Z3322,Z4715⟩,⟨⟨(R u56 Z1197 56),Z5630,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u126 Z2393 126),Z3566,(R (R (R Z4905 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5119 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1734,Z6893,Z1734,Z1734⟩,(R u62 (R u56 Z2786 56) 62),Z3840⟩,⟨⟨Z462,Z5264,Z462,Z462⟩,⟨Z1928,(R Z7700 u95 95),Z1928,Z1928⟩,(R u57 Z3020 57),Z4247⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5448 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,(R (R u107 (R Z2236 u99 99) 107) u111 111),Z3373,(R (R (R Z4760 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),Z5703,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2507,Z3617,Z4964⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5141 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1790 u43 43),(R Z6961 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R (R Z2872 u103 103) u120 120) u127 127),Z3878⟩,⟨⟨Z561,(R Z5315 u90 90),Z561,Z561⟩,⟨Z1972,(R Z7764 u28 28),Z1972,Z1972⟩,Z3106,Z4391⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5488 u114 114),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,Z2262,Z3428,(R (R Z4797 u76 76) u90 90)⟩,⟨⟨(R (R Z1445 u76 76) u84 84),(R Z5777 u114 114),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2613,Z3674,(R Z5036 u114 114)⟩⟩,⟨⟨⟨Z292,(R (R Z5173 u20 20) u84 84),Z292,Z292⟩,⟨Z1833,Z7166,Z1833,Z1833⟩,(R (R u56 Z2904 56) u64 64),(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R u80 Z691 80),(R Z5350 u90 90),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z2052,Z7851,Z2052,Z2052⟩,(R u126 Z3203 126),(R Z4531 u114 114)⟩,⟨⟨Z1116,(R Z5560 u114 114),Z1116,Z1116⟩,(R (R Z2316 u46 46) u61 61),Z3498,(R Z4845 u76 76)⟩,⟨⟨(R u126 Z1542 126),(R Z6412 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u56 Z2672 56),Z3738,(R (R (R Z5073 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5100 u20 20) u84 84),Z35,Z35⟩,⟨(R u1 Z1672 1),(R Z6865 u99 99),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2757,Z3808⟩,⟨⟨(R u1 Z392 1),Z5220,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1879,(R (R Z7588 u28 28) u95 95),Z1879,Z1879⟩,(R u121 Z2960 121),(R (R (R Z4167 u20 20) u84 84) u114 114)⟩,⟨⟨(R u65 Z854 65),(R Z5401 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2159 u46 46),Z3333,(R Z4743 u76 76)⟩,⟨⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R Z5639 u114 114),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,(R u63 Z2415 63),Z3575,(R (R Z4911 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5123 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1749,Z6897,Z1749,Z1749⟩,(R u62 Z2792 62),Z3860⟩,⟨⟨(R Z488 u76 76),Z5273,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1943,Z7729,Z1943,Z1943⟩,(R u57 Z3033 57),(R Z4267 u90 90)⟩,⟨⟨(R Z941 u20 20),(R Z5458 u114 114),(R Z941 u20 20),(R Z941 u20 20)⟩,(R (R u107 (R (R Z2240 u75 75) u99 99) 107) u111 111),Z3382,(R (R (R Z4764 u20 20) u76 76) u84 84)⟩,⟨⟨Z1341,Z5725,Z1341,Z1341⟩,(R u57 Z2516 57),Z3632,Z4981⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R Z5149 u20 20) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1820,(R Z7097 u28 28),Z1820,Z1820⟩,(R u56 Z2881 56),Z3882⟩,⟨⟨(R Z620 u15 15),(R Z5322 u90 90),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u7 Z1981 7),(R Z7787 u95 95),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3118,Z4415⟩,⟨⟨Z1079,(R Z5495 u114 114),Z1079,Z1079⟩,(R u107 Z2270 107),Z3439,(R Z4813 u76 76)⟩,⟨⟨(R (R Z1469 u30 30) u61 61),(R Z5826 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2646,Z3696,(R (R (R Z5057 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z5179 u20 20) u84 84) u114 114),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1855,(R Z7222 u75 75),Z1855,Z1855⟩,(R u57 Z2939 57),Z4067⟩,⟨⟨(R u80 (R u79 Z787 79) 80),(R Z5366 u90 90),(R u80 (R u79 Z787 79) 80),(R u80 (R u79 Z787 79) 80)⟩,(R (R (R Z2080 u72 72) u103 103) u120 120),(R u63 Z3229 63),Z4563⟩,⟨⟨Z1125,Z5593,Z1125,Z1125⟩,(R Z2342 u111 111),Z3517,(R (R Z4853 u76 76) u114 114)⟩,⟨⟨(R u63 Z1560 63),Z6713,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2700,Z3756,(R (R (R Z5077 u20 20) u84 84) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18477 ok18477)
