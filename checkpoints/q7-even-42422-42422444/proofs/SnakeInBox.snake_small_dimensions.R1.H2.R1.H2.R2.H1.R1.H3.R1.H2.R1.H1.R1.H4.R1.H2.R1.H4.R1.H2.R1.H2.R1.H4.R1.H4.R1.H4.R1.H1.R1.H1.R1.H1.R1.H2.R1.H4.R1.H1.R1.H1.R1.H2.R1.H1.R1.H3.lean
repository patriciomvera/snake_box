import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s40629 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 855785096081817648) (lf 57349)) (node (lf 1368103) (lf 1117002666804314136) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 981894675969933370) (lf 13490495625) (lf 13490495625)) (node (lf 7315693645) (lf 137998776270870) (lf 7315693645) (lf 7315693645))) (node (node (lf 614411) (lf 3539327) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 17046683706) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 8486511185782886891584) (lf 1728707) (lf 1728707)) (node (lf 2040055) (lf 1130500274902138922) (lf 2040055) (lf 2040055))) (node (node (lf 14161191059) (lf 105557411708939) (lf 14161191059) (lf 14161191059)) (node (lf 34638576115755) (lf 981879282807029804) (lf 34638576115755) (lf 34638576115755)) (node (lf 52233044189259) (lf 1026932872340865100) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195139) (lf 6272586614173472079880) (lf 3195139) (lf 3195139))) (node (node (lf 103364831641740) (lf 136348770959466) (lf 103364831641740) (lf 103364831641740)) (node (lf 9445602264933327044768) (lf 1026920777309962294) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 12986944728738600517712) (lf 1103472077786349576) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162411) (lf 7010483406417541988374) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597573) (lf 3440993) (lf 12348883024) (lf 1597573)) (node (lf 58827831877675) (lf 119853881704472) (lf 58827831877675) (lf 58827831877675)) (node (lf 927853687049044106) (lf 1026937269984591930) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 140203773452495) (lf 1130525562596212762) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7527046280383705464964) (lf 139646432641035) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 126457259802696) (lf 11879686289) (lf 11879686289)) (node (lf 12544200348022960848916) (lf 8412634141893413404744) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1153058410315284664) (lf 1130525564072607792) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84022336846697872777953286) (lf 954868679756480523) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823350956087) (lf 9371810775139363586092) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245001371) (lf 1008922871877861460) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 6051198665889813790732) (lf 3293449) (lf 3293449))) (node (node (lf 10671579287) (lf 16643981336) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 8043681236124437119030) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789603) (lf 137997836943368) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 6494019610548032061466) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3539307) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 109962706092076) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713499443340) (lf 125351439925306) (lf 112713499443340) (lf 112713499443340)) (node (lf 811091) (lf 1130525562998865952) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 15435874311) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 14227947604) (lf 1499191) (lf 1499191)) (node (lf 2023641) (lf 8412724213885960978504) (lf 2023641) (lf 2023641)) (node (lf 2105589) (lf 1130511271360757822) (lf 2105589) (lf 2105589))) (node (node (lf 18143619751945) (lf 954875280517398604) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200551833759) (lf 9371864818334892130348) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701855) (lf 8486529214475047567450) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227925) (lf 6272613637970259607564) (lf 3227925) (lf 3227925))) (node (node (lf 15100813471) (lf 918834384642424856) (lf 15100813471) (lf 15100813471)) (node (lf 125908377215173) (lf 954863183674900534) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 1130514566540247052) (lf 1892455) (lf 1892455)) (node (lf 3309887) (lf 828753601907441700) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (node (lf 846773498580074636) (lf 123157516910646) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53331750395977) (lf 8486421113790339317824) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859795) (lf 1103503965503078436) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 954857684640038923) (lf 5436219409) (lf 5436219409)) (node (lf 100617327796375) (lf 136354743648356) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287234073) (lf 8265096220299510841420) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445881521099734106334) (lf 138003608223824) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14698111123) (lf 1026940571136852058) (lf 14698111123) (lf 14698111123)) (node (lf 106115691389105) (lf 9371954890327439704108) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202699612367) (lf 1035953265735155812) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326235) (lf 7010438369321756573716) (lf 3326235) (lf 3326235))) (node (node (lf 12013854883) (lf 139646432919576) (lf 12013854883) (lf 12013854883)) (node (lf 1892547) (lf 9371972910223507357750) (lf 1892547) (lf 1892547)) (node (lf 1621353597059760200) (lf 1130507970007253012) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3260747) (lf 909828290939273254) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548869) (lf 3440987) (lf 882809992917844030) (lf 548869)) (node (lf 10847144912192639614982) (lf 1026932871938015256) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 109958276907066) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 1130534358420930582) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1663115) (lf 94567328481304) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 119859653066816) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 8486529200181396406336) (lf 1744981) (lf 1744981)) (node (lf 17114783927) (lf 1130511270018580522) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013756563) (lf 119852807700491) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 94565114003500) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 51133398212635) (lf 9371981929517390020684) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260675) (lf 828753600028393480) (lf 3260675) (lf 3260675))) (node (node (lf 4228128799) (lf 11543085080) (lf 4228128799) (lf 4228128799)) (node (lf 5570601027) (lf 1144014369366425654) (lf 5570601027) (lf 5570601027)) (node (lf 141302345441441) (lf 1130500272620437512) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309867) (lf 909828289865531414) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3391845) (lf 1071975470918910040) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 123152416636952) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921925) (lf 1008926169741606970) (lf 44535388921925) (lf 44535388921925)) (node (lf 2097390) (lf 1103472079396962336) (lf 2097390) (lf 2097390))) (node (node (lf 253963) (lf 475147) (lf 253963) (lf 253963)) (node (lf 450611) (lf 116561923440716) (lf 450611) (lf 450611)) (node (lf 117112149942421) (lf 8265096218100487585864) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040507) (lf 134703731900490) (lf 1040507) (lf 1040507))) (node (node (lf 10256632915856606773254) (lf 1008911876090232843) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823216705567) (lf 8265042159511796252716) (lf 69823216705567) (lf 69823216705567)) (node (lf 1126021967331803290) (lf 1026937270387376212) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244301) (lf 828743704692031500) (lf 3244301) (lf 3244301))) (node (node (lf 14966579351) (lf 864785690750451736) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021381) (lf 900819988146356278) (lf 55531042021381) (lf 55531042021381)) (node (lf 1876069) (lf 1130484879725854732) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 855785094605422618) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 123156845821996) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 1144040757645852730) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 1103475378200330276) (lf 2023669) (lf 2023669))) (node (node (lf 1695919) (lf 868363) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578662) (lf 125358956118106) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728663) (lf 9371954905720602493000) (lf 1728663) (lf 1728663)) (node (lf 2089087) (lf 1130525565012131902) (lf 2089087) (lf 2089087))) (node (node (lf 10330573015638421454868) (lf 112159515033676) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1144019871287591070) (lf 954857686116761644) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 12913288357932668928030) (lf 1144034160576118874) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211543) (lf 828755799320117260) (lf 3211543) (lf 3211543))) (node (node (lf 15101075617) (lf 1026920777309929496) (lf 15101075617) (lf 15101075617)) (node (lf 117111747289221) (lf 8412697182392592056374) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911075) (lf 1130525561656688652) (lf 16040911075) (lf 16040911075)) (node (lf 3440961) (lf 7969786163542802956324) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205138888510980100) (lf 3375485) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 136351656640566) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502292496) (lf 8043735284817523802176) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2040053) (lf 1130496976098770982) (lf 2040053) (lf 2040053))) (node (node (lf 10805715081) (lf 94565113888775) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925158) (lf 139653412798566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 9150539935839179931724) (lf 15101272277) (lf 15101272277)) (node (lf 9408965512754617893054) (lf 1130534362850115672) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12684894363) (lf 1117012563684425818) (lf 12684894363) (lf 12684894363)) (node (lf 141300197744801) (lf 9371972904725949218860) (lf 141300197744801) (lf 141300197744801)) (node (lf 9371954918371161129118) (lf 9372063007504822370404) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277089) (lf 828753600833699860) (lf 3277089) (lf 3277089))) (node (node (lf 8338730055520019054755) (lf 981890277923356696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 9372062982216054931510) (lf 48933703852101) (lf 48933703852101)) (node (lf 59930564976683) (lf 1130488178931875862) (lf 59930564976683) (lf 59930564976683)) (node (lf 3178833) (lf 101166210678822) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286731) (lf 3162463) (lf 999903583229689918) (lf 286731)) (node (lf 127005875364007) (lf 1008922871206674456) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979607107) (lf 981896874993221690) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503584176538449985582) (lf 1130494776270176282) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 81000834017446539126980612) (lf 105557411430411) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215908654132681342992) (lf 12885770304) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 46734814781461) (lf 9150620994035402981440) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 1130525563669954602) (lf 2039929) (lf 2039929))) (node (node (lf 5704458261) (lf 125353654517818) (lf 5704458261) (lf 5704458261)) (node (lf 1581245) (lf 7527136367765052981292) (lf 1581245) (lf 1581245)) (node (lf 50033349713947) (lf 8265123246295321624660) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 972878683709308936) (lf 3449251) (lf 3449251))) (node (node (lf 6375596059) (lf 13422362648) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 8043645207327418089526) (lf 15235326147) (lf 15235326147)) (node (lf 140752589668512) (lf 1103489669972656136) (lf 140752589668512) (lf 140752589668512)) (node (lf 3457325) (lf 1071957876451164182) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3539301) (lf 972888577166475338) (lf 1089541)) (node (lf 94569476931722) (lf 1117018059967332376) (lf 94569476931722) (lf 94569476931722)) (node (lf 51132727140421) (lf 1117012562409111610) (lf 51132727140421) (lf 51132727140421)) (node (lf 2097328) (lf 1130500274231050272) (lf 2097328) (lf 2097328))) (node (node (lf 647199) (lf 13422911560) (lf 647199) (lf 647199)) (node (lf 12282388643) (lf 126457528238156) (lf 12282388643) (lf 12282388643)) (node (lf 9002984002601856041108) (lf 9150539933640156676168) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089211) (lf 118759604838488) (lf 2089211) (lf 2089211))) (node (node (lf 12282224791) (lf 105562445267008) (lf 12282224791) (lf 12282224791)) (node (lf 96114251527134608588390430) (lf 9371846803936382615596) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6241869909) (lf 1117009263874359380) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 666609716033650700) (lf 3162383) (lf 3162383))) (node (node (lf 53328528793625) (lf 1026915279751708696) (lf 53328528793625) (lf 53328528793625)) (node (lf 117111478853827) (lf 8043699250522946633782) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134550210374361710628) (lf 1130491476795719692) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3359035) (lf 738678305187987488) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 3424627) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511141) (lf 136350985551916) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449862223) (lf 7822320312737077985344) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 101166076616740) (lf 2007219) (lf 2007219))) (node (node (lf 2214731789) (lf 17046683659) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957927) (lf 139652607492186) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 9371972920119112007752) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529086) (lf 134703328395332) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50031738740763) (lf 981901273039798283) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356162593) (lf 8412697176895033917484) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321423) (lf 9150612004428334268512) (lf 15101321423) (lf 15101321423)) (node (lf 3326231) (lf 7969786150348663422988) (lf 3326231) (lf 3326231))) (node (node (lf 2617548835) (lf 105557411708952) (lf 2617548835) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 8412724203990356328502) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941351) (lf 1130485979774369812) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178821) (lf 999900283352629284) (lf 3178821) (lf 3178821)))) (node (node (node (lf 109960827576452) (lf 3473789) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449468971) (lf 13690830906) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 9150539929242110165056) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 1130507971215212582) (lf 8523817079) (lf 8523817079))) (node (node (lf 1204243) (lf 1144008871808172043) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 7379517379178834346028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950553) (lf 981896876067078220) (lf 16711950553) (lf 16711950553)) (node (lf 17249067201) (lf 138004682096744) (lf 17249067201) (lf 17249067201))) (node (node (lf 10805747853) (lf 1117015860944044039) (lf 10805747853) (lf 10805747853)) (node (lf 106115288670369) (lf 1116987273641803820) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690051105) (lf 1130480481410842632) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227941) (lf 101165002719252) (lf 3227941) (lf 3227941))) (node (node (lf 10773348923200854310916) (lf 1144019866924613656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166948361) (lf 1008911876090232890) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288176133265261609034) (lf 1130493676490096662) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3293521) (lf 7969786166841337839658) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293535) (lf 107764488405060) (lf 77978150488493595035746308)) (node (lf 126456052433063) (lf 1117009263874179096) (lf 126456052433063) (lf 126456052433063)) (node (lf 113813212455107) (lf 112157300195386) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040911055) (lf 138001058578458) (lf 16040911055) (lf 16040911055))) (node (node (lf 11610988677) (lf 123151744958475) (lf 11610988677) (lf 11610988677)) (node (lf 11879702701) (lf 116561655005256) (lf 11879702701) (lf 11879702701)) (node (lf 51132995510293) (lf 9372062987713613070400) (lf 51132995510293) (lf 51132995510293)) (node (lf 206716307161176) (lf 1130507971886301232) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 116558232961156) (lf 136347495383051) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356244527) (lf 8412580083304722071596) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584816600607743361050) (lf 9150566961834990714964) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178761) (lf 7969849198544423469064) (lf 3178761) (lf 3178761))) (node (node (lf 10805829787) (lf 15033171992) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 864791191127326774) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 137997836746760) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 7453223280784909303834) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630585349) (lf 3391851) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 139646433312792) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 123152416636986) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 1103489671583268896) (lf 974899) (lf 974899))) (node (node (lf 1302673) (lf 15033171979) (lf 1302673) (lf 1302673)) (node (lf 20669939748) (lf 119860995244116) (lf 20669939748) (lf 20669939748)) (node (lf 1777875) (lf 8486484168583169130568) (lf 1777875) (lf 1777875)) (node (lf 893021) (lf 16443179112) (lf 893021) (lf 893021))) (node (node (lf 48929945346069) (lf 981894679258415176) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200686117047) (lf 8412634126500250615852) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820749) (lf 8486511200076538052698) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 8781316788803793485836) (lf 3293455) (lf 3293455))) (node (node (lf 10625756950164884619280) (lf 1144008871808172056) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125908377182403) (lf 9371864823832450269238) (lf 125908377182403) (lf 125908377182403)) (node (lf 134155788370116) (lf 134702523580428) (lf 134155788370116) (lf 134155788370116)) (node (lf 3522875) (lf 855785095008075808) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 13221798021) (lf 13221798021)) (node (lf 846773498580123812) (lf 109963377180726) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1827023) (lf 9150485886046581620800) (lf 1827023) (lf 1827023)) (node (lf 2023603) (lf 1103489671851704356) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 864785690750451723) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 136354475212896) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865737) (lf 1117002666804592712) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204310388959) (lf 1130525565817438282) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10404369013426501148682) (lf 1117009263874179083) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1441187619047604256) (lf 8412724198492798189612) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202833862815) (lf 9371981940512506298464) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195163) (lf 972878683977744396) (lf 3195163) (lf 3195163))) (node (node (lf 11476967587) (lf 119852807700504) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 9371954895824997842998) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755045) (lf 1130493676355878932) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342661) (lf 828755801064947750) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 15301640250) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 981890278997311552) (lf 14698586323) (lf 14698586323)) (node (lf 8523800631) (lf 1130525563401519142) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 918834388870463542) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 864785690750566444) (lf 136352328261814) (lf 136352328261814)) (node (lf 136903762026697) (lf 8486511192379956658252) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105569) (lf 666607518621007880) (lf 2105569) (lf 2105569))) (node (node (lf 87971266199692) (lf 1144039658134208523) (lf 87971266199692) (lf 87971266199692)) (node (lf 7121298999747529801888) (lf 900819985864540214) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 53332555800657) (lf 1130485978969063432) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227943) (lf 972858890352525332) (lf 3227943) (lf 3227943))) (node (node (lf 125355869642914) (lf 1008916274136809496) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729796874249) (lf 1116998268757737530) (lf 57729796874249) (lf 57729796874249)) (node (lf 109412288176132714901618730) (lf 134702523662358) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3391829) (lf 101166479114282) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90117) (lf 3342681) (lf 972878686393663536) (lf 90117)) (node (lf 56628540203047) (lf 1144024264971190296) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270217) (lf 1008916274136809530) (lf 14564270217) (lf 14564270217)) (node (lf 7315693613) (lf 1130525562327777302) (lf 7315693613) (lf 7315693613))) (node (node (lf 1155211) (lf 196619) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 109964048269376) (lf 12819226795) (lf 12819226795)) (node (lf 1728659) (lf 1008911876761583680) (lf 1728659) (lf 1728659)) (node (lf 16712130743) (lf 134702523826218) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403111059) (lf 105562444922938) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 1008900880973905964) (lf 34638576050203) (lf 34638576050203)) (node (lf 52233044189211) (lf 9150611993433217990732) (lf 52233044189211) (lf 52233044189211)) (node (lf 3219847) (lf 828750301493461000) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 139646433312779) (lf 1302559) (lf 1302559)) (node (lf 9445602263833815416992) (lf 1035927976698921014) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 12986944728738600517664) (lf 1130493675550572552) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195179) (lf 720658410730946582) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3490145) (lf 130854232637520) (lf 1204363)) (node (lf 58827831894059) (lf 1117012562409111576) (lf 58827831894059) (lf 58827831894059)) (node (lf 981897982156300426) (lf 116555346772026) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 140203773452463) (lf 134700510019610) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 253969) (lf 11543085067) (lf 253969) (lf 253969)) (node (lf 12953460881) (lf 13422641224) (lf 12953460881) (lf 12953460881)) (node (lf 12544200349672429617172) (lf 918844282260521032) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 9445854497302812229816) (lf 134702926594110) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10256524826167014998022) (lf 981890277923356683) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638576148527) (lf 7527172396562072010796) (lf 34638576148527) (lf 34638576148527)) (node (lf 120410684874907) (lf 9150593983432754987092) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 6124985642184786214924) (lf 3326217) (lf 3326217))) (node (node (lf 12819095707) (lf 17046683672) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 8265042165009354391606) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 1130534357481406472) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 828755800259641370) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630683653) (lf 3260783) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786292772) (lf 112161729380396) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13758922892) (lf 1144039658134208570) (lf 13758922892) (lf 13758922892)) (node (lf 811059) (lf 134700912672800) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 15435874315) (lf 1695883) (lf 1695883)) (node (lf 34638307680295) (lf 136353669906516) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777815) (lf 8486511190180933402696) (lf 1777815) (lf 1777815)) (node (lf 2105533) (lf 1130514569895690302) (lf 2105533) (lf 2105533))) (node (node (lf 48930482233365) (lf 981896878281670732) (lf 48930482233365) (lf 48930482233365)) (node (lf 864796144030826654) (lf 8043735273822407524396) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825364451407) (lf 1026940568922259546) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277077) (lf 7969732107153134878732) (lf 3277077) (lf 3277077))) (node (node (lf 123708011454623) (lf 954863182198259736) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853765) (lf 9150539923744552026166) (lf 117111478853765) (lf 117111478853765)) (node (lf 65428391796839) (lf 134699570298892) (lf 65428391796839) (lf 65428391796839)) (node (lf 3350935) (lf 7453250307880231714852) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433647) (lf 125356540198966) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 918839884214009920) (lf 53331750363153) (lf 53331750363153)) (node (lf 1859763) (lf 1130525563267301412) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 1008900883859898412) (lf 9731940489) (lf 9731940489)) (node (lf 105015642742935) (lf 139653278580836) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 8412670172889455689804) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445881521099734106302) (lf 16442523728) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 981871590588432522) (lf 1035947770391609434) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691389089) (lf 8486529189186280128556) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202699612319) (lf 9371981942711529554020) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178785) (lf 675621314945531924) (lf 3178785) (lf 3178785))) (node (node (lf 15235080355) (lf 900825483422728216) (lf 15235080355) (lf 15235080355)) (node (lf 1892559) (lf 1035927976967716918) (lf 1892559) (lf 1892559)) (node (lf 1621361843598295112) (lf 1130525562193559572) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3342667) (lf 101166210482214) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155655) (lf 3490139) (lf 909831590682116158) (lf 155655)) (node (lf 10847144912193109417990) (lf 1035940071326973976) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829174317131) (lf 1117002666804314170) (lf 58829174317131) (lf 58829174317131)) (node (lf 61030076833871) (lf 1130491477735243802) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1155085) (lf 3892510731) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 123158187999296) (lf 16040583343) (lf 16040583343)) (node (lf 48933972369429) (lf 1026926275271098432) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023655) (lf 1130514568553513002) (lf 2023655) (lf 2023655))) (node (node (lf 14161240211) (lf 119856096297018) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 1116987273641410604) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232909905995) (lf 1117004865827848268) (lf 52232909905995) (lf 52232909905995)) (node (lf 3285391) (lf 828755799051681800) (lf 3285391) (lf 3285391))) (node (node (lf 6375612447) (lf 12214255640) (lf 6375612447) (lf 6375612447)) (node (lf 1614019) (lf 7379562420672666271798) (lf 1614019) (lf 1614019)) (node (lf 140752589668568) (lf 134702523547656) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326251) (lf 101165136740374) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597587) (lf 3424613) (lf 1071978769453793374) (lf 1597587)) (node (lf 783720904639398026) (lf 1117015860944044056) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 59928820162635) (lf 1026940568519524410) (lf 59928820162635) (lf 59928820162635)) (node (lf 17181819056) (lf 1130493677161185312) (lf 17181819056) (lf 17181819056))) (node (node (lf 385035) (lf 1138746) (lf 385035) (lf 385035)) (node (lf 483379) (lf 119860458373196) (lf 483379) (lf 483379)) (node (lf 119311307415701) (lf 8412670170690432434248) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007723) (lf 138002266783818) (lf 1007723) (lf 1007723))) (node (node (lf 100615985488019) (lf 1026926274868150283) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823216672815) (lf 8412616112101741101100) (lf 69823216672815) (lf 69823216672815)) (node (lf 1126020317460381850) (lf 9150611997831264501844) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260685) (lf 7010429357724455305228) (lf 3260685) (lf 3260685))) (node (node (lf 14966841503) (lf 900814488306286616) (lf 14966841503) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 9150485880549023481910) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 1130485979237498892) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408183) (lf 101165405372442) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 125355869110316) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 136347495776314) (lf 7449747535) (lf 7449747535)) (node (lf 2056437) (lf 1130496975964553252) (lf 2056437) (lf 2056437))) (node (node (lf 927837191354318986) (lf 1138794) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11437512784544503578646) (lf 126458467762266) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023647) (lf 8486529204579442917448) (lf 2023647) (lf 2023647)) (node (lf 69826975096895) (lf 134702925938750) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10330573011789929414664) (lf 1117004867103031372) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9371810785588483047582) (lf 9150539918246993887276) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 12913288357382577569822) (lf 9372063002007264231514) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227927) (lf 7453250294686092181516) (lf 3227927) (lf 3227927))) (node (node (lf 123708011454609) (lf 1035927976698888216) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840311429) (lf 8486484158687564480566) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526567) (lf 134699570495500) (lf 131407143526567) (lf 131407143526567)) (node (lf 3506497) (lf 792723701350400036) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205143286557491204) (lf 3391869) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449485359) (lf 139650191573046) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502259728) (lf 8265096213702441074752) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007269) (lf 1130500274633703462) (lf 2007269) (lf 2007269))) (node (node (lf 11879456905) (lf 94565113888779) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925142) (lf 16643981418) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368585) (lf 9371900864724097204300) (lf 14564368585) (lf 14564368585)) (node (lf 17249067257) (lf 138003608305758) (lf 17249067257) (lf 17249067257))) (node (node (lf 10403094669) (lf 1144034161448697946) (lf 10403094669) (lf 10403094669)) (node (lf 106115557171377) (lf 1035922479409578028) (lf 106115557171377) (lf 106115557171377)) (node (lf 1843297) (lf 1117019159479009382) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 855785094202769428) (lf 3326241) (lf 3326241))) (node (node (lf 1351717) (lf 1008911876090232856) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 900825483422728250) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076801067) (lf 1103469879702585366) (lf 61030076801067) (lf 61030076801067)) (node (lf 3211601) (lf 1071957877524906022) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286739) (lf 3211615) (lf 104465953521726) (lf 286739)) (node (lf 100067236438178) (lf 1026937269984591896) (lf 100067236438178) (lf 100067236438178)) (node (lf 99739700883462732043010058) (lf 1008918473160097850) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503584176538181550126) (lf 1130496975293464602) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9887797121270329483274) (lf 109960491499544) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1369121227842879504) (lf 136352327729216) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 51133264076869) (lf 9371981922920320254016) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528440295513) (lf 134701583761450) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10182981044251920580612) (lf 126453166161978) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548461) (lf 7822284272944942678060) (lf 1548461) (lf 1548461)) (node (lf 104576584825608357357961290) (lf 8412697198885266473044) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3514795) (lf 999900281473581064) (lf 3514795) (lf 3514795))) (node (node (lf 4228112407) (lf 13690830872) (lf 4228112407) (lf 4228112407)) (node (lf 1663171) (lf 8265006136212335362102) (lf 1663171) (lf 1663171)) (node (lf 140752589619360) (lf 1130511267736879112) (lf 140752589619360) (lf 140752589619360)) (node (lf 3178801) (lf 7969849206241004863510) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3457383) (lf 1071975465952804952) (lf 872488965)) (node (lf 95668988559498) (lf 1144039658134208536) (lf 95668988559498) (lf 95668988559498)) (node (lf 59928820162629) (lf 1144034160575987770) (lf 59928820162629) (lf 59928820162629)) (node (lf 1007735) (lf 134702523744288) (lf 1007735) (lf 1007735))) (node (node (lf 647215) (lf 14227767303) (lf 647215) (lf 647215)) (node (lf 12282388627) (lf 13691076684) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 9371900862525073948744) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056411) (lf 138003206307928) (lf 2056411) (lf 2056411))) (node (node (lf 100066162565266) (lf 1116998270033264704) (lf 100066162565266) (lf 100066162565266)) (node (lf 96114251522628260181950494) (lf 7822338316140471222316) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6241869901) (lf 1144030862041235540) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 7969660049559096819724) (lf 3211535) (lf 3211535))) (node (node (lf 35736342700049) (lf 1035922479140667416) (lf 35736342700049) (lf 35736342700049)) (node (lf 125907571876035) (lf 8265060179407863906358) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134568224772871192612) (lf 1103472078054785036) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3391803) (lf 8191093047033168429088) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 3473779) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 139649520484396) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695947) (lf 8043681241621995257920) (lf 1695947) (lf 1695947)) (node (lf 2056439) (lf 138001058660388) (lf 2056439) (lf 2056439))) (node (node (lf 3288473613) (lf 94561892663303) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 125359358771296) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332425) (lf 1035937872572366920) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544902398014) (lf 134703328591940) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 50031738707987) (lf 981901276328181844) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926223028272) (lf 8486484153190006341676) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114603743) (lf 9371972933313251541088) (lf 17114603743) (lf 17114603743)) (node (lf 3424537) (lf 792710507210866700) (lf 3424537) (lf 3424537))) (node (node (lf 2885984291) (lf 109955995090968) (lf 2885984291) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 8486511180285328752694) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 1130488178797658132) (lf 16040911015) (lf 16040911015)) (node (lf 3195205) (lf 101166076461092) (lf 3195205) (lf 3195205)))) (node (node (node (lf 109960827576452) (lf 3506557) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228243495) (lf 14227767354) (lf 4228243495) (lf 4228243495)) (node (lf 6107586627) (lf 9371900858127027437632) (lf 6107586627) (lf 6107586627)) (node (lf 8121147495) (lf 1130514568285077542) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 1144008872681259052) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184567) (lf 7527091331768779194412) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885001) (lf 9150566957436944203852) (lf 16711885001) (lf 16711885001)) (node (lf 2105593) (lf 5460866824533992112136) (lf 2105593) (lf 2105593))) (node (node (lf 12684894357) (lf 1117015860944044043) (lf 12684894357) (lf 12684894357)) (node (lf 141300197695665) (lf 1144008871808679980) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690018385) (lf 1103463281693196296) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309861) (lf 1071957876316946452) (lf 3309861) (lf 3309861))) (node (node (lf 125905692565667) (lf 918844280247222296) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259970569) (lf 1026926274868150330) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288176133265261609002) (lf 1130494776001740822) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3342673) (lf 792726999885283370) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 972888582535184458) (lf 1138821)) (node (lf 1035927981531652258) (lf 1008926169741606936) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410416455883) (lf 1117004865827602490) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911023) (lf 1130507970409906202) (lf 16040911023) (lf 16040911023))) (node (node (lf 13758472325) (lf 123154631229464) (lf 13758472325) (lf 13758472325)) (node (lf 12953460911) (lf 119860189937736) (lf 12953460911) (lf 12953460911)) (node (lf 12544200349672429731908) (lf 7822338331533634011208) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 206716307046488) (lf 1130514568956166192) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1237015) (lf 136348770959418) (lf 1237015) (lf 1237015)) (node (lf 35738356244511) (lf 8486367059599694495788) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825607806998102042) (lf 9371927890719907987540) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211529) (lf 5534689831825006821388) (lf 3211529) (lf 3211529))) (node (node (lf 10805829783) (lf 15301640216) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 9150449851752004452406) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 1130522262853320712) (lf 7181492323) (lf 7181492323)) (node (lf 3326257) (lf 6272640667264605274138) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1409392645) (lf 3441003) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416811) (lf 100067101294636) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758972100) (lf 1117015860944044090) (lf 13758972100) (lf 13758972100)) (node (lf 1007715) (lf 1130514567882424352) (lf 1007715) (lf 1007715))) (node (node (lf 1433745) (lf 15033524320) (lf 1433745) (lf 1433745)) (node (lf 20669939732) (lf 123159530176596) (lf 20669939732) (lf 20669939732)) (node (lf 14564352151) (lf 981894677043822664) (lf 14564352151) (lf 14564352151)) (node (lf 208915397443676) (lf 16845832296) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 18143619768329) (lf 1008916274136809479) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200686117039) (lf 8486421102795223040044) (lf 140200686117039) (lf 140200686117039)) (node (lf 12839366271999406669900) (lf 1008926170412744794) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3326223) (lf 6272568601973985820684) (lf 3326223) (lf 3326223))) (node (node (lf 10625756967207516225552) (lf 100059450884120) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117111747322053) (lf 8265096208204882935862) (lf 117111747322053) (lf 117111747322053)) (node (lf 134155788370084) (lf 1130507969470382092) (lf 134155788370084) (lf 134155788370084)) (node (lf 3162431) (lf 101165808025632) (lf 3162431) (lf 3162431)))) (node (node (node (lf 73735) (lf 3424633) (lf 73735) (lf 73735)) (node (lf 792728653582860428) (lf 112162400469046) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1958095) (lf 9371846814931498893376) (lf 1958095) (lf 1958095)) (node (lf 2056419) (lf 1130514568150859812) (lf 2056419) (lf 2056419))) (node (node (lf 5435957257) (lf 864785695783780396) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669479) (lf 139653010145376) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972287513) (lf 1144024264971468872) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204310388927) (lf 138002266128458) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 85232590957989897410068490) (lf 1144030862041055243) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926222913568) (lf 8486511174787770613804) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967070927) (lf 1117015860944126048) (lf 14967070927) (lf 14967070927)) (node (lf 3244315) (lf 101164465848332) (lf 3244315) (lf 3244315))) (node (node (lf 12013838499) (lf 123151745237016) (lf 12013838499) (lf 12013838499)) (node (lf 1695945) (lf 8486529194683838267446) (lf 1695945) (lf 1695945)) (node (lf 57731273498697) (lf 1130494775867523092) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408201) (lf 828759099599880230) (lf 3408201) (lf 3408201)))) (node (node (node (lf 106507) (lf 3408255) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 15435874362) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 9150566950839874437184) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 134701315325990) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 981884783653765174) (lf 10134659219) (lf 10134659219)) (node (lf 16644513974) (lf 900814488306401324) (lf 16644513974) (lf 16644513974)) (node (lf 136904298930377) (lf 1008918473831350348) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105537) (lf 828744803935240200) (lf 2105537) (lf 2105537))) (node (node (lf 103364831690900) (lf 1144039659006836836) (lf 103364831690900) (lf 103364831690900)) (node (lf 9445602264933595545776) (lf 918834384642457654) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332555800609) (lf 1130488177992351752) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260711) (lf 6272586621870053474326) (lf 3260711) (lf 3260711))) (node (node (lf 125355399856260) (lf 1026930672914726936) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333745161) (lf 1144019866924613690) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742821) (lf 138001058545686) (lf 7315742821) (lf 7315742821)) (node (lf 3424597) (lf 1071957877793341482) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 101166881767472) (lf 155653)) (node (lf 10846928735012479320070) (lf 954875276826345496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119310502109321) (lf 1026930672914726970) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315497005) (lf 134700241584150) (lf 7315497005) (lf 7315497005))) (node (node (lf 1269899) (lf 1138712) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 112163071557696) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 9150593972437638709312) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 138001058709546) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013723795) (lf 112159514787898) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 1026915279751823404) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398278219) (lf 9371972922318135263308) (lf 51133398278219) (lf 51133398278219)) (node (lf 3227907) (lf 7010483398720960593928) (lf 3227907) (lf 3227907))) (node (node (lf 2214846491) (lf 1144050653250650123) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 100062672142390) (lf 1597507) (lf 1597507)) (node (lf 12986944727638820388896) (lf 1130494775062216712) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244331) (lf 828753600967917590) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3514795) (lf 999917876880851032) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 1026943867054456856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981897982089117834) (lf 1117009263874179130) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1144045712428351662) (lf 137999044902938) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 385041) (lf 11543863340) (lf 385041) (lf 385041)) (node (lf 864788446912544912) (lf 136352864600136) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311307530437) (lf 9371864833728054919240) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121531563521802424) (lf 138001461477438) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10256632912558071889926) (lf 981890281211904064) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 69823216705591) (lf 7822320301741961707564) (lf 69823216705591) (lf 69823216705591)) (node (lf 1126021967331868874) (lf 9371954912317672259668) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178765) (lf 6272559594774731063308) (lf 3178765) (lf 3178765))) (node (node (lf 14966579355) (lf 819749693805658136) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 8412616117599299239990) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 1103463281961631756) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 7453250302382673575962) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 11068532857727317475340) (lf 116559775957036) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1695823) (lf 126450951569466) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 137999447556128) (lf 679987) (lf 679987))) (node (node (lf 1433759) (lf 15436177510) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 139652204838996) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827027) (lf 1008916274808094792) (lf 1827027) (lf 1827027)) (node (lf 2007229) (lf 138001460625470) (lf 2007229) (lf 2007229))) (node (node (lf 48929945329673) (lf 1008918476045942860) (lf 48929945329673) (lf 48929945329673)) (node (lf 1144019871287656622) (lf 8265096202707324796972) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 12913153249393756454942) (lf 1035947768177016922) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326229) (lf 738667311682322444) (lf 3326229) (lf 3326229))) (node (node (lf 12953329809) (lf 981884780365135896) (lf 12953329809) (lf 12953329809)) (node (lf 125907571875973) (lf 9371900852629469298742) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616103) (lf 137998105182220) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375425) (lf 7969759141945038684196) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719403) (lf 126456051843126) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 9150503900445091135552) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 134701181108260) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 1026915282369413164) (lf 10805715085) (lf 10805715085)) (node (lf 135802505322647) (lf 15435907174) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426767385) (lf 8486457149184428113996) (lf 66526426767385) (lf 66526426767385)) (node (lf 9445881521099733975230) (lf 138004682096720) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10805797013) (lf 119856096428122) (lf 10805797013) (lf 10805797013)) (node (lf 141300197744825) (lf 1026915280154820652) (lf 141300197744825) (lf 141300197744825)) (node (lf 17114587343) (lf 1117018059967381604) (lf 17114587343) (lf 17114587343)) (node (lf 3211553) (lf 828750302298767380) (lf 3211553) (lf 3211553))) (node (node (lf 12013887651) (lf 918839882200645656) (lf 12013887651) (lf 12013887651)) (node (lf 126457663258818) (lf 9371981917422762115126) (lf 126457663258818) (lf 126457663258818)) (node (lf 61030211084363) (lf 134700107366420) (lf 61030211084363) (lf 61030211084363)) (node (lf 3457357) (lf 972878685722574886) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548871) (lf 3539291) (lf 104465953325118) (lf 548871)) (node (lf 88859811120685952352403462) (lf 112157300195352) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 1144024264971190330) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324303) (lf 1103472078994309146) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9887652990688889487364) (lf 9328607256) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1450033) (lf 125357211287616) (lf 1450033) (lf 1450033)) (node (lf 51132995625029) (lf 9150611986836148224064) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 138000118448170) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 123154631229498) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 1144008871808286764) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909905947) (lf 1144026463994724428) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293443) (lf 855785093397463048) (lf 3293443) (lf 3293443))) (node (node (lf 2080595991) (lf 475160) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 7527136373262611120182) (lf 13624713411) (lf 13624713411)) (node (lf 123709958062240) (lf 138001058430984) (lf 123709958062240) (lf 123709958062240)) (node (lf 3375405) (lf 999900282413105174) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597603) (lf 3457381) (lf 130854232637544) (lf 1597603)) (node (lf 783720904639398026) (lf 1035953265466703896) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921869) (lf 1035947767908483130) (lf 44535388921869) (lf 44535388921869)) (node (lf 1949872) (lf 1130494776672829472) (lf 1949872) (lf 1949872))) (node (node (lf 647179) (lf 12885426183) (lf 647179) (lf 647179)) (node (lf 417811) (lf 123158993305676) (lf 417811) (lf 417811)) (node (lf 1098997070630109380) (lf 8486457146985404858440) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1007707) (lf 16443179088) (lf 1007707) (lf 1007707))) (node (node (lf 10671546515) (lf 1026926277485690944) (lf 10671546515) (lf 10671546515)) (node (lf 69823216672799) (lf 900814490588217388) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224371956382669815962) (lf 9371972926716181774420) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293453) (lf 7231790286609372577804) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627843104918) (lf 954857684640038936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681079912863791333380) (lf 9371846809433940754486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134568226422340206660) (lf 1130488178260787212) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3424567) (lf 972862188887408666) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3359091) (lf 13221568645) (lf 13221568645)) (node (lf 103915460059301) (lf 126455380754476) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989323) (lf 139646433312826) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 1130500274499485732) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 16643981323) (lf 1187857) (lf 1187857)) (node (lf 11437512780695877238806) (lf 14630600794) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826967) (lf 1026930673317609544) (lf 1826967) (lf 1826967)) (node (lf 69826438225983) (lf 138001460822078) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10330573015638421438472) (lf 1144026463994478603) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1144019320927797406) (lf 9371900847131911159852) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101321435) (lf 8486529217773582450784) (lf 15101321435) (lf 15101321435)) (node (lf 3277079) (lf 7969759128750899150860) (lf 3277079) (lf 3277079))) (node (node (lf 1008911880453079184) (lf 100062672109592) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377182341) (lf 981884781439172662) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007335) (lf 137998105378828) (lf 15504007335) (lf 15504007335)) (node (lf 3522881) (lf 855785095276511268) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205143287027277830) (lf 3416479) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3154468903) (lf 12885426234) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632368042000) (lf 8412670166292385923136) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007253) (lf 134702523793446) (lf 2007253) (lf 2007253))) (node (node (lf 11879587985) (lf 94567328989228) (lf 11879587985) (lf 11879587985)) (node (lf 9076626847213796245654) (lf 17046683754) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885013) (lf 8265123241897275113548) (lf 16711885013) (lf 16711885013)) (node (lf 2105599) (lf 1130534363252768862) (lf 2105599) (lf 2105599))) (node (node (lf 12684845205) (lf 1026943869671735392) (lf 12684845205) (lf 12684845205)) (node (lf 106115557171361) (lf 9150620983040286703660) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332690051161) (lf 1144040757645885542) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178789) (lf 101165002522644) (lf 3178789) (lf 3178789))) (node (node (lf 6778298403) (lf 1026926274868150296) (lf 6778298403) (lf 6778298403)) (node (lf 44535120437257) (lf 954868679756480570) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076604459) (lf 1130491477466808342) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244369) (lf 7969849215037097885734) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548883) (lf 3244383) (lf 1071961177267748926) (lf 548883)) (node (lf 126455515504802) (lf 1035944469373550616) (lf 126455515504802) (lf 126455515504802)) (node (lf 99740291179273090748661770) (lf 1026932871938015290) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110621361574202983892762670) (lf 1130500273828397082) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 11611021453) (lf 119852807421963) (lf 11611021453) (lf 11611021453)) (node (lf 1369129474381430800) (lf 139650862661696) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 51133264076821) (lf 1116998268758081600) (lf 51133264076821) (lf 51133264076821)) (node (lf 1693419988264484952) (lf 138000118644778) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14295408787) (lf 7114014731) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 8043645201829859950636) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961242) (lf 8486484175180238897236) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3547567) (lf 101164197412872) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 14227767320) (lf 6375596055) (lf 6375596055)) (node (lf 1728707) (lf 8412580088802280210486) (lf 1728707) (lf 1728707)) (node (lf 1859683) (lf 1130514566271811592) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 972859989864153110) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 1144040757645852696) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1026943867054456890) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 138001058627616) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590002182) (lf 14630871130) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 100067571941522) (lf 136353133035596) (lf 100067571941522) (lf 100067571941522)) (node (lf 1098997070629994644) (lf 8265123239698251857992) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1007725) (lf 134705074077790) (lf 1007725) (lf 1007725))) (node (node (lf 18143619768341) (lf 1144019866924613643) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691372719) (lf 8043699245025388494892) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510321749) (lf 9372062998708729348180) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 8191020978444014092300) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293657) (lf 94565113888792) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747289283) (lf 8486421108292781178934) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134568226422339960868) (lf 1130494775330652172) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3440955) (lf 828753601639006240) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511117) (lf 12214288438) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 8265042170506912530496) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 1103486373316771876) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 94561892663307) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 126458870415456) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 9150620998433449492552) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544365527102) (lf 138002265931850) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10404224882845061103626) (lf 1026937269984591879) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 175926223028256) (lf 981879283881033772) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321375) (lf 1035951066711900256) (lf 15101321375) (lf 15101321375)) (node (lf 3490073) (lf 855785093665898508) (lf 3490073) (lf 3490073))) (node (node (lf 2886000675) (lf 112155286781976) (lf 2886000675) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 1008906379203444790) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 1130491477332590612) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 999889283538616356) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13422895236) (lf 3539325) (lf 13422895236) (lf 13422895236)) (node (lf 7449468967) (lf 14630469690) (lf 7449468967) (lf 7449468967)) (node (lf 12470404363979179180050) (lf 8265123235300205346880) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 8121147447) (lf 137999850012710) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 100064886734902) (lf 1812111379) (lf 1812111379)) (node (lf 12886417590) (lf 8412535047308448284716) (lf 12886417590) (lf 12886417590)) (node (lf 123709622493385) (lf 9371927886321861476428) (lf 123709622493385) (lf 123709622493385)) (node (lf 17249018081) (lf 828739306377019400) (lf 17249018081) (lf 17249018081))) (node (node (lf 12684894349) (lf 1117018059967332363) (lf 12684894349) (lf 12684894349)) (node (lf 141300197695649) (lf 9372062976718496792620) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332690018337) (lf 1130484879457419272) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162407) (lf 7969849205141493235732) (lf 3162407) (lf 3162407))) (node (node (lf 125905692565637) (lf 954873077803057176) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333810761) (lf 1035933474257109050) (lf 57730333810761) (lf 57730333810761)) (node (lf 109412288176133265261412394) (lf 1130496975025029142) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3277139) (lf 972878685991010346) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 111063023288394) (lf 1204357)) (node (lf 1400875) (lf 1026940568519524376) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 981901273039798330) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114718415) (lf 1130514567479771162) (lf 17114718415) (lf 17114718415))) (node (node (lf 112711552835717) (lf 125351036649483) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751766673) (lf 123158724870216) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544200349672429731860) (lf 8043699260418551283784) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 141303956054201) (lf 138000521101360) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 30238247673875) (lf 139647305891898) (lf 30238247673875) (lf 30238247673875)) (node (lf 69823350956091) (lf 864785693569187884) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066955) (lf 8412724220483030745172) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 5682263784414951669772) (lf 3227913) (lf 3227913))) (node (node (lf 12819112095) (lf 15435874328) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 9371810780636921724982) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 1130525561388253192) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 828753601236353050) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3457387) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 11543199788) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713499443340) (lf 1144037459110920250) (lf 112713499443340) (lf 112713499443340)) (node (lf 1007699) (lf 134700912476192) (lf 1007699) (lf 1007699))) (node (node (lf 1695889) (lf 15301640203) (lf 1695889) (lf 1695889)) (node (lf 169328146415636) (lf 125358553464916) (lf 169328146415636) (lf 169328146415636)) (node (lf 1827033) (lf 9150566955237920948296) (lf 1827033) (lf 1827033)) (node (lf 2105595) (lf 134706147819630) (lf 2105595) (lf 2105595))) (node (node (lf 48930482233367) (lf 1008916277022687304) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200686117023) (lf 918828889097732140) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826911) (lf 9150593986731289870426) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 6272586616372495335436) (lf 3178773) (lf 3178773))) (node (node (lf 87046201075363972919787536) (lf 864791188308672536) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907840344261) (lf 8412670160794827784246) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099004218327990436) (lf 1103489670241091596) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244351) (lf 1071957877122252832) (lf 3244351) (lf 3244351)))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 846773498580123788) (lf 116560447045686) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040845519) (lf 8043699256020504772672) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 134701180911652) (lf 2056403) (lf 2056403))) (node (node (lf 3288604689) (lf 900814492802809900) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841255) (lf 126459138850916) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865689) (lf 9372062992111659581512) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204310257855) (lf 1130534361910591562) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10671579283) (lf 1008926169741606923) (lf 10671579283) (lf 10671579283)) (node (lf 106115691421881) (lf 1008900881645305900) (lf 106115691421881) (lf 106115691421881)) (node (lf 17114587355) (lf 1144037459111002208) (lf 17114587355) (lf 17114587355)) (node (lf 3277083) (lf 972854492306014220) (lf 3277083) (lf 3277083))) (node (node (lf 15235063971) (lf 125351036928024) (lf 15235063971) (lf 15235063971)) (node (lf 15503843529) (lf 1026920777712959542) (lf 15503843529) (lf 15503843529)) (node (lf 66527500755017) (lf 134702523645972) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162443) (lf 855785095410728998) (lf 3162443) (lf 3162443)))) (node (node (node (lf 221195) (lf 3441023) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 868410) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 9371927879724791709760) (lf 14295916691) (lf 14295916691)) (node (lf 17114800375) (lf 137999850209318) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403094675) (lf 1026920777309929483) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 918828887084318764) (lf 136352328261814) (lf 136352328261814)) (node (lf 1117015867454554312) (lf 9150593979034708475980) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 17248821441) (lf 7010438362724686807048) (lf 17248821441) (lf 17248821441))) (node (node (lf 103364831690892) (lf 126453166194790) (lf 103364831690892) (lf 103364831690892)) (node (lf 9445602264933595545760) (lf 981884780365168694) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 53332555735073) (lf 1103469878763061256) (lf 53332555735073) (lf 53332555735073)) (node (lf 3309863) (lf 7453178242589612261398) (lf 3309863) (lf 3309863))) (node (node (lf 1026915284114751620) (lf 1035937872303685656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532535098593321028) (lf 918844280247222330) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7315742797) (lf 1130507970141470742) (lf 7315742797) (lf 7315742797)) (node (lf 3473749) (lf 909820590197129258) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 972874283515314224) (lf 286725)) (node (lf 10847144907794593103878) (lf 1008918473160097816) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118760746287240) (lf 1035937872303685690) (lf 118760746287240) (lf 118760746287240)) (node (lf 1957999) (lf 137998776467478) (lf 1957999) (lf 1957999))) (node (node (lf 1400971) (lf 94560952975371) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 116561118134336) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 9371954901322555981888) (lf 14698569875) (lf 14698569875)) (node (lf 2089207) (lf 1130507971483648042) (lf 2089207) (lf 2089207))) (node (node (lf 14161207443) (lf 116553870163979) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909034) (lf 1035922479140782124) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 51133398278171) (lf 1035940071595622476) (lf 51133398278171) (lf 51133398278171)) (node (lf 3252619) (lf 720650714149552136) (lf 3252619) (lf 3252619))) (node (node (lf 2214846487) (lf 1144050654123114616) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 1116992771199549494) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179297) (lf 1130496974085505032) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260715) (lf 855785094336987158) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597579) (lf 3375461) (lf 118759604682840) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 1035951066443415576) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 1144030862041055290) (lf 1679437) (lf 1679437)) (node (lf 17248936113) (lf 1130534358689366042) (lf 17248936113) (lf 17248936113))) (node (node (lf 647185) (lf 12214255627) (lf 647185) (lf 647185)) (node (lf 1466419) (lf 139651399532616) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 8043735289215570313288) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056315) (lf 134703329247300) (lf 2056315) (lf 2056315))) (node (node (lf 10256632915856673923078) (lf 1008911876090232839) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 69823216705583) (lf 8043681230626878980140) (lf 69823216705583) (lf 69823216705583)) (node (lf 1126021967331868826) (lf 8486529211176512684116) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195149) (lf 6493920523659648335884) (lf 3195149) (lf 3195149))) (node (node (lf 12819095703) (lf 94561892663320) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 8486403093894271664182) (lf 55531042086981) (lf 55531042086981)) (node (lf 1035953273856082082) (lf 666609718919331852) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522869) (lf 765696606027989018) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 11068532859376786243596) (lf 119858310889516) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465227) (lf 1117019159478976570) (lf 5436465227) (lf 5436465227)) (node (lf 13651140118577370775602) (lf 1130534359092019232) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1695903) (lf 868359) (lf 1695903) (lf 1695903)) (node (lf 65425170161703) (lf 123159932829786) (lf 65425170161703) (lf 65425170161703)) (node (lf 14967005335) (lf 9150593976835685220424) (lf 14967005335) (lf 14967005335)) (node (lf 140754267570364) (lf 1130522266477199422) (lf 140754267570364) (lf 140754267570364))) (node (node (lf 48930482233353) (lf 1035940073810214988) (lf 48930482233353) (lf 48930482233353)) (node (lf 1144019871287656606) (lf 8412670155297269645356) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 105785658228184424664121374) (lf 1117012562409242714) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162391) (lf 828753600296828940) (lf 3162391) (lf 3162391))) (node (node (lf 15100813457) (lf 1008906378532012056) (lf 15100813457) (lf 15100813457)) (node (lf 125908377247941) (lf 8265123229802647207990) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400242012188368994) (lf 1103503963892465676) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3408193) (lf 765702103586127908) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 12214681654) (lf 3288719399) (lf 3288719399)) (node (lf 12396576851988690042896) (lf 9371864829330008408128) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224480056518695862450) (lf 1130534359360454692) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456909) (lf 1035922481624170540) (lf 11879456909) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 136354877866086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900407449987383320) (lf 954875278302806092) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 9445881521099197104318) (lf 138003205652568) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10805797005) (lf 1117012562409111563) (lf 10805797005) (lf 10805797005)) (node (lf 106115691323553) (lf 9150611975841031946284) (lf 106115691323553) (lf 106115691323553)) (node (lf 17114587295) (lf 1144039658134257764) (lf 17114587295) (lf 17114587295)) (node (lf 3244321) (lf 720657311219318804) (lf 3244321) (lf 3244321))) (node (node (lf 15235113123) (lf 954868679756480536) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 1144014369366818870) (lf 1646665) (lf 1646665)) (node (lf 61030211084331) (lf 137998642249748) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490125) (lf 999900283486847014) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 155659) (lf 3342685) (lf 972881985465417790) (lf 155659)) (node (lf 127005875298467) (lf 1117004865827602456) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979639883) (lf 954875276826345530) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503516619794991923246) (lf 1130493676758532122) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9887797105876965343236) (lf 105557411430407) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416622125) (lf 126456722931776) (lf 35737416622125) (lf 35737416622125)) (node (lf 51132995624981) (lf 9371972915721065496640) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023607) (lf 1130522265135022122) (lf 2023607) (lf 2023607))) (node (node (lf 1220629) (lf 125351036928011) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 7379562415175108132908) (lf 12953559213) (lf 12953559213)) (node (lf 52232909840411) (lf 9372062994310682837068) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 101164197216264) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 12885426200) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 7822284278442500816950) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564909216) (lf 1130507969201946632) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3440941) (lf 101165136936982) (lf 3440941) (lf 3440941)))) (node (node (node (lf 873787397950750852) (lf 3506533) (lf 972881980096708670) (lf 873787397950750852)) (node (lf 95669055742090) (lf 125351439925272) (lf 95669055742090) (lf 95669055742090)) (node (lf 42336231399437) (lf 119853881704506) (lf 42336231399437) (lf 42336231399437)) (node (lf 17181819056) (lf 1130496975696117792) (lf 17181819056) (lf 17181819056))) (node (node (lf 385055) (lf 12885426187) (lf 385055) (lf 385055)) (node (lf 3959873587) (lf 125358016593996) (lf 3959873587) (lf 3959873587)) (node (lf 1098997070630109332) (lf 954873079279550536) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1007675) (lf 134704671424600) (lf 1007675) (lf 1007675))) (node (node (lf 12282159251) (lf 105560230330379) (lf 12282159251) (lf 12282159251)) (node (lf 96111964126363120197550110) (lf 9150485875051465343020) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321755) (lf 9371981933915436531796) (lf 6510321755) (lf 6510321755)) (node (lf 3326221) (lf 7453151215494289850380) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 1008900880973791256) (lf 1318945) (lf 1318945)) (node (lf 97926681115943860034904068) (lf 7822338321638029361206) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13134568226422340206628) (lf 1103469879031496716) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3522871) (lf 828752502127362080) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000375941) (lf 3391859) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 11543593004) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 1144050653250650170) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 134702523777060) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 16644137080) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091763) (lf 136354072559706) (lf 105015777091763) (lf 105015777091763)) (node (lf 1108007568621060246) (lf 9150611991234194735176) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 14093884496544902529118) (lf 1130534361105285182) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269787) (lf 1144026464867303500) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 8265123224305089069100) (lf 1581121) (lf 1581121)) (node (lf 140202833862875) (lf 1026943867457142880) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293463) (lf 765688909446594572) (lf 3293463) (lf 3293463))) (node (node (lf 1335331) (lf 1144014369366392856) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 9371927874227233570870) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577847527) (lf 1103512759985618956) (lf 16577847527) (lf 16577847527)) (node (lf 3547567) (lf 101166076264484) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9664798852) (lf 3441021) (lf 9664798852) (lf 9664798852)) (node (lf 4228243499) (lf 13422362682) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 954868681233039424) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 138001058676774) (lf 2023543) (lf 2023543))) (node (node (lf 792721505079361672) (lf 1116987274916986924) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 9076653869361651826838) (lf 139654620758136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272265) (lf 8412697194487219961932) (lf 15101272265) (lf 15101272265)) (node (lf 17249067233) (lf 134706147213416) (lf 17249067233) (lf 17249067233))) (node (node (lf 12684845197) (lf 123152416636939) (lf 12684845197) (lf 12684845197)) (node (lf 106115557105825) (lf 9371981911925203976236) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332690051153) (lf 1144050653250650218) (lf 53332690051153) (lf 53332690051153)) (node (lf 3195173) (lf 999900282278887444) (lf 3195173) (lf 3195173))) (node (node (lf 6778363941) (lf 105560230330392) (lf 6778363941) (lf 6778363941)) (node (lf 57730333745221) (lf 981890277923356730) (lf 57730333745221) (lf 57730333745221)) (node (lf 58830516477995) (lf 1103472078725873686) (lf 58830516477995) (lf 58830516477995)) (node (lf 3260753) (lf 972868785957175334) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548899) (lf 3277151) (lf 972885284000301124) (lf 548899)) (node (lf 126456052375714) (lf 116555346771992) (lf 126456052375714) (lf 126456052375714)) (node (lf 99740291233317385788735498) (lf 1035940071326974010) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114718439) (lf 134702523695130) (lf 17114718439) (lf 17114718439))) (node (node (lf 13758505101) (lf 119856096296984) (lf 13758505101) (lf 13758505101)) (node (lf 106114751783085) (lf 112163608428616) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972254741) (lf 1144019866924957760) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307161192) (lf 1130534359763107882) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14295408773) (lf 9329000506) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244535) (lf 8265006130714777223212) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608357357895706) (lf 981901274113589332) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3383707) (lf 1071957875511640072) (lf 3383707) (lf 3383707))) (node (node (lf 6375858207) (lf 14630469656) (lf 6375858207) (lf 6375858207)) (node (lf 1859779) (lf 8486367065097252634678) (lf 1859779) (lf 1859779)) (node (lf 6913040483) (lf 134699301863432) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 6272613645666841002010) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3359083) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 136347495776280) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947140) (lf 1035951066443415610) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974931) (lf 1130507970812559392) (lf 974931) (lf 974931))) (node (node (lf 1187979) (lf 15033171975) (lf 1187979) (lf 1187979)) (node (lf 3422855189) (lf 139651667968076) (lf 3422855189) (lf 3422855189)) (node (lf 14967054547) (lf 8412697192288196706376) (lf 14967054547) (lf 14967054547)) (node (lf 1007709) (lf 138003608961118) (lf 1007709) (lf 1007709))) (node (node (lf 13745439023113) (lf 918844284475113544) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691372703) (lf 8265060173910305767468) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321741) (lf 8412724223781565628506) (lf 6510321741) (lf 6510321741)) (node (lf 3260687) (lf 666609717644263436) (lf 3260687) (lf 3260687))) (node (node (lf 10625612834976808763408) (lf 1116987273641295896) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125907840311491) (lf 918834386655871030) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909316706469) (lf 1130496974353940492) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473723) (lf 747685504442744864) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 105565330604086) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 8412616123096857378880) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 1130507971080994852) (lf 2023635) (lf 2023635))) (node (node (lf 2214731785) (lf 94567328596012) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091735) (lf 15033253984) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332377) (lf 9371981927318366765128) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304358756543) (lf 1130522267282505802) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10404368998033136959498) (lf 116555346771979) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1441187619047604256) (lf 9150566939844758159404) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202833862863) (lf 9150621011627589025888) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162395) (lf 101164465651724) (lf 3162395) (lf 3162395))) (node (node (lf 11208532131) (lf 116553870163992) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 9150593966940080570422) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720846502) (lf 1103472078591655956) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260741) (lf 972867686445547556) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13422952585) (lf 3359103) (lf 13422952585) (lf 13422952585)) (node (lf 7449600047) (lf 15033172026) (lf 7449600047) (lf 7449600047)) (node (lf 1745107) (lf 8412697187890150195264) (lf 1745107) (lf 1745107)) (node (lf 8523800679) (lf 1130522264866586662) (lf 8523800679) (lf 8523800679))) (node (node (lf 5570207763) (lf 864791188308672523) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261814) (lf 819749697295401004) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930389) (lf 8412724216084984234060) (lf 136904298930389) (lf 136904298930389)) (node (lf 17249018049) (lf 828743704423596040) (lf 17249018049) (lf 17249018049))) (node (node (lf 12684796045) (lf 1117018061242564708) (lf 12684796045) (lf 12684796045)) (node (lf 141300197630113) (lf 864791188308705334) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332689952801) (lf 1103464381204840456) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211559) (lf 909808493958610964) (lf 3211559) (lf 3211559))) (node (node (lf 94569074278532) (lf 981894675969933336) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852041) (lf 105560230330426) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288167125515646877738) (lf 1130500273559961622) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375445) (lf 999900283755282474) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 118759604551760) (lf 1335429)) (node (lf 58827026571307) (lf 1035947767908483096) (lf 58827026571307) (lf 58827026571307)) (node (lf 8043708269824413548682) (lf 1008922871206674490) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718383) (lf 137999044706330) (lf 17114718383) (lf 17114718383))) (node (node (lf 13758734477) (lf 125353654517784) (lf 13758734477) (lf 13758734477)) (node (lf 12953460909) (lf 125357748158536) (lf 12953460909) (lf 12953460909)) (node (lf 12544182333624451366932) (lf 8265060189303468556360) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1153058410315284696) (lf 1130522265537675312) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 30238650343447) (lf 918839886428602432) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356211759) (lf 9150449846254446313516) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066907) (lf 8486511196778003169364) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 5903624713299868942348) (lf 3260681) (lf 3260681))) (node (node (lf 14966595743) (lf 868376) (lf 14966595743) (lf 14966595743)) (node (lf 55531042021443) (lf 7822320307239519846454) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789635) (lf 134699302060040) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 7453232287984164061210) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3506539) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964965) (lf 105564659515436) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758972044) (lf 1035953265466703930) (lf 13758972044) (lf 13758972044)) (node (lf 1007667) (lf 137999447359520) (lf 1007667) (lf 1007667))) (node (node (lf 1302667) (lf 15301959780) (lf 1302667) (lf 1302667)) (node (lf 20669825044) (lf 126458065109076) (lf 20669825044) (lf 20669825044)) (node (lf 14967054487) (lf 9371927884122838220872) (lf 14967054487) (lf 14967054487)) (node (lf 2056381) (lf 138004682702958) (lf 2056381) (lf 2056381))) (node (node (lf 48929945346057) (lf 1144024264971190283) (lf 48929945346057) (lf 48929945346057)) (node (lf 140200551833775) (lf 9150503889449974857772) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701915) (lf 9371954915616207143002) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195157) (lf 7453178237092054122508) (lf 3195157) (lf 3195157))) (node (node (lf 12953329823) (lf 900819985864507416) (lf 12953329823) (lf 12953329823)) (node (lf 112713432342661) (lf 8486457137089800208438) (lf 112713432342661) (lf 112713432342661)) (node (lf 134155788124324) (lf 1103492968776024076) (lf 134155788124324) (lf 134155788124324)) (node (lf 3277119) (lf 7969849211738563002400) (lf 3277119) (lf 3277119)))) (node (node (node (lf 319495) (lf 3473785) (lf 319495) (lf 319495)) (node (lf 846771849111306380) (lf 119858981978166) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412365) (lf 8265060184905422045248) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056371) (lf 1103500666968145956) (lf 2056371) (lf 2056371))) (node (node (lf 5436088337) (lf 918828891312324652) (lf 5436088337) (lf 5436088337)) (node (lf 105015642841239) (lf 15301689444) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769417) (lf 8043735291414593568844) (lf 66526963769417) (lf 66526963769417)) (node (lf 140203773386943) (lf 138003205521488) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14698143899) (lf 1008926172627337306) (lf 14698143899) (lf 14698143899)) (node (lf 106115691421857) (lf 9150593961442522431532) (lf 106115691421857) (lf 106115691421857)) (node (lf 14967070879) (lf 9372063005305799114848) (lf 14967070879) (lf 14967070879)) (node (lf 3293467) (lf 828744804740546580) (lf 3293467) (lf 3293467))) (node (node (lf 11476983971) (lf 7114014744) (lf 11476983971) (lf 11476983971)) (node (lf 1892553) (lf 9150611981338590085174) (lf 1892553) (lf 1892553)) (node (lf 66527500738633) (lf 138001058529300) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195211) (lf 882806693175001126) (lf 3195211) (lf 3195211)))) (node (node (node (lf 352267) (lf 3506559) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 16643981370) (lf 16040468655) (lf 16040468655)) (node (lf 1794259) (lf 8412724209487914467392) (lf 1794259) (lf 1794259)) (node (lf 16712130791) (lf 1130534359494672422) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 100064887128118) (lf 12013707411) (lf 12013707411)) (node (lf 16644571321) (lf 954857684640153644) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 9371954907919625748556) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 675614717875765256) (lf 3187075) (lf 3187075))) (node (node (lf 103364428988556) (lf 136347495776267) (lf 103364428988556) (lf 103364428988556)) (node (lf 9445602264933595480224) (lf 1008906378532044854) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53332287299617) (lf 1130491476527284232) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326247) (lf 828750302432985110) (lf 3326247) (lf 3326247))) (node (node (lf 125355869642884) (lf 109958276907032) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564270277) (lf 954873077803057210) (lf 14564270277) (lf 14564270277)) (node (lf 7315742765) (lf 1130514567211335702) (lf 7315742765) (lf 7315742765)) (node (lf 3490133) (lf 972870984980430890) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p40629 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x384a5ccc6b117320c5c1928c9697331ac45f3831d17311f161a987c50f6147761908b84a3b70aac15c51d7810a475a8ecc1a30699475e118822f0052031487251d58bb24132888c1a12221474e01980351b7605ac6f051d1855e0c9418451cf827604dc6ea81671b514736155830890ef21e443b90d2a397384c2f68e1ca1eb02e407490f4a0c341846bd51c9889a469a8e3c6b1034e0b5c1a651c581fa44ba8e1c28d23831af431851bf834e0b5c09951a38556468a8cad1951bd206146f64703816a1c0c3c1478190ca1e028dec28d22ad46ee071806ea3731acc383d0931d151bfe02f826b016a1cd438387790e621bfc3c991b8a247021c141822f046608d40e79122a3731ac488982c1068a0d3c14a51b790aa1de28dac0d901a635c28d9c7672363215438e51af8d66424c6ca51ad80ba048a8d5c13b036d46a6359844f234f424c739479980ba1e628d2c0e10169468e15c90bb0611468643c87b0a33f031c1a6519d8d66424a8cdc0dd01b235fa8ccc2b9232f434434b5195830e063470547958f061e5414950878092421a3cfc79f0571464e358865f0ca6067489b82ed069946464338726a31f443414950518c8e1aec828884ca31b439c369518ba1ce434a38bc71710ee42fa8c4c4cd1dc1461e4338782a2d745ac3bc518580be45da8c1c0b5011e460639888650e4945fe35f8047009205fa8bec735016945ee3878292a2f3073c119517783aa081a8bac029046544460429110a2e7424c70e517180ca0014090479590ce1e528b7c04900dd45a68b480b4a2db21543a5516b90aa1cd28b4c737210a04823ccc0b50e6a1c1c3a581288e1f1c3c3cc5167831a0644701516580fa01fc709516390ca1d1a8b0c5ed0a1e2b3289ac05d2269457e02e803701ae04ec8aec065221702d48858718a2b70a1c16a8212a2b321143ae50f38d7e1af435880b901ca43ca8abc6bd0c5d45560ef8232a2a70b541a2512384ce017c35880b5221e1cd41a78707068a1de416082048eeb448c3ba5109a2123b928a8c18d0241453e14382eca29b21943ba51438a1e450a8a5c8670eb1452635f914784ba09840438283228b0764119514382ae1f8605a870b8eb21c0e4338732801b055c3ac875d0e061c2c39987e1016a00342095141833a1ac413e8367069144fe37f8763037143d635f86bd0d6243d289ec6b10692032c1a78445036e02d489dd10b0ec544e605c82a4a26f1ac40ce8363069144d607c9133816a1cd4898c7070e96048a897c1a321c944b607d8132a2571d34894c8450ef5449e0908065224b1d1c891c8650e3144863b2873f90ce1cfa0ffc08703fd41e60449078a23f1c3c3be511d808e01ba88dc87b107321b441c51198efa02d43878738a2231acc88841ff850608ba0fcc1f9003e07fa88bc6b105ae0d8c1a25115810a4442889c1d5040944460818162a21f0a44886c0b50f26442e4328730a2131acc07082910f261bfc39880b5088e4412883c6b3089a44168498edca20709f43155101a1f6399a87fc6b121fb02e405d834ca1f7075c10950f9850e43de0eb8214a1eb02ec07590f387060d22878c04d00e543be8218694a1db0084875c02d03ed43a633b86d121cf21dc38b886990d21aea872c6b321c702140b150458ce24112870c65d0ca6437e1f28459099d0d1e35e8628868b0d1c0628344a1bb1ac41458625018e0d2286dc6ed0c2e1b8a3d7c66d077612b238ac7150f5d42ee85d87b0a1b319b427686a2a1af07840f18666a14b0c448524713893a1ffc34c871310c1435604b8442a1a719c485f50b3a1661ec2868c859219f21b43cf471190b61c443e48352a19b1a0c33486f705e61a8a865c68f0d3f19a4379869ea193077401747c58e2e1f12863c6790da543160da8354a1870d5416587c50f5321e43d450c18b021fe4436881ea17f1aa436947a18f420d5438887c8a17b21dc85dc8790f3942e615d907f8d7641fc3d050b78dee42ba428c8510c8d1fee42e87faa16b1ac433e86e28eab1c4c3aa480590f22012859c87910ad42c607682a4a15f19a434f50ad8392164a3d6c7110f5a0b2a855c85d0f4142a6151829b0195429e0f38285045942960e2809702f9428e32d864d20ad42862c0882190b6217441045b98cd616e284fc6eb0d41427600e802b07a1426e04381d9049b0a0c116422b83b209341155099899a1314086509781d601ba84ac39320c5424e044845307261092848c293211f1dd44328792a11b1a0435247bb90ca1eea845c6b10de20c3c36350898d160f92843c0e900e14216422874ca107030c01750818d7620ac83fc85d10dd07760ed81dd0ccd41f6345845307c941ee0448d9d20f3115421250778d021a7a83ac6290c6209fc839c45d019541c632a8661099d41be2238468a0db03a4037506b81d21014038481190ca2042834c6b11899419e0758072a0cb21943f450638112114c20f50619b2a143c6ce505f8d760d4c435886d0f8d417633a84e30d31416e18986c6a0b31974327905786221b1a82ac5330d5a10342fe90538a261aec402905190f221a2827c285045d413634b85af20972164414c86d105141263568533081a146281ac5d32069411e2978514a08b1a5c368904390ae410643c8876a07f19d434c503d88f611f4017503b8d3240e631c82b8a06f1abc1578317060d40d60ef82810435) (ReplayFast.packedGroup 6 0x37860c191aa9ba337846e8513b816a44ec0de4dd18332068c888805b0d7e1ac435e8ded1bfa035c1398dd106fe49541a8925f12020c9449a525fa22206646f681a31bfa0d440d28e0324ae060c92ec0b50e6221943c982949ba344440d28e0324ae068c6fe8273033237b406b8183018e031405f805b0d66496c05a873110ca1c946e88dab0066023c21384231bfe10b47004dd1a22206947019257034637f413981991bda035c0c1805b018a496c05a873110ca1c640b58dd1006a0504032525b80fe01ec6fa9259a49236aa92bc6b3089a424c6ff4de18332068c062805b058a474c71b80d70276019438c871b10ca219c39887470e4e3784055826704da3a6474391d7249208d40468dba9bc3068c0cc8e370276060c02d92571bc203cc09152578346066471b80d7034a3b240c1805b02d636ec03d80b5089a467476152559d320b146fb4e818d6209f48ec478990361e22726ce4d1d0245160439144a4a70b5c8ab525184fe1892927d24f1c4d48b60ec922ca49f0c0c74b5247831e01f492347d590aa1f52926c1f903f6492e0ec825ca493020c125822ea48f0cbc0aa92458f82206c3af5181a30202d2921c051049e49060ec81f6a47f1ccc05a523d86061c2e05a870b02a948ee1b882fea0cb02d423590650e6148e613f8628a46f035c0678e2d02ce36d291ac0f501e638448888df2a2a71ac48a95233810e47ea918d1fd06b548be07382a4a45b021c1248230a40f04dc903522b853e09728adc1d722b548a609d9208a44f016c06792269bbf04dc6ef5227811a019c912d1b10e51488e07c8120844b0c0c112521b81da486a910c6b10346487e13e8348a437066487280292222021432f86532282486c178521d80fe089290dc27b0196085490cc619068d1e7e436879ea42f1afc13d82a50172039c87280fd0301485604286bf0d66007402a805102c606640c052138c3218a2908c31d06a5483e32d864b0b75483640d8739016a11348ce8e3aa417174c31247b390da1eca904c05b01ae061c0db812122da1d9a3c3c8450f0d473e35f90e501fa06040459111239e3744903c1411bd948163f987c30e5d480e38c88650e8e049a900c7890e5b206c39651ff81ce094c15251fd90b61f228fdc1df050208ca8fcc05102fd47de13d8212a3eb1a5c8f9c6bb10b221b443551f1836e47be8988766a3d7011c0c051dd817245ba389c47109ba14c438951cd84f643ea8abc6b106c20d12823c6710d2d201e4368806919745b43c247b1851a1b4e303862a8a37146c53e86d315221ac4576831d035e0d548e687c68da7146c8ab86d31c360d8c70c46d3a2ae1ec428d81af0d662b343588aed11961a9c0cc8163003a03f40e481c5133e2b5c037853f0a5e1b4c2c1813f027235d2369c53f103e208c4368825100e21fc82386370da5455e3d8811b0a3606bc53e86b3159a1ac4576865f0ca60c541928a6705d60bcc4cf8aeb0ce2072456b853f0a5e138c88bc58310421a6242dc85d10b5374e39c80b48f63146c53e86b3159a1ac4576864b0cba0aac3d891e90576043c6e99111222e267c70d8111063a2b0454884af03922b5c29f84bf1c41374e53e82ab0f6247a415d810f057207ac28d86bf0c9619746f481671b56267c0888ac1095e374c1b88df704c209045274dd389da0bfa463d14122911ec68f486b115da29f415586a70f3a21e43d88309063a2a448e88a670f4e1f3c431851b05e62bac4cf86710d32138c0e48ad68a3729f43588aed0d7e1af428d8315063a0c945488a6706fe0df41798aeb133e19c41558dd3118e455c15d87a70f9e218c34c84d109c6164c56b5157933e1afc325865d021e04440a08ac1096605ec0c080532222039c0378d78918f267c46390d123b9374e53e86b115da146c1928a670d7e1af418a831d15220df415582f315d619c43598acd1c1644446f68dd31baa0aec07e87a721ca1f3c0d288631c821a6429f84d122ad374e4cf86bf0c9619740878111026e2b046bf84b3030201348f5451b8d7e146c6e98e0b222247148978ded1baa00740c091eb933e46ec09b8d7e9ba7374c4cf51578b1e2b5a6e9d1570a361afc8f48dd3021e05048f582d71bd235e4897801d23db46ec0c051eb94fa1ac457686a714ce0abc33c82cb0f5621b43d983089ba747ac0d3911105ae04cc07d8dd2a3d737a48e28dd0a3d337ec8f3d1111c311fe643687f8a39b21b43d991cca3bb04d415d515794fa47343d888790f3a267c09a915585560aea28dce1b1c6e44446fe851b133e04ec09a8d8f1bc22326075916e918f0bcc575899f0ce204f434c451b9c6e386c8888dfd030e1acc56686b115da232435f86a70d7a0dfc74c8a9101ba146c11a828f23ae3a1c11c8dbb02d6378407991cd0f721f3c44091550c0e455a28dce9901ba386c8888dfd030e1acc56686b115da232435f86a7149e231c743825d04ca05ac6f080f3239a1ee428d87cf110245528e6ca7d0d4e47328aac6d10daa19e42a18798918f386c8888a7d0d622bb4465865f0ca61a9c10e830b0f721f3c440851b1d9e1b44142867922aa0bc4533451b8f721f3c440880d0d662b343588aed0d4e231c228844f0da618dc28d48c784d62324463918ea0d308cc7434b99869e2e648ee9068a3cb1ac45848b73063a2c728f1cb9917ed47862ec8c40a3bf017c889820522f2)) (q (ReplayFast.packedGroup 6 0xb14139819f20d303e40c1805b02521d34422877b24e1150e710819f1c15018e07c807d0a7a046c0c186530d6219745c485430a7e1e645bf84cf09de26ec0318b7897df082408d8db5018a1acc32f86531c2238b48c9819f05e239c473c8bef20d2469e35986b124d60c5c1908c3297df0824716819f1cf24724062811b232639c432f865305e236d4708807d0306031c05f805b0d66469c7348233045e00b411a84251ce6143c5c8829f1cd6036493f4b918d661ac45c88c7d064a2fba8d3c2091c5a067c73c80c50236464c7388db51c221acc18191a720d22fba8d3c209037e38b2898c3711cdd41a628791a68413082409d80d700b641a43b388550e3a1d2c032813b0306016c0028122a0d304ec06b8183036d392e02d803700c9378e8d887969bb708bc11a8dd084130d3c1048de31bb538ae06280bf039e07548344de39b6a1ac41608345058a386c07c813b01ae060c02d8de323de06e26f1c1af1b6a1ac41608345058a046c0d68de3097a3b1a6f1c57f1d89378606b806d80b601b26edc34f0d6208241608345027636d40c1805b1c2239c403e80f9062e37560aa91310eb53746019808c8e8f04ec06b8267224d0c6674b922d1ccd082618c86bf035e36d40be805b0276060c6e892230e8e219438c874d108a1dec09d80d70306031c062805b0d62449c032826704da09d400380371c9a082492485c10c4a3a5a6e8c13b01ae36d40c180c5224e099c1368e152492384a18ccdb50276035c08d818300b61acc708807d01f2488c3a6874b108a215439b875b02aa055c8d3807d0306197c329850f1cf206ac1788e7117320c6420780b49b6b060c06380c5017e1acc0d181a50332374492f8e4b1baa48dc7388e791c5a49e493d8e6923ae08cc11a802d084a39cc0408ddb06a239ac9339249108a36d4395808c9bb704ec93c9237036e48243b49235108a376c395816b011a36d26eac0c7018a1ac49198de10e0e49dc6ea47078d6601fc04087069bab48cc0cc81a30306016c6ea8e871c5e035c7158de3016938ae91980c7018a1ac413b920b1d2d378e92f8199246638bc09d8de29bab497c0cc81a32222060c02d927524fa481c09d8e371baa09bc01980b50e622194392808d046a08f490a8e2aa4fb068c0c180c7018a016c35892751bc602d4137827124163b3a6f1ce4b24be060c02d8de30e6937566d8816b1ba949d60cc9272a42b075c90a81f69bc721543a581269bc348cc725925f033206940d181830172031402d8ec91c823a4406b813b00fe09bc93a80b50e621cd443288550e4a1d8c3a58de102420d3c1a8800501e63a846f182a502d608d40468dc8a4eb0694359927c9c97497c6e88199034a068c0c186b30582392c73c8ec91c8248cc748807f04de49d4731915f24fb49f4940d0931db149f606380c50d62113c9058eec9c97497c6e881990346060c06380c5017e016c3598e4b246e39c4716813b239249e493d8e6923ae08cc11a802d084a39cc040927d10ce1c9c0468db5249239ac1a8927f84d2443a93ec7330eca02d418f81b6a4f7374493c91c924be0664716813b034639c491b818300b601fc13780b50e62219438c8e7d00ce0fe473a5279806600d46da816b1bb5472635991c89c97031c06286b11c9649de228920b220d49ce06b910181b638fa72dc3510529392e16080c51c96440487d86b32126396a880ce4b24660b0492f81990346060c06380c5017e1acc109802d084a38ec7618e8b00fe49ca725d2330582497c0a7851b0332068c0c18081220217b47438e2f04ee49d48af8e4aa4eb031487d5101858249d493b85d3058203148805277818e0314358821b0c4a075c7335275810248cc92f81990346060c06380c50d62482c7678e471d2e49ce137915ea4bf44440d28e0324ae068c6fe8dd11be648cc6fa826f033237b406b818300b601fc05a87391036211c0a7851b018e031405f86b324b638242f68dff084a00b48e985c10429496e06380c5241b1ac490552038aee11aa8e9c6cd0c2545e604f825e9ba306640d281a32222060c062805b1ba2474c6f68dfd1c06035c13992572406496c05a873510aa1de406280bf222608148bc8df4a40744440d191d31bfa09cc0cc8ded01ae374432f865304020bc402d86bf0d7a0dfc6fb835111ee497a8e9c19900c2480c8e980d7233638c28e9cdd103320694888818300b6474c1399127240e04ec6ea8e4102d636c403d9271241a1df2938c0c5017e444c102926da2f238ba893c05b22e2206c3be82050026001c89352039ba206640d28183018a02fc02d91d304e649b49018e41027645c440d877d22260814937d1791d2145c602d87210e9e45c2936d1d304e637440cc8183018a016c06b80cf1b6205ac9248dd51c5e04dc079911322560482901d1d304e637440c180c7018a016c3589203108a1cdc3bd8205041600442e080b50c4a11448835203a3a6374488881a30cbe194c10082f10d62480c933926d14d545ae8b5820aa4db374488881a30cbe194c10082f10332069406380c50d621af4366853f1c8e18947228e3f0b220fe41ef8ba2a407374488881a30cbe194c10082f10d66297a8e9cdd1034606640c1805b23a638dc06b813b24060192935c6b30d622f3c18e8b7ca4d3424c71d52678e9a060c932c05b0276049a931c0b506621cdc930c8450f7d) (q (ReplayFast.packedGroup 6 0x36d435985e71cf23b2471085eb1d220c0c305844f2501182e2f58e9103aa36d4710807d0306016c35980b50e66219c3c182290bda4a022f5cdb51c4201f40c180c7018a02fc02d86b3046600b40e781d9084a398c76c8037089e1d7a2f3c6ff00c6066c0d386bf0d661ac435e860b06fe179c5c985eb173238b47388e731cd61b345ce4b9997321af435f81a703360dfc06280bf0d661ac40e781d11c5608cc72686cd1c5e3a2c5cec3510a1e31f25ccc4510306016c03e80b50e6a21543bc873110ca1e4c35e86bf034e066c1bf8205058236c43668b99173a38ec28791a69b63031405f8e871d3208bc5f7c23505252e663668b9d06a22e648d34b9d80fa114435986b118fa391c5ccc50f1d352e4e35e86bf00c6069c0cd837f08a236d40c186b11c22386c7058e150d9a0d4449a8e468bcf018c0d3819b0c1611446da818300fe179c7088e1b1c1638541a88e468c17114437f8db50d66182c28d8e111726424c8e54b939b6a060c06380c5017e016c1199249005a073c6d6807b00661d7e05a8b770e62170443287192469182e22886ff0306016c03e80b50bce17ac39b8845102e1cc4432872500c6069c06280bf0ebe1b34305850f1d1608bc92482351ba237023afc07d018a02fc743822f249208d46e88dba8c17060c2a545eb818e031405f86b30812109401682332371179e22886ff0306016c03e80b50e6e21143df873310ce1f7c3ac8063034e1acc849807d08a2060c2f38ec30a1e17b430545e78d661a9c35886cd060630cc1998c4d0a1e143428185eb0bce39cc396c2c70586414237fc063033649ca031c20900c636d40c180c500b637a46f98e0300fa1bfc92b872d1bea1d7c704827517262ddc06c80cf24b237da5c9c5c51c0d1d7e0318db51bd2082470180bf018e1acc062872d1bea08cc01684251bfe143c6f992570dfe01f40c1805b0d621af431285c10ebe2ddc1398dfd232637b470085910aee2b1a5bbd119040d1cb603182091c06495c6f986ff1b6a37a403e8183018e031402d86b104da1cb470486250b82081c3be881b0e7202d43afc0db1c011cb60318df304da082470192571b6a37a403e8183018a016c35986b1233a37fc28785ed1a921b346fe91931bda035c05a873310ce1d643ef860b882e150e00a81568413018c0d48df3035637f40cf8ded0cbe194c17882091732469c37f8db51bd201f413980d70306016c2a1877d10361ce405a840f233a37fa2a1c2730d62081418b83211501082603181a91be61bfc6da8de900fa06ac6fe8273033e37b406b865f0ca60bc40c180c7018a016c35986b10a86081c2e0860b0c4a37dc70490931bfe113c05a87310e66219443387250f0608246fa83030bda08a2305c6ff1b6a37a403e8ded01ae37f40c1805b0d7e1af4146837f23c638c4704860b1c8d1bfe06280bf039e07541198df48a8706a4031819f1bda035c6da8de900fa37cc0d58dfd04e6060c02d877d10361ce405a86b31c02424c2238dfe841336d40d48de900fa067c6f680d7018a02fc1179249046a37446d540638cbe194c08d820917de1d7c37f831505e2018c162854301f209cc18a811b1b6a060c02d8e25035a1cb45c981d120d11cb618a8db5035a3adc75083710e5a2dda031c20917de1d7c37f82c50236197c329831505e2150c139805b01b22e740318e251b623bb2712c2c523de150a6d8c07d04e636c4748830314a936c60c180c7018a02fc3598233045e00b411a8425221e113c76c406380b609cc16280d9173a150c03e8db50306031405f80631b621b3422892629b6344249278235045d2e7606380c50d6218942e0874d0415150e1398db5018a02fc2a191df0efa206c39c87211b6a060c02d8e1f1c4a036c22483f9016a000c0344b93818a1ac403183031c9a36c41b88b91173a14fc0e08b929b633a149168e5280c71acc0318b7c8dff36d437f8e1b041238dc08d80c51b6248543af81bf0d66424c761850f1511391e13a805b01b24972718c267018e031435886250b82081c3a6d08f05291bfe062811b041236c490a875f17de36d48c98e0b0e9a1bfc133826d1c6238bc14f81fe8dff36d4705807d0306031c06280bf00b61ac471a83611c62036437f8e470c4a170414a879710aa1de4103917724d9448e1198e2e8dff38c422891230dfe38ba3afc209023636d4062920b1b621d7c70d91931c1536c60cf81ab1c6d1d7e062811b0412482c90a834f17de031c05f86b30cbe194c3a682f11b621d7c133826d24aa3a1c1199249005a36ec2128ec5087e3b0c216850f155548d61f283e700d11d7e71580f900b648d4103877d10364674761850f0ebd48d606380c50d6217043128ecf0b8a3b323afc07d03061d7c0ab484f90da213c3234db19c5603e40c1805b1b6241a689482049b63031c06280bf0d66099c1368e991d0e08cc924802d1b761094762843f1d8610b452d474d81f22fbc104811b018a016c35986b123260d14160874d1c76143c834826704da38c471792491b6238fc21f842d155544a63be881b0e9e04a23a6c183018e031405f86b3084a00b411981291c5e1d3413691292225485676491931c81482e5f7811b0cbe194c18a82c505e24822396c07d04e6031405f805b06063a44119822f2492073c11a8dc9040a033c019808d0e5a1df2904c6b114d6481e18e8a54a3df) (ReplayFast.packedGroup 6 0x1d2c0a884591c1244645f78e9f1cee13346ff4e0980b6382425e80f9024604fc7744e9f8d660544358806308b215a42b5872d04de01f40c7805b016a1cd442a874b0e66219c3c1873110ca1fa4181853d17de0754114840d1cee41bc74dd1891c0138262668e089cef063c03e8e9a9be3016c358908e8c170c0c137818f00fa17b4305472da33a3b74396844b089e3b52396cedd04ee063c0a8807d00b602d439a88550e961cb491984cd1bea03e425e8123027e3a3a396cedd02a244148918151031e09dc03e805b016a1cd442a874b0e5a2fbe02d84cd1be603e425e8123027e39da396c08704ee016c05a873510aa1d2c39888650f260c5426684bd1d3e1cb45f782308e5b1cd442a87790e62219438c805b005a073c0ec8207040a170416290e11be20f9c3964e9f80b6495474f8df7027e049a891c08702a2018c13c91078d661ac435e84590ad2032c25e80ed0b25441613b807d031e39a426691049dbb05448838edd2246111c77251239d2e021c8fd8e7f062a17ac0c7807d099a3a6c70443198e6a21543bc8e97010e47ec73f83150bd6018c02d831904f20744119820500520b0416281331c11441e22e910722330a24906510f858a449a883c06321e64702882ce9b1be943ce35986b108ba15a40c7807d0d7a09fc26684bd0b2603b406580871d1639a47468df504e6111c74dc0f9058a1e625cec27924911cb601b80688a1b0b041a6423b806602420a9c3711d5505461a386b32126054c76c85090a22054403e805b0d4e3b8406d84470a1a098c13f828905160a147508e791d923a440ea818f016a1ccc39a886710aa1e0c3bc918f0452444c11d85ef0e5914360a98ee101b6018c02d86b108b63a6c7488b9d015e063c8b381851d9239041a6834922820b04171834f1d42143473c4b9d8d6218942e081531db2111c06d807d00b6483473c826d17393a6e03186bf010e08bc11981d90e9b032c150809504c114363a6911282a7054c1458e6302a60a2413f82630a061434287819102a201f435990f321263a6a778cef10169440643287e908cd3a6e02d86a71daa3a6c73980db0892075405a8b770e621ccc39a886510ce21543c987830ef20a4c11482050bfe166c39650f382a60a1428791b882a7018c35986bd08b6054c04490f282a71ac422d815102a6143c03186bd1d863b541a491c1228242a42c88e3b1d6f15dc486415380c61acc35e815304de3adc044845721e7108c21280cb071a110c07386309d6f143c0c8807d00b61ac476a80db089202d439a88550ef2116c31285c1241a45dc73941538a1e064403e8153220a46e20a9ce8b010e47ec11981cf220105460a8815321e6441c75b828b22323b2275bce0300c61ac488c8ec9069a0d24160834f2452390489b8eb6a20f441c887828b1cc5443e89180890d66115c2118425071a443c2215123a20e143c879815300c61ac474c8ec305160d341a482c1069e48a471d91371d5543ce0a890f322323b2414591c71d6d446603e83031d22021c8fd8285220a08cc73c8ed9039e09cc770805b0d62036c2238b772213170422d8624a1e7441c731828b00c61ac41a491c70a1e1acc884808908ae108c21280cb071a0a8c8798442a21f018c04b80caa2133b0c14591c71d55441e287815100fa0c0c729808723f60a1411981cf220244160438285046600b435984570849440602d86b11daa39cc22d80db089209cc847c62520d317045bb4ef18e6a46c40344ecf9c123b3c07c830302b510466fe8dff0822105a776c737108a205c7438e2f1d223a5c36685470aee3a3239dc73b01693a66701850f1bfd39ae704844f1bfd018e03183469ccf1acc8824063a4b6018a731c6b31d92424c2878ec29ca746e42878e909c9b1b342a54e478d9a0cca718c05b0276048a712c51b2396389a20bc5ed082d381e35f817c9b6b0b041094b998aee41923afd1b10fd910461378303002a005c0ad84110451182e114801302a9179e76481a91bf9082639880b480c7018c0cd85e71c5a035c6da8e1100fa182c0c1805b041239e48e480b50e6221943f48e7d1cea15dc1fc846a8bcf182c06380c50d62179c31285c100c6066c1048db500b61d7c7108e4100fa035c5cc8dd18d663b846d8d093088e3b625ccc183016a1cd442a8779018a02fc5bb917724dd1d7e30580c7018a1ac42f386250b82018c0cd8db5030602fc02d86b30ebe382c06b8b9918fa08cc01681cf084a2ddc0408e1c98fb45947098b9d83aa2dda5ccc6b3089a45ca3afc60b018e031435885e70c4a1704031819b0306016c359807d0ebe2e648808b77089a49a25ccc0c5017e073c0ea91228ebf01f430580c7018a1ac42f386250b82060c05f805b0d66035c849875f039e004c0ea8233237211348a14b938e66219c3ac81568ebf2ddc22486ff889a3b52305c0c500c6066c0d38db50d7e1bfc139826704da3a1c3058e988dff0314031819b034e36d435f8e7104de09a47348e6b0c1749240be45e780c6069c2f385eb8bd609d413b8e708bd739fc1398ece8bcf1bfc03181a7041236d40c180c5017e016c2f38e7f1c4e3b3c776910700fa02d439888650e321db42f58e97046608bc0e781d9046a399c01b8b7700d207c42ed8ef08bd736d4713807d0306016c88380b50e66219c3ac86b30606056428791048bcf1bfc03181a70412)))) (q (q (ReplayFast.packedGroup 6 0x391403186b1050e0d3416a81231c31399e9108e8106c20bb2722d1c10652048c031865f0ca61ac413e8349069a0d848f382ec9c7f016c05a8e3580b61cd442a874b1b6a04820dbc351036d142e285850120a10ca619491c09b631afc3598db09bab048c712494f9bea48a47174329868e048c03186bf0d6609fc4a7827f0246018c35f86b308b6375422d832904fe048c0318e09223238d488383189c6b1ac413f845b0c4a17041948dc50246018c02d865f0ca6441c8fd90a90bd62e4417891111c2209cc63e4e098d66021404180891b5a10fc5c98e1c9bb709cc734432984fe048c03186bf0d660ca44a7ce1b010a058c07e845b129d0ca613f812300c61afc359845b0652375670f8db1810a058c07e894f9baa032a194c45b22321ac413f8dc508b618942e08db104de0874091851b00b61acc8498ddb010a020c7088e1d087e111c2068905129e0ca463e4ddb8d66371422d90930d6209fc31285c11b6209bc03f812300c6016c74f80cb0bd60c6407680b50e6221943f48ddb1ce63b6c6f8c3f923c5376e6e281230a361034837846707f23bac2bb8e449b8b048c06b80cf01b638fc6e281671c3d36c609180630d7e1acc6d892331c2602140b180fd08b63b746eac0e701da06026d8cdb104fe048c03186b108b618942e091fb23723a347098e691d2a0204223808504e60fe488385eb23c536c606780db1ba930ce09180630d663874745917502c517ae0c981971c0644447104159816a4404398412382b2036406d8e9d0246056406b85ea8247056406d80cf01b2048c3598e9d1d8a37541818a749723469c5c84bef86060b145be415982b2470237fc6ff099a37f20acc34723be44640ac4b93885a250a193c53d064e2e6237fc18f03223b22193c6bd035e15dc2c886b30d6230a469f8d3b04460c9c7434159a3be056413e80630d620d2409186b3116a42a22f5c0630d6209f41a48361228238d22a3d16b01691046136911282b3056476281590246018c359865f0ca61ac420885eb0a8e424c26682f11cd63b948d482c5179e18345e645eb8d66424c37f8ee08823063c091807d00c6016c20885470bd602d439a88550e962fbc208815900c6048c2a385eb0a7a39dc74d4759828e06e2208c18f00fa016c0ac8759172617ac05a8737108a205c2088ee1031e048c7264b9380c609fc8fd8e751d1a09cc0ea8df08eb3063c0ac812300fa016c35986b10186032422d85eb016a1cc443287251dc23b943668c3306063a346ed8dd48823063c03e805b016a1ccc43387590246459a0acc15908222e4c222844b088e45dc7334b938822056403e805b1dbe45dc2f59192882f219c3ef441182b2048c03184110896111c2a38e668823063c0ac812300fa018c02d86b30d621af420b85690a8e17ac05a87330e6a219c42a87590f061f7c3a58e0917de424c26684bd1cee10442c9910501da25ae04382790195108e04484228a8f1acc13f9093220e43cc2a1c3031215105e22c815980fa477c18c81591d9239c40c8834700c61ac413f862523f617047668e8707f209b48f143198d6611246d84159831e477c091807d00c6016c35986b1172617ac05a8737108a205c0ac8e791cfe1b34619896b0a8e0c0c2bb8e691c5a09e407680ca82b31acc849807d031e016c05a873310ce1f7c09186b102b20fdc2a18319060630cc20b818f00fa048c39988670eb23b3c2618ee886331cdc42288170e66219c3ef818f024601f48e483188a870f9c03e818f00b60e1400b906907c9056639988670eb2063c091807d0a86056473e4417882e472a73ec6b321261cdc42288170e66219c3ef818f024601f403186b1063246243668547197e15cc6e691b91d1e104c1ff84291d11373613c91fa9727048c03186b30d6209fc31290930b8247ec5c98dcd1cfa39a41fc830307be30026e6c18f024601f4031805b0d6609cc05a873310ce1f7c8f183f91db63a54209842d0606373448580e70195478e02d80b50e62219438c8069000e2dda5c9c18f00fa016c00a91e31cd22e4c13780b4a3f7021c11791ef8542032a5c9c12300fa2e4a8f1c017031e01f402d827316ed477e22d8346a3971b3476c51c98d661ac48c486cd0a8e11842098cf523722e7421f51899db23a442098b9d085a37228b3c31902b30c0c0ac45438e66219c3ac818f024601f42a1508f9b762e747434151885a33b2091d1c123121acc0a886b100c6423c2b4812322ce471e35e84bd0b2546268c48346a327133425e8dfd1d8e03e40c6813f226546260a88123211e47048bbc6b30d62018c2b486bd04fe424c25e91070c4a164c04183df228236ec21f8ecd1d8610b41fc8936a2cf450476251438d6610960448424a2471fa423550e18c12305a847c1511dbf11741a3412382a2018c09180cd01b2033c06d8e9d1baa0c0c6e2808308b23b748ce83150a7a197c3298ed523123a6c73a82f1058a3a7c5c285ed1dc93b7613d80ca9bab37145ce8e8c82474674091472d87da1192091c72d0606063c0a8807d00b6048c26684bd1bfe3b5c07c813f1ba9048e0a8872d02460c0c223840f0a7a12f44ef8e9b027e3b7a74fc27f220d182e8d981bc82471cb4137818f02a201f402d80b50e661cd443388550eb21e0c3a58e9f0c1613346ff80f9097a048c09f8ed69d3f1cb4137807d031e016c05a873510aa) (q (ReplayFast.packedGroup 6 0x48e07a815480e3054c05f80c5030601c470d8e1d1c22020402f827302463894713922d173a08bc2278e0f1b5a08d401e821f0a86035470f421f885a387a091ce1104e6017c70e80810306031c06280bf0d62189470f85c1088e087c5ce82331b5a073c091421f9c3a387c22380c5018e1ac431285c11c22018c6bd8183043e035418c8dac843f09cc02f8c7c82a3012c84b412381aa2dda038c34700e23b0c0318d8f02a602e406280bf0c96196c7628ecd024608749168b9d0466423c72b85bb087e007c2168073155e10042d58ec0824701c47618ec5088e054c06280c70d6218942e08e711c56017c03e8183024605440cf874b16ed0546091807102a237f407c81531d8a3b0c0318d8f1cc6087c6dd8319808e425a10fc44700fa060c06a842d001905460388ec31d8a111c0a98ecd00fa1afc08d819b0352179c71b874b1cc623d4738805f00c6363c0c180b9064e0f9c1f590f11d8101c61a3807d02a6060c06380c5017e197c32986b10c4a17040388e731db6017c139815105e237fc162821f1d1608bc14f920914ad087e16280f904e6017c0ea850a82a33b540c1819b035238ec46b8ed9063202d439888650fd2480c1fa84c31dad01c60a980c5017e1afc32f865302a20bc40388b9d045e0a7c5c8821f033e05f210fc50f018a031c35886250b8201f40c186cb1b92087c6e88e791dc2017413980d50a8d01c632f865302a20bc40a9807d0306048c37f819f1c0e23e418180711be639d4716805d01f2111c06f870a80e3067c06280c70d62189405c80630e720b146bc804700e11ce60ea805f018a031c35886250b82060c35988ff170a2df4106843b081e1df4029881b0e7202d4194840120cd23e60cf8e8d1c5e39a46fa844701be39da37fc65f0ca60544178815300c619740d686ff037e2e448308e53043e011c18188ff087641ac26746ff8d9610fc47c830311fe087c16286fe91f31acc7468e691b6e394c21682c5176105460a986bf033623d40a981a9033623e40a88b7b060624745c9c0b922392dee35e85910d661ac47468e2f1ca63a442bb8bc71a7e0c9461441518352066c06386b1018a189405c843f02a20c0c48e894f87be01da48ec6bd0b22018c35990611b3a36646bf8577185123fe3598b8516fa10345bd48f98262054a0a8c6bd0b221acc7468e2f1b6e394c748857702a123d65ce817c8dff44c45c84153868e054c22d8dcc8d9710fc35986b11d3238046d5842d182233d41928bb08bd7007c0374543a30202420a9c1530a86386c0c985eb099a37a22a1c18f031a1bfa0a9c153068d142e894820c843f143c74c82c51cf1054e32f8653043e0bc4031827f02a6146c70d8e1d1af638446f48e1f01d60b1422d80cb0106150c70443018d960c04285415384fe197c329821f05e21acc35886bd11f2116c31288ff220e15a404184bd07be10fc2c981531d863b147668dbb1d8e10b41fa893682a71acc358830311ea24744858917120a0c842068153120523fe13f865f0ca60bc435988ff01d6032c041843f129e3b0c7318ec5172636ea4a7c6b3060623d44858917120a3a6420682c51ce523fe32f865305e2018c3598d851af2363c8308bee91f309fc32f865305e2018c3598d871d0e3a2c7348df501d60b1422d80cb010623fc47d8543887e103447c421f843e150c712894f1b6303ac8bf806e929f018c3598d8f1b2a368c18185ed185e13348304543843e018c358827f129e03b422d86250196133400d8db10a8635ea6d8c0ed00e1150e03186b320c2150c6c74c3382660074836494f84fe018c35e894f0a3638746bd8e1f1c1603ac22d80cb099a020c70485911c4210fc20685771289253e13f821f00c6116c266894f1b3a03ac065801b00c601bc6ce494f8d7a13342c8827f00c6253c8308e630a1e03ac1818ed51c763adc065494f8d7a13342c8827f00c61acc4a783031b1e3b1471b80eb0aee257c065494f84fe018c359890b1852032c26180eb1b3615cc6cc48d79daa037c71d474b9d8a037c71b432980c635fc06f8d98843f087c0318d8722fe41b210fce8b043e3a5c2278e6900be018c6c380eb1c26048c8b28e2f065202d4068911d1b6d0ca62668e97089e3a442878eec843f018c6c380eb0d6209fc22d86250196006c038c3df00e1048e091826f04da39c2091cddb1d0d018e8e18e450652087c1a380631c32021414386b106921af435f834d05aa0e0c0e280cb08ba0b8c0918df7032a3a8210fce190652391403186b1050e0d341608349069e45046d88edf043d1d0e4228742843f1acc042806302c603c48888123043e48a40ca8e40843f37b40c58e02824746746e283291c8a018c3588287069a0b8c919874b23821acc46b808500c6058c07883290d620d341608349069e048c28d9141239e253c111821f053e269a46bc32900c61ac41a481230a36375470982650446087c70a845b21520a7c46b474b8652391403186b1050e0d3416a834900b61afc35986bd1c3202140b191c501e238d41c181c5019611143a580b500fe0204619474b8652018c3588287069a0b54160805b0e6a21543a58e6b1bbe0482735c32900c61ac4143834d05aa048c8f44e358d660214031816301e200a419486b1050e0d3417182c106920d3c919805b228236c48e7894f017a111403f913d016a38d46f64e198652) (ReplayFast.packedGroup 6 0x49e02e81268243017409044138102104a047c07b011d024e03d8092845301fc11446cf8d521b3a183c6af060d146635685188a2b1ab428a430d8d5e0c32185c6af06150c2635783088da31aa436846d58d521b52399c6690e6520ae42e88508ea721743a9482590ba20aa3eec86d10991c1642a87048ee321543b8474190aa1d02104c86504111f3e43287dc8f9b1f3c3e647b98f9e1ee23d3c7cf0f4d208e41288229017209440547ff904a1ffa3f3c8250fcd20de425883c9067212c41947e590961f92416c84b10591c3643c870c8f8721e441b453b8f8614ea422c7c3109120d63e18834903b1f0c40e48038f86200a3f9c7c30fe51f663e187d89037206c423477390361dca23ac84508e9205e42288168ed321143b4470190ce1c023e9c8670fa51dbe433876e8d7721d435d485390e61aea426c86b0d75203e43886ba8feb21bc35d464790a6191a386c84d0c8d14ee407853a88eb1fd423a40198e1a0062384c70900311c1638280188e031c0400c4c33850608ca208c05f08212fbe07c805d22a1048e0c28122979f1a0486c4bb98d62436a5cec087214d0936043824c972719a484f422b810e08aa20fc089083d028604180a08b7719ac2dd442181121082119c087046508b6043822c845f021c1174231810e08c2374c6b10dd11b9e35886e68dc71ac437146e18d621b82372c6b10dc912be33684ae8a4f1acc29345298d6614a2295c6b30a55149635985248b7f19ac2df45bd8cd616f225ac66d096912c633684b0895b19b425644b38cda12ca350c6690d411a9633486a48d4719a4351452d8d6614b205ac40901692e4603191ae971b19fc34f4b858096419a48ec04d20d523fe0318d9a91f3018c6cc48f580c6365246bc0631b251f8e0318d888fbf018c6c347c180c636123dfc0631b051e460318d788f0f018c6bd478380c6363a3bec0631b411de637786c68ebb011c8364757833644b2091c07d02451c7638e88550f2e0a523a5c84b0f211ce637c86308e6f0c3c12c4735833604ca399c4f320ed1cc60cd8c328bd301fc0c783030bd205520dbc0dd036d1c9e02391ba8d4f063c02f82c5244517a62f482288bdf15a423f852a8bd31e1c3ae4543a2e2142e40d87c0870309cc0c7830322260ccc3bc88550f790de61c086c306f1087e7f082c51f1102d6038865f0ca602d48888e66816b01c405a915716f6087c02390ff00e6011c038827d0d620d3405f834521fe100414f88d6816b36c405a43298f861f8a05acb7b00e209f43588361069202e405a911d043f01c48a08e06816b0b0405a807104fa1ac41b083490356018c83086b3159902d603891410d7e23d405a416390ca1d5a05ac07104fa1ac41b083492282494c8ca80bf016a381c038827d0d620d845c98348816b018c6c28d8704da17b439a8da280e3087c7558071043e3a92038c0712222087c1948199029e197c32982eb0a3602d491986b3010a058c0148213051223fa05ac071029e197c3299111043e0bac28d86bd016a1afc1bd832902ce1d2c21f877c865301c410f832916f50c0603d80d3048200f4046421f816a01c404280630d660c040cc8163003a41b46ca8d8f010205940b3911100c636246bc91b51ae235d4134805d032600ec285808d0e4e219c399821f1b31142e03182350472475c6c3430180e2018c398807100c6150c05a850b24661af435f837f00e20ca488880631b12466c6bc8d7f03260d441808d7501e604d403191111af201748f8430180c6361c6c486bf0d661a9c358816b01fa35c412e90e50472479458a81a516422be42f485ef06023672398c3291b1d1b2e06e8081043e15fc89f87308a870ca46ca450b80e202d4888865f0ca60bc435e86bf06fe0bd2194c32911f21afc8f6432981fa477487240b58a1601c404286b3016a06640b18029243647da05ac91d0a1601c40a780b50a3647dc00f802921ca02e4037850b2466018c6ca8d870d9617b46d140b58e72142c03880631b2a1b2c6d180632466361c2f6844f04de44446bc805d1afe0624040827b1b320ca405a873310ce1e0c3ef8543242e08d4113801703a610546c1842d23fe35c22a1c737108a1efc13780631afe06241608085069e0cc43668d9d034a441a285c6b300e202142a1819902c6007407691110cbe194c17880630a1601bc6c7450b8d6602140cc8163003a03b40b3814f0a364444285806f16f51df63be8b908e971d2c6fd4b7b80c63632285c0ed06e201bc5c880631b0a36546bc82c5081a10fc28545438a86247603187391b1d23fe74285ed1d7d23e602486bf23d5235e21d80a08a8701c4888865f0ca60bc42a1477d881a142a3a5c2c51cdd142e2858b8c8a87150c39cc0eb0d7e01bc88e80490301150e0a7851b2222021403186b30d6236146ca8d7f1af2017c139808103120b1439a8da3089e17b46c391d7245a2e7413c8233046a360c6b8802901a200f42a190e5081a06945e786cd1b391cd6040805f00c609fc6cc8329088e02d439a88550ef21ce410681cf03aa08cc6c3473984fe1ac4884470b83360b6409947038336032a1a3c0b50e6e211440b854480e301c41a346ff8e0608a2038c0710d97116c88c464b810e413a2f3c2850c49144602580728a171ac447f831d17710c9e288850920a10c6639b80b480e301c48e0421f888e46920a9c04b20d9))) (q (ReplayFast.packedGroup 6 0x1a8a934c0e51e610e5e25e83970dc217241f252678bda368a931c033085a023a92fc50f082536ae07a81371b55497602a8118a4b7174c10d525984fa0a9292bc75f08cd495641188529c3b010c70e52538bda1842927c0870506032a924c287042548f63a08112a46f0424871855d068948d607980f91e3948a608490e29b13362438d513380ba44ca6d5c18d1b561d6c0aa522780b200ba911c1d3047a4872910c5a30d1a199a8f4c45323d1486e0d182830685485e27484ef07a1485685587c8a41b0c9481f9043217d482e04f8180a41309f41a65203835e160a900c5970b5d47ee2c1882310fd47c634186f30d4144fe2988111227d47be23c87aea3db11e425651df8cd2477a8f4c39307c9479e412883aa3cb027c13043d9857a190c2d943cf879e00841ec51df8de61b1a8ecc0530872474e1c683d0a3a342bc32a85baa39f0aa43d382b8a3971ffc42951c9835e163a8ddc53f0a5e160a8dcc479095d41be2fd906ea36b1fe441485ad0c82126a8d7c47709d212ba8d4c47909650c2e18e830a8beb17fc43487c30be9469e1448624a34b1a3c17551a3878212d28cec6f90b25466e15483210595465640788370bed0e3e33085bb0b7201641c783d0a32711dc257478d8f861e328c6c3c70b79462e8bb91898f6a46068559154a2ff1be4363517b8a7a149a8bbc07d00fe41ea8bac1c906f945ae40f8580a2cf0e742565165878216e28afc6c30c51454629f8516a27f01f4040904f08e244f640487fb093944c63388698a2530ef4221511d85060d2288cc8590d31444e37d86c6a223216c24e86370d31442608b84b2a20f16842cf802ea20b11fc2935101853247ba879d0f30dc1413e298904ea1e7187c30e90dba13e164286cc61f0195431e8fe8354a14f13a42c7509f838e070406550918d0e1b92847c837101d423635d86330d3141f68f98694a0f70aac18644f989f21a7a83bc28520e70764116506f810201fc830506ba3e61a62834c80920cf216c34c50618b3217da827c4710a31411614191d88dd31a1c3744f898102113c1044eed810603940654eeb803a07da006c18501f2143c0064ee986060cca772c423084a0e342214ee180aa07ea76fc26906a20cba76dc66b03f53b6601c80d907e601a22adc55b1daf11fc2924ed583260b140904ecf88fe15342924ecd81aa00fc21a80909d9345ec3a74da3846e368a2c4c1730b1105d60ba86c68b9f17242e786669d8f169c3334ec58aa6162a761c3971d830e543334ebf80fe09bc91e46ff80fe09bc18186fe8eeb1dd410346a7858a1a9c89582049d6f0b1407984112256048210fc21f20150dbe1bb836f0d8d3aae23b84ac9197232c1144ea18c3a1b8274fc1d11c961dd41024e9d880601ca74dc44904113a6683f82bc9d2f069c0654e9586d61b1a748c6870dde154c3724e8f80660fb421a80671d1b48940474e8987ee019c743c7230fe611aa742c1a902653a0631386c69cff0d841a14e1384da075403f805f22fa46dc7094e7d8a5e1fd273cc27f054939de37886e29ceb06ac1a14e738606063c0aa4e718356394a3b8c1d3044e1dc40f84e6b89d639a623b87ae9ccf0c4c12f4e638b820f9272dc7e5086d0b9617282df0ccd395e13385c50c1d394e14590729c9b1d043944e45a256082a6d6c033019e36b2720c2ab060d38ee21a808e9c6f101403a4e35a2c637ca718c57f037138be12b86c686cb0d9417f4e2d87160f42715c02d07a5389e38f8769037138961b286c69c43099c2e29091040d387e145862a9c3b125c0894e1b8d8618c236bc6d70d8d37f66fe83429c331d0c3844e158f0a063407c85e89c270814708c2c10685383e18290509c1736640364e0983ba07f2703c7750821380e8d880688b1316243634e018e1a1e726ffc04b00dd36166c287849bfb0a2c3704dfb86c60bd26fbc6870dc137d60d3912c9be7063407c91ac9bdb1f3435d4de98516377e22d80ca9bb70ef42dc4dd5862205ea6e8c6df05160d2a3cac2650f29373684085b29b9320142894dc5858236ee1a783429b630e2c1ea4dad811a48041134daba2da46b26d1c26503a61e563ca82269b431aec3e6835487230e441c786669b3b01948928bee9b371bbc34385530dc1366638c8d95a2c646b26c9c7a90f391dc63b887849b1f03a48b74d8d90a6208c2c047e78fce214a6c4d1910119361e3bd9085025136168db84109b0704ec5f74d7f8d1e0ba22f4d16d02510bbe07a85e885cf0b9c32c82ee9af700cc0464d7981f204a26bac45123a535c60c89134801b02040064b7780be2dda2a3c05f0a8d31f6354918c90f3061c8af4875a0fa133a2f4c26f0bd10e0602f8380844b01fc112472d81b61cb2439c449240521c61348e5a90df1144726486d84e639da435c6a92315219e03d922690cb1aa4822485d8cd2423242ac1871c611d1e0c38746847701ec11d48518d5e468a426c6af23a1212e0319060909301540fb48478d52431a41ec6b320f501a602d806880cb016c032406b80b601aa033c05b00cd17e635585f88beb1aac2fa45f78d5617da2f9c6ab0be517c635585f08a2f1ab428b45138d5a144a0aac07d02a9081602f8204812301ec048422780fe089a0abc07d02ad056e03e815a811b01ec046441581021052106c05f0419081e02f82068417017c105412980ba04a2092c05d0249) (q (ReplayFast.packedGroup 6 0x2b540d8899ca85711542908568a853040c8df542781da07341529425862645faa11c27b0429508630085aca6b319cc2cb93590d2d1ad62cb85d90d2e2164414884f0d6a16b2a0fd3fb09f9507629884710935506e1b08630a81f14c4238940ea8331b3c8218698a82f07449c95415821e46ba92ad2550b09504e0fb85bca8230b0490d540f8ff2126aa06c10f02f1502e37686c68f97208c3e55409830e501e07991aca80b062c0dc5403a3720f42a00c31d27c1389e06b8e26a7ff00ec068808e9c9b00ec0688e4ca7fb198425953fb88ee12ca713c13b1c4d4fe61208090a7ef217c34d4e958ff2127a1b9c3731d294fd62138468a7e71cec3f98468a7e3088481b53ef8f4e0afa9f6c69727d7434415d53e981b2099c9f3c20922661c640028064a26f44dc03853e583aa2dda713ce2700c94f8e98085b4a30b09b48c253e190ee411a9efd1b7040d4f7633e90aea7b704f40c381bca7b3465c97f48f5816a23d2973c53125cd4c369869154a7af191415d53d58c720aea9e9c85927a3433c97f53cf90b21fe425153cd8d0213c437a90aea79716642fd85aea79316742dd53c78b2e16b29e2c273221d4f0e86782bea783148421c8178a77f458c09053bd8cd61b1a9ddd3590d354ee633886cea76f027c22153b5863a434a89ac18d22694ece3cf8858a62b4c5434d53b183de180c2da53af8df6415a726c08f1c9a044a9d6c5350b054eae3799320a753109c1eb53a7875a1f4c38d53a58a5e31f2179c68305e64cb29d1c11109454e8672587190406082285bc681216d380670082b8a73f4c0415c539d9bc60a4a7bfc6810d3d3d9637b87329df704d477d4f5f9eca04ec0a08f5e9ecb3d9409b8f7e9b0f361c106539b8f9a2202905c31324154e663758732a72f4b6c8aa4b938cfa2e4a966c6c525994e5600f82129dbf062476f539384ce2dda861c18d031e430a9c8c1d104ea081a9c7c4ad02314e362328e039c061fb29b9c04726e538de0268e36a717116c1f253898dda3a829c3c38d083d4e1634486e28a3f147c8715383a1ae084a9c0c50f02b5391e0cb82771c8d35e60c68d78a6ff01740ca8dd2a6fb12041cd8666a6f7148484a537984da08329bbc19302514dd620d855aa6e7038c039478b844e1e2c422860ea6e3431c34d536fa6ce199a9b6c4ef0b154dae189817d26d3060407e90e2a6cf115c1cd8420a6cb154c37784e90b154d8e40788370be14d863e1879ca6bf053c184535d842a0094065535b939617644e4535990b220a42d653578c2e4d5634286e0a6a7181421b535188ee4d3e3478666a68b18049a2534d809201d21ecc3a507b2127c32086450b664c0415d43d98ffa200441687a707b14d2e2cc85aca69318dc31c92dea5a31a2419c92d0a68f11fc8f48524a68b0e8c2ef85aca687067492753418be2446c367533f8ce21a5299ec641092216ca99dc17d02f6013c05053398b3a16e28e9c5bb0b7201648e953378a5e14fc28953358626027c12e533387660f14017533186420d52997cfd91fc217b47f5532d8dee1a823bac77500d14cae3558916a65319ec2cd9050a64f0c545dcc68517714c9618a86e2a6471bec31553218d021a8298fc089010a14a298ed2550b054c66979931126314c6e3ff849aa6330c44972531186224c4298bc2bb0f4e1aec4a4c60512914c5642c90cf22a94c4e18a8e90a62319b4889530f85764c363d388630d314c2e2fe88eca613020c00d8087004a07ec12f53078106021c12e530589ea12b2981c5af260320b43d1522b861e48aa97fc2a905754bbe1888083010a4bba97ed0ab23b5231645f85d9118941fe83f91daa5574aac42c52fb83de22fa97cc089010610fa97bc5990b5d4bd604480850a9e14a2979c0c1017e0224358834d00e14bc62748592a5df07240be51118a6a135442987f50ffe44424a4c5ff12914b8e37b92e2a5db10342f852eb844217ca972c0830046006c04292e4a5d3135c973c47109394b9608c817ea5c719a436352e1821e05fa96bc089010a4b5a7e1c40d1f854b7e24e92dd85764b6e3d38800a5b3020c042817ca5af11e429552d58106021c12f52d3803600940fb52d18de21b92967c30f0106006c043802521164b3676d825ea59717fc110830d0be64b2641b87b6a58f203c41685aca58b20dc2f952c38b3a199a960c25f257f006c01281faa11f423c2f9522b8106021c91552bd8112021423f855d0a594aee35787dca5731abc94b52b78cea4ada3d6c7ad10f91c5638a82caa56f0b2c34c87158e2a218a95ac5530b1d4ace15590b8a5630224042847f0a5548960198067244a08ea957c675055e0aec6c982caa55b251426a8940a557433c8ed52a9821e0aea953c675055e0c5c86152a5861e0a7c1c152a3a396126a950c28103be085294fd12502414a7613d90f6a537014c0505299957a2aa41d18a98a1d31aa42ff860921d14a5e2ff822110d24684183529583ca079c333529380fe09946e9529181da0dc4152528fa20a1092946c081089a0822945c273032e45f2944c13f024d4a1e2b98548a50b039c12580a0a50719dc368528181da49fe0ce80caa4fb03b493dc19f019549e6124907290ef21dc42b5277a0961a5a93ac5990b6549ce21684291e5949b693682fca4e347cc81f526d8d020674936526f9e6604fc78d526d839a13c437a926b85ea) (ReplayFast.packedGroup 6 0x211aac6c321207e53fc42b85712b17410442355899aa614dc682558780b20154259511b8c12473c88d9282ab0b346c2998ceaab0717f42fd8ce2ab031bec314557f968614bc5a2557d83de2af2388c7110d2d55ee30d909ea4ef17ec93b934aaa9b0a34aa655798c061f7298dd31b105d55de0f78a3eaaeb14c429c8ceea10342049a5449d8222127281cc7a7207155ce30083a7254555c6298853919e955be339906aaadb182433b86ceaad711c495151198552213c88c5569874e46d2676c5310a7214d467655678a6214d469f556582224f5aab1c5ff1631547691c951c89474b742515561817a0a94316482b8d5617c441d8837215620ac407848f0575557e26893dcaabb07bc8eac5970ce6475233dc2a90cf61c32aadc6072a81556698082bea47348e43185251a4a218c2aabc68d05d955562ca955383d616eaaa8c6630b714b0e34792c2a76707bc9d9903eaa9f1a6442c8829219e49d424c82beaa9b06bc1ad554b8cfa1b829b1c60726c5552633d85d923e9550ea099542aa8f181c314554589f61a7aa91c6732a45550ea978420aa830a34316553f89aa41aaa9ec1ef2a770aa415c53efa7de1aeaa9cc80f106e473aa9bc6f30c5154d60f593c8aa6707bc15f4b398bf62ce2a09c02d0042504aa97c0c9017a54ba8e7c59b0c1217c2680d1cf0d752d961468630967b2d94301860116792d965b286051a012ce62ff85fd167154c632b8526aa5f0a94a92541387360e34a09552d851a0962a95c4d527af4d249eb55298bfa17ec67b55278bfa17ec681552588ae18baa91c5d90d2d12863d287a70ffe1aec31e84a0aa4318049ac54bb8bfa52ea8e5d1cb0945547e1c984530841547622b8624aa371aac2cc85fb210216ba9d9c2a92765546635585990bf64d8aa8bc59d0d16199aa85c6b12a15526e05d80bd293554562ee8adcaa2752e434c5511822a00ba868d0d10d35543ea868cc109ca2892a86c4df09c627eaa85c6870ccd54260158424a2130f248845507861e4b8a8b3c4d122cd54160b2858ea1231bb48485503862e3dcaa80c6eb28f553fe1908f72a9fb00a4015823301921092a7dc0c5018e526a970d0e325c153e60d183488f971f2c1ad507b829e41eaa7bc02b00420462a7ac3bd276d53ce08882baa9e348c434c54ef82221c4a830c5fb20c153b617f8e4ea9d719e419086d0a9d319d434b54e7821e053c0bf54e587361092a71c6f90c51538637886e0a9bf1aac2cd8673109e5312a6ed0bb1c814ace35792b2a92f1aac2cd8677292d536e18e904729b342cc72054d7a2aa434482354d5884a534e1cd838d0b71079e0f381d90b75515e3039456a93708cc0168424a0d319c426a9069266d21f6a4d887ca9a3135426c8cc4a99f42f436854cd877a4ce29ebc69910b2433c3fc93d6a997191424e54c9a7661a6aa63c6a92919531642c8696a8bf19c4a2f883aa987216434d53d58fba1fd442c90ab27aa1a5aa60d37d084952fe8e584a0a97b42ac15f54bb8b364652a5cd3c310b14cde2389336a96f120c33354b5825e52ce241810ca96348541ad54af804207eaa56c6f90b2152ae32486c6a95313542514ded853a09821abcded06ad529e06281cc9043208434d54a5a0f642ec8ed5497a92e5282a51c8770d3152862cd86090bf1527e02c8442877f0efc221549d8f4e0aea833d0670f914f4e9e9903e9ee7431c81f4f6f9ed63dcc3668f6ea937216c8235499a1560aeaa4bc82b107552560cc80caa9270a7c99154918796110aa47c1eb057d52363ee8859208d522e2ee8d4ca32b1aac8ca5489863a2142a43c6a90fba216499f548589a61354667548389a6135466c5481a28a0982a3fc8590d2951f625192db057d51ee33e86e4987b03848c74c37986e182461e54798d5617eca3c53d7a7ae1272a3cc599232951de35494758ce241aaa39d1f30d3551c617b8eaea81b06bca06538d81b64e321cbc4c1072d483633c920c9d7f063c75f46ff831e1bfaa1dc0db287551be22b928ea6b317649ac546d81c20a52945c05f25151d6606b8758a50f11249435237835648da774c26f1dd13ade0c98eb68d4f09cc3534e538106394a9fcc03d27f14ba629892e8a70306449c053518cda4d4271dc0d51c754a0613e9280a56b1bbc95a51518a5e4542747c0d51d1d0896137822490e7037c439487181ba21c2437c19710dd219e0198866a85f111ca17542b834a50aa952c6fb254949d62fd9274a4b70a2492d4dd18642211a41ec1ab1ba108ee067823a80c7018c41e517380fa1acc0409172a8b31bc4a2c451f834a147a115c28304554f7637593dca6171814985532b8d5e4caa9abc6ed26ad42d637590b4a8d713ac755546988ba0a1406554678d52203aa32c6af101d518e0f78244a8c313d42c5545f90b61a5aa2ec1c90b21516e2a6936ca8b30ce49c25457862a4e12a2ac27b0431514e014801d03f539de3438e76a8a3075c10b544f82764f12a26c66505d9512e8928066a4db0d8c936544988ba06ac36f8568a6f307549bc54478aba4412a22c6ef0dc9510e80e902d0bda3fe2a20c0ed0b1950fe34784cd05d950f61d383a5152d147e085851e9ca7038c729543b87ee15fc2355439a256049aa1bc1d104e60812a1ac4790a4d50ce33383912863169401750ef8ce243bc367542f870e10a4209542d808a0fac2d583ac8363))))) (q (q (q (ReplayFast.packedGroup 6 0xe9484047afa3de1ebab6fc68b0bad4f8e9f182b8a68b16649a247af87761ebc25a847b088610ec0b890790b19571e0f795c6adbb087420485f6adb70bfc17356d9817602e41a556d785fe0bb2b6ac58b0b26155c84f45f18b3217c2b3fc4572cfd5b4e13e834aada31aa43558d32ad9f0c841a956cd873a4d62b65c55326ad5b262778592ad8f0bd435055f380360464af956c583de291296dd2db28393b163778ec4ad8713ec8ce55458d065512b60d19101254e6e9cd86d0ad7f19fcaa24cf399e614c42998ce899e7346429c8cf2ad7b14f4a5656bb874e5aea373c5570dcd5aee1d28c9ca1e71bbc87956b98a7e160ab5bc6fb06fd5abe15496af24e15ad608784aead671bec8548382ad5f1344b5784aead6314cc67d55e98d5614ccaf456af821e42e2ae1d5c30b5d50c634586670b47168ca1856ad877610eab55c4dd13315a9630196a4ad531fcc3b554a38ce2528ab53d3f70b5d459e29a8ab89c0307bc3018e0108de07bc33a82a905721e8c3d3882d10c616cc8b38698a73f4e7c93a56a583de1fd4b38c82521560afc15c810f0c8659c425956a389a2464ab50c4eb2325562e30185fb16e11fde29f958b0fed5a7e9028464ad3b135429a961b0fba55ac2d594c2ad37038423356998dda1b92b4bc1ef2c355a5637686170c515a4e37686e2a7ef20b49fb56918dda4e12b47c0e104d6463ab46c5d915a9446633a9118ad1717ec5aa554faa9e124c24a9558ad13180c2fd8b48ad0f187c85495d7019537266e48826ad0b1bccb3b4e0185523802ab3d5671a495a0e5568533158d5a0604d8180acff022406554f3855253cab3ec1ef14a5346e29a852f1a3559ee0a7817aacf313b48c951fba3f642fab3bc6812ceb13b4857567389ae0444a65c7f521721feca6546a589e61a929f7c53502224fbab38c39d0b6559be29a957eacdb42f4a9d566b8c122c6aa5ec5990be509160f794bd048942063559080acd314d42978d12accf14d42978ca6accb4aa442752f783de4e7c97b566381d20602962c80f0b324b12b30d0c52cbf485415d565d8bb64802b2dd3010b6559662068436acaf06d44d84b3d96722cf2b2ac4cf08b215a2b29c17b02fa59460278118ac9f0444a3e564d85524b72b25c5b900b207dab24c69920861b42b23c4e1196159163798732ac87115421145018a02517ab20c409073a10eab1fc3a108c2134c860d0c1283958f640487fb283958ee18a9500ac735874974c05302fd4b7608892dd25d158de1d092a2ac6b4ccc2dc563380b243ac1e8562183d65882b18c6a90d5635bab17c47f0ccd58b622a8420ac57044497456298c3a18a2382c1d30e0a1e1490e5627abaa51dab12c4dd2ac933b629e86e499bf33b466f562389a60e84230849b086e1f943fe5621873a16fa579caf30c0a17f457b4af3976e17fc57950a1a1421a62b0fd61f0c0a17f45a4561f99ce17fc599561d82f605fc07280a0a0932cc42ee8b6e9a2311c48244cdf9a2214dc2978cde9a2333842998d10a81f503caea52c38cd64b0a64dcc9b0a6e32a2834c40d20d135263558d48ac3742343d382b90c7e18e483555d5abaa17f42ff8b34ac3358642fe85ff166d586667d860516b9585e55f85dd1531585629f8b14ac1b583450c561389aa136426e89f8a077126c40087ff0f4e218481d56118b4207dab07c05502fd524604d9490ac1b135c26d8cc6ac17349426f8cb2ac130aa433a82c8ac0f14d42988d3cac07580c63556059a7a11c4691560389be314263ac5350a6231d250cca2b1402134c50c56018bfe41aaa54c535295157fe2978d18abfb19c433a867317c957ee21195f988aa115caa555f7833a05eaafac0b7017e073496c55f3810a020c0bf55f182f605fc07281ccabdf0c543724bcd8d5a1aac5e6508d90c642325d8c5370a5e2ec2af6c533166d57ae0899121037157a643488052091579e335940aabcb0f1caf1c38d08415786338930ea6a71f9c9a94b41abc217f42ff8b40abc32dcc3028d0cabbf138c26f8a02abbb14dca3b55db89c6137c4ff55d9abb217f42ff8b3eabb32dc43028d0aabaf07141bf55d596aa181467852a988de191495455b788ee56daa47c10f291d14062ee9047298e215c82085012ad94aa695484b2aba707740fb54bda97a1e3a6a4c6a90d5a3522ab5c6ad2ad557462ce85bcab9f4d645b555cd871a418aaa5c6eb2a952f9e338867517cd572e08793faa9335264319863f261d5726339907cab8f411cae2d04d10b2190c3cf55c38c724e7aa5cd4b90d35570629b852f19e156fe268810f232534063018d00ab7b14dc2978ceeab7713b45c655b983de2922adbc4ed095956d613d862aab6756cc299852f19f956ce69e853719e556c617d837c9a0307bc68055af8d1a169433355ad83de2942ad4c09b0792110aa2ec6fb28b933d6ad4852f0a6e33d2ad5cbd10a5e2f22ad4ccff0a6634faad3c4610b015696ad28c5f0a6631d2ad2c52f0a6e3172ad1c5df150556860f78a46ab3f17fc5a8559d89a23aaaac9d0ab104a0af4ac985b2ab370e7493b5599a0961a52a2fc5dd28be473aacbc10f25fd526683587f50c725262acac6731ab1342633886731a115566aac9274a8671a2ca1955638bf6558aab0c0c92ac1564e1ce810f0965564698182beab1f115c316558d81ba505a2bdc3212b1a15ec2b683552736) (q (ReplayFast.packedGroup 6 0x406c80f8f111a963f926f8c4a5046a06c49e4805321d512960d893c900a6020c335812d094a37c43b8c3c707724a6c05c80bd01ce5c5c318802903b61af436195e50ee2438cb0e84a9286537c609684a503624f24029866b03ee00b41e880971f220a946f84f91a792075c2ce861b2dbd37c60f5839d0c5a18c430386bd1be211bc23f8f9114a2506433886991e26216442b87f92082591cb2486d09f232dd45a6960b1a3640ea6f8c05303ee076c0148083286512960d893c900a6020c0f98f9107725c5a096c1b12792014c041866b09fa0f1c252812d2536039c31886bd03ee00a40ed9432825b13f425284ab07720f1c0d893c900a6094c31686192bca04b210fc68d21ba199a096d3c904a607cc04a83130b824dcc041861b0c325bfc01780cb05fe060c096815d0a5604340bd85d30566067410f8d6f17375c145cd4d6fa002402c809900d1e1a3f746a5c2670102111c0708df0843f2fa46b78d0f1a96103410f56ffa792094c31886bd0c0e16740f984d103d619ac041868b005e199c1598b8916fa44c442c90cf2dfd2e26b9588592556433c5c4572ba07e29aa917c631247248bab35c31d16f12e3e33886991e26216442b853d0ff2410476b86d1171e50745444b7d8ce21a6478988570a7a410476b8b7c836306c411a80532e5606c411a966aa40f32cc66d8cd7199214d435585ff2ade33727fdcffb240e295ab99c4790a49520e269948321d23352b8ad603063a5cccb8a8c3aae1b5c3455d84df17fd5ceeb039739a54617fc575573398e20c7461255679a92346cab38d6f2e6634d2ab3c69b2e72216268dcd1b2acd5ce63fc849b0fba17fc6995737959e50745615735817602e41a457338bfe4a8ab96c22114fd5ca6823887d2e4e21648739729219e0ae411f94870a6e2a12b76c69b10c2208c56d97210b02118455b41b180a606c4b76972b81ce028415283b701920f92b8ed71d14a15c8e34794b6ae3b17745265049a0922dd2b76c1b12cd718b4029960d01420edc9c55341a6823c4aae4d5fd20d5437615890dca8032cbc5af84d316954d069a0940116db2c1c3048b088857572421593412e4e2dc43048b6ca68359ac58e442b8d5243bc5b88b3f16da3c5c5af95d90b3619dc2159340ab932c345b08b7516de2d0435797212b915926581831d162d591eb37853f09362d0ab06c0bb017a1892a0cd6e314314fa65af853f16ad4376159802e836306c41298f910772408a815c6250c59408e9c5862c9ff70c841928a6c9fef0a2410a4f91813e3e427ded0dd00e13e460298e2c99533e344fa84e319513e3626e84d513f13dc633896489edf3ffc81783031f593c5e36786d50cee311c18e8c909e2719c4a0c487f80be4fa2215c87f1046410429b8581085621a25fdcbfb2dda326275bc637093506c604f8053010606c48ec838d2bca418c22a84790a4e05840178e278b4216ea0d8c31326e619ac0d8917f17b30bfc5bd477188f214ac0b591b88363583414c824b2e560ee4029809f2e3a4dcc04185a908ee5cb426884ab097a0bfc2dd86630caa168410a877107ca130c06396fb05da0d245ec8f6f1e265c8c75b86cd1f9a3f747dc8f0d1f0e01042e281b10aee389a75bcfeb1e2e3e4480a8eb71ff53c4e7f38ff71e263e348088eb79ebe3ada5ecc5252c8e2f6481590230aee3ef23b8cff91e2a510c8168f711fa609c401a8770ae5b16ecb7bc5a12e2d16160da85370b09591e017810d02c2352467a96f7043e2bbcafe906b0bca2bb2b06d71d0c592e6e5fc832517352f665ec972d043d161623085849433583450c96471a45439e64186091901319e8738bf710fa0aac5fc4bf785562fda5fdcc9917f6319c6438c970d5e14dcb98c5fd20d55cbe0d38348ae4f411c87793e110c20c7441190e1186e14dcb938580ae5b357467f840d1a7d5cae029809f2adb0f442cf85baa1cf1aa4b948c95190a3244632956d0a6e17f48735729a08e43bc42c87b3061a2fde5fb860917e930de61b8c38ae4f1aa433893e1063a41f487084610bfa3022870d0e118315c966258609188d5c8e81186cd20195c8629a853719d55c76189866b2e3a0964313971f8b76196c363571d850a079e0f38232ae3729fc4c684e314ed5c6634784830566199a5bec6d116fa1b3ab8bd03d005e0454257571589a6302ab86c4d909aa300ab77ccdf2dde3212b80d41d15a14f3e34c93cf2c2d582eb8697012c152dfeb8a8c2496fb53ac18e8b7f0a7e2df2b8acc1b0742302ab89d1db184d5c4604f843eae1f1a3c33282e8ac07580c62c8c7109a63212b01d60309b2135462a570d99ba34d42698d5eae03136426a8cc8addf5c04b77570b863a0c1ab84c31713c15c1e02b8118971f2fb41928b8eae0b0c8418e8b86ae0730946188c1b187658fc605570198f614fc64256ffa3b629b2b7ec0ff0202199ab7dc0bd018e0732b7cc19d06915bde5f48bad0bba2f92b7ad1db063a5372b79c1cd02f12e26a9d8b88ade34aac823566dacda53aab77cc6518f631c4b1f8c58addb19cc64956eb812a05f2b74d09f019602549b556e7890e149a43ec87d27715b962aa858cab0b025412e5571aae25612249c67124ee124ca63559183de564220cc43f1dca106483c56e3adc6136426e89aaadc72c9427289acadc35b8426c84dd13fd5b8665784e5142d380633a8e00a3df) (ReplayFast.packedGroup 6 0x311a6b5ca7f15d60c7495c4d25987635bc6ad482b992a32445fc85ff055619dc2cd860910552df680096072e7211c4b958c7a871f06c457781b12c624524aec8cff0fea42ac3ee887b28be2df41c78d250b7e07ac6b585250a7a3c5c8ed97249ad733fcb778b7f2e564b6c18e8d6a9a4b0e3c5be914903625764b188cff0fba21eca2f812d073a58cc2dd859f07a2015c69285250a7a3c5c3038f4c9f8b1b0c0c04f4dabb233fc3ee881f22be2b6490181809a4b58c4aec8cff0fea1fecb9b4cff99fe348c29b8ce899ff14d429c8cfc96fb504c83191492e7658b4b3f90068fcf053ca06443788c214d4b1184370c7a1f9a5b6d7211a4a14e467f4b5781124a5a0d8c1b1025a2d5ca2f8fc5087d2d5e5ab8b6d03622d5c096869b10b2433c7a684fd1f912d5e0d891490cd62d5c99c93c90b3a517c1e58eeb2c9607dc01281d71f8a5b7c3038f71062a01c41ce868b286613245be4fc5a792517c99c83cb03ee0094b258eeb0cd63f14215c6b30855401e1c785252b1e5cea5abc1b116ae14f478986070c592d5e9a38671036204b47e2843f16ad3fc6361862a9f93401c7ae824104723f5cba98ffe96af06c48a4812d0c62337c3618b571f920314063902a9f933f242df85b91dd61684871960f03ed3f261ce909d25c24f3a7e2d4132b1e10927a8c53515893d0e7a18ff11ea208f47e44f4d961a2d348aa811113713d0e7a1823704823d327a1cf4304723f129d6c31d061148c6ba38b02a3b32a4454791d91505481e538853914e544468ed8a80a1cf29dc537846114e142fe05b80c105491296210859f23a506c68a4967f025a19ac0d890bf26724f241db83cb1dd6592c0fb8025094a10fa85fc1b1025a47a421f50498ce62ba25fdc2ff05d112962129143085711fca19435b81da07320d8d1492cfe44e4146812d28be5cecbaa81b1071e457c21581af094a2d041ad87c90f9a216c84686992e425652252d231226110ae0be818101fa043c87185250a7a12942158b6da092481c2ee8ae8885710acb769206894b1aa489886712e4e3c4c42b9617208242fc18e90e116da30dc302911083634524a2f97552cfe5cec89c812d17f644c44308823071e457cbad81af03621494295853d029e3c4cb2390e7275a585a0d8cbfb19be06c4252575b97f644c442c90cf02fa06040a780fd021e438c292853d2c8e5d668aa8f90adcf0584b73575784f208ba9a7c47f269d17be2f78528ae77504c210567f819259fab0ec221060d355eb0590ef2e76355aa2fd3392c664f226a3c04d00e92d5ea2f961d16ae0c745bf97270d9a351a5bfd5d9184a2dfcab58c30a273031489c5755ac1a39e2ba7c60528ed59fe05e82a4a2931bec188812d0cd61b1c359967f053e4524ba8567f8df619ac18886c72e9e07140df807723861bec14d914100e259fc3144e3b807e38eaba7c66b06221b1c32d96052e9e16f2ba9c1d904615d468498070ae9f0c440be8181225e2122ba6c2852925351e6a38d56ac97198c0ed964aae9706840818132ae93068c8714eeb80523baab13c0590b7158160be8181010a44bc07e91c500ae01c494bc38d005d43beb0996169aaf5864a634d47a1de14fcaea94c696af2d5cb0c94871ab630ec6ab8b5e96af3524b138b571ad6351a6abd60519fa355c69e822105564a5ab9dc4d52c3e531ab13d3e10a7e589a6a3cc312e76351ab94d1ad001e0822b81c29f04c1525e4ed941b89aa275a94bc40d292d04b609686fb0cd60c44363937316f6506c37d866b06221b1c0388409172135aeaec8b570a7e5c0c63e86390cee4a5c6b553e98df60a7c12c8c3306fd2d5e59f8b5716964fa4b94574796da2c0429f887cae8b5864a3b51c3a3861f8a113c5ed044d5d0e14f8630a5b7348c67e8cc71a7a30ec1d092db23b544be01680290d66438c89780c72e83450c038573f8732107ab9ec5b90cc2167ca8884b2ae770aac94b572b96ae30c46b78d46ae5358fc59747a18f420ae2b8ecb550c122d4ab82c353046e536ab7fc54d29595bd61438214ac930a2c312524581ea39cc9228ee8ac8f319c21550eb88b20f92633cc6717ee32541108bf897ef3c4c5fb97289f232fd42ee8bea821b05740bd819b021904b687580511f2204b40fb85a10b7140068008b4aa33719e48cd4be9989e0c5c5f4545fac16517ab0ed6031a92337cb778671036210ac83e96158c0a2a12ab3d615162d517e68d8d49168251cc5775419863a0d52917c303131947662ff945ea047420c0174f919f2204b499c90eb04a6408a875c12d0b7d409681286cd2051420e2438161200640eeb16852aa0071494293842102c2420a7c8c12d0b3e16e26c9d53b1b26466a6f8c15f0a4d352ea928422971f2e7c5d184d517551dc6b8e8a40894b44c478988611046160c56a860915ad06c6545853f151104b60d893c9025a1be491782530c6104b60d893c900a6020c33584a5046a04b43b880531be20f4404b812d094a08d40d893c903d6020c33581f70052076c0eb8f91054a18b431886070c321af406591d90b82014c1ce937301061a2ca19846f099211fc6a48b8f1a96400450c973aa00331c46128d311adf0884b7a4d4b9a92582c69a8d1b2e712e3e0c18d4b16fa580cb6b834505ee35bc18e832114a92df6338913110ae4104368831505e22df45c74d4b8306582cab382ff2006))) (q (ReplayFast.packedGroup 6 0x4524589850099234be45b8c593038f162c0e381c120e92c4e335842b0df206c42689149025a2c4c221843f0b260edca9781c1228648e4a138630962719ac8a481b109a210ac5898c910df22dc2121c2210485325629e91c906a932468bf87710cba12b2632c6b322fe15346328c3696272c4c215866b0df245242dc865b16e245fa632c1690b1d30de2a69104962758cc0d89149025a5b8c17f85bb0b4208c43f3961709ba13644c847e79fa63d6c11e8ff8885706c4589842b036213445fb9149025a06c42158a1909a21f9c5fbc3c71d5510ae0d8842b16272bbcaef8ada885745240d884d1025a10ac5fb91ed2c061f9ca008b1315b12fde8a48bf7186d2c4e67f97151626520c6124bf7885645240d8812d0fce4b5c23c83b9079a3c5c295814f17ee1344b7b4bf78b7607ac5fb94892e352fde54584df09c6278a3f3d60321de411c42c88630f661f343f3970c885745240d884d117ee3aac2154bf797ee45243618b7097ef45240d8812d08560f341dc84d118ca0214b7b8bf698cb05f4b7d83e497ef16ec77590e3018a031c89c902a8ee3351c5ec442bac06337c6ab8bf714a106c68a4812d03621be421592f9087e48e4a97909f2dfe3b92215c42b27924ce402c859d0cd606c409696331dd607dcb25802503ae1dc435f8b7c96ff3d7c7818efb1ded2df623b94328ee345fc32992192c0a55ec2eb442b8cd606c437c9149025a10ac221843f076e54bc772914322fe15343b84b719636457a3b8d4ad02d24a3a215c1b1085631345a086f92292550c5778ecf0ee12c6ebaa86308ee32adc5be853315a11406aec850114a110ae8a481b10df2550c21595d914a23b3c28045f5a6c217ca280c50114fe0c7455a8ae715d62b3c206911a8a031aa464a8c9117f2319463d82210c12103429985f4885745240d886f92a8610ac09685011d9e44c443187cd1a9247645428a89081a2a42280d13110c61f3442c87b30ee24d0429e973316361f9c5848b0115fa2c1c2808afa96372c3c58d8b15163a2c44280c5fd0a0110ae0d886f9229210acaa18ece96270aac5618ab50a7235aa215c42b229206c437c812d16262dfc7a64b138ce21a6443187cd16262dc46a4d16b063a3dc43d8835296e358545b89476962719c434c88630f9a21643d987711a921f9c5898b0f07422c426a4caff15fa0e8457d442ba29210ac5288b7f99e62a4c7c88b7e885706c437c9149025a550c2158ecf0ce21a6442c87f92c2e5074aea94770a722aaa215c6f92a863b3c2154cf585564eb2215c6710d32218c3e68859219e396c2158cf51a92481a72dc6710d32218c3e688590ff21ecc72d90490fcf535c15594190fce4eb2824caff283a2c027a6cb4b167e0e845974e5b9626507458a4d49863a5c148ed4d25846e0d4a67ad4870c0a44c442c90cf14e2476c11f94da885710ac5b8ca870a722a12215d615290d06c60d88d25267210ac9e481eb079a0f1c3358eeb2c9607dc0128b7115de2d0467a961a9a4b10ac0d8812d1a92110c5778b411a4a11e425985b90b7e045cb084d49885645240d88aef078e2d041e683b90cd6349435992d708f23c5c2958161005e16842dd81eb03ba19bc34c8859219e4442626c6af0d563132692cd4919ea2df6824906a96071abc83f442b83624524335842b26724f241ce83c7079a07ac775964b03ee00945818b718d6611e4a194b038d522c0c549972b2b662dc47a68b7d1a492dc6aec8b5f165e2dc459f8b0b28ca11842068e5a96071aa4898867110b2433c58191db200e41ac869cc67185214cc60950078c0a17fc60c4c678a5e14dc6084b03a262216486791db16122bf458185fd2bb910ae0d8812d0856311e1e38442885745242158c3794a22a4c56c8b7d14fd2fdead98f9114fd10ae21581b1229244c442b904117ee401c6338c472e6614f478990d3063a1aa461b4c47988e5cea633d007085606c48a48bf708f212cc087951f08f244c442c90cf2e6614ac29e814f2eb2319a803c42b036245245fb84790966045c08a810f25ae1dc49a0853d2e66504c01785a10b7a07aca5c4bf7a26221648678bf722d616fc7e4c1eb23b52fde3b890072ace4d02215c6a9036245241ce8bf714a257645498fc908562b645becf910a6e2ad2215cc0b1876306c2308b7d0a6e10243ee842b2e653f2635495b31e9a3e461558d6a9e9b312c61d8c1b186210345be4bf783620f341dc86a9229244c442b90411e9a3f2496b84792e6614ac29e814f02c23c4c869802f0b422fdcb93831d0ee230de8708c370c0a14dca3a4bf7a26221648678a3f17ee3e44aa991da9f9344c443187cd10b21ecc8678fc9200e45ac18e83532463476c901c2371c8145ae53e8a7b14de29d42ff8500a00f1dc49a09231063a3dc4b8e853f2bda5d127e4d5a5147e5854a3b4f4da29206c478bd5e5188f115cab046d58c0e14f436a4b7d9816306c23086050a6e4d4a428c21d1c8120ae34594b6885714f48b5438f833a5cd40e641b183622bbc1c781b12c624524096866b10564ce49e4839d079607ac775964b03ee4004012885108562df2428cb0b16be2c7c18e82ab10a214d4a3e87e70f4120ae1c781b12c6245240968a51188e16fc22081eb081220aa623d631073a2b645498ac30a6a5ce43228d6a905740044158d250a6a2bac2ff88690fea1f0c85591cf23b6) (q (ReplayFast.packedGroup 6 0x9cc1054c9380fe01f47d34bf599262fd41928b96a74f00e41c3842f274e5d8e0678068aec3062406f873aaebf0a1411947c5a06e0c5c3e2575d8de24724372575b8dea13dc857497792ee07bc4775759806e019aba3c219042a0b6c86b574581f2055aba1c31102f95cf694a822c9bc7115429093868523378c148573b8066019ab9cc4090a495cde00e973686130abc18456f78e1e21c2a32c059005e0ee4b7b4f3d80fe01f479e510d84d64434a32573780560f4ab95c26505295c9e3ec872eae47012c2dc81faae431bd42c94e3181be38c2b8ec1df0502084aaf8d5f1033605ea9c8c049023117862e293910efe20d42f0571badde14ac29385bd2e2b0e34b16458188a2112c2c042cd80ba017c16657058a9e149aae2c2890431570eae286352b855716ae28696a73b03649ce8068adff111c23356f780b207f2352c6810d495bce37c94608d9f19cc30486ceaddf1984293852b073658b2b76c6b323bd2d2e22a841e935f199432c84ce935b5bb44d784d5135926de5a58b5f09ae26dab76c4e309ba2d12409c54502ae452c40956b7a07a12b2b2fc30f053e5adab23c05916ad58f62ae8ed6ac774f7426887dd263a1f1c29e963b06a9364e33c8d928f5b19e43d68846ac67549c6b296238c02342ab07c387008a1c22778c05b1de157b686b8216abcf021c041825b114950b6214942cabcb0654a0355df8aea062c3ac435f86d20d7c36355d5892e0eaaa97d52f0f8d565619c82fa99db0c54676558f81b201a2abdc71f00cd55b629b860120d555ae0a794d0aa5714d4a9553d1a7a221ea85ed0bd22a9559e18b94d0a6bf0abc9af55618a6e1f72aa1c315294554be3d994d185560c22a67c6fb2e8552f609683d2a22f14d426a91169e0f04dc09a8f06a973198c32a82eca96f1abc155870ca963433c35782ab25521c32a53c6fb053e1b4aa41d3fd0b7951ee1e09338a8eb4a54119546d8ba63fdaa32c26b28d93ba60c78ee8a81304d4a04545f813e11022f8c5fb0be150ce2fd94bca8271ac4af3540f8de618c29a5c5fb2695394e0d58e52a7f3034c9fc52eb8dd64baa626c6a918994e8602f93a0a6531aac99443278d5a0c9a6bac2771ae945a602e9168a1870614861400d889a00326b8c07d1ae150361f6803900cd4f3e3bd871f00ca001c103513580fa44d29b0c04b21914d4ea589154a6830a7414b80caa67f1bbc2a98590a66f14cc3fa51498dde4522975c67d0dc20a2ca3d509da13a5c1a970c04900e54b6e34286230dc54a5e2ac8590a18f431c34b50d98c3a4362928c41b0a49481e2ab9388a3b309fc93e51c9867a0cec065516b83960dfa8a4c54f0b214446b2f9418a1df494431450e18a9a534465784df1a4121de43b933ea1bf14fc4234ded812a37b2824c05300ae05e2815c08301121102811c12f21bd406e09782eca0034374b914f91810a020c05b80bf2de53d7e155831d0f413d6630d862c9e9b0a243154f1781c60282788c59f077216e2781c5310a72250a77dd56d0b7d24f6298956a9137030401748939136137c27188929137226c272893c9a9345040384c9f8ba2199a64dc311039206024ddc31d1375311e42c940f2c3d2df60d58348894b1494295855b034a032a0d8cc9b0a6a14e464f412d825a129462384a516fa4ce41dc81b1062604b43358efb03622df49e481f3094a4ce41e683b90626452409695f51a9212acb8b4d49862605fc0c08199039a0a843168c6504b92df60d88313229204b43358d4916fa07d417f8f0322fe01d45bd4f03836204b41898d4916fa07cc8a484a52bea07d4b9e4d49894a06c4189812d0cd60ee46a48efba2fe1accb0288c720c601c26a4cd49229206c418984a52bea04b41dc8ef7079a00bc08a817f02060bfc77d80c9053209742f3862c9df753e410a82e69a9345240d88313094a57d417b81b1025a0c4c77b8d4716f63bec12e8d4904c13bee33581b106260ee41e6812d1dee00bc08a817f030206648a48299284d3bde2d081f30b752e169198c650bad12960d88313025a12949e4859d03e62e1412e8c6524665b7a632c61b04652e162528c65279206c41899149025a19ac14c8b8505fe396c5bd8efb018e509a632c1b1094a4f240fa8e2d267112960d88313229204b433582ff094a31940fa8e5b00ea2dec8bf81f306265bec77b8efb83e607d43358299284e067cb8893b716ae0edcb738424894b452417f81b1062604b43358c6503ea07cc72d807516f645fc36396fb094a3bde12e82331d8302eca534dad8332438a252c1b1062619ac0fa807516f645fc11a812d04924a7431384a51b59396e0c0817d01fa49726d6c4fd1b5a2864b7090ef288536b67fa901b1fca3d64788902904da07542f68dac9ad70acc8714d57a562408a64cc08502f12fa65f48c989a9348b411982850c593196713850096fb097c13085bd0532168411947718d1e3b02280c25f04c20a64119442bac7a4cda0e0c59b25d506c6215933903624f2402c91490cd63bac0fb964b004a1dc45be41b188564ce49e4859d03624524096866b00b207ac268963303ee075c0e0960b18ca400455284d315b1070637c85010b2618c491c86bf0382509a632d6032c165b7c338970d0c0e2c4e18e94cf23b5140637c917f0d6610642c5442b88561be40d884d119222c4c577866b08561be40d884d118ca) (ReplayFast.packedGroup 6 0x36c677183e70d8a0a647698db124a6007c02c823304bd3b8e6c8930b07e63b8a989c45110f14c2e6c8913d1b2d4b3633482ff1b154ac60168021259944f61f3889e9b230f9c6c883eb07da227c6cf4d9187ce44f49b992531da60fe46c8525380a636c289ec3e70cd61b14336829924a60f3c89e843f04be0e341ea801f046519363268649071636c49c5801f1709494e1f38ed307f2227c6c8513d8cd619b41e78059087e0e341ea4c9984e2494a4ddc9bb13792f16238913d0a2525ee2b485ef019524de10a82f0925b0c84b35490d978a309c18b8c7291cb55dc54648e3a2aa300a3e5c1b50f96160a462c1b51175227e0758076911b17f4af44849a07e42cc81b41fd918a02240418023003602140fe88492f7a05e408c96ad12222512444c53325f224da424c1fd118a212434880270046006c64c81192f764be44a2847709d24d94a5e84ac83fb4ac44628083010a05e4bd9810f265607f4444888d055642e430189491e06227a0fec849256223140fe932b010602140bc810f2f66134404484e3233a224c48688e32d5a0aac98b48dd81060214ba141fd918a020c0428179256207f478188c51092043cbd9930a83fb4ac44628849010602140bc97b32e86043c0fe828d11ba2392488c4f52339239644f892d12224d4c15581b52bc225b49b2897a83fb006c01281fd021e21240418087262623947a19499095640ac4a45313821e212446ec5df11ba180ca4c48dd9092022446e96ad26172524a4c52b1918a020c011801b010a04640bc4f03878e40aa498c90b120a103448b491f8d5a1abc48548c5817e02dc46281cd0df60c4448f8023126257ca48fc8c51e064ac44a2891ea5f7138ca3b4945a5f625142978942a5f714cc29b895e926319b405b808900365ab4363807312613c0e05f80b7118a07349158089010610fc4a449319a92470a48fc0bf016e23140e6922b004a006c0fb88a526560c4437d891f25f6249683f88aa923f19acb8f49038106021c73348db89ea12ba462c8db1092231445885df117d231646d83df118a212246dc6f90186006c01288db2456240c0fb93c921dd240e33586f90d620dbc31848dba5f219ac7818779062625240b9932b256206bcbdf87c72616247c9898925120624c446d840d044241fcaaa9194a6274c4c1aa491f9292247c9898da0af7f4be43358f030ef20c4c4a4817326564ac43ee930ba35e2502781c66b017e030c060802706925d04a138738929325249858a4292833c0c4a9853312815ef6041808502f25eee96b80230036046264cc08319315ee61e0946aaf6b022404183bd087917be35980c3017e022404285eea5fb00cc2f19763106a1c8a888c1371ed522ee15591109093233c97e97b511561abc34180bf016e008c00d82ab2f72043c08c82bb25ae5d6cafa87a7116a22ec0e686c3062614bc85788a50d76212430188beaf7302fc05b8083010a05e49e681ccaf6f0bd49d557b5a7560bd497ec2f326311e3e2ff824325fa1e3a424c0830046006c012808502f25ecc4248119095616fabd9c31325b15ec637990eeaf5f45640ab57ad818202fc98c8342af573c842d58f2caf531bb431457a78182030c312579d805a00ac15a549d8622504a9fec3c727fa463231cd34b24ee20c431c949cad63097c4b58260ab3356649a547798d621de2ae0d5c12d6234ea6fbc55d1bed4e6e18e939b2831412e1f983f92f3a3b422d8d04b0b615e962778ec4af47116c38157a190521e7e3cf86430b615e7e30095c2af130d8c41e51978cea465ca9d55b9ab722b4abbcc643057155f6abe866d148955f6335866d2af90ade15b97892f3e137427181450286043cbbc866d15755e7e088866d0cd22b0abbcc6692f42072464d87271af90ade15b866913410ade15b866d13290ade26c84972f3e5e2415b97790ce249dc4ff42b7af3e5e24bd1848b092e0adc1ef978eaf471344bc4919d0cd20724bd0c2ff1d715e7ebc484d1021e19ac362866d1426122c24a84d5144a3b14519904710b2201cbcf853d0a9a4f8450e851513ba053c18e817b039227b2bcfc6c10b155de6268866d19523b1450151f3a3e6548a35ac6032ef10ade2cb86730d2e1ad442c82b7105216c2bcec0591b615e6e8c893feaf33064ca0357978b2e4b1abcac0db2819591e0ec9646a10317ec8405793a1b2366a863c675218d5e462b293889b6319ac3368db0a6db15449b64a159a3e138c50a578f89aa1374513578da3b218a2bc4c66b2f125e3426c84dd1322266c2ec83df13395e36bc4866902222682bc5c61b0c555e2633586690cda2af456185df0bb22a64bc3c3df157d4436070910caf0b1a341785783899e13ac9c5578185560884186577fab8a5154315577d9fd23e3c1629012aa5b0c5c81b8353043a54b2bbdc66d20b50e661cc851d08494346087915509a24342992c60726495de60f795c2aeef46d4a3f4e2b803e38aabb4d769232541360f5904caeeb0f1c2565001a00200ba8ecc45d23b15dce34385670dc90d9634e8364a7070364b9541bb8aee06ea25dc4bb27050a461488e4aab8f19c430195c6aee319b4bb7c6b30d8d4ee629f93b8abd703cc0c395ea9e2f011c78b576dae820e340384dc98a6211c42cc83a7284210346e4576ba35e13a4bb4c05709595d9e19282af060d040607e81010a4d5d96362817a9f4f)))) (q (q (ReplayFast.packedGroup 6 0x47ae03f93e4a3573c948d2d21b1e393dde0fe8f369caf17148c2877f108a395c2f68f771e5d395e72b918988963cc2710c5c516ee01fc0088f251c420a0c11a822e96ef099c02f8b77231e073c0ea8235049a3c9275ec5c50eea3af27bbd09323123ddc7955189832e063c79a85211e3944f640d87f09eef3ddc78e818d0322443e78d904b899a3cd27bbc5211e6a065478d94291e511dd600180110ee93b8e040844723c53b4678d926f221d3afe0c18ebf1e3e1cd40818f1d031e3cac1b1926d01760d0a75fc1852e963c72756c27708960f9426684c30b823cd479986cd032e184c943881710853a9e8c494d09cc30c4c04a81809cbb1bb486c862e923b1aac48e4a19943232a4b0984e509be284218fc31f0ba60a2422d8dcf0682189272cc4772f05395626e84e31a3938f66c486249c732b1418e8a7297eb31b418e8c2097cb2fd4624831717c938565f08c8f062e310a706ce0d172a0c945f94e0d86420c745c04b8397ea0c8418e8b829c07130425c86669bbb131426590d697d32fa44dd4dcf8ba657125f4d70913e126ee4dd89ce97372e6c5f44dc7a07e2f826dec55f1be136e606b91aa9b5f385411249b78ae600d42248e88935b26b44db4daba1ba46926d1c1311b2f1a3c2674d898dda5dca48ec6ad0d5e30ba353c6a71eee10bc79846a7886a10a4797431f8ba60a2422d831f0dda1892326c0db1c06501218fc289063d0c8e06e8da2863f174c22d97730c49092606f805d027a15fc1fa846b0fda1fa43f7916d04121da45f7831f27b5043614f8249259a19a414f82ff021a0c8c335866d053e38cc6ee81511c9e1934757891d0e4e36e46de8eb91d5a110c2d5843519c60444504464da0960436086866d2721107e2af90948647092414f92cd021a19b49c8829f035e092436282a123d6365a125d04b1d5d09261248669053e0bfa124c3230496020c12482a105320a7c3268171227a3a0c3538df9083e07340b3819d1c2e3a8c1818daa883f362409b86c11d5a036c20f927d0b1536262b58137006e111475680db1d12107c75746a79d06020c02d870303361114b7d81672f263ab470b834901b603d475f441f8ad6161c75a84490d4e1c643f493f5083d1a9e75a819522c6501a326c66d021a0c8cb2897650c9a1b042c881a50aa21a9a326c32304920434334866d053e38cc06b9651227a050415b8eaf09fa0f9c75697590c9a1c8c8b187f31b1221cc75a4d89897e50246fc464d81ae00dc38c864d1d5e051c1fb97588c9b1fa438c80d70cd219b427e83e700ce21cc09d8eb5097e37e220fc66b0cda5d64a0683e7079e3a9a191cdaf01b619341248037053e08d46dc8d892ec509263268323053e09246dc43d788ae1082124cdaf0646373c12492b10cd64afc20f810d05420a6414f823507ae371c21a8dbd8cd236f26e3c0db0cd219b4912823b0e5e0bfc92e8dc687af036c33586690cda01641eb8427244a08ec39782ff2e0e371e89e87f3026e119c6fc84450e05370e06792249b7319a417f8db89b5f0a7c6d74dbd85fe3a9a6d7c66905fe3ab2191c2531b7a0c8c1f383ed24a63962191cdbd1b5e094c1258e4900fe107c150829902ce05c47068dd7006a03d4041805b0d8218a422d91d900d23bb438192811cc21c640c18def1caa11248b181630412055409b8323024136fe3608628882f10a4a0285ed0fd6105c20a4dbd84a639726d7c25301b6397220fc299053e107c06b80cf1c5247fc6d7441f8c9a107c086866b0cda0a6414f82351b7a39747688e3d23fe092402c930b1b864ac49d492249b7b107c086829f046a36fc6d98dc71c724c5c6de4dc78cd20a7c77180590492043414f930b0cd619b495883d7084e1b1411a817d10ce371c3f691b100d9371e43984671b8e11140d286a69b9f0a7c6d9441f883e36fe14f82531b6719a4a76441f853e4b0401c839d021a1b1422193531b8636cc1f6824926164ac403387230fe621cc6e38dcf08ba50146df841f0a4205f2a02c4292dfd373e6e7844b2c5a119c2148dbea6a7043414f82350c9a19a4a76931790ce4c2e336814124ba44f2960c6691dc70bfc7194ebd84ea478a353c66b0d8a0a84880896b01064b02086c669053e0bfc0868ee30d4e035c0678e3302e236e2353c02326164404222810d01f637e407e8e17031a01f4771866b28a6393c01b80f100521b141508299053e08d498b8e3302761a9c0be824b1d060d241a1861d05823af41389168a62f00ac00e84450cd619b40b881cd1b7215ac0468ead0e5e1fcc23583e707da0f54753530b9dc619aca298e4f006e043407d8df9004600a43248651053208d4063930b027638cc940817105d63a8c6dc8213019e02347368729058a46dca1b530b818e043407d8df901fa385c0c6866b28a6393c771805b01e200ac00e80230052193c14c86a703564a0475a85271c2e01f433586c50cda05f4125809f1d060f5c20f81d31d4e3aa4b07850f2f5d1a9e6fc86490ca20bac75182131cda0744353410d80461944362864f05420a64985810d01953afe75f8ea2a6171b0422d8628a40b19a4a38513d8cd20bfc6ee4e8981b63a22825c2b71bb93b8e14f82a1003a365a6d8c7692809365e03792cc9b234814233425fa5424a7412f464d9b6244f47718d9107ce1b1436086291b2e3b4482592530c9a097a769c2ff2349) (q (ReplayFast.packedGroup 6 0x60c43c4de9a46a46b26cecef30276035c0c18daf0a8636740018005006e45a4790826b04e2373e793922d1e49367609d854301ae060c6ce8065001e4a7a6cec20b00b6060c06b85431b3a457478e827703463caa2f5c0c5042602e42f54879a35a068c91a48199e6649bc0a3819b1e3d082e79b88191e3e066c105926e9033051c799820b84163c8c40c88789b5f11446c1c4bd1e69082e2e2820b10f3130c78d420b84ea04ec78f819f033a3cd479582c504161dfc4228d74903304ec78f805d1032036c7984819833a3cac13b819f1e6a1b3422881991e3a01f40c180c506321cec93088450c26170410c92a105823ba47924543858202e406282132e3a075c7928f2100fe09c42a188190bd63bca2a1c2c1018a084c063876d014b029479c85430582373a2a1cef301ae060c2a18f21006e078c0324543814a36bc79c41ad9b063c72052cef301ae3cac0c180c5014a06b478e81a51e6a1b3443c8f270a8621c4160879721f646c47258f2090f33bcc06b81ad1e3a06940528f3508a237a416091cd1e4221e471fd71d00fe3c926f4cf2b1e6a1b34228860701ae060c8b8881b1aea1704374929d11a221e4790454381ae0d442a183309b5f03142e990f6835b06bc08d814f035a36a46d28ddd014a3bcc8c480f900fa060c0628e3e814b031c05c80c51de60294138827704d63c947958f2703be4d0c0d381a31e3e3c6c78e813b245a3c8401b8db51b3932660fe80cb249e0a1c13e8f251e463c9c03f81d51bd2036472b9392929f09d4222845908a6184c79a8f311e5e0fe406d8ee30a8211aa421c0db1de120660ce81ab1e3e4c4c79a41e184e23ce41328f270ba60782398d71d1e490926075827b042a01bc78d825b1e3e578479b804b009a5eacae88f2905aa3cac12d80eb04f601dc2018f311e3e3cdc0fe8f330afe04f42e983dd144a227479c80cb0b1a112c0d282491e391c0e076870284b7096c0a992b10e61096e79b815301d2096c79a819f03fa116406582891dba18b212dcf1b129e210c2e0815320da3cac79c86cd03264d4c799825b193220642f04c9982a64a84792894f1e7211448368f2b0d9a206c6d7845319323cba6d7c81b0a16054c9508f2500fe253c79c845120da3cac36682770326017479b81fd01d21db476e82171e4e0b04723861104425a3c798494f82a6116c3b6946c90873ce40a9906d1e563c6c0c993531e6611440a9906d1e561b3413b86131086205c2f0d2871e61096e0a980e9018a031c3b6894f0429054e791825b1e723cdc074807702a60f9c2008f212f56178212dcf231e6e03a46d795e900ee054c20097ab0b7e096a9a9c0e9080601da6d7c27f1e463cdc0fe80e926a636bc1b883672f460b9a6d7d35305823cdc0fe827f01d242c411a845b2bd24a04a3887031e4a3cac0cc8f1b03aa36ba9a9cf3703fa09fc3988f1b26a642c411a845b2bd24a04a388f251e5606640ea82c51b5f36bc78e506d9e520a1c16a939520d939167228126ac1f3b0c1f2560b87ce0fcc1f2838b1e5957a622d80e9010e4d0c1428f2b01961c0c13981991e363c741628d790e9e447caf481d1040937a60fe85c51bd23ce2af4c1531e413ab6181815a85033ce422580e10b82098c06483df1d5a3c6c02e81932be63c8c1408f252526206c30786130bda1b347978f35212612f4af455f3832601741628d8722fa1e648db80130419361e00780111b0d3ab61f08eacabd315348dc8f33171a2862895c20d225635e2870cf3908a2113c79a8f2f097a3ccc25e83df2126464c2a6855d171a582c30690e119b2356c2698d30abc3061c0c48f1b05c63caa74fcf310892412a0f0c0eb1de603b478f8f31019a02ec74f8f2303c2578410a41e3a24a49920f0c0cd01d63bcc79880ed1e3e3a7c79180bb042a03340758ef31e6203b478f8e9f1e4607840f1802d0276061c02d80bd1b5236941f28e0307ce377479997591e6a15fc38c871f2362458c408876927ea049c2a493db1e560b04364834f2db157866d48da50892377479a4e9f80fe04ec0c3826d1d3e21e49e282c10892112c7948f2b1e6a3ce4ae2c361107940d609d8dbb82663c6a148c265046e36ec1484b99a4a640d236ec4491731147e28f81ab050636a46d2834d06861b74845973c8d97147c0d58459249e03341418da91b4a1b2c79380eb245a3bcc790813b2b8a3c8c74f82c11cfe3ca2ae2d71d25421a3416e85cd0ccd456e794915b1e41526e0748f1f1e6203ac2018f33027a15fc39c89988d9711640d5924f0d963cbc290949a8d971b2caaac4bd1e651b2e02e813d0d9553b62e28f36a97b1fb43f4916d2e5151c607580caa81b06241348208a7eb01fc137917ca44f0e449134781806e4c5a3b6c02503ae3c849f281df003e01cc79b81e3080216f4bd5825b1dba3cb40228da51b5207847018f25039e4fd411a81f10eda1e04a06819d03323cac1128f1ca81b3cc47998f1f0afe5b9456953f583ae077c00f8f2127ca01cc79b81e3080216f4bd5825b04f60a9418f958084b73c947908f2704b608dc52553e59b4a36a40f181e11c06077c0f580e901d63c9c12d81df1e4a08dc7998f311e3e15fc6d48da51bba163452453a9833a509a9a9c3711e514c5e06d8068a617038423552c1846e0a4a958c2d91e511e2e138878a873311541cc525385aa3ca2912c40121e1) (ReplayFast.packedGroup 6 0x32c06689f31e4621e4014852c8a970c9c79c89f329da3c8a296d1eb1b390c9e19382c7044a3cac08381051b5236942e79648864f008c05282c7019603341128f2b13e63c8c02f81031e3a01f4083887900561b2436f8f3503223914797844d0a1e0c6440b854a858f211479281031e3a041c22c845308b63cd42968f2f22c23ce2112c1031e3a03c401485e11bd24564112845d08ae395c79a42258bc2041c0828da91b4a173c11242c389fe109479742259bd245640818f1d031e03c401580291d7a0894797823320f23c9427f8eac844b00ac2f08ebd1b9e040c78e807d10f2063c4f98f2300be04140838e3d1ba61e246f4926122b203c40148da91b4a08cc3128f250d921b640ea83031dd2089433386ff02b60b1c16185950bfe0c9a75ec1031e3a00ac0838de922b203c40148f351c8a395e797938106063672722c527084938f62668f35089a51bc7974de99b9e040c78e818f13e63c8c02f807d10f23a7c18c45e18bc2373e0ac8f309b3b08cc79245e19e72040c78e818f13e63c8c02f807d10f235d418c881702063c740c784cd09863cd479986cd0bc135d6082810308a2426479a4c9fa1263cba4f9d2b113e517562e685d50ccd27ce014821290f321e41318029042621e44f98f3904ee35d24f9c87904c600a44a7c5d30429172e2e58c9e90f33c8c1368f2504c6211601482329033065c75f82d71e551eee3f9930a8edb3bcc1fb857302b201b422481591d0d1b2e3af930a8d4f171413a82070efe1fcc422894e8bd7064c8d8805d02b24fd47928719001e08241398f230ba64a820f1c193027614340f181590a2304ac033450d832601740ac8003000a00dc0908f2122da4a742e98f39089609dc8be446d87ce15fc0ac846d0977109ca8f441f82b23cbc353844708c90cc622d80a504fe3ddca38422784ce03740c381d1040e1dec88f8817097a3cd4224937f0aee0204797909309fe1512101c0d7028e019a0d6c271044d054e79b815307260e2c7968f31087a1a9c1f589f282a7116412d8f1f21d612f42668f331e36054c79185d31e723cdc0fe82031e62112c0d64203814a098c1358202835b061c02e81590afe0fd4a5e846a82a73cdc0d68f3108b2096c78f80a503fa054c1318267040751c47934153a1d617042668f1b030e054c795815923d644d479286cb1e3906b6798825b1e3e133478d818721d6170405280b308963ce40a98f2b0dbe0a2c2868e4482a70b14a1c8fa6814b054c77980a507ce1eea0a9c0a51e6204ae1fc8f36814b3cc409584491e6a55540528f231e6204ac2248f3503563cac0d48f1b033e3c7c0d29235088e3cbc0ac857f027a3b543a887f308da109c20f412b9e6205640c1812b02a63c7c0d68ef306623cac0d381a303563c6c91a8f35040646b43a887f310e5080e1018f3102b202947918183017204f479984030a22227c79094171e4d0cc679881590256080c0a98f1f014a3c8c02f818304e60cc478d81a90dba3cd2198c0a51e463cc40ac82732be5082e09e8f3284073cc40ac80a51e4601f40558f1d0342068c78d95f31e5506b60a98f1f1e6205640528f23035a01f4001800f1e3a06840d18f1b1e5604eca258ed4835b3cc40ac812b014a3c8c0c181ad23c5054e798815902560294791818302a606640ce8ef31e3a3cac03e827323c5056606d80df041504ae2e08f31014a3c8c06380c502563bcc12d8f1f02b210042018f371e5a3ccc2e2857f1e7221e479880a51e46017c0c1820306620c6410488170fd21194213909509fe157c2a28f3486630e4c0528f2304e63cac0d181ab28dd080e79880a51e46017c0c180c51e5e1a9c1c384650fda1fa43ea8209285a09b41338f211e4a49e47934159818e02e41f2802100e504ae2e08f31014a3c8c02f8183018e04ac19883e523d20e2c797808124e60562095c0a51e4609cc1018f2b0bd61db409543318b82367479988191e6e0cc400184ba9b3b02947918183018e03141ff8f371e5a150c01c8f391de221e603e8f1d034638f23ddc0b900ed06b61398f2b0bd606b43b6d12500d917ae0ce81a71e3e04ec78d45d184da373a198c0a51e460cc479a83fb00da1c648d89163251606b479544bb90320294791805f0306457403e8f1d0342068c25d454384ea3af2198c0a51e46060c0d481ab033e3c6c1988f2a89773b447954331a89e3c7a124c0dd01b2082e78f825b1de506b60c181a7034637a478d412b833a069c0d18f1f035a3c6a052c0a502563bcc95885ea825702940628da91b4a04ac10588191e723ca416c82190ba212ea095c12b014a066c78f80d700b606a479a81a71e56060c03291b104925c7479293f5063f11247984249a5620292095c0a5018a02fc6d48da5006e00e47908f2d03ae0854109868d05c204ac91340a59e360c7c79c82491de60294105854310f109262f5831f018e03143b6821504921a342e68f271e523ce4135825b1e3e0b040c18da91b4a0b541688f2b0cce0d4443887930f760cc436684c51e6935d69298f2a814b0c7c79c8f1b03063bcc105887901ae02947999289210a1c7c0368bef87f63cda43ccf1f033a3cac0cf8f3503323c740628879042a084ca3685c105823ce45f7874f103635d243ccf1f033a3cac0cc8f1d03be48bc79240a59de6035c09d8d9d1e7251b40eb8f21006e019438c9163014a))) (q (ReplayFast.packedGroup 6 0x7403a40a782063c6c00e80a71de6056c795812502a5056e084800702063c6c16285431e45054e0538ef3088a04240818f1b004602940a980cb051643820a9d49b02a604a679884491e6904961058074814f001c16081031e3600a405280a724de04ec6d78f291e3e3ce492d8f23058a056c79540a7824a029c05881090b82040c78d887901e201b48d69085279e3c8c2e98f391e6e36bc29641258162040c78d80f11b310426798802b024a0f9400382c102063c6c43c802302123cd425e81291de649bc10d80b1030e064c0c68f1f1e563c749408f270a3e0b0c79243278072056432684671e5e109c9bd42c39de63ccc0ac83e71b4e01b439087230e1e1fcc9c1829308d6119c30285791b41086e015812502123cd425e810302523bcc937815907ca0f9c78d80f11c1504a6015812502123cd425e8f3307ca0f9c0818f1b01e2096c200820b1e3e3cb40c3857f235a1d443f9840e82130564015812507ca0f9c0818f1b00ba21e40ca844902123bcc12d820b1e3e52f44394109805604941f283e702063c6c43c80f1021246b48999085000655ea084c02b024a0f9400382c102063c6c052813b1e523c7c0948f23058a04247958f3902b70d8c1458342825300a410b4125800e0b040818f1b10f203c400e8029019202f4222845908a6116c10d8f351e5e3cc479c8f23032a02040ac82c51e563ca4899810900e649b4779813b1e3d042678d83e704160c9c779400782063c6c43c80f1000e111422c84531e6a3cbc7988195010205643cc40079e6200ac09483e50b82040c78d887902b2042479a84bd1e66107c77982c3024a49bc1fb8f270e9e42140ad911f0e3e3c8c03380070419107e12d8153027a3c7a161c1091e6a12f47998103024a421493783f70e3e0b1a084c159005604a41f285c10906040c78d887901e236a46d2819508921e6403e8d871e3a3c8c08485d48253040c1f38129210a1c7c20f8ef305863c8c0ad8f27058e49bc1ff850b8bc23cb2163c24900d9056e014815b04f60b1a161c41f1de604a4842871f0e9e447c1f3887906660b0c79380a702b5107e09487510fe60f9c12d840108063c7c7988f2d1e6615fc207c46d083d0b0e1f38879058601a2199d58f0587001c102412982063c6c0948195030e3cd478f825b1de604960818f1b01e212f493781248253040c78d80f1025108963ba85468417096c201820b1e3d056e0818f1b00ba21e4078815b04fa09e47958f25032601fc2f48dcf22f9056e0818f1b10f203c401180a5019651c406680ed1e623bcc78f813b030e04848b4908500061c7c288410b80fe040c78d887901e2008c01480a50326042c793815b1e4609ec1128edd28e203b47798f1f02760b0c8b482c7a312253c79c42c384f600a46da422582163c9c0ad8f2304f6040c78d819300fe017443c8029088a1164229845b0632374c79a8f2f1e72498440d85ed1c8e1b3416086150b82086a0adc1031e36064c03f805d10f20b140ad844508b2116c18c8f351e724984723415b82063c6c16281d502163c9c0c9807f00ba21e40788023014a17a43c287bd22fa08a4199860d1e7209fc19880cb1de603b478f813b224d042e0818f1b032601fc02e887901e20894797810b1e460b142f4917d088e3cc2085c15b1e3a042c08481031e36064c02e80291b5236942ea82c30192111422c845b04364a4c79a8f390582142c72342c39b4a36a40ad8f1d0212042c2ea82251e5e01fc015802907ca1bfc1f3844f05863ce4160925a844b056c78e810b021201fc01580291b52369422982251e4617541f286ff07ce152c161c1031e36064c43c80f126ee1d243a79085230e142c38f83331dbe3c7c12d8ef3058608a4003806885871b2430691a71e7108960818f1b01e20b14208877b210a4dda0adc1031e36064c078822502b613fc64f80f102063c6c0c9822502b621e403f84ff05863c8c16281d50f3235e420788ca858701fc43c81031e36064c02e814f058e0c648429293103600a41618f390dfe17048498f2f0bda183a37fc1031e36064c43c80f100521e642a5c2c1042d0b0e14485d305850b1e0818029058e496c15994b2858f3ce42278c9e844b040c78d819300fe017443c875b22b245b418c82251e46152c14482c68bc33b6479b454b82063c6c01482c30a87174c163d1891e710b0e10d82c11af108963ad91b703aa041e1628204820721e4078802b02063c7403e8225058e041c79c827f05160a141448f271e563c9479182490606017c2668f3528de3cbc9c0844d0fc1041e11281071e4e09e413d8f251e460b0c3bb85430b8246122a1c225020e3c9c13d8f2302063c7413e8f2b04f23c9418181050c0e42643748f351e6e1b342e28c488587040c78e8225020e3c9c13e8f2b04f23c94181827b1e46075416380c910f203c40159187229608a40ad85ed0585041e0838105005236a46d285431e46175409782168a870924163822502063c7403e8879099a3cd422885431de653b412d8f1f00be09246e9870f23d63c9414188711e55150e16383271e6e130c296c3fb1e650c9e2a18f36858f040c1638f1c844b040c78e8225058f064482542258046029416380cb0a5a3c7c93483271e721c0c793844b019a089479589f31e46040c78e807d0a962dda296c3271e7235d40818f1d030a152c01180a5058e) (q (ReplayFast.packedGroup 6 0xb9c79580cd000e029443695f31e3a170487181c5097a4d1c27982fe821702b402f8ef3021603b478f8129028e0492094cf3109863ccc2668f3500be1db2092c4c31e65042e2618f3300be3bcc5f784cd1e6a130c799805f1de63c9c0858f23015a033409287ed1e6211242b9846a821702b402f80071e521c2c07740ad845202b422c81e31e6902b610d8f2b045204a402f8ef3014a02b478d818d032a3c7479a80851ce2082c79c40ad9e6204a40ad8f23015a017c77984c3099a3ccc79a83f70ae604943f6810a8437086c114cf31025202b40ad8f2304ce017c7798249000e02941148f2505023cb401c83ed05123bc438c808100224534797820508a60b049278f2b058a36ea140c2291e4a021c7988129015a056c791826700be3bcc124805b014a0e2c149917d01023cbc229924f01963cac1428f390502056c79194ed11850a4e1148f25010e3cc405680a505260a541f2924f01963cac1428280852b017c779805b015a09240ad8f2304ce114c79784591e6a4a343c98295069e08a479280a505863cac16386c922390b1e056815b1e46099c124805f1de6016c09484531e5e020439d881d1e62463c11a84591e6a03241148f251b5236949438f3309721304b9e42c3815a056c79182670492017c779805b0252114c79780810e76207422c8f35251a1e4c22d8f39052a0d3c36688710a923c7c2b596fa84533cc409480ad02b63c8c133805f1de6092402d80a500fe07548f5929322fa17043c4881b23620a24796838b052647a49c583e51e5e3ce406485ed221a08a4308834f063a384c795429380be3bcc056815b1e463cc48d882891e5a0f9c1ff8124851300e41f69316844b061c78f421b8326065c887420b99323cda094cf31063e3cd4056815b1e46099c124805f1de63a7c09481091e56112c2238f391e5e02247384129897a04a208fc2c1000e029408f8dba82b7056c14495410159078e0f18f2882b702b414680a51e6e07f4065815b015a0a342e9862c815b3c9c0568f3683c720640ca8f1a82a7054c78f415987ee15cc74393168207074401b931703e21dcc39040ad820617040568f2304f6017c0ac8ef2815b040c0fe80a50b8a02b479c410383c63ce40fe805f1de6029410d8f2304ea082c4b580cb1e4a373c13e807f230a3cac3bd91b7229a205c38c829300da040c78d926f03260b146d782248527017c77983fb1e6612f46d7928b1e69086e10d81fd014a0f8c76e421b80be3bcc10d8f2304f605660ac8f3084b7435c10a421b83c63ce40fe80a5041625ac0658f251b9e09f48c28f2b0ef6453440b871900be3bccb05805f1de601b4034803902063cb4937838b07fe0f92105c05f1de61a9c0ea8f25245a074479041e383fa0294056c27f1bbd017e1058f3900be02b40f18f2104363c8c9f28ff68437082c79c83311e4e017c0f18f2104b63c7c14987f10e1e21c479587ed236e02ec12480a504ce074414a8dc50409078e1058f3906623c9c02f804b05261fc438781e304363c6a149c0ad1e6e082c79c83311e4e017c798824908b6096c78f822707ca0f9ca4d8873221d02b679b820b1e720cc47938f31049207f400385c10ba63c8c13380ad0f2e1e6c8db87f3040e073c0e88f21009600bc113c38b07263cb479783eb280902b61618f2504163ce41988f270ba63c8c13385c11e62092412d8f1f03c60a4c78d8235058e3c841138f330afe02b2163c04b24810b0e1058f3906623c9c2e98f2304ce170402f8249230a46dc3cb92c103c63c8478d804b0437526c03a405f84163ce422d8f3703fa0294065825b1e3e082c79c828b1e5606241428f2500fe0cc479382891e46017c13182491e6221c43cb8793236e08242088449058a443a105c25b0c0e457c0c041e384b63c7c00388711e5646fc79440ad815a096c78f818704ce017c79b824903fa0fd436e8f35083e526c0f1844b088e3ce47978e7108da3cacb7b87f083c7099c02f9064815b096c78f818704ce017c1248f37015a078c79983f5027a52f498541e381023cbc229839304b63c7c79b81fd000e36a46d2840323d2422425c85c126c2089c790415b9e4e092422d84531e723cbc10a81d703be3c849338f2482b3049c79a844902b236a46d2929d1e4200dc79b83f900d21c8c3f9846b0ae63ccc25c97471e51049e0528459024e09ec0ad935c824f12f479983f71b52369479384cd1bba3c6c93782c70e32458c10b821505820a1c09381931e55056ea2a80ed1e3e3cc40a9cf2905820b6416a8f1b03c63caa092c2670492001c05291b1236e01b4199926f058204ca085c24908d5042678d81931da1040e00380a5026613341608f350d9a21bc1c084ff0205029e13d80a68207438c78e40a7a4a6084a051c34f1079001e0928ef30212170400382c102063c6c43c810b1e460b147958f29014e028c0ca8187031a047c79a8f1f1e3a0d8c90d8f2503aa081c8a6871900da12f42968f36814f042c79181031e36001c1628f2b10f204242e080a702a60b040528f2902b639fc793415b90f2092405381090b8247ac79281031e36001c1628f2b05822ddc0ad807d069e46920adc24916ee0a5400893df0f2d054e13e82831e4e3c9412491ea8217029c00382c102063c6c02e802923ee5c741098f271e4a0a1c1248f2b0326042c94983170e1e5caa092c10907be) (ReplayFast.packedGroup 6 0x1a14372441f9bfa1b92209cc03036a2faa207c317064a316a1c0c3f10687577c8d982028667050c71891211c390cc6226925e809f05f4027817a864f01548fc431f8fea18ec2d642db8be64b2418342d18de62f3a163c6010bfa359a162c30f2ee10b0eba08666852b1a1cb49429389aa41f2148c04b00e90a1630085fb19e10a061e484b28493089c12486732d2a34e2113c249044e366a13ac31302f50926113867129c634fa113c227049109368098ff906063eaa124c67115a1089e30b822684530e3421242278ce634e4339855312c619bc8794225af1e285210dc08908aa49ea01bc0371ea63d1411b8f4e84173e2c7b681371e1d081e5028a0709aa283a0f1c6fd062245d20f0c29f06f5077e23c8671237212cc268839d2b31056e0a783030a56102488d412b84425d9a094c84d064a053c8bd94a2824f55041a94125873a4eda090c1510c61047e1da84b28217581caff8d228213198c32a82e8820f0a2c93f40afa75e0a92056d3af23fd029e2029716814b26ec5f48321064a2742032c31106fd017e0248e9c8013112406a842d0a1e055c3b0915906521cac2098009011d00de01b8ff3047a3f2a01bc24104723f1a007c0df1d35001e01b82c1014a3c8c0858f1b000e02b400791cd1e4207843984037801e0294791800702163c6c056805f1e5600dc79281e11e42075c053403780be3cac0528f23006e02b40ef810680bf02b479880a51e46042c78d805f1de600dc78f813b000e02cc05780cd04ee143479c80650e3217ac9df41079cc20932052cf2902163c6c02f8ef3006e3c7c09d80ad019a02947908e4b0e461fcc003826d1e4a09cc79582751e723cc41338f27016636a46d282a11e6e2e741fc887308d63cd42b595c528920b3c9a740a5800e099c2e84037815a03b4007cf27000e09a479582651e4a09ac79c826717323c8a003c10b015a033402f8ef3000e00dc05292690892112c0078f351e723c8c25e81091e525e2479540a580be029407780ac814b00dc00380b102163c6c05680cd00be3bcc07691891e623c7c79c8449001e04ec79a8f231e5257149e28f2a806f001c16080371e463cc42248f350162042c78d80ad019a017c7799127097a49ba01bcf31001f017c779844908963cd479c85d3024d001e0038f23020e042c78d805f1de6003c09d8f291e3e0b546fd400f82163c6c01b8225006e041c0038f23001e0b74056926902163c6c0ca8f3500be3bcc6d48da5024e13142ea400f815a00dc0858f1b031a3c7408380071e46003c0928f27019a02ec02f8ef3014a047c792829122b5047e0e2921a806f041c0038f23001e042c78d80ad019a017c779805b22ba001401b91691e420b040f1400f82163c6c05680cd0176017c77980a51b52369403f80a90006003c792806503be1c641269163024239841af8e10800f041c0858f1b00be3bcc095871f0ed23ca4003834f06c63c7c0c38db8800f017c77980a5000e3c840e880ad019a02ec083812b0e32453410282c1023e04a479382911e4a081c0858f1b02b6486c9d0818d1e39047e0858f1b000e3c840e8812b0e3245341028f29020e02b4066805f1de6016c09d811f1e3e08241b1821a8257001c790805f1de600dc0858f1b015a0334032806902763c7c0959268800f042c78d80ad00be3bcc003820b02763c7c93482290e320a247968227223e092403f80811e4a591c797424980be3bcc056810b1e3649bc066937f1b05089e056810b1e36017c779820b02763c7c93482290e320a24796805904921fa40768f27020e49bc0668207040a170408f8f371c42089c1ff938b1e71092602f8ef305123cb405680b7000e073c115c38b005d08a6083805f1de6042c78d820b1e5204ec78f8363015a033402d8da91b4a453410d8209023e06542088f351e4a08ac36b9734843701fc03e80111e4a3c74a088204841702b406681291e4e086c1a7871d015a033402f8ef300ca08a4001820a8437041c0ad820b04521c8c3f980ad02163c6c0c38f1f24d2065479a818d1e3a02dc02f8ef3000e36a46d284c5043609241938f2c849301641c5802f0996077210dc0ad02163c6c0c38f1f24d2065479a805f04363bca114c0ad02163c6c0c38f1f24d2065479a80cd00be3bcc036821b87ee5552105c1291e4e042c78d805f10fe3bca0adc10b1e3602b4066805f1de601fc03e80a91e4a3c74a0891268253041c0858f1b015a033402f8ef301da3c7c0c391271e520b041b0812500fe01f48d5412582163c6c05680ed1e3e061c066805f1de6016c9f34107815a033402f8ef300b6042c78d8f2b032604a48be91b722da049479182c5020e004c9bb4125824a017c779815b006e3c840f1c1d7015a02ec109415b824a042c78d8f2b0326017c779805b015a033409482090e32001c052915d206a3c7c0ad9268825304940858f1b1e5604a479182c5114d04a671f81259e56049479181291e62003c00182c102163c6c0ad871922c64dda0adc05f1de602b4066812b00d104a60858f1b032602b4066805f1de6016c10487191e6204a40ad850b1e4d056e0858f1b0326017c77980ad019a02dc0038da91b4a3ca416882db02a63c8401b812b1de1054e0eb9226825302b402f8ef301da054a092c10b1e363cac0c980ad019a017c77993c500be3bcc056810b1e3604ec78f926f0402)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14f49ab8ccb0ce6166c70794ba927b30146058c0117fe0e9c29c86011812103449e91252a3144f626a94728d2716642068471074e14e49519081111a51e43498e0ea24b181c89251278fc2530a892cd9b2e194486aaf893ca2375a5c59451158aba5402236c6af0d563022183c68508da1b8418a8607060e190c2f951139b5a0602829c6ad20a544461da84aca21f0d9c9d4510d813e211414c82a1241605fc7d59711083614040148daca1f7043c9f650e18df618c2866c6012179432637d977aa06f04449864fd18bfa4bb27e7cfaf1fa215dc7e74d73827604d46b94d25862e349481b50c38bfa47d285ec6ad266d3c861548f20a13317fc9944b9d8c022e72841c4ab2e0d1a8e33f86a2a0fb0714b75507180ae4ba2836caa515c2176c5735065850638fa250c4a1057618fc32294bea0971ae4a3e50438b42075c2dd4d89868236222a1c54323920a5281ac42d047540069a58ff3a3ce17c27e5cd4f044230d27e3c31304b13eae04294949e6f3cdca004fa7862609827c1cf8305213cfe03d80811e7d147628e84552e7d184e7bb913d089609ac3094bc5881a2f127d0c4f509693e5e81e84b28ee31dc48004f838802075c7cb81d71f053e6e3598667090e12140174f97809607ec2ce97229f175b043f54f83a8463fdc3164f7b80e2087a7bbc44b08d5382e09f8e0a9edb44447864f67a0e25b7a7a9c08728d13d3e95586949e8b19b43634f3da07e410ca754f39a1d641c279bc4d909aa2ca279ac1ef20fd3cce37191d90dc93cc626a8a5c9dab3b5477b93329e5f069422a90e50056450a6b2c6590cc6175a5b3d58b16ce17fc6b24f2d8d864f2412886309e5714f482a4f29aeea19848c64f27829e3c026d2c53f1b493c9685784d11d793c8e0888ebc9e4319d49f64e3d8d0e0e2c71e83e49e3f24b46064f1d8c86171a78dc5df21013c3e18e8edc903f207c3e381b5218a33b42c14f01aa5e0d52656d695195908a622b82289d9319d418b82af255e0aec3ce90cf0f5246843e3960906120d541a98267218603e409e80dd1d9246b2779c6870aa61b9495a8ee9833a107a771c5551b45387e1a4827d1c3d3b7e14583489dbb0d548fe90469dab3b542dc4ed9ab462a3276ad10703ea16fa768cef72c693afe75f87669b57030486e8daa9d7f45b46f94dab8d1e453c6d54ebda72e4b9a723c4e91c8e46ba75bcf671e0e3e0a756c66304b51d1e7d08f971f363dec3a38f0093ff27ec2fd89fe9d435bbc2de4e9f94f217ec53e47758eea44c274ec54d0f2d3a6e2ae94470d0e1b940d1841e9d0f3dac7dc81351f0d39fe139826f1fb139d617f825a9caf42f49da4e4b83d6522270ac31d294538367068e149c8f30dc2a695049c7f1964328865f0cca51d271ec5651d412e1633186590cbe199494a8b8485bb198c32c85d705ba1b8a691c1851a451f8630087e096ef06d45bb438180720e02710c18724c92f162988bc49c270c44aeb42438bfe090a036c0d900d93846225969a9b7300a46dc4ded862237b23d7c4f50f5d1e061fc8780858b1bec16242278ad6089a6fec0cf2e751cde14f87369bf700ccbb14de989d6468a6efc07b1e79377623b976a8343068488a4dd38d665d426e7c6fb2d0d124e2fd8492894b11fc2524dc58de649aa6ddc6ad2d3936e600e90829b6b063c9224daf8d7e58126d4c5ff25ed369e3019462848b180c1224da58a6a58fa6cec30f2e0536662b5966e9b071bb4b144d7b856256ba6bac5df2a290e561c58395096534fe37d92389a7301548644d2381a206e264fc2391af53266029838d08720f4a624c52120f12fbe32b944c97d3045c08a85a2979f0ef421d450fa6ae143c5dc4b9d8a6e0e9c26a9776973317646694b77a83247f432645138a26102421d4a1589da1c2a503c55d268d28161e38f110b7219842d084b322125442288c6f10a2127ce10a929d1c4d26ee37d894f854618c2465c61728b121fe0ec975e90f315849c4486f853e4934b81486d86221becbb8486b8626477a422c31323c907a610781e8907b13dc25748198dfa164a40bc10f2cf51f8629c95688f7b14e4b1b479b9d220674bc947998d0e43ca3cbc6f90b151e16336917e8eeb47f4a0c4773878e4ce20e5c5590aae42a436f90d903960de20f0c30f0df607823b6d359073a548c42c94b110ad1cee2fd860316391cc6bc686308e430aac15e428782ee110a12dc2eb05da0a1c12d471d9f6a3e1409d8f088e1f13b486645118a221b92385c477232612b437fc05707160f4a36ec67523e91b5e35782af109d1b3635487dd10d651dc3e3857506a915b69f0856d0ae24dc2353c03f07565c9c04745af8c0607bc41490cf2ef216ba30ac31d28ee44c4a5188630ae21852326c4e3226118563e694188c234aac89845eb8a6a54fa2e8c5352ce515e685486fb00c903be22e828b0dbe06ac2bc85eb062206042e88611010a42a433680fd272203ba308c28b03561b7c2bc85eb062206048e291128c1b14dcad345eb85161b7c5be45e98dbe1174b2445e1830e06e22e8c6df03560a2c73880850af35d0c1a4454b8cc60acc15896348a930aac9f145478bf647ba2a1d1c91b124362296c3bd0b7d147e2ec867323311446378837d06f64764371450d88aa08a2285c50b0a1a2aba287c2871ce9143694c850b07422a7a285d43d2531130675b869888db) (ReplayFast.packedGroup 6 0x14f429f885918a61ecc9af9104823b2a647c682af0cea40fc9068f3d0eea4adc4fe885908a2062c09a8b77023a1ecc38988132759080640282dd068a103c3d58c070cea24b41008c511716278a4ffc4d10b250806157820105f227d47518ea5284a2c940f793b31b2604f43d049fd855e40fc9068f3d0eea4adc42c886308a21ecc3e69767275a48441328bfc84030abc2368c0509a21374b70849313fe17644fe82010a623a744fb4c05a41a32e43ba492d8cea32ac5c589fa900b0b7420787ab180e30145ff8beb198a2014601903f0a6a216465694ff28ee54ac0d78601021e24b2656c46d1959332e27e974b10ea0f848f44cc597d6331426e89d2998b53fca518cb9835e5af2603c2dd181a301c6594c7d813e05f2603c67514062e2e26e90368f570b745d68b7917161eac5d18b77137d1eae5d68b790f562e2c37c91af09d2043c2c5853d1cad1eae3388b9f0f5640dc4df4309864a41048d088470a7a301c1844c0b8a7e4e92603c14f28692ff606e8d70925b482c5fe48198dfa072403247ab973e13744df42c983922062100c6790fba31f43d5887b0a7a0b2416586d10402046c3038f66881f24b45c5892d081e2faa496cf1f062e24b45d64b2f9f263c6409d8fbe860b4a5411842dd85ba0c14595c6ed2ced2ca618b8cca95f71bb449ec66d20ad0b7616e86ed060a19b435890568edb165c339876c8f371ac4376977a85bb264482a879b060a2cac35886ed2ef60b7462c8b2f20a6331c60591db055606d43d187a1106e0c548ba938519b2181c444c22128650b7635886ed2ef611b449e82dd27663804271859919890b7637686b12ef624f457d84770d7207bc8ed91d52ce21e8c3d3883b105a218c16e9193096613441ce86990c6a16ca16ec47711121bb43368115022e2ca474d963d1bee0b7420486070be2334a594cb0f19720b7637686b10c2e0b74a184b0f974614bc5d04afb8d721bb460181ef0a5e47546038c00927b1a1c5878b2915f606d4297893d164d2cae82a879b0dda315c660917b036a14bc65b8ccf180a2e94344893d8aba511c78086e4927316647004889a5ae222449c479ba0aa1bb418286b12ef624f43cd8b2b22f6180c59784e316512cae6678603161e2cbc5948b2b15f5333e62b8ccf19823014595c1b52a051e6e49e86b1060a1bb4bbd8b2b22f611dc8c484e30f352cae35883050dda5dec2368b2b0d761f743d38859207e54f45974b2b88da49c4667493d8d620c14376977b230a24f46888b2aa30b1ac418286ed2ef611b48c284d122f6464c23b810f0d761e9c8c484e311c5462623696a5165d461618291850d621bb4bbd846d0d0e11dc8ca96a52311465623696a5161d4626236912116514616376846d18ae2e946608689224145ee667950d198145e61109060a2eb302c62c8317175545c62b280ca88fb46e4257847d222545ae37883671e6545a619c97ad2391444e889817ea2c30194aca8382a2bb5d24032515b873a12d28a7d53b25fe07ac893c10f198544961ce92a9223144863ee881e9e03053c18a8f009987482caa688449973330c2978cb8a2370c4c8bc507fae9657c282ad3650609414e0f78b2e9e6f068cafb46e78de21564373916b21b11b9e15186f10dcd150e6c185428dcf42a486c86e68f3711b4aa4879a9e6b13c47624f2b8dde5b52182c3050aba4d5c9a34e0f8c0217ec6514dc9aa3e58f26ddc68921e51e6697a854f0f31332e11082da99630d4c10e828d2669301e60386171bed32b6abc8afa8c6f14e41d38b9d0c6a18dc98d9420911b1f84a3f466f89ba449a323c31123bd147e0f58d9c860b2a6428f8669060a1bb4358846d20b622345378a9f0c8e2c9c65a86030cdd191e32382ab16524b744d5488d89e21ac437686692e421e5c0ba8418900b5c34605464783de180c29886468f375a54661451f8f362ffc6558cb1111a2c9415581ef0a3e32b23cdc88d0f36201465b8cbd164e32d430181ef2cce1354b0d4805900a22343cd846d0a62332c79b8dbb0c063cd26ddd4851981332e665893d0a6211b46dd8f35165d36ee2988dbb2235332e2988ccf1656332c688c5ff1999332e236956f2d2a332a66ac6ed0d62416c324810d1813211499a81d9173308ccbaf82830dc51e6e402830508da22345cc893d0f3632f45938227197607bcaa7907e8f371b8449e846d0a6211c497c86ed25460e7421d90d50812414c29e879b0b212e6665b8ccf0a6258944fd493d8c0617ec596488d860a1bb4358905b013e5c4408695251dc920166058c010a6258944e946e189a23b12337c1ef2cce41fa323c46d20fd0c1654b8a99060a191c54d83a70c024482323ccb708e2191c9ab853d20aa3332323ccb708e214e46658ccd0b36191c795954a8c8f10342fe846d26c50c161828a968b87451412e44c18bb22a82182c46d060a32dc6538cbd2d76180429c87f510b61fec65d90810bb232e4b658cb509aa1302182c93d0a66302430083051962383c6564305ad2a11c4376846d0c8e19bc66c8cd50b3210343008533232a546444683050b864142337c60108da1a4c5cc464788e20e9c300853308da449420685991b924d2c800853d104e20b430386e1100a1f0c3378d110bee0c14323512588da5e5c6695001881a4002707c46d23e53026299893d08da32ac6678471199a17f4206888d20aa)) (q (ReplayFast.packedGroup 6 0x186431882a303860cdc0fe8373087621b484943738cda1a3402b84a9076a5db486e83730b960ba20d8c0af024e232c626810f299e2cf41ef8ba50ce22fd4654869910b2216c3fc81b10bbe142c56994a915792fd609394cf135e0cdc06380b9015e07f4336847706222fa40df8117014205f40af842307c23dea4d7c1270df607f45fa41b183621fd20e1c6fb03fa42a4bc580ca815f049c37d81fd1a7e18c431482a30c32032c05781c3295a06946ea40af824e34fc37d8631054607f4314861901960cdc30380af11961a3434883df174a32a427e8f130a7a04c44d785d305e130a6237852490df0c440c0450d8a6a14e455640af815e4fea1e4c30f10dd02be33681270df607f4a6783c91852143469f86310c520a8c73880ae9853049c61486fb03fa11dc6d18bf587c62fd2614c3c9024e1beca6783df11962e94338866d09a244c442b904118520ed469f86310c520a8c30386190da2109418a80af80e202ba614d737024e533c18891132c724a6c05c90e2879346e425e81270df6301cb99838d0d6619b423c8d7b0d1a07f41e4862921ba17247cd4c07aa3e5cca5fad0a90c612fbe33686b308f2199a5cfc8f523852e3ebb4802e96fb19b481e821e93ff134478949d3867e032a2f5cb3d28ed17563938e668b9b1b04318412787be049a1a4c3491c1e3332171c66117d212ba161c5df14f1049e2e685d3024e173430382c30c2e2e9434882ff1ee20c5423b81fd07c20b9c08484c305c517362f5812707c21a440fe82ff13a608442e690dd07c611dc08b915f096641c402981811f5603b431645cd8d220bfc09383e113a61b2423b866d0586175433683e30b9a380cba08b7b2e6a01da2eaceb30ba9274e3468d6516fa0bb40978caa824f049c29e8bef05863b64b4a8ba50ce2528c70a8bf513a627fc5c78b9e8bd75a545d24127a6ae2e943548bef0586049c30385ea974b2e9455345eb9db219c47b8831d17ea3a7c2f58a76980b14c429a8c28824f2fbc34884fd024d2fae0869138974b177c5714ba1a50218b2093d35717de0b0c76c869105fe2e84898902510c61f340934ba197d62e844ff8ba498074d345bd4befa9c6186c30c86072d961be416181fd17de14f42aa854d1e26032c60384198c62039c20c4bef9806538a5bec68d1aca130c17643499c1e17f465042e19bba3012161c4d10d222fbc65482c305c2185c30d85d305fe2df466042e187c211dc0fe82ff05c21734171c66d095e5da49a68b7b043d0b866b2943e85872fbc65484770cda134434681fd26ae368c267812f07c60f841618cab0c3617241a497412ed2087a161c68d05c20b8c2e682c2995711dc0fe96df2ed2168a654ccb719512fbe26886f90d2207f417f94e319562fba662c6f916ca0d4a660c4cd05cd2fbe30d861903fa32fc06581311dc6174c5f74cbf8df251043184cb78bbe32b626c8abc96e31be40fe8b7099571cc48ce4c07980e2e825ffc6710a5e14fc8504bf597ea177c5ff49d393a6177c4ee4c5b9bba13a46024c07974a55c4b124c0587a63aaa601c61b0c321be40fe90da97fb34e42594beb9aa6177c6644ba59966177c6964ba19466177c5014b9f944a2e2c61a4b8f82221a64a89930f10b216ac3228e94964b4b4422e9458961f045469c4af1a3b6485490849ff8a6a55924fec1151f2d27ee29a9624935714dc29a8ce2925b1aa43558d6691c71aac6204813866e032a402d4eb0f625b3a240c48128611eae04c83d28f4304d4af54775823a2a92389d4870fea472c85585ab0e41162e1ce820189d23aaa094c451231d047608e82dd0e2604a4100858b0eea2a7427189d313f6576c2cc85fb064a138c338846d1c02302c4d582c513ed1dd65d184e3137d162e3d08cc884030c44100913110ae41043d58a6f064a1dd454e90df06120c9489888590f6618449d98e4103d6162c59347ab8df62e94bb88ba32262215c820885908da2e8458793b92af2181ca498af084030b742368c0d19a22eb46648cdb0cea17ec2cc869910b21b5c23793b32d5e2cc429782c5197d04a63898ca90e261eac1008a6f2262215c8208325153a437c54d88590f6611fc0944775a41a14f4192913110ae410442c87b31982437c3ba8cb68f571c4c08e82dd08da2eb45d28b79173e2e3c5d191310a6a21643d583152af22bc4b2f81af171e44c443088230ce22e8c5cf9117237614f45d0910508fe332c76b47ab85ba2eb45c7913110b21ecc5d194a30a7a14fc5d08775aad6441238bc1c90df64bc2389c11d14b2080453781c90df627fc209920c8b17087439b44138a7a5172100c2dd154d047616e840f0f56047410084130b161c4c62a89e309c6193490688570a7e0c2462947138e2613448c9810f0e2e27e472b857511751c5e957813d11751c4e157903f0eea27f495b8859026a2ddc86788e28b171eac20982af05ba103c08e82010cea1be48d784e9021e1c5c2c5441385ba103c3d5811d04022fac3898c0313a6104c2718f728e272fac33a86f90e2613448d7810f0b160aa438bc2bb0a7a1c5c3ce47138df2528c29e94ff035e429a100c2dd181a334462d820119921c4c3d0c4e314051c4ea8181b51405080660682af140608048d7810f255e3b2409e81ef0f4108061578675256e540c09a930e823b1eac33a82dd081e301c4028201023a580c62a920d0d32) (q (ReplayFast.packedGroup 6 0x30d429b8c14824f177c5258adf024e36641108ba5264e390276fc5df1ce93b5e33886d09d933fec3684cb7996e3a76348969502593a5614686071fe1395e5258adf0256049a647c4511db1310e6478d6716d2310c424c22110912e565ca8be0996f5a5465b4bc582222f1270fc6750552044426e930e996f2e9470f80ad0d2232da70fce1f0b82395ca678ed91cea114689888572082374479e84510642218c3e687a910b2433c45e953b23365824a7f8353030e563273ac0ad14c5395e34880ad0bbe047272ad3d317c12e565c08b9519822bd270fcba50d2202b46cc8cb7996e04726ccc0ad0d2204742ef81271b322b7c5258325044253648984d99815a29642ef8a629ad71abc3558b089a3f35ac178454b8a7214cc5a142eb9b3255fc2988b4e82a7014402a8180815f585452185fd163902b668f8e1f015a1a2435880af0d2207f43768d891b0638542a580cb137618c40758153078a395417f82ea9cab19ac0fe812f220e1324a8541538b7216fc20386610b3e130c0a94e25948614dc2998b4e9c3f347c05686ed1c7a02bc68f80ad1b06386e2dc859f07c9385619f861f2d212df61dc8b7c9a3f5a540564cf9aa3e3b3a5b2cb6519f214e468f4e0fa39e14f4b9c4e0195363c8c53743dd805a00ac01083dc99932b5429a8abe86bb0d747124b7d8b3a0f345be40ad815a33241ef8dd587b6359637c90ee97fb0dbc2c84255803a0f346b28f110cd607f42dc86610cb619545fe42538df219aca71863104a6547414f843f1f7a09548bf42538df218c414f94e30cd64ce49e486191e5a0edc8bf82532e812c3e08a84b2934f06ac2b443dd83fa4ccc88385b8815b3324057866b03fa0f7405683c122ca3c44330865b0caa2c3c25940ad8d2202bc6648dd5015a14340e183dd03d607f42a5868f1c020bfc175812f1daa31344d38b4120d640e484649a79c1e51dcb0f86110222401c4d34e01999202b4700450d8a1a14d429b8aa88a1b143455d4e0f8ce2544a1eec0ad0d2202bc66483dd0b7604bc66c82ff1c031bec1ed90ee82a707f42a5866b02a639d2672c2151fee56d21eec1fd0b7e389c99941c383862aec271899483871354b55415383fa152c67282eb06c24382056c0af19924ce49e4840103fa152c34881530b3a084499c83b307ba4f24a3d866b0df626ec18881c3066e06fcba080652cbe02b4775925d0301054e17f8b7b02a50846346861b0422175a6fbd61909aa587a6eacddb0caa196c33083bd299a07f42a5866b1b7a39d426184070e4e110a6ded4cd0df618a46c9c45b21dd35d634790229ae3068c76f4ccd89be3332676d0dd26a1339637d81fd19ca16e402c90dd19da0bc2672c66319c933663318cd89acb07f42df85bb079a441a665c663199534fe1488d470b7d34464c885dd133933b68218ff7292607da672c5a105e23fdc94e862a99b319541754cd3876e16e2668d51d0c51332eb2585ba85d70bb466582ea999f1a440964ccd8bba2b52665d0432de93326348812d015d054e2ce868d0cd607f4961971902a61324b6b42538d7a450c70f8631087e094c89c4cc58d120d042ac86e4998344c443187cd10b21ecc18e861124064842644c5fd081a54e262bcc890bba315a655c6732ade414485c84d1194311bcb5a4c3d8bbe522a5b2c5350a6e3392558c3b12e2d106633886a92ad9102e300956083971be420c40af994202bc0e586070816230447197a5036123060d88ab10ce229e4546831d0da223044404ab18ce2176453d899d151e0c747b8939b09ba06bc4888abe91831f34662440b9942181c0e580af135e27fc47186ed0c3e1a24111899b15a60d5e5468add036a19cc5b294f0844727fc47186ed135e1764b4688c3118229ec4ce8a8f15ca1abc0da85fb19562ba455892c52a3236841ab931d24aa088c110840b032e30f2655d68d0bb2267454781b513fe238c37686910c62335417f81f9149a42c40f78fae86af1abc98e8ced06ad32a688086309943538c05781cb13fe5ea447149ff93fe266c5698a7916ee2a32366cad30ce229e45468abd2422135483344a58bb25a3457484a50d9a2a3a4ffc5d92d1a29ec4ce8b77151d26be4d785d92d1a138c4ce49af9336138c56949ab95d217ae4d58ad2894b17643008ab08397072c25280af0bd617a4a2e436b839224420e5c4a5015e07f42f589af25a2072c373836b1c3526be30386fb11c65174856853d13fd238e4d78ae28bd7538c252c4a5015e533c19c83152b02181c2f582250e2632a22e5c6af11c5129625295810b96533c2f545cb8df607f42e545eb815e06c47358ca115c62abc4cd8ad309c614dc2f54ca18bb25a344d78ca115d24bec4ce44a5ab021bec0fe84a50b9718746c485432152384a252c0af299e0894ac086070df607f43898ae32262216442b90cf2082172c9dc8ac90c62130414d82a3094a115c0654713935e1aa42ec968d135e328455f8a7b133a14d4088871299533dc45714ca18bb22fd63018a4c95d31764b468537156126be2ec8ae88b9756e4b4691db1869013e0df831102be013c0509742898311fc6de4225844a17641b9ce5513350b0e0df837c836335d42608d75153d049e1618a6e815f049c057945d0aaa26ba057c1b1024e02bc37d86310c520a8c30c81c3066e0dcc18894f72e823a0432881310ba65e121b9c6fb0c52) (ReplayFast.packedGroup 6 0x8941ff85be86b302bca678d65015a57f4189862d0c0e179c12c81eb038611f2112cb630d2202b405794cf05ee32dc20f828d053212940638d83069657f462688e3118214341128bb10d32218c3e6835906422cb4b988bb486b30d6480644a5815e2d8c20f810d06261294277c6b1281512965b1841f051a02bca6788e31aca2a5425286cc86b30d642bb94a2883f02bca6787390c6218b411286ed0c0e107c471447d8d32215c8208ec91711117633a867317b5107e5ca8f70860b0d147f2900f205217145c18be484471a1c0658e970ace133a090c59b259502be057866d02421bb43588b63023a02b4348936504aa11744d58bb109de32dc1118b3d0d0e13ac23b89af05fa0c147fa8ba7203e49c42be950284470eec318923921aa0a92093c2fb0622360c2a180b9038a5aca057c121023a11f411184ef024204743768b63015a1c4c05c863101ce0a34894850d03861a1c20f853d0aba247405681270ce641ac05796190f96264c2fe899e824f049c93887dd17a62e5c40f89ca8e270484277871292730ffc26747138dda07f414a92590c610a56376977321b20a52111c121023a11f411146e7aaea338c2998d1286af308429c8c1484472d8c2778225044604843768b6317620d5c4cd422389de048437697a90c0e48e45b1868704451a1663f853518d913be09086ed03fa253c2a1447d83fa154c6c18d9b09de3a4465f81070b19117635786ab23c21a120f1c6df0dcd04865b1845d023a078c12a812108fa2d045b68c4d16c602b45b595c884ab07f48b283c104aa1984587910682432d8c090845d8df2538c39c90ef08ba5174baa412183860482284c9c709ba2eea090c1e3023a142437d847d015a2d8cbbf812113a1142623e850d178d11f60f1811d061314b4a4896111bb5078e5b188e303c604740fe83090df25bcc398891086132d8c4ff811d03c61c4c2688e6916c602b40fe8311182e11f4666810f127233440568ae51b32455428483090f392b9659e86a9174a1fd48c08c349273176449c89b309c62d6a49cc6a915ca2ba449c8d5495d3138c29b8a0a95cb1aa4680471396c627fc0f18b63023a1bec6308713167a2ec44d58325055e2b94aee8aae95cb17645748a4d25722b92389c0ad2bfa2cf43548cab20d5078e5b188e30e26078c5b188c19182181ca7141e38e261be4056945d215a14f4268869105f6550c0f1471396c61c4c4ff49ab94f2176453d47138df62d8c5d8822513561c4c87793752cd22bda5cac0ad1c1a17645c149ab93562e52683cd2f09ba28d25d2cb3d0d52138c5178ba5136133466a684e314593336056935b09c62f4c2ec8bd0996f2a342ec8a8e98c33344b564c3f8d565b4426a8d5c977f34bc26a8d5888a32f4c26a8bbe824f11440934bc796c602b4a3b80af18c229947fd8a6721d228ea090c65b0b7616e41d981210d66418c5cf4bb1ad1a2b4a57bc11d0df618a43038b631b7a2bdc4718c3f28ed142686995c122aa1e8c3ce88372342389409582212f022ec4ad590610a122f1a23ec4b5253611f2655c0ad176a14dc53049d18cd64eba4dec9d113792ece6558bb30a722eea655c5370a6a2eba643cc870a6a31ca651cf5115b5323e17d837a972b313459e8b94982f02ec05c80bd038a0d342bc4b6b96d62b6a5b1c3df02392bde62680ad165a2d8c5d38af7258a305a645caf728ed184e070861298c340fc43187cd1e7a556cb6749d193de26a409589d095ef318457a85fb15ed31862ff860317b9315e39d956319152a560568c43152a2a0418b8a6a988b01540174c3d8bfe359a5d3cc3d165a08845d34c43815a3fea61fcf71064a3a7a61ec0ad14a9305e5f08bd109aa51da5dac0ad14b52d1eb448b470bfe34a25d3c0ad14752e56056947720d619d45354b6b89aa2b125b1c0ad14b92cb60568a669647538c30f86f90c6242c415294ad2292072a342c6af0d563112228c6050bfa2daa093cd0716c62ed208ec11d0d222cb4228869103fa2c8c502812d024e4d943428a970a6e2a72093c685015a114459181fd140a049c236811d172a11b45d48ba716f2166c1558caa974b0aa484c846f2d5d2e563fa96af21561984aa9953a8d0b04743488685165b0c4c596468588a21a443428b2316e34d94096468588a204743488685025a527466685dd015a29925b1cb3b18c2212460b4a6595ca29945268a7b10922a3a342c5dd0bbe04740568b631dbe2f6c6b08c3d0d0a17fc35592710a5e21b46a04b2d8bae06c2228c45106261a442eb8b23823a06c2342c5dd0bbe04745b18d61187e212462b45d7a82604b2228c11d2c2e114426e8d1088a304742eb84512c2e4f4c0888d108baf0474b0b81b1015a1a442ee84d9149a2b9453d8a6510922a3ca4e812c8a1f2a8c2ff8a4088a302b452c411d9d3a0472093c127164617f459641278bfe1814651411d824e02b4348811c872f50549e94127996e049c1cb9695299e02b41a28dd306261e121cbce9d072e5a542e085df1cea3b645698ba509be11421cbd4cf024f3a741cb850f2d96049a287c4d116e1049e09385df015a143c62185df0b82323a287c9c909ca2e521cbc127196e02b40fe8e570d0a1bb430b850f0bae0f8c1cb82e29caf3b7c2ef8e75188640fc8598e56824f049c26882c91dbf137c27285df1449049e76f86750d3221643d981269b33)))) (q (q (ReplayFast.packedGroup 6 0x3484657858519cd106600486750d2a2164867850529e6006434882fd1582002433a869510b2433c43187cd229e0c4c3cd878915da2b5c56f84191565141654880198032262c28280190e1217fc51d470980121c2452a8b1114b91c26004870914ae1aac00494730d3621643d990cf10b628ec52a82ab22aa476c6609781021e07ac535814f27fa4f2452d8a65217a14dca6f8a5f14c211bcb82470994c61ad451d45058a0a002418980190d220bf410595f506ae1c2438985fd0a0e58945d745078626141a389c6910032141400482fd04160c4cafa8357172a1c261898bb30a0f53d42eb450580321a4417e80090d36216441c88290d56298c2fd85992d4e4d2c0f5839d0fba1f2c52d93450a6e1f8452c8a6114ba13d45cb41b3932a22344c9410380ee4dcc9a69662803319d4004869510b2433c389801903661a4400482fd041619d434a88590f66433c0818505109253cc52293f114e5141608180090cea1a5442c90cf0e11040e348801900120bf40d9820b16e24f2437c94e30e725dfc73c864b0206039c3f3420b8cd63aeca1241b38012141400c869105fa082c283869105fa00240d94507a79219ac00485bb1d7616fc29686610caa16842cf83c52bda355c08185ff0d99082e00c857b041511d608b8115220d082e00c93c908ea082c00486750d2a216486788570d5629942cd867b19424bfa105c01903061a442eb86c3025a4f2428384750d221a1c00486750d2a215c3d48859219e1aac17e8a650b360aa497f8ba5021e38dc402820b109326344248988900b046c25f95ef0595082e5bf81af2a06439c1054507801219d434a8859219e141c389c1eb2a75141e00486750d2a216486785070e132a1ca79898e8a0f11d400c8691030604b4283857ba7fa463408b81151e06441a283c0090d561c4ca398dc92b4914160f5919688eb1a4400c83132bea002417e847506260bf42eb94131daa0d141ef94512efa03ec83f44758626175c20fd3c9046a040c77b821686af0c4c2eb81831daa0f0477b81f513f9040e2d483e7204e16fc7e98fe91c6e3c540819020836713f48134019836600645c480090cea1a5443187cd10ae410442c87b3219e54ec1ab841f0df211d44028b230e1234b223ac6750d562ce48358cf90dcd107eadc847513f6141c6104357aa7607ac3558313229e54b41ab92710bfa560ca798a088367122400c8b89001219d434a88630f9a215c3d48859219e1aaca9d92ff021e01048d7841f0f36453c0d992710bfa54a45048d05064243120d9d589233615eca7f87a10366289200cc009171219d434a885910524f2c9a588390bf6215c3d487b3219e1aac835953d0a0a00625d2d0cf055259925cac6ab28e52e260048a8d0cea1a5442c8829171220e42fd859927964d2c0f5839d0f962e525cbd2051d6650925cad34b073a19d45ca946b150e22345424b95950a4d145414b89951a55dc9e5487589823b3c2a6912d10e92c4608893148f131e142748eb28e2717fc2fe8b108e1353cc51945058bf640fc42b86ab0cea0aa4252906a883f002433a869510c61f3442c87b3219e1414355867525fe043c8d784750a0e107cb008b0488eb26c49f889dc883f141c61a841f218a11d4706450790920c5c8628b588a0b002438944758dda3a6a00cc04520de1664355867505524bfc0f69119059a0e2407b80190e121e2423a85050a0e17c4830956704e248723b7c56722e107c63b781f0970b0b746594b8383d60e743e54b638a6e1b725a0d007161118de26a8636965b0c4c8864b0f861e41f20d8c1b120d903860708f7695ef19445c24ae9819e327a054c0ab015106ee06f81ba95cb00ac6dc4a958dde3312502c59f19a527fe03e8f3e823f11ec08f49f38d7e14024e5c01d0d7e1acc02380492225144e2978512935f1aac8474417888e105a4d5c3111b9d0a4e29a8292814f0134053415981b6056221bc3a1086d253e18793e8921b09ec4f940a98152361a471c0dd2819003e0c5800e8377062c0dd48c19e0628123e5d11b2dba517a389c69b10b2433c41486ab0b3244949a5470d8e1a137426c89e28e1b279c2728c508d9b002448e8cdf28e5179e84f817a8a132514a3944a58b3249dc246870c88fb357429a8d3288cf34b429a8d52888b2ef429a8bd0883f30d42978c2a86b330742978c1e869759a468e43058dde3bca12acee92889089627a8eaa82bb05942c6404f8172013a08ecf310a1102be7c3813f1e19002600480af0f360474004825516c619b405780ad0d22238ca6782f7068a2a54752815c83070f042df4009801202bc08e94f516c6335447180ad299e0d1454a869105ee3a94751815da84a27fa004c0af046a04741f380ad0d2207f4a6782f716c608943358ed51dee00ac10b8db920c6002406480c7088a360c1a58071284a05740c181eb23fe0c146218b6b17110c16806900b1eaa10b406a8f8b08cd060e05680c9018e0d2c2d485bf03860e7405695fd0d3221643fc818318865c04486418387ce403c8068fdd1f9a10140818f0c82bb002422d862c801302bc112800901e30c4ca094009815a02bc5b18225023a07f476a802b1b72418c77b821701e21a44a6782f7062643bc6b2834506b20a6488086270386060c0ae8305083e07ac8ff817d033e00246218b888013403480590111f5200247aa441f823a) (q (ReplayFast.packedGroup 6 0x587c1658df70ff227f41ce84910b092e5e00c8b958d6627424eccc1d022227625c4cb79062200625c1c1830bad2dfe0ba894e96f319ac907917e96e303ac1304b418df25dba4fec9fd2c3e507459a85fd16a92ce671c8a86806f0f341dc8715217e00da302c6710d52411c8fa88590c0a55e43008a4285972d0480382ca8c0b292c3028aae8edf360c3b791012b092cde524853514892c8e0418b22806f021c01b4b33a20e3e6a591cf432bcd00de0fe8083006d120e344970f09060bc2588cc1b081a30c201bc0372bcd2aae01280270b4d299e21f8eed0b2529961a089d29447288c2068a0e94b742940654a5783ba3b1a51cc5370a6a2cca516c22114534ae499289ae942f138ca0d4a1194225a0a509ca7314ee2e74538445188a251ca19dc6f106764b6a228c45123e9276e26e89da942314bc29b8aaa93fb587c30285ff283a33c24fdcea10b7a021488349f18d5e1aac62549ef9c560e442d349ed8c9607fc37144c7833a1b92241c483098e46fc37249eb8ac637c24f3c26f04da3fb24f1c67314591146339867508a1278629a8c3493af14e460f49d5aa4e588a446c5392ae504fe09f8147027a3bf209fcf05027e3e02415c82b111a3be24e7d725189d273640791cb254620b499e49c7804200b40448f9b084527164e28d2b07420e9468149c587460e9467448ef91de088448d40af815e403a4e1c6a9187d27060a38fba937f3c547dd813b1f1d132626482ec937b3db47c349b99a3a0e8467b49b387460e9467042e189d208041c582e08fcf1acc038976d0fcd17b625e8c068aab40c42f68ffe8aa315542a890a890573adc0a0813b1ec506ce4cd81b3134112064158481005d26964d289a109be26624d2c4e509c22b62446cf071dfd1a8e37b86a290eb3f9409f8f849087210c77880cf1ead0dfe8fb924906fd212602b83d4900b034489d47e78886108a2f6c5ed20651f867f993ca837b035c0de47af8192467a3c4d6f505d916b6407882d074a16b432092a28aa7154c6dd474d8d664ef238ad10719d915361e68117235105768d78c370a9a0572389c82910724d2cb2085f0808311e4020838d0a551c363398671177d1c26422911b04f251d2382c6892d311b5e35787f482b311240ac45858b0a1b5a18fc69710b2216c414831e8b0b16542de4505a6e63c2224ac59924ee2e0c9e54493892a347220fc53723e91066481874c87133b542eb434b869659a42988d36860b41bc2f8906104e21c1217cc6592ebe419437142cb8bfa2bf20f6d2d7128903de29c8b36814b14dc607404188f240eca1a40198032010405289cd09ca13742718ba917822f54735820107be2edcbdc839d17c654845ee40a58082006426880090cea03dc4f7869710ae218c82087cd05f2285c26a8a29014a28e49988dd1035e14f42c640a58012154c7488315218e06bc2c640418032002402080a503da0b2c4e489c309b226fc08e84d12f4a273c18294c70d2217fc2fe89a50a0e2702182c5310a7227144e08c370a9a44a40b3858c85970294020801903da270c26c89bf023a0024bd28493139d07b602080a50d560064268800903da2fdc4e085fd09a22fdc4e0847723265ee4256810f137e0ee49ea84df0a66271c43a89c483db0104052801909a200244e48477232607b425640a580321374052804114b90296004801909a2010427284e3014a0b2cbdc919326ca2eb408794d716f10b2ebdc8ba2814b006426880090082139427180a52326043c100839d26ca18e45f094d71701082e8dc91ed03db043c1ce8638814b2f445d185fb07be51acb668bd2808303dc17c80410cea006400480a50d2e216442b87b3208207b410593f11319082eb7197a5137253ac30483df136507b633a80090d2e21643d98691135a4fc4a4b40a581ee0be400c870d014a5e944f880410012411c42c87b3137903de17c80f70032137427180090596307c33a869710ae1ea442c90cf060903de00c84dd05f22a1a052c9e709aa27aa020c0090032029420c820b083e19d434b88630f9a215c3d488590f66433c18982a92a764bfc8a782cd03d6010407b866b0ef254b44eb89d513c212542fe94c681ef1aac5098a09092a17f436e404180821a5c42c88390d561664837927703da213c07b83891c32387220fc6750d2e218c3e68859219e1aac34892ff229e081c2fe86dd092a14dc50844198cea0024052869710ae1ea442c90cf00320be4165830509c6137460f42cb8cea1a5c42b87a9055e0c5c165813d218d0c1626e84d125fe04e40a1919b254e0c1461342f98032082e00486750d2e216486784d12b2e464a052c69105f20064004820b0832279c38684d513d65e941a280a51d463a94a1244198d220be433a84190cda1e6ca128345014a3a9220cc9eb09be278cbdc946b2b3627b2105c6750032002426e84e30552082c3868c6b17da5e9463993ed0d2e0c9409c87148417006427184e50d2210641058313083e175a20cc01909ca1a443ba8419083f1ebc336879b284a5bcc1a286b32c8601c220cc01909c619d4268800917e20aac87d919284175ee462a40198032299c00c899f0416141400486750d2a218c3e688590f66433c00c953b149e349453e4357868a3a92105c505001219d434a88630f9a21844118859219e0064348914f2a7653cc0f5841905fa240c105841f06ae) (ReplayFast.packedGroup 6 0x1bec85140ef81de078c08e81c526321bec10387af06ce041c317411d8d22276c4d6811d055e36a2103c6fb037e4c6434889b32152484c57d81e32bfa1a5442c87130c0e56020f1cbe70d6a26d45a48b8b1611003657d86fb0d22109c82c800c834f194ca55400d86220bec1be838303fe1ebc9048f370356068c0d394f723ba3914b298b7b00521b1c1bf8e331d063ad470b8df91b163aa4736826d01ae0032077d2ef03922bec188919d295a134429e80ef03c61a6c42c8829219e16bc10393cb23b62c22103d67d147a483451d41e393f6155c0f1820681df027cb2f80ef2925285e01694ae93b7285c4ed8c1e9667455440b94d0964738bc72d4afb8b52533c556c1f9009d29ae146873887330eeca3084f5260a3e842c9839902e210f220fc41f0d2d0c16204830494ab18041d3831f863e18d431992c694a74f54319863f27d9284e2d48b3293f71bbc94b49d58b5227520aec4e902b90be60f282f88827450420949e38df2516a4d5c6b115f507a62d281e888f711ec88849458d66424c6a480710d6211648e389a68d271ab434949258d563222452c6fd17f9224e8eb973c882f0e1c20b46378c3a26aa209c27d221d029e1d880a683671a1ca70404f83660c444498339164a3854027965f037e1062027c01b036600244498b2528b2232c19c84130c96013c2118637114a36244d548a5923a2cf44a288a503de249231bc91d00362cf431b95bd28e647d427189e2809f0c4402789ab25ae4b92496d0d92925244617d8382824f1a4409348938d2206cc98c81268c6f56e45ac8cf71a6e353c7e58fc288a354c4a7044138366366c977831103c65172163c2a905562952103d0a9264506ce004801b0366104c1038451156e0b1c6268adb15da14dc9ea94732102043c302c4d122b51146682892d2b120b1c2284207882606cc10381b308262db400d8d05125a354c69682c72279107e93b885910ae0e74a58441391261812103cab7158a18dc56d41b38c0a1bec14f81b32ef60b146a5891100e106ce4fd8605082619c400d8691083e2aa410381b2883f411c42c8a130ce21aa4300841e94271aa455d8aad137314e44dc41b38366284a4fdc6050826006c4fd82c515a628444cd8aaf15be138c2fe947693f71814209801b06e619c43488a79157a06ce5c581b2937318043ee46d38da64ee2488c3150da62192209c29f10320c5420993e091274bbc0e4965f295a37b473894928c0b224c3028911015a1ad452949118c0a224c05689fb2b8e290c00d8911015a571c4dc8a48922302b4ae38a43039202b4ae3904710b220a44888a41268a293a4fdc893015a006c5bc460580362b8c44980ad00362cf44fd801b0c0a02b4823885b0dfa006c55790bd1c8e2b22302c0ad0c09224e0048893003629ac59e8b232b8e1aa45248a4316c628ea535c9fb1645081e34884dd040d224e00d871716f22b145298ae3156e29ac1d3889326024ec25bccb3d0d52411c42c86052b8e290c52285390fb91816557860515792cce1d383a3170916d61d385b48c0b14e43024b2394a62bce35a8ae293f72b4c55789b98a6e1812306c4df0c1926ce1888c8e9127294ca9e8ae28e1b5aa443946cd936626e22a6d79d26f914260f78a4c85970c44bb7423186261d3201bc66b0d664b5c23c91ed1af62df200dd3c9006e006c4818ed50b7608c4165866b0d221954579401b806e5ee42df82cb003600dc11886910dda16ec1e28509217e18c2284c6890cd62bcc883401b803600dc1e2839d001216ec71386630caa142466f870d0d9914263358ae50bde2cca01bcccf006e1ac4376977b1c4e0c4c28080991df500de1658ccf0d12006c0048b790a9a247401b85bd290611d408781ed12924f5201bc2cb199e2de400d86b1006e13444498b22806f1a4411882ff079a0ee4667801b0596002428490dd0d121ac43358477006e096e097825a8a132524284454d95ca4b5c2a6910713f62fbc1dc90dc96f3006c0048b790b7e1a4450c839d0d992de65038cce8d9b1a6c62386cc8037006cbd28b7880372de49b282cb16f2154c00d8efa8a9f4bd42a790f296f31a446ea812c95e704bc17f8b8893871abc3558c228e1b1c346fb89c323e908c69e482312f722bca23ac66108ea12ca579d4cf062208c41658af321c20d841b392d9062226ec2df8e2716f24a6c99980fb03012bce8708af305952e5e0d08d1e95e71a3c18886fb0b7626ec2df8e2715e63394331929b06e20bc40c0812f2e0d2e26330865b1d592bce37d85bb1c4e3394084423185961a4411884d1199e1ac45798a19112656745c1d193022a1c52591c477077235d438ac3cd07721c52118c69106222e0c118829f0596333c11883112792389c1518b230b7e0dc494d909d03012dfe00e811722252c8e19c94591fee04242dd4509a5ae4cac28441e9856207a2248c3e1005d08c634884910d222bcc188823104c237b4335807709fa1bec71388ff16fd08c657982cb0d2213f437d8e27025a08c419c92d11c2601940cf8b231cb92de666c85ba95e70c445bc49fd86721a24288458585f62dea165c69105960064248c311170511469ea95bf28e50b2e00c94cf059619ac00c86fb06225dbc5e693c917122ecc0048af308a10b2e00c94cf00320b2c188869117050b2e9e48b971712337c48e867500121a5c22893d910b2))) (q (ReplayFast.packedGroup 6 0x50aca6980892dce07ccb3f842083e707d40f9802e85c70bd434182fe854f16ec9b394d32a6e16841528523046e07fca15812d0b7e0f1480142a5adde0a9436182a722090a9615286270e990a96a6985b9011218a421086fb019202f422a80410a4e474c2438ed105490a9e290851d2e361acc31493bd26ce16e402c82510cd62ebc0fb42378df218a49b384572bc616e210fc9a11e9e2632107ca9314fe0c7457741ffa1221574b21417982f207fc80781431ed61a949a641ff83fe100c9a641ff82f206bc2618e8682f305e434e81ff113e18c20ffc4f302f3432c0bc41e9830205f407e939082f31c9c0d7817911920bd437b806482f306bc0f4974b02f107a60f48135027a3dd20f4cf6102863e4a04dc021013610fcb3f83692b52110c1be81e9084a16a44248409247242c482493c1029e16441ce81ff0c52181c1078ab1189a08dc10f864305721e9c35d856f15ad08de3018a4e843f31342d98dcd104e11f42b791a1190633d461c420f8bf617c441d8837104a49d42be94672cf907feb4a8e3c83d3008489c85a910921be41ad8fc483bf002406cc37f0d1a01d2053c05900a6140203ac1e90b52036418981df00ea013c37d829f00b24934bbd87270ef901d606c80a70d220bfc0ff83130cda50945a0865d16f6158446d807483ff07a406c879b03be0e7405396a303fe17b48c941ff8d362164414934b10c2208c508831f0c020a146318cfb141a34340da96b883bf029c9fd40d98b5207a459e80a701b207fc2d48ab10d56083c29b85332b7256840ef854f2cf9083e18f860528e507fe35a8a4281b31a440f485a903f2013c17f8fd2814f0364189831102e6029c34882ff0b5207e47e98fbb2aee277c0da82012b71029e34880d906220bfc2d4831303f205cc35f837f0cda12a42558d7b014e3f4c8138f151382277a06cc115022e07a41bf866d0b521a4410784a903fe0bfc06c82e31af607ec5ab837f0b823f4c10f8af70aad087e816901d089e3fe4a2181d30d6a1e2a06cc6910b520dfc0f4820f095207fc17f866d022e0e74087861b1d7635ec740947503f6029c7e98ff9200a3c5411b81d301b218e43ca40a7822e01bc03a80b7014d07fe08a81170cda0a9c30d861903fd083e75581e906fe16a4348821f054e0bfc19380270182030cafa92d9041e161c9ab43278b52129c1bf821f0d2207a415382ff022e0b8c08a866d1af61242171c3df18050a9e027949303f1087e336837f022e045425381e90b521a4430d861903fe0bfc30b86190c3616a41f0820f894e083cafa84f518b5083e08a81170cda2fa486e802f043e083cba0972f2aad07fe02792bf03f2047450b83c92e82025440941e98cda07a4359847910da4b5c884801903fe0f8410f41ff83d24b5c436801908f244242d18be902c22de20f4c1e90cc2165497c82e317d21344259839d03fe2cb40f585b10d3507fe26881ff0c064eea0ffc4d127ee4d2c52741e988ee44240ff92f908ee44242d4837f03d20c9c268866d0cce087c153811f021e4fac34d41ff8d7a1df484b863083d319b46bd909300e25c440ff81f903d12f06004948c977f4e2c3144bbb978614d45eb480f8bf64204a8d880f073a07ac41b87ca976f0ef409649258a6624925dac1eb16052ec60048696975f132c26281dc8e5b111c214872c965f00e4033979501ae3eda09fc13f165d06660c0819902fd2eb63938b7100ed2c6e58d953696332c64b2b8b58975302b443248ef91de26025d3c06f1f0643d41744ba5a23a487c12e4ba3a53a097223ac3c507662e8c9994441878211d42dc425784ae110212dc66b0cc2196c2cf825a8e4342ec390425b8d1e437412d802e974704bc4e68dab04292e763599506833306641ad49cd8d1e27325c4c4090a7a30a25bfc6690d621bac82d4b7da6da032a5bcc2b329692db61e0930490a7214c3ff93ef09ae58849d14513873a144a3b8c5b90b7601643b843cba25e594a1dbc3b7079643725b1cd310a6a356a5a4cad90a6a2b0a215d3b72e220e74204842a968b2d1455d8531158d2d16297916695f72a1c29a8a8a8afb07bc59b4571863a29ba2b7c57d0ae215bc7d8457d9f6615f47ea4ab183de293a51cc993074e26524efc1ef13112736159901a9367158c96843bb89d60f0c1dd49ad822e41c425943c3822e0f0c25949119abe14d469a42c386220cdc16148dd8d5e1aac4ef463b98e214d464246259dda0972310c9cd0c7618f498d85b281ef28e407b8b4486c731d41b1458598de14d4641456181322dfa2abcc3324660ba21dfc0c5018e18921ddcab12d6d0e0e189924d10890dfe006801886fb026ca4f436981360efa1b1cc690a5e31aa006c00900190c9e23d9716840f158492840efaa12438a006c00d15f60c4407781c50df63d1482c9109040e0eec0398b7b06c60dc403895252ed9081e2598171088503be077800d15f61a447358311040e237437d8c171e8a09b60398584840f045cb4040ef9356003600686f1062203bc0df81c525ca069c8b58e5c81df003437883110d2203bc48841e38ac218849aa40ef801a03bc1518d8322d103be00686f106221a44ad8400d95f60c44006809f01de078c1b48367118e4cd4422905b208a07641938eda83c7003434882fb03c1047650b8d3881df2bec006809f2e860a7cb2f904526690036077800c820f) (q (ReplayFast.packedGroup 6 0x477c0f7953d0f461d2c41b82431d2a50ca0e0c1290216026c0b080a502b6321c14b8685025642eca9e415b843604a4085809b014a4fc43da90ab0382476a094c16115f602940858129168a086c651815b1ade54d4664412982c22beca09809b02160abc052821b2d2a3324110859b0f8a3a54094409b813618e214bc1610b09026e14b8b45194617bc17586f30a1a029411a816101360edc58d409b814a05840e0809b05861a146b7837c81370bacb76940f22be058417580a5046a14343798e79012e026c86a843f083a1ccc1ea42eb85d602b45a442eb8a1a029411a830d060e0baa186c30902590c1e18380a5061a1a941558da916c50c3635a80a4860f0584052868506fa1b3c18e94d70ada124c66042eb814a244435a8466852f0a5c5a280ad05d62d2214bc29716922d14175d6952c8a281a14bcb45052e33242ae9356852f19cc34b88590f66433c0528b4502c22bec08591db09520c542ae870482c3058414b8b450d6602944e885eb03c703dc0064161852e2d1418880a5046a058405682eb0df65dbc0fc8e650383029411a857d2b7214d455e41618df60a5c0068161168a1acc18893bd088a119caa3834a82c307045a280a5052e1ae4a4e86f10676078c0048161263200341be8445058619d41578221298a1bc40f1833b0f6620e4183830d0ac6053c52d4161862226cc96892e501960714852809702c214844379707087907065a28359293a11fc14b8009168a029435c81c1001a0df4222845d05860abc34b822110b21ecc41c830d029e14ac20485f70b36353429a8d2683830a5c00494590216332430381c086b32d1414b80090d662744052810b19920d640e0860915e5070605286b90ce61a5c42c883903820d6605286b92aba0b0a1a5c0a506fa0c9414b8ed710f60b0c3d9812a85d72e545a24297968a1acc4e882970d9e2d14165c6b30c8d0b0e6a785351a510a5e05281ef06222d1435992e30df65dbc05282350d4a2d8c11082c30c565d5c14b42c3814a08d43528b630442192c14bc1f91c91086e56b85351581042e53b853514e503de05686b4814b2d1407b8b37014a0d64085945905960a5c1b1410b81ee0d640528b370bde042c360821b052e0a761b19492852f027c188829d06e231f472d815f2e22106cb58421b813e0c44161821b26ea4d0210dd14706f5042e152835881ef086c1ac80a5166e186407b810b001a0d2a10dc0a5166e0d6410d908b0de24b3c3278649040e27ac9a08c0884370d640528b370c3203dc10d8467001a244210dcb3701ee0d64175800d177619e435283250436053c42687b91102529c368421b81ee2eec0528b37013e0d641888c7d161e05fc087910504360a5c99a8845043a07ac35287212ecd086e10d971085d70d640528b370c3203dc3678445001219c41b9869510b21ecc175837d93c23082175c6b306220c9443b853d2ece213410e814f266a31f4293864f06dd0b2e18892e513f903de07b83590dee19a418882ea81ef0d6414f940e814b0d6407b8cdf0d6621ac67f82cb015a1adc42c90cf014a0df48ed42cb801a2ecc2f5801b03d60b2a1acc3590a191ade67f86970d3619cc5b2864387be28622d8c17f043a41ea1acc3590c862cdc2d8863a8c870d6459b8643013e094c35b831326121c440f58845168a10fc20d84c122011c4635c95c28c87094c35b86850d9e190c61a825306e61816155869b262a532430288628c8714d466a86428d9f34ac29a8d508d6f002431d8cff0b630c4c35285b119aa2442352cc250a6a30ea346ce1501951976a66812c85b70b0400c415b85560c7435b86b90cee18242cd928305b621ec3d9884f19ea11bc0ad464384a60c4c34284670b62308231cca5d0a6a2982052c0a513ae304a052c53501490d8e422887f26690d6633486f30c720bac43586b306c630141ac436390d61ac43598d1b06c60c742f88cde85d75dbc175463986262cda313c6b91c1e1b3a1dbc6830cd21acc99c859d076e58ba19ec33d2ee5141e86e8d7e84a719ac04f82530a0e416c32d8daf0b71141e35e84258626477c28342538c32027c189866b0a0e477c27796ed118e2814038842504a65bea30dd4fb21c9186630c829f26691866ba681e68c2f368482f86bb035e0a343d3920b291e2112302c1eb0f9a449a2fac6af0d761ee458181eb20be3904146821d1f8d17c62f8810f22aa1e7486791a10f8e32c472045f1813e0c4c905817f035e3c9a2d8c31d013e16c43e390cf0f664554a7394d08b63506490881af051a31f4422814f1c95168e33c832518150be637d92331c2a0be459292d1173227b417881a903b2597c7768d9c879307241888d9d02a60f221e5d45302a6168c1e581fa87b3044482583d88b472c8c0fc456f97360dfc7064561806a3a222abc5211695153ead68ae08a4730f45b444f5804213d401685230d66470484988f48a471af48fb8f4d042513d6358937300e602f487e87e68953480c38844a78d7640e48fa4487a9ba455223ec2a9064259821b4c5350222135c40f90cf0ff20da21bec1eb009d0da615d8645093909c62ff82210bea4552094c5ff1651037618e85d91e1e536c35a886527c21c4406e818b04e204a2193c0ad2b8d0b2e0049196854f0024a6341ffa9a6418ca6981ff07ae18b20ffc66b03fe0a9637d82ca83ff0a9c152823703fe) (ReplayFast.packedGroup 6 0x5a7c71d426b81463f9c0c58fe30aee06bc066826b037206ec1a88fdb01d63c2438e95df068d09ae0518fe71fc60abc38640e59fc6028c7f3844900d202e407380e51fb63ed42bb818b02b606f47ee835103761d8c4088544837b041416f813282b73f8c0518fe701ca3ed42bb80e3019a3e1438e85e10ece46c4135410b880a4d32059c0690cb2199405d8e6d046a08e416140a39fc6028c7ef80b302163c24bca87190e3e458c3b484bd099a3f947c2815b1be63f747ce979903263da40de81651f6906f62bf8758821702cc0518fdf1fc6033407180e91e8e3ed425e84cd1fca3e142bf837d0e561da42f040b3816603a47da84bd099a3f9409e8f8481673c24058c4bd0675028e08580b3016212f42668fe51f0a028c173834b1e1221d40de434b9fba0e2c15780eb01d210041bc90eb1772103a0dec0690cb2199415780cd017a02e405d80b71cda3c240de8fb51dda49f47a38fdb0066382c9ce80f9046a08e47ce82c391263f620decf091fc615fc0de826b9e120abc6f040a39fc6042c2668f85097a3f942258feb1fd20abc066834b1e1221d4135815b1f6a1d448b6857f10061d9c27393db015a028a085c10b097a3f92085c10b00d213441a58f090586051c43a81451f6a0b7c3ab8f68869701a41578fe3016e03ac074804d1fb63ed42bf838b0802437487590fd0b821b2436f86131fd50b0e0858f0906c63f8c1358fb502b61d443f9943a82b709ac7da818700d20abc7f180cd1c4221546f982c1000a3e7491b834f02b509ae03482af017a02e405d8eed1e8e37f438c916304d63e146f98f9d245207142ae94f884d701a416f81051d09042e05e80bb016e3f740858f4704d63ed4074927d1fb609a4161819306c50b0e784803300f60abc0668ef084d73f740d7826b1e1203ac1bc82c31c6e3f92161c26b1e1203ac7ed835104d206240858f471fc615fc1bd807b111e2012135c18902163d1c1578fe3006612f47f2857f0483080c0dec71f0ed21d62085c2af1fc6033407180e701ca3c247ed8fb506a2062425e8fe502b6000c085415b8afe051c305820280d33f8c034815b1e8e06f47ef82411cda39bc22584471fd63f8426284cb08724dba120c15b1e8e09047f2834b1e1203947da81471fc615fc744800502b63d1c0728fb506963c241208fe500d20abc06684cd1f0a061c705410b80b6238c08541bd84823f941a58f0902b63d1c0728fb5028e3f8c2bf80e71fb601a41578b2f0e3e1c8c3b487f301c23fac16180b1037a0d3c1a88fdd0dbe50fcb6c415b861a02dc05e8069017609ac7da927d1fb60d2c78482af076e056c6e143b780d20d2c78482410677133443a430d80d23f8c213830c84d70d2c784803304823f9403482af1fc615fc10181470e361c7c8c887691a463e741db8fdf0676109c216826a876f0d2c78482411fca00cc15782030e3646441bece3b1fc50d2e0718f471fc60d2c7ef843504823f940748fb50afe01a415780cd1c761cac39787690fe611940588e3106f704f41b1c4cd1f090d2e07580691cda39bc1c5840121d613142e7862c86770334047430d885a3f8421a97151fbd0a267ce826b9bc63f82120c4bd00d33f8c05e80b901763f9c22480690aee3ed40748eed1e123d1c12082af1fc6033492b8dfa848301a405c80bb017a3f8c7f385771f6a3bb47a38427085a547c7f0415b846a090411c830d1f810406080833b1fc104060748f0900663f8c22482af271a3f8c05e8427086a578c7ef40699fc63f9c224806902b63f841c981011e8e038c0738f091fb609ac1618feb0fda0f5c8d8843905123f7a080cfe71fc61124080872f0fe60b0a080cfe700d2056c7f08393016e0d2c78480eb01d23f6c7da826b04ca3fac7ec83d7084e424c9fc93ff1f823da408081d918890d2e7f18449055e0b0c3f68307a36237ea0adcfe308920abc18387ed0fd646c48c8815b1fb6039c07680eb1e8e3ed478480331bfa080c1a5415b855e3f8c7368e6f04d209ac1328fdd1fd63f641b18f47085a4fe47e081d91c763f7c02c8dfb1e1203a41bd815b1f690dee05e80b70716100401783e521121724b7e43639fb23f8c0718f091fd21e047e0824f21350c1e1578fe3019a11942168f4701ce4c2c7ed40699fc63f9c22480691e8e038c07282c31e123ed47f182af019a0c1c1acc14706971c741a3c4c31fc90c1e02d87ed0fd246c4007800300cd0b0e1578fe3019a11aa034cfe31fce112415780cd00f601a47c2805d032a0b0a034cfe31fce112415780cd017a02ec05b83071f6a03a43818f091fb600cc365806886773c240198fe308920abc216938c861b41cc7ec43079fce062c03d8fe308920abc0668307058708241a387e909fe1194213842d05850c1e0d782af00b63c2418384030b1a22da183c93b09861632157cfe3055e3f94175c3f51fd10abe1f38fe3017a39b47378fe907f20fac7848fdf01d6038c074838b097a3f6c7a38fb507ca130c25c8fe70aee062c7c2805d05d609ac7f582af0b9d0bae7f1844900f603349f98347084e10b427f82c3a12a3f82157c26515ee3f6214bc3f31fd1086e1fd8fe88383370c9fc823504723f040b0d0771fb1056e9ff8f6882533ed4784871d028244b47b4410b8fd250ea052cde71bca1b1a04dc15b03821ac4094809b02160b040b08019014a0a5c31d86850442))))) (q (q (q (ReplayFast.packedGroup 6 0x1b69128f08809700142b5804b1fbe01b4784808d1f6a028c7ce80fd1fc602cc1fb90831fc902ce067800f1bfa02cc38f8db11fcd02c67ec8ae91fb5028e046808b000a053c0be86c30b2612f42c8408d80da3c24019804b1fbe015c002800f02ca3e740468f85186e3f8c1c580910092109c21690631fc102467f18f0907ee0d1a046c0f9031a003c6ca8fe31e1200cc067800f0e4a1c64931808f1bfa3f8421383f7071a485c7f2406d80963f7c00080570119012e00080a3001e3a3c7f140499bfa033c7464005809602c47ef8057019a02447c280e51fc602c47ef80fb02163f942bf8fb5000a0f9c007844b08be01a47f58fdb08023c24036871b2322070402440fb82163fa442e800915b1033607d8118800b00147f3819f01623f7c7f180e5001e000420084591fd23c240fe80db0196098c06640b381be003c0198dfd0e361c7c8c88769011e498c69184270511001602580051f0a03ec05897071fbd00167f1810b1fca03941f3800f032a0474784810122c602cc8d68fb5000a0d0a08ec0b11fbe1004072410187ce0402059c00f0165040606d84490ae6448a058c10b1fca00040588fe702023ed48b783811e1104060808fe2816304747da8d8f023a3ed42668f851fc6003c78480b12f2902ce8b180b2823b0d8c0c38fe302163f940078e310eca464471d8f4702d63afc7ce410b9fc6000408580a3001e04747ef97950e3e1da47da80df1d1e3d1c0b58f9d030a06e42bb8129897a3f9a08ec3ff01c9042e7f180e502020ffc7ef41018202363c7844101801e05c408040e5a7560392080ce8f1e8d0396072804b09f903967f2804b10ba2862058c1650e3238d47ce405f9c623f8a025c00f1fc6017c7f280b1020227e47f1810b1e12017c7f280b101ca3e14080800f0afe3ed40b28f9d1be6421438f804a821702c400092e0820300041f483f71fbe3c2402b807281cb017c7f28fe305d6017c7f28fe30162003c2668fe70ae627e2059cdf30165033689a80b382ca3e72058c05f10ba39aca3583c11fd23f947f1800f07be02c4a8f8fe1085a3d1c0b88fb50afe289451385d9145502c65048a0f0bb2282a02fc4eb00bd028e8b78f0880bf3f8c02f84ed0145017e7f184ab1fbe017c244800f000227e49708f0900725e5438c871b22c61f4c1d583af002a16a416e84bd1406130c7f38541235a3e1202fc00107da017c78440a389563f7c268810f001e10c421a84331e8e4dcc78483ed29322802025cdfd009305c47a3403da26a3e12007cfe3007a1c9c01e800f1f6a01240b88f6880930404784403d9cda39bc01e8fdf00963e1402480c701463c2443a81371ed212ac1c583ff109242241f2859d2dfa420a051c03d1fbe0004912404980963e1401e8fdf001e3ed40248fe510ea04e47848f690802421a024c03d1fbe01240258f85001e3ed47368e6f1c6e3c2409b8f69014616241ad40a38092003c7da83771cda39bc82b409183fa3fa2025c00f1f6a066c01e8fdf0002012c099912d003a3da42618fe5028a3c24046c40100e5012e024800f1f6a39b42098fe903fa00f47ef804b1ed20e2c26185071fca01340a28f08809700f47ef8049001e3ed47368fe903fa0e2c02b84130a0d012601e8fdf1e8e00049128f090066012c024406fa57e0472025c1bd1e8e000401e8fdf244a3c240198fdb01aa04dc7b480571fd20fe498b871b23220c04574808d1f823f6411a924080933c247f2815901623f9a01fc0d51b22023a01ec001007a0f9c1f680771e1100f67a38435073a003c7da8e6d007a0124209803e8093003c7da8069086a03546c88e3a807f3f74042808701123e747ec843d0606241201ec03d1e123f6c7a38307086a1ca43f6823b27f2384411a82391f8205847f5403d9e8e01bc02580491f823da47f485ab007a10d401f80910faa100c1d784971fc902463948e3a80d3112c2248feb23b23f9a007c001001e3c240488f85026a01a2037c00100dd024e21a86a68123130c0078f0900023f940a18069a2de3da2030c7271e8d00f60008076801f06bc0308358800300047a380e71fb6028c7f380911f6a3f8c2bb8449055e003c3dd876a801f00047a3815b01ce3f6c07180a31fce02447da818b1fc615dc03480cd017206ec0dc83511fba0b7c094400181463f9c0488fb51fc615dc22482af019a01ec18684650fd61fa43f791910ed206ec0478001007a00cc0078fc11e1205447ed828f0125024603480bd017202ec77680ed1e8e3f6c048823504723f640f2822c8123039439480b9017602f47768f4701d23c2401980b31fc60334766903501223f7c7f08427270d03960728f69017202ec05e8eed1e8e03a478482af236237f4080c137028a0d1c7c240e581463f9c0b28f9d032201a405c80bb017a3bb47a3807b01d23c2401980ed1fb63f8c0518fe708920abc421826904ca3f748328fd8816713fc7f180a31fce0abc0728f4702163ed40748f09020215cc7f2826b09863e14161974501663e72161c3070eb502ce0768fdb01d23c2415780b302ca219c09b8f6884d7028c7f38fe30ae63f940ca81bd89863e12080c10b1f6a03a40728f47014604047f3410b81ca3d1c7f180a31fce112403482af019a02e40d78577031609ac7ee81bd1f0a0b0c7ef8545102a20748b6876b281206e47b4871d027a042c7f242c3886a) (q (ReplayFast.packedGroup 6 0x36c03387230fe600ecb7f8fe0802b004c1f3804b1e1200ec7f0800f07fe3f8c7ef80db2f2a1c8c3f994048027012c78480131fbe0a5c00a8fe700263f7c0258f09001e00e406790850e3e5e547f1403980263f7c01d8fe10162003c00280131ed23f7c7f28497009600ec7f080151fce0e1c784803500163ed41d587d10fb21f3c39183311bfa03f47ce401580263f7c0258f09000a3da400784bd098a3f94258849707e227d2009cfe31fd200147b4804b1e1200d401d8fe1001e111c06d83f900ce1c8c3f980131f0a1334261846b1fce15cc7f24013801e012c7848fe907f200147b4803501b6019c38c9163236207f41c5800b1f6a0004a038df3032a3e747f3845921d600fc7d5400b80163f8c2bb80df002a3d1c01c8fdf0002011c21380530142004c29e81af00763f840028f6907160334244973304ea06847c287a1006a1412023c00b1fc615dc06f803b1fc211340c5800f08d25aa40dc4039802600547a3800b1fc615dc01d8fe1001e0234282401380163f8c2bb80df00763f8422680051ed2003c1f380131fbe010c1c38429011a119478487ed08061f54aea8fe480270f9c0058fe30aee062c0028f6907fe10047f28f09006a0902005c03b1fc2002c2238fe2801704a47f2800b04363c2400a808f1e8d002e0058feb00da3f740c481291fca3f9c01d8fe1010200147b4800100263c2401a80d7040600e438f8e7f0ed23d4c051857f1fc5004e0028f691fce002c7f5800100da3f74023805f00b639fc7a981a51f3a03d40c481291fca3f8c00a833300263d1a02fcfe700ba0d8a02dc06d1fba04a47f2818900763f8404082090ec6003c02f400b8016018201cc05b0071002e0948fe50016086c0478f08801701b47ee8277031204a47f2803b1fc202040028f6900163c2402d803501ae00e688582028017002c009cfdf08024dca005c06d1fba09dc0c481291fca00ec7f08081000a3da4007849700723c24009800b01223d1c0478093016310a47f1409380763f841c380051ed2010c00783ab0fae1d0c0894091885e3932009c03b1fc202040948fe500da3f740c4827700723c240028f690026023c7a380d1085e5e6c91f401382523f940368fdd0026011e06f8fe2802700ec7f08081031209dc01c8f09070e00147b484970086003c8be923f1f121d043ea91870ec60eac213842f1e8e011c78b8235036e38747ed8013250a06b47ec403980b60fc406b910b007101b60948fe5000a3da40078fe30afe01b42b08f0880db04a47f28fe31fce00547a3808f01be15fc00080831ce23fac0d5803b1fc2116403680cb249e098c13e8fd91fb603843f8841710363f7c307838b0802398a047c3e726e501b601d80011ca606ac927932e80d321c4471879280c300547a3403b80763f8a01fc0c51fc63c2406d805b000200fc7ee81931eb201a44b593f51fb100fe1458ba0807701b47ef800f00761c64bca804b1e1100ee01f91630075012e00a8060807f001400a8f470122011c0258fdf0872100401f404b8122012c7ce808f1fce06440028f6901ea00547a38fe51fc60ccc0494091811e01247f3408f802a3d1c047809f0121024e3ae8fb4812300147b48fe5002a3d1c04784391fbe125c0218fe307d2109c0258f9d01ea003c70e87450fb20ebc2d481f9000a00547a3808f08723f7c7b4804b1f3a03d42138fe3001e3f9470e804307d2125c3a287d9075e3f042d58fe8811f01b47ef851d08aa00147b4804b1f3a03d47f2800f1cda39bc70e873d02c6023c7da842315ca5bbc27f8157031a063c7c28fdd05ca1cd2047c0051ed23f940258f9d01ea06141998fe280db00540728f468097012c7f383931891012e7f180151e8e3f94007857302ce3ed40c580df03721dac3f9806d1fbe012c439406d81be15cc007818b03721dac3f983e910e501267848fe51fc600147b4800f136d00fe1c69403212900ee25e80cf1fcd00567f180d5000a3da401d800f011e3f9401f8fdf07d2125c71d80930e52005491e403f811e3f947f180051ed200ec0248fe1085a111c175803e80930e2c0478fe51fc600147b4803b001e012c0248fe70ae6112401f8e89084e3c2484a804d0802500a024c04b011e3f947f1800100923ed42bf80b300d90126025838b000201b404480051ed200ec0078dfd0092109c84a855709fe02c47ce408f9fc6024406a80051ed200ec0078403097a130c7f38f85019e03cc3a491910e7e38ec04781131fbe109c244804d1c5902467f180051ed200ec0078f091d1e3f7c07d8049085a02447f040fb9fc6003c7848e8f1fbe035402584bd1fc23f9c931872922da033e0028f69001e130c06740e58872547a048c0051ed2003c02584bd09863f9c7c28195280e421438f8dfd1c6e3c22025c3e700020244072804a81230f9c0008fe7012243c407d40918122547a07ec1671e8d02461f384530002109c21c8fe31e8e035422480fd1f0a43c404840fd80f600147b4800f000203cc0ca9133280e098c3a48fab23224ffc7da40fb9e1203941c68453251d039625e821b1fc902c60028f6901ea1c6438d81632322055c0008191031e3f9c7ee845526864a0405840cfabca3e12066c427085a0f440298f468147003c0d4819f1f0a17847da408daf2a1d7c39640398072080a025d0f11e1100160258f47000a05dc7368e6f22fd) (ReplayFast.packedGroup 6 0x1062057c5fd2cb101de05b8c16806726440578a830066040403b8f3501bd01de0578a8300662a7403b80df8ae22a9a03bc0af150601dc080868111621ac437582dd06d22a64adb84ed170502be03b82f3020101de080807715061bdc52c8033062a22c40578aa7216a0356bb98636815f00cc1928a6e80ef2964019831714dd00ce4c8811d153a04040198077153213b423b84af0e1e043c5419661055629ba03bc033023a2a7408081110a6a135c03b8a9b01aa157429e8aa705e62a0c0da934923f501de080962b10020bcc3e690c5150500ce08e8a9d0202296401980772a022a9c0578a99022204a454d80d5a20a037c53740af823a2a7452c82a902021a042768477099e046cba587ad220a044a03bc03302021a0403b8a9909da11dc2578df5099d01de0578a588067296408e8077153200cc08880d50aba380206ac53d154e4f444234077827201dc52c82a9023a2a7408095b709da11dc257810f2cc20e2c8758a8302121a8c16e80d5134d04e603b81ab019215941a6407794b2040403b84ed015e2a62094c7f72c5502be08e8a9d05520444b308a8302021bdc18886692c9a5dbc54d4077823a04040578d47269a01dc0bc84b501d200cc7df40af899a04043348783015e04fc17a837506da1b1a08ed3cd0201044e29f8a9a8203044c0f58101152e2a8c2fe8aa5001211b408e84a6822704045518aa50012044c00c801b05ba2a7c55385990ce203f493b885910ae0e7428594b114dd0476bcf8a9f0a6e023454e4113954a040402781eb14de476c8558a97154600242fe96f1160642f4553853715361e6454e4101823a040454e8113154e023416e4113954a044c1298a9f06fe02b404f867108860e7493b8aa28227040454e8aa51482023454f832706fd04062b58aa5001204a40898773078e2a84339869710b2215c86792a9020229ba089c00905ba2a9c8238859107220a40898a9e82532a940048a83153a11b454c809b09aa51cc0948a9f0d6a29043028a6e8253094c287411d954a002408e8aa7293a0b7208ec6c9023a04b454f411d954a411c42c88391052044e33886b514822a8c085c5fb092904269e481eb279a4ce45c695bb073a134404d8a992c9e2642080d1db296e07ac2ca80cc81fb02b482340fb8c122c4a079c59b1fa1039695281e116f60d7a070c4410259034e23b83ba808707bc2cc85ff055608848ed94a5273e1e8c3ce80430e9620dc8d08da7048617cc2fb8e4101a610bc13b844f031e460a06fc14f1d4d036e44493252c39035e9b98d470885035633686b306b9034617f8788819f14dcb5240cda31a006a059d373210e5d0a058ca23146d028eb1385ba814317fc153408d811a4cfc9e6808d0df25b24096408d811a19ac37c86312472028c05090b104a21b1c3bc96f90161028605186f9014218c42c3866b06ce2294058c23700e1028e37c92390c62094c0e490b08143023433586f90f2e1cc43188629011235241b78e8104a242fa049c963128e244c2998b0281232c44625408d8df202348e8863101da161c33585bb0cb62294a9b886b1cf1023e2cf85bc811b1ce491d94e30e7219ac20987390b7607249e486550cb609fc33586f9121a509c084819f04aa0efa036c68f17f501ae335951680cf28ec0f78a6280c359f4571405f8a9e393a02dc9df133501462a78fd2809711ec5c74049818e02f40619074808f1bb4318403f8c2244c40f588590f6600f6189809f0b62446a01dc291175900e618e8ba8806b0a7c1878339164a4b443448e152cbe067c17c862480672a7426b8a9880631bc482c89eb040e40ac85490d51cb9005e01a800b000a591433583e7058227345bd8001007600f400b80ad07ba00fc01c8f491dea1044019914d005e1c64018805500d637a40038111158500fe01a89cd001600ec00b83dd03e65d4a01cc035000a005c0568001058216a41f380391e1610443bf88350bc500e600b80ad0b520f9c97e40338d1e076c0194017807a00d400082c1000a0f9c78a801700723d6a01ec00516f600d4005803b139a1a3c3358051220e3b4487681f721ba00ce26481dc802f001478a803507be002c01d8001058216a41f381d9248611d47ad9019006637ec91693a70e321c6c802901d229a1f4c1338205002e12ec1d6403b806a0004160800507ce021c04181fd1eb63c5401ccff91c0e37ea01ac3df0016514487b80c103ae11d42dc800b28a243dc06081d7253a096c0288055018a02ec7fb87390c563fc437d81cd03010056043808303fa26044a592bd12d2399c20688ef1ff9004e4dd800fa632150a005c5bb0cc216fc296801b2c8a233c0058a51001e2bbc3768d83247218c4150829507fe088a007c52d003659140c18ac3156a2bac2fe86ab27921b240078ad90ba22682007c6f90025002e296801b2c8a2ad40c18ac30a7216ec57593c915ce1654005800f15dd004e6c994e2801716fc1e296450a5a006c0c18ac315d60ecc00592171d89003e3048ab50bfa5cb44d7400b95b22ad429c85fd0d56214c4d04005800a10042df4005800a0f7c6ff80eb0c621bb4b06400582a218b2000c00500023f9a002c04b002a0122000c00b1f6a00147f1803b1fc210b47a3800f00963c2406d81671f3a3fa40fe84470002067c22c80cb099a098c01e4005801e012c784801307ce00147b480351fc6))) (q (ReplayFast.packedGroup 6 0x75e1ba95b705fd05569b98b7100e5034609782b300521a3c0688ed282535a546c186ed002a38f470d41099c7e0972044c1fd09fa28640aa4015a73207a40f9810903fa020c9cc868917725a4438297b50c0e00544a48313260e4b5412f8bfb03ae07ac331815522ca02242fe897d03ca2602044d2ad129500560849399257a247c10181290112024c5da8014812704a448f81fd003607ac8fa86730125080e09481fd1226246c48b89050ce6430a0fbc1fd0112021c042824d126240720f9c10924564b4c00541eda1720aac53f4109a73204240f4c33905fe005a0f2c6730d2e216442f90cf10663c7415c41098212198c2d0859d27321a24376829519ca26ec5fd4109821216e20ebc4bf2db504260eb9399021216ea0ebc5b7001504261e283b321ba1ac4347866b0b6e1dc433381d7002e0bfc37883390211078617d851083b700341b941cb8e4e363c0f441c1a6024f1a0dec5350a8d06ee256809a81d3421c074828100e506e69408f32836f13d4ba041ada2aa29da0cfc7990395066e3778559098e27ea0cad0d90196440c3714193ac52583a0c8c6eb031f0a6430f862a831b0e941ec418b8d7637343d39778831304442504187a3b629da0c2c4f90de6194cbbd4155a04e0b04042808701123eb47ff81851f2a0b6416b8fef205e3dbc0ea818f030e3de407a82ef02aa36d42aa875b0d9246dcbd385c126f1061e81381851f2a0b4c0438fff05b20b5c4f380851ede020c7ae8023004a3b9c160818724ba11dc9a884ad0b6e3b820c3cfef1fae36149114185810e3ffc0428fad204e0b046bc80f90e92452c0c282d51ce640ba0c2c0851f5a35e43a7911f010e3ffc2088fee82f3360c6c4868c82ef02b434b41638cea216c5d84161a0be2c0c35d828d03d61ee4428825882a31acc8a99750828b17ec5e041439e52006a095c12b1346056479a812b1346050c0ac867d0dd6054435c814513362664297899716fe11e44c6898900b60aac4cf85992b261ed441d80da82570564b42899f02a226540a281590cd2026c37a898d055614c44cb86b320b6016c15c879d234226246b7812b131e0bcc4c5415982a21ae40a2899b134205842688159134619c48988859105220e40b189950a72264c4cf80092b86125402d416382c213444d08159134644c442c8839105219c40a886b9028a266c27580330bbe570c02d899f268a12544c9415982c226840a886b9028a266c35881430cda13ac01985df2b8607ac02d815908f21e644cc85370d0e1c244c941619342054435c81451336267c00485992b8607ac02d8161134619c4823927710b2215c1ce883902c61f2c51c4163a96226320b0c1451336054435c89a10012570c02d899f0286082c0acc1430d6205444cb852f062626643778f44828705444ca809b0a62050a0a8c145133605444c9860102b213440b081631342070c76282a71345058e0a881451336058451c8995132618042508145133605444c9860102b213449ee89a30d5221a40b0899509161bcc5c690af133a1a0c2cb867b131505860a2899b02a2264c30096851342077c4ce85d9298e268c3cd805b2f3d05660a2815102c2591450a8151132605144cd81612c8a00cc0b186a902b218042d6899482c705844d18159028a266c0a889930c02591479a8033142a26641d18461132a46d43ed83fc82b3058437993cd2c8a59dc4cc8033132a05644d186a902c505660a2899b2c8a00cc2ed815882c705444c98461028a266c3008da5086e1ef46c68b89132d05864d08151028a266c4c9860128ee268cb0d805b0d621bb4bbd8a392a420566b4a899c82a305144cd81591342058c0a8810f02c252620a8c151131e05644d0814513360dfc05681630d36218c3e686b51312330c0f5951b133d058e0ac89a1028a266c1bf80ad0d6a262404f831302c6043cb51817f132a070c0a7849721020adc28d917e82c705644d0814513360dfc056816114a5056e18e85f082b305640a2899b02b605862fd899e82b7268c0a8898f028a2634354831d1606185c02d4159828a266c5bf898d1312016c3018b0282a305144cd899f0bf6054402d8b03131905460a2809f02a20f244cc4151828a266c4cf85990d56203c0a2899b133e17ec00489a105e62dfc5ce898b1346265c2d1898c828b0234066c0cd0de6051499c87330b72167c5df4145819a1bcc399839d028a167c2ce8bbe828b03340a886810de613440a2809b132a19ac2dd80a302b2126ca0e846f132e1acc0ee823103ed05662dd81eb10021e9c0ad41519efe03320a2d685019b054406689a52f7200ca066c1511342056442c90cf019a00244d0898d043e4c340f5810f27fa006a066c673133a16740a280cc82b31a6434d8675015a262a0a8c9a102a2006c0f581c3013626544cc815913465a544ce86730d322164867815ba3b626320acc9a1132622143648159131204b476a899f15ca41a44cb4159ae9e26820a8c15902a204b41de8005080d05664d081c302a2268c898885f106619c427e94cd133a00246ed8595133e18242e341519342070c04d949d04a60bfc0a884fd134253344ce8673001214b40f5821e82a326247589695133a55bc2ff899e828b3f244c641438f32265a09fc6b30c3502be29980ae82730634ba2412983da026a08ec3130edd044e35584a48213199424140df8626) (q (ReplayFast.packedGroup 6 0xc4c0bf809f005a01641ca804c805f11dc0318313005a00ac4d68053008a043c017879b004a43243c282fd0032015c1a28b9b201e3c341fd901280c701143cd802500c643241a24063808a43242558313005a00ac23b89ad00a600bc3cd802505fa175c3ba856f20123c341f9901280af04ac62c8cdd198e11f45d54053a10e01cc071817c808b00bc015879b005a009423b80450956014c17e801917360d5a029c0450166235c3c386b3098612f48498b910f22212c09c876111f20ca4a174045a5e61acc329909300e243fc6fa92e1099e251473891bd0fc500be43586bd2ced00ae01581150f3600b4012831300a600bc15092e105ea0b445bd87850032043c0ac8a9315de2b6423e8a68805f00ac0b5831304c2045c08a808500ae00bc12e8053004a486c02286f3005a175c50b4045aef604fc038402b808a018c0158053858a1bec14f805280c700b423b84b32cf20c4c031806f0bae0f4a037c47709660c4c00f80a680c7011414f84772212027c1298382808b0e548d7831300b2011404f920b03323b04a40933480b359e401683130bad011623b84b3235e00b418983d3009a561c0cc8fa6805b011401690c880af492c13040539b5a4572022c313005a1e140c2804528d60f04275802508ee12bc3cd810f003232345188bdf1aa211f46b44045a8d6061401282fd09d639ac23b804500a612bc3cd810f2b9a27541a28b9b0212402c155809080a70c4cbb886ed09d646e4022946b004a0bf47358115098204cc0208165068a2e6c7dc8f87201e04f40954045804a0062016c0250d6239ac359946b2b9a01c41a287af07be5924a49402588ee01bc04c8025005a39ac275946b07620114359906300e20f7c35986b10d1e43e4029893905da11640d5856905920bfa029c0590d1e04bc05882d7174d00b633684770d1e01bc04e8025005a026402981b105221df2029ca1714ad00b601680458cda1a3c012847703ba0274ac381fa805b1acc01283e107c6424cba0829116f60b545cf4025813a01bc34784770cda0114012879b005900960128083155627cc333402d808a00b4a3583b108ee0f0cb50811500a60264347866d005e015c95090d705fe17545bd405788ee00b41e1946b07625a8408a802f00a613ac735868f0cda018c49c8da307b6547c02b929522023f1a031c053013201bc34796d7005a39aca35971508ee0f0c1d896a1022a00bc029809900de1a3c336813100ae4a543478bfb243e3f1a02bc0b100e25cd48b740538cda014c347802d00de11dc022809d26a22aac06992950e6d014e01684eb1cd61a3c18984770d7a1ac435992d5095e12b4ae68071022a37b419b833516fa59548b780b0808b0f7c016d4cf005a11dc2598313008a01bc04e809908ee19b402b826126e6014c03186bd244221141e9406397b21b1a02bc313013a19b402b93731932018c3638b7b11ea0b540384063808a0274029806f08ee19b435e9221013e0f4a02bc477013a1a3c3368e6704f251d435989f31c56424c21f404d8f5612ca022c02d013a01bc34784770cda013408f804526a205742d34045805a027404c8044809b00b423b84b3005a027404c806f009a01160d88044809b1a3c33689ef26a1011618984770efa12cc0268154805b045c18992d50d1e11dc336802d008a015c86b951080af0114037802d26a2015c04e809908ee19b4a5c80630b4e173ca4982fe80c7015c347806f05e200b49a894b9008a0c4c33685a51e720d94363404580de00b4347866d1d8500b602b831302aa018c16087bf11ae1e44022805d017600b41c2850102d645cc3c38d7901f21d2438081d103a61f0491987de81772dec35986bd017605c483c807105aa17a447a862e82e32dec359868f1cb2424c03891bd05aa23d43f140bb8f222dec35982c10b82424c03882d5238a1f0447a878703a21f8c133912a80c70c4c96a809d00de11dc2558d97071614f422c90eb07a602ec35e86b10d662514ba0806304b20a0c4d381ab14cd02ee5f4935080af0c4c96a809d00de1a3c23b866d025e02ec02b815501620e441e9802f02bb4a5488d40b18d66424c05840bb88ee130c25640b196f646fc038409daf720c4c2eb809989da1a3c43586bd215d01be03780bb2aa101be05d809928d601ba04cc0bb2b6d01be04e809906264b6415882b308ee02ec2598117005e19b432f868f00de040c25684c32a3e17b41f081b102ba02c44a782fe816326fc058901c82bb013c17f89bf0255027605d82b3056240ac04e802f0726517a084cc4d2b6642e205dc0bb05620acc08480830455042604c8477021213a4771815d26d5042615882b302e2060432f819d1efe1c5409492d7245604220cec2b10626140405d81fa83030c4c23b804b1e064afc280417186260264255818082130acc32f83130e2a02fc17f8ba503ed02ee1588313014d026615880bb021213b42758ddd0626029c04c850100aa507a04ec31308ee027414080550a01042623b9768817702ec32f977a8177197c1898785062602ec86e930706ee57d205dc6fb0562009c0eb82b3062607941ca817101760314098819d1c7e0b9c2488ba2817707341ad80bb02110796158831303c9075e15982b106260dd4afa81d7005d079628081710729075e1ba81d72cf20bfa0ebc2b1004e034c159865f03ae0ed438a84ab0e15) (ReplayFast.packedGroup 6 0x6c04681eb196a14dc58185fd1975005602280151856304404683df21a630b43398009123a430c6174015808a1abc00a8227011a258467780090032350c70a85fd23ea01cc3734015808a1abc00a81eb003633bc69b95bd0012350c2fe91f50ce60f7c6a04015a3b61e9c431801504922ec200ac0450556002400c94c909c6005450e40458012011460886b516025a54616879b2a420e9c60e404580fa002435786b5050a01143cd809b23ea51cc03c824880fb002435a82270d2e216486791db03d6006414280450d12385454a8903240e5ba203dc07b05ba39ac004807d18561ad466a8b0080fb1abc66a807d06fe2b2203ec00900fe026c03e808109aa51cc0428b510bfe350a042c02f2d1502065a1802f1a2501fe70a868925f22a546dd9207033e032a03ecd37005e2d3a03dc07b1bb62f3c6c194e480f71a44080407989aa1e6c55c407389d63caa022cb55166a01cc022831e80e7166429b854b0492107a037c0090a9d010e0469632807b000c0214037a76e5c441148628806b043c01e4007853e0a72001c003000e00d41a78019001200dc837883b10b6209407e869b269613441ce8eab00de01cc4ad84dd114101be040807f013651e201bc007000601e401788eb12de002401b869b00de216201bc007006a0d3c00c84d5006d01e60038035069e0064037885901fa01cc4c1406f8f6601ba01bc02512ad000e0038035069e006401b807d00fe000c4c180fd10b21ecc1858914806f000c0038035069e006400480371076216c07e81770d3625e433988c3010a134400394cd17ee24fc26c895a806f001c01a834f0032000c01b88c300fa01fc03c808512f203f403d8858810b001c01a834f003216749e48211000e002401a834f010201fc8a28ffd192653e40ff4079800e00d41a78019000600dc461807912f2021442c80fc810b00d403e807f00f71ecc185890e80f3001c348865c806f020403f859b294217dc4bc85ff0bfa23c4129894c8007000c0038035069e0064008c08d0251000e00188590f6601e2001c007006a0d3c00c800902ee1a6c33988c300e6000c268869107be190c01b950e800701ec0038035069e0064344923300060044062833f172d00460d09233046638fc014974905e1000e9198085000e00d41a7801902ee19cc1608091045e424c11a8011000602ac03e80811f323e7c10681f10eed02460038035069e00640bb867311860b0403e8081067e188c37490931f3e02a42668f7c810b001c01a834f00321a2403d81d924665d4c8a28c33049e03145cb909313fd01ee0038009010201fc8498ffc80e7001c00480578dc21a6a01ac00700e602640048035012253a447e4035800e002401a807300ae003403d80fd010a260a01ac099000e015c01a800d11fa19d40398bb0806b00d4048408591960212048c00700e603f4056809900ae25e44658090806b07bc003807301fa015c4688035114502660398007011a22e4066905d0c9a229c09488d081231a5c33988c2810b548c4614079a2ee243a039c8a910b21ecc8bb406fa2ee245202bc007003201e4046892b0df215ac003807d010224bc037906f11b220ec41f80732ef6216c405892101fa413c02b4079925201e442c87b3013101e603c889080f74f2c8f3906e80f3001c271905d0d3602b447b4007800e2332031cae50711001e0318085115e001c03e807f11522344185831d0f661f1c45c90c51105001e04886690d6219f4375809d2bf2001c03d950125d627b403c854d251d01e61a0807901960b0403e807f1bbe3e8c77680e301ce0b5c16a874680f701ec04e9115212501ee0038091013a01ec6ef95f90cfa1ac4334807903561574afd94c120f2025c4e9979c80f71bac33e89ec800f1bac33e809113da027405395f9000e14840d280ee800f57e4375866900f601fca8081a31e9250a479d80ef2ede05b40b480071e8204d4095409d81221bac33e807d010201fc04e89ed1f490276048809d014f1bac358866902de1b1a04ec6eb0cfa020403d807f13da3d2a04cd17712010216042809190d601ce040807b00fe1acc8b980911b6e01cc6e04091a2e644bc359809f0e0e30cc11980710192108a042c6f5010201ec03f808522e6475c6db8e8b02ce3cbc2c8408589e2477c04880990222462c46a808d0109026603e807f013a238404c8906813b1bd4b3c81730b250266a5281ef011a22f2048c07b00fe221c44591770f6e1d2c6d3808d1139021603d807f022209148c5890e80e753f409f406380c601cc27890b680e725fc039897520de02444204073811a018a037c07b00fe41bc3c68da680c7018c03780731232020403e806300de01cc4b3808512b2413c40687b922ed0216031806f00e60214031806f00e6259c03e808122a22034048c7b922ee2462042c9ab130901ce03980850a5e020403e80910a2e146432091510a7a42dc040807f09da256c0d989070c0e45dc3db88370bf2255a048d0b7101a1ee48bb84ed120d0216040807d209e20343dc88090ff658ac8bb888a80e742dc44a84ed12a204448c5890880df018c4b9895d216e13442768abb227e2262031c2cb0d6625fc48c91770f6e20dc83789d112e9016618886f10e99015e49189350f3224a2029c0e1013501360ef8b5a808b0e741d3946b168500be0f180f7003100ae23b802f0056)))) (q (q (ReplayFast.packedGroup 6 0x3ea67808f0de20cf40118aad00420124022800e80930c440e290a5012e4da2011c049008a003401086f100ca002401181af038a016473b86870dca14f47a9802b013601b44b6806b1e664cd2036c8210b0501ae69b8cf7144a353c5e28aba80cb008c0e2831100ca472401592e480cb008c0e280c31259016601581da8047016401180bd1259018e5c08c2b1842277433a94ee80b30c449844023a6821a4401140498d2201146cd831125de517436f86d903c101164d592d128b20ce45928689015a0b0418886f10d620d3c972804500ca0be42bc8e81035206947498ecb1c0a388c13780f90606491a022c1bf0c6d00c6adc8186804f32b48d7950e80470c44378916080431574010814f263e008a010c6870042002496886f10dca5384018931f004d00c622b855a804f0c5400680592392071404a8e61021e3a9c5c0867505521a5c42c90cf0a3e0af2010c79900b24b4400680090b96009c59e847f0a4a4c64011815f029e4d5c22e81b30c0e4d9c22b86370042108436d82932f3a2fbc5de809b0db9009e968847f040e5b9c18893190de21ac449e81a72eba071404b886f2e0e00c2011c6f10a4e11442948657090a115c3728421214a4722010cd4d16b2353c53b82ab0241005eb228023281e1bcc00b83612641005e01180171996008485b86f3177e0f8c25c974100d5008e00b808f281e1bccb3f97b70d0647c48578ccb09e634fc01090ef0cd616740538e02804300848768f11140a3bea00bc0172d0a094c2dc86f301461ccc71640178b3a167c3798733177d0006a678ef7000a005c00080f10689000617b82170002006457388cf062642445cd90130092171480a975f08b6440412c81eb01c5005e00293570199001677b94cf0cd6001400b8023017e031406381a90356157ca6a8071004e011400c8b9b05ee084c000901300921674051848080930efc57385c520290116335877100da167410a40278de61a047bf9321096e0bd403589368047005c002808d00460f8c2b486b30131008e01185bb0b3e002c8754023802e0c4c0028ef7299e07ac0fa80450092008c013808301ba02a45d2806d0031012600b808d299e001477b804508b2018c2b440458de61a047bf86a119ca12fc17a82f1243e17a43154017a99e02343768073008a04a42b3801905ea2e4c467811c800b001437680170cb25e442b38ca8802f001477b808d004604a415a4005811a001405b80bf0182030c4bd4005a99e012417f812d1daa005c00280ff020a00641a28b9b137a04aa024c66301461964a6786f30d420bd486e83e10091038e5348a932cda2bba06ecae71236261c4c0893301b319dc07d40d58ac61c12031c6b3084a0c4c03140d38f360152064c6ad1cf9012637980492f6100ee189803a811f0044046805501361bb4b4a949d00321a1c17a86a115ce2bac528859b00fe29fa02ad49d011a04a400c9685119e015406483b9011d0326b4a80c91b060f9202ac4770d0e1ac433581dd1dd60154a3284b2819311dc343866b1bd2060c02ac0550d62574a02bc04d10b202b43ee94c70d5a2b42026c04d0df202b434d84d11922034c06a8057015a411c064804d011a1a6c67c8ad101b255c406e8ca50692336c5c286931819037626c8ceb1a66284c78d40d9815a036206ac057009a0234056869b208e2a7c2728a3281a70f7c064c057009a023437c81770ce618cc31a80ad0d36411c6b18d6d0bf603241f389e3002a341c1008399073a342429992c6819305dc33980ad0d36411c66b84d90d6a34bc0128b6e80af01340568056809b01340bb8673015a1a6c82380c91ab2138c51a40c9809a032434880cd87be04b2064c0c9004a02b434d81770ce6411c06684df01a60f7c5b7802f1ac5034e54f802f166103366a9802f16c10326056869b208e2daa026c0ad0d3605dc3398129009a032455d84d905ba0f7c56a40c9825202b434d81770ce6411c26a84df2f0e2e12026c0ad0d360134271812a809b009409481770ce62b4c017804c80d329fc53c802f1479000e00180688177000c06e40b580065d82059c003063102c66858b3f0442306a055d4ad1ce218ba054c89b0429029e2e082c117220544ba080b50f820b5c3f1879104ce029c3c3912b237a073c0ea8c650fbd029e6b891bc813311fc035407b80f60264ad08acb00f6291c30186c9002a024490088310f4e476c53a409d8dd619f4358866903250266375867d215e12f49ab40918bb62b2a03dd3cd03221b242d4831326121e6c6c18091017236242a1807a812316a498486eb0cfa0654880808581be02542e1407b9572005403d83a501362b4433e808109a24e8c40087a729e6297a03dcad10cfa1bac50d807b15a200540de85db2d2a287a040d0b71b8901f626d818c80f307bc310401595a2005403c82dd2c8a2b3a03cc6ed0d620234a4e807908da32f46298cb52a6e187465d94d500fa27dc0da80812c7614dc4608c9c810317f42ff8c9d164e3d142bd83c704ad01f665a867d0dda329c1b4812a80f31a1c03c964518f601f4095407f8bfe0aac516407d811a34f437683690882346203dcd3b18f2345c1b48a2080f30234bda896912ca257c4a1867d09f21aac2fe88970ba2254a039c6ed031d011677b81e72ebe0a643154015802a22d4378812706720354a2c401580f6005416e8c01193a) (q (ReplayFast.packedGroup 6 0x2b1c040805f03de016c095800700f65afc019807d183a35bc68b407b8102001c02f81ef0c0604ac049807b09f600cc03e965d1a2901ee095805b00be07bc00386f5010201ec55c807d00665514b6188fb038d024e41887a723b6276415f4081800e1bd402f81ef0c06016c27b807b01021a0cbad4081800e13dc5c680811796195c2cb883d095a043c1ce965b057d01ee052953c80bf017c5638a47005604ac0da805b1572044445d8a7480cf1384019405fa79a001a02dc00715a201ec00a4053863a0582014d645000d005600380171591001e567805300522b4402480d3002a2f24026885910721ecc3cd8b51000e1bb46158d43044217fc2cd8e4128ae17ca00ac0070052005456785dd15a201243cd80d30d6a02da003c02915a22b3c024879b002a001c2ef81df0d6a2d4a003c05300522b4456780490f36034c0038c7717922d446a0804d177221644318315219e1ecc3e68353246230aa029cacf000e0b6a014c007159e00645678029064e2b3401485ff0d922b3c0508053011a04b404d80e128f62304049405380522b340298221159e02b400394db18ed014e56680290bfe2b3c364805700ce242c0298c2a80532b34567805b00be02a40338c2b14ee094c63380288153017c02d8313159e013442c87b3219e02b400391db22aa07ac0878b2d003601b463b405f80b60c4c5668acf009a216441c8829015a19c4085805f159a2b3c0268859105202b49a5839d0b321ecc86788570ce252c403680a880bf2b34567804d10b220a4056934b073a17ec338883900b6042c36486a9017630449a2803300ae0894869405b9602001c58a8acd159e013442b9041015a1b247878039276a18245a9805f0aea1854066805a80bf2b3c5a7808d00be2d4205dcc111372307205bcb55159e001c00c804d10b220a40048b5126960e7486780491602572c8aa40a9800e2b3c4f48a870cde3172003cacf015202dc00380a90176165c567800d015a003c5688671009e0a1482640bb959e02a4006804d10b220a4056800f15a21aa405d804f03d64f2c6a28cf103be26e468b40bb81762b3c054800d009a216441c8829015a003c568867102162b3205dcacf015202de006800f15a2017e0268859105202b42d495a12796017a054cac9159e003c568800901525bc40f5804f0a5a04b2054cacf001e2b440048ac9299e19c4354808d121630bc53b8b0101c217fc1498c1c814f411c42c87b329ae205cbc040a586421e7486790410f8e32546e84089874a00ca043c8630f9a21643d9941924220c8cb85406f8012050c86893fc80cf0234615405f96aa0c9c6a1405b8d721aa40a2959e80530024a6385fd1821007e6a6802f16b500762e6801f0052194402d864900ce0ba41b8805f0262007436086690cda0f7c1f184c3099a163c04490a880cf017c00f836100ce362c07580a680cf007c1b3836100be130c7198eaf028e04aa02fc05b0052007c00e86490ca20bb41b0978480b700a400f805b06e20b6402f8e431c0a04ac36286c1027604d46cf88c90149017e014805b05b2007c1b8866b0cd202b4095810d03f2153c7148def027604d46c088c91bad016e0148eb9015a0434335866903f2017a014c66b021a07e433480291d7201bc72740298cd20bea00fc01f021a2fac33482f70cd619b40fc8e4f0a9e239403380492da601841908ea2803f2fac32486510cd2007c13e827b17f5007e086967f216242fca38866b03f219a417f92cd1b6638cc47280b700b50076335866d021a0074043808303fa4afc0148e651d26372c024823d2f4e23b447988e70c123bba00ec01f01d645bc05486c50d82425c39392391b7e0074a3884570ab6444a054c01f01d6043489c8543018e1b0487740a7a2de130c125401f803e029c334810d0cd607e46d992cd05fe153c02d88e5015203b471980b78276051c0da8df91d5e56e425f94ac81531924328925905d20062053c10d0cd619a415181f9014e003c2a1854f010e23bc72440a78cd219ac08681f90536007c3248651014e02a4095854f1b02393c94883611c520bc40a384c31cbd02a608680a70cd607e40568e65021a029c33580612afa02b4160801f1cf60434335805b09ba19c41a780a910fa3dc40cb8273286e1dec9308b8b065d02a63038dbe814f19a433581f90cda0bec727854f00ce016c0068e1f157900a6086866b0cd207f495f89771cc9007e08680a7253a09ec335866d0432085400f8029023202a46c08d8b00b60b649488d771ae635f2054c10d016e02b405440b7821a19ac334854f025636cc7278dd7028204dc1b882d91bd502a613d866b1d72399416c92911056016a053d423003e425a01bc6b30d7a00da051d2dd02550266188893d02061efa04bc2ab02250256011812c80db3c3c0d7806c810b11c429f8513283901ce33880ba80db0c7459940498092008a035cb0900b32ac48ed40519ad600bc2e54049809a2164024805100221fe404d806b0d5e276c02c406b81361f745a3962500ca00bc2fd89b480cb26c42ff8a2e80b318f44e1849d11b9014670a8049001e0c4cafa81791b06362415080848093008c02688590092385454a8687240e0234358831301be5094984810d213e032c0a98095249901263cc855325f2250448f89490fb901163cc933f1dda3b9421f4023801e0062010c1f900a1) (ReplayFast.packedGroup 6 0x3445f804d10b21ecc56f801f062629e452582ab04425c2c2a98ae2803f1be400680ab14f2007c5714035801a00c40178019015a003c18881c9299e2b8c5258adf014e29e2018c08d005f00640268859219e0034569802f151600d4524803114ee061c15581eb00de012404d8adb0142021a018c00d15a600640268859219e00c201ac00d15a600640268859219e094c018c01b03d6061a017d4cf15ae003c56d800d15a600640268859219e292453b91db014207ac04d806f0035006600c800f006200bc5248a6114ee2b6c163832502c61ed4b0e8ad6805f02340068691005d00c6a678018805f0054531836b157a387c0ac400d805e00ac006402f86fe02b40268859105200e40f593cb006200343d990cf009200bc54383132e2601b4611402f815a013442c8829007207ac9e58031009200bc0068057062600d201cc00d062600c43488039012a0bfc5bd87271396425c13040398092026c056802f0072531c5628a55156d00e62fd8601005e2aca01ac04d10b21ecc86780ad1832318c0368d0c806300bc02786fb001a0c3c0268859105202b401781eb279600c401a8601014a010201ac02f19cd00c60f5802f015a013442c97a1074e20a49e590cf23b63062017c37f009a216441480ad001a00bc59681eb276e0e743cf402f801a0dfc02688590f66433c01a8839021e4f0c0f5911b043a027c21f840920c229f200fc04d10c61f3490887b10071003600f800d009a216405685af005e007c006804d10b2433c035402f803e00340268859105202b400785a9279601840178051000e007c006804d10b217ec867885b0b5200c400f800d015a013442c8829279607ac027934b073a40ac18886fb034e0194028873928ba10ec389829b20f2115479786090bce293403a94f680a3016c00f40298a4a001a011d435000d007e06290cf06fe02b402688570046007c017802900a217ec5b98b090556021c8ed4051804600bc00f8c4d06fe013442b80ad018a20e441487dd00a22c3458488d315fe19c49a593cb1372044c1ce839f07522bf415683050875014600f80c5004600bc62687dd01360dfc056804d10ae00a48678829018645545b98b4d09324d2a014cc4d0e762c8457c8b1d150e1f743388096803f00bc0ef802306fe02b40628829003e01642c58028803f008c0ef837f009a215c820885b015a03142d4805900a2001c0648a770eda007a02cc5a90bf62fd462b8b7311d201cc584405188f2313441c882900521f741ce91ed235213440879315161a2c243138b0680470dfc026885b015a0314414804900464b5c0038051219a16bc46f40518106110c017839d269623b2011c37f0092013442d80ad018a20a40118553005e016453b8b090bf64d2c064839d00a2001a02cc37f0046031486780b30bf60162059c02f0092077c056882900520e7486a817880a302ac14391a880534d2cae7402386fe013442d80c5219e16a43488b3d00a21abc014840b217a001c3cc8023035900a602885a9167a01240ef837f015a1db4014405186fe013442d80ad018a03342d48b3d00a242f405940cd8b5e2bf2028c5a9005e014453b840b15f9030e05680c2818b2164026837e81870c7476e8cb927c1015e30085b480830124003804d10b642f402b85311551008e3cc8a7705561abc08784ff0186002400780490046013424491a910b20e7441490cf0f66476c0628b591a9e31fc2ff97812c3a0c6c3ee814f01ea055c0208761084e14ea062c1ef26962d72061ca7712e2356c5af803d15c103061d08032808301048d440bf8a0244bc0be40bb8622019637d8064816f1acc04a40b5809a017a01ad1db22aa07ac01a40b38f32001a00ec01d079502ae00e84ee815300744e340a5803a5dba04ac01d2849024e00e917e8123007482d4081803a05d203ec01d1af5019600e86c680c700743334031819200c202fc0150d220252014c6b51675009e00e95871c11005600c8033002a009c006800f00522f845198e1f1a5900a60068cad06221aa4338802913620194835809b0392002451780a713b900a6338800d195a003c014885910c2208c42b9041100e016c00394ef177a25549e9810f00c6026c55d805f28ed018e0068bbd0622003c01488590f6607240bd814f109a018a02dc01d0549009e006803300b6139401389c9021e0024790405b80b60034007807d282a395203ec05b002a0e5c0068af5062207240048bdd014e2e0202dc00d001e21b400a950f00b62f84ad58c8a80b700cc006801510da001ca87805b001e00a4430882310ae1ea48208859100e216c33a82a9059a01f4064852300bf14fc906805e80fb433ca9d87b31aa62d6453b9767109a483411f85032575017e297853f21be4ee45ff91bb0c1a0cb4195858108c602d4059832922b2048c8a885150bca11cc20a405b801e00340148859219e45549e9800d170100a68988dc6802b003400a800f15c50056014800d0d22016c17d950f005644c442b90410d2200cc1e784fd202e0054366405b803a1a4417d80d701c900a600781c925de1bf414f965f00ee02aa00ac01d06221bec14f86d32ede001e00a8a890052001c188805b0c8e040c5bd877d00be48640db807ba2ae470a02fc007002e00a401980911591016e00382f31512005600a812b00f606d402f805b03de3d7c53a407b802a))) (q (ReplayFast.packedGroup 6 0x35c0fc87bf00c9001e0318717004a030c0048477073a00a40b2802300ce01a41d8962d003e03140038599009501a603386ff00c5019e03183110e2e00a4255812b08ee39ac03a807f00ce23fc032402382ca06bc01284ab02560024087868f08ee133c96880230236029c00f859900d239ac03a806701921d4c0a44069873a0024025c0db00d100a6012831100c612ac08a84770096368c03e951f005202744dd933a80fb009404c404b804a0c44061839d015a018c2558115009602ac047806480970c4401284770172031c19b81a526765db473583b5009601f487540ab80c6045438b809d2e8602f44d580aa817b009405e929b013339ac04c40ad801207f402780ad0a91018e066967908ee12cc1ce91af00c6002453b80d383de03b2031d6790002029c00480cd0c0611dc259839d2d4246bc095868f004a03bc884811f01323e440f796a521ba59c429787c9011e018c2ca85b310621e9c8ed8097036a034c1aa40998df6035c0fc809881df0004053800903de5a9429b805b01db0aac9cf801e819b59e40128059055611dc259839d0012007c066939e81d717f400f400b80160042074c0b1085502a622b80a8807300e474c400d801a0122049d45d021e0c4437e80e91936206404991c31ca618ba074d2ef0aa1039e3f280ae81c7007c9cf82ab0099038601580d681b714bc299808280670fac01940d587e600ca05fc4db006502d61f780328163134c01940ab89fe15a2054c4ff0845027627f90e2800f14ac003408f8d66001a045c313017d00de01b809480ff39ac07440778002197202ac001176d011e00b85d6808b000403b401b8df218ba00cc39b0151004e2ff801e80230004096400d874600ca000c6ed0c620004008800d000e0004344801b0dda004c023801905e642bc2688045157a04ac08880551e4a29da02ad2dd06d20aac5f9404581361ab40228a4f02562b5c5488603224101162fd809b0d5a04ac02a82ab008a291496e8a4880ab29dc8908a6c8033011c00d80130136000400c80d701c1011e00082a106264c240bc40138f3600045958019001a001c00d80d700ea14bc070400d80021a24376887900264b5c00680b900fe011c14690a905420154b3a82fe80ff0044000406981ae3732006c68910f2385400640138aba004a02bca772b722c0a009c6ed00021a2443c8631257a06e40098011051a006c04d96950e0a01a416780572c8a0272034c1f90d4201d406b8fce80af0004382831525a2031400c80e280ab1a84034801f01ae1e3c02040138dda18c400092bd05421a2443c8a6501aa4402000c0010cfa1bb400996c6808b07bc8ed87a30f3a20dc8d082ab01b500e615582a900ad000601c8cd5000100e6b4a80dd003e166c00080391cd601540d8800901ae030c981808a80735a5406e859b00361bb404d8687009a01fc0204001809200e4000808e8073002430080ab01ae0114a67804d007200fc18b85f481570024300801b011642ac03a804d0a6e1b5a045d1db0099011600d86ed0d625dec04d401b808a006a042c1ef0bf65564a99839d0f46110c3a5808b14d6091a00dd3651e6a1e640558687011a002405a801b010a007c2cc85fb0dda016c05882ab145102d679a8799000e007c2068f35003e023400497a52d96366c01980b501ba181c2ed87e0816b007c01985a90f32366cb659365000e181c06e85db0036011405a900103de0212022cd9b0c3e1a1c6c1819b00890396230803281c7417c01f40e19606013205bc0b7000d028e15580a280130024570402180120082021c009008502c600480b081bf00240f640dd80122b9a06bc0090a9d034e004820e819b0024ad640cb801258ca062c00913e1030e0048b66817700244e740b580122712059c009173502b600489768157002467940a7801258c2052c0092bb10286004894a812f00245fc4087801233a2042c009167d020e0048cfc80eb002456c407380122bba037c00916bd01b60048b1e80d700245ba40618012343a02fc0091a69016e0048c1a80b30024585405780122e1a028c0091849013e004891a809b002453f404980122ad2020c00914a100fe0048a9280730024534403580122b0a018c111256500be2ed8032803f0024575401b8d62025200cc00900222d9a00ad6e7000d003e62085ff1609003653280d50195002600c856b001a002453c800f0092026c55e8ae309aa4f5c898810f10b21fe44038015007e0214525800719821acc05d8a8c802b0024006800f00922b8c53c8019157a135430881eb0ad6026ca3b913105562abc02785fd010e2a32007c00d001229e415586af0032006c571800f155e14dc00a90b92576043c42c96a1016900563cd8b3c801f0024006801b15c6003c5468a79003239ac019801509be02b4026860510b2216c52587b315be17fcbc080c9029e511c003401b801a002453c80190d22006c012815914962ddc546801f0a5e21b4003401f801a00240508ade803700340048a79003621648679155021e5a8400a401b80320034326899a80130024129801f061201246674009803215ac00f81c3003607ac00f8049189a00642b5809b00121a6c42c90cf23b629c4540867123ea17f453e401faf7200bc00d81eb0d22017c0268859219e476c455801e805f1a44781801f81a6038200cc019001a00bc0188035151a) (q (ReplayFast.packedGroup 6 0x17d40134013802600a409580310112004c05f8111006601cc01a82ab22aa128c3d187a50d7220b43ff849f0c8214242d94035802629ea019c111017e004c75e8a7a8063004c56e400380065b1200ec05700060072017c00300c500b602b86288057000c554402980062afa013c0031489008e0018abc801b000c459400780ae001c028800d00b2002402d84d10082013c01582ab0046043c01e920b006d008e001804d0046007c04d84a2801b004c01c40078016007c003803f01ca011a003c00300a201340448013000e0154025805d09a2010c0138073001a5072013c0030086014c04d804d006607bca3e803d14ed001e0018051009a022400380030136013402485fb03120112003c0510002009c001804d011201cc001804d0162026c00387fd0fca02bc03a8030804f000c0288601009a026c0448001189a000c0268189006900660748072802701ac00c867700be004c008812b0222009c368887b219e455453c40278022014418e8a788027000c0098019800600a400c8027155200b4b628073124a2b02016c003009a017c33b8b1314e500a6001802700be19dc00c804d14e6056cb628b12804f0064001800115890066001812b0032009c088802900f21ae404d8061005e02249e3882f0ffe00b4322849e80f304ac00080170016017c33b8597005e022405f93a30ffa20cc2e340778d521fd2016c089093e00b425140758a7e4302039c08f000901c602b8630806b00d40f7818a80df532c31e863f25bd01a60018a7280cf000c560405f80ae551a016c6b9091e12340e082ba804b000c00f809a8047000c00580890099006603480248013009402e801b00120064948802d0c610066012805d0036017c016800100ce00649db976d01210066012801b00ba0004033805f001200b402c80230102197c00c91368047006c02f800100ce0c4c3f3802280330064ba0401b80360172036c60300f101ae000801680130024760406980120b8a033c009071d01960048b1880c7002459c400590d60012030d5450009017e00496fa80bb2e34002405ba15e001202cc67f0009015e379800480ab002464040538012249a028c0091519013e00488ac809b0024543404b8012317a024c00918c5011e0048a84808b00244f240438012320a020c009152100fe0048a8a807300245474037801228fa01ac009135100ce0048b168063002464b402d8d3a0012015c00914d900a6268869f0009009e00482f5004b4eac0024023a3be001200dc4f10009005e002801715c604ac00d801f15b6000c5628c4d0ba1007e9e68004803717ec5764013800a005c55e4009800a00243234011802e0012005d645000900260028f65000a0bcc329932d00161afc08180088017351c5c8840900f601c2004c77d11ae00cc47c4005800600d400a8001014e001404d801101bd00160468005299e07e406b8093062201946ec81cb0f7d001600480050026026c0088b0303d6002c06b40058012026c002801100360142009c011000a002404d8013003706240954013807e004c0284009806a00fc0028011003e1e743d390cf20821f1c02686af0d7614c4047809500120c74a0c9211035e0a34a5686d50035002604680090002034c035401f809a455400ac1110255001601f80050069004e000805f063a00440ad85f5010e026c29980b6800b0004053801100260c4c00a809b10d21f0c0928023073a00041d38009267216fc06e8bb5003e02ec02780f30009008e053806100a6016a00ac08d00120e9c04a8037011e016c09585310061004e1ce800100220054009802300120e9c012812b0222007c013806b00b229ac5784027800202140398d6f00b50096008809b00ad008e0468074802b000405385d10255004e0f585bf01ad004600980a50026008c00f80cb0bfa0284002c005002a3b5400840238026008c075805a8047008c00980eb010d008e00980a301d6010c0414013802600242fd801e8027004c02a81070b71004e01380250046094c000801300d5009e129801300d90096129801300b1008e02a8077003e16fc06e81eb01b10086001809a801b039c3fe4007818202c4a0e400380020034b428023000e00840d8868b000611dc015910900520bf41a280b31d4a009c0124029a6220114136400dad0a001c011802b001a002406b80e2801b003400440218056008c0fc968500060bec01480232d0a533c010402980065a1417e8023000202cc1a280e11f99009606b8fcc8047001cb428010800f5a1400184771cd600b42758001000e2db41e08de9030606ec08781eb014a029c01c4007ad0a00b406b9685001213ac23b946b095e0e740879559003d000e00180170006001c1e08010800f001c001946b0622011a003c007022e001c00183cd27f5001e001801108ee000c27583df1bd20f04068938e8007000c27690ca8007018c0878025003e000c100839d0051000e0048063021e008c00f8599004a030c7358007025611dc0008049008207bca9995592ce21e9406a80b50f6a20ec3aa814b029a01740018a77036a025a001c1ef0b3209c4110878f1c8245e4227800280935644020c06f00da0164462806a8047018c012810f004651ac1ce801f0053002406b95588047001c012847701ae07e417f8e5105c200240208049019e01d2003c00728d6018c1888025269a) (ReplayFast.packedGroup 3 0x58011000e004c001800100ba1344006800500120084095811100de148c00782ab063a22ec24396611f960192004c01b002500160098009002a0c4c002809f003a022a00ac073002600ec01680a900e2174c47a8004801b000c044801300ba134400a8073283a1fec2388531001a000400f801700ee22342fd8001002e2b5c00c8ab2802b000c044801300ba134400a802500d90056012801300ba13440018089147a0aac00a84a2801b00046264003800201ac011800700ce0034034800300e6056c299802a8007000c6b78026801b17ec0068077215601a40179155007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40629 : (runProg 6 (evenMask 217) (s40629,get4 s40629 0) p40629).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h64 h76 h78 h84 h90 h93 h99 h104 h107 h110 h116 h117 h118 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s40629 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R Z7688 u28 28),(R u1 Z3 1)⟩,⟨Z917,(R Z4847 u76 76),Z917,Z917⟩,⟨(R u99 Z1848 99),(R Z5524 u93 93),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u62 Z2789 62),(R Z6216 u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3886,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5114 u20 20) u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5633,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6452,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4371 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1458,(R Z5227 u93 93),Z1458,Z1458⟩,⟨Z2297,(R Z5739 u117 117),Z2297,Z2297⟩,⟨Z3319,Z6767,Z3319,Z3319⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4716 u117 117),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1657,(R Z5425 u93 93),Z1657,Z1657⟩,⟨(R Z2475 u64 64),Z5974,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3517,Z7193,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3760,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u65 Z23 65)⟩,⟨Z1032,(R (R Z4879 u76 76) u117 117),Z1032,Z1032⟩,⟨(R Z1920 u117 117),(R Z5545 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2868,Z6284,Z2868,Z2868⟩⟩,⟨⟨Z296,(R Z4047 u76 76),Z296,Z296⟩,⟨(R u120 Z1224 120),(R (R Z5133 u20 20) u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2161 u58 58),Z5657,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z3119 u116 116),Z6524,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z514,Z4431,Z514,Z514⟩,⟨Z1560,Z5246,Z1560,Z1560⟩,⟨Z2336,(R Z5770 u117 117),Z2336,Z2336⟩,⟨Z3357,Z6887,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,Z5446,Z1723,Z1723⟩,⟨(R u121 Z2542 121),(R Z6024 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,Z7332,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3809,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,(R (R Z5061 u20 20) u84 84),Z1088,Z1088⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5573 u93 93) u117 117),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2945 57),Z6340,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4169 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1341,Z1341⟩,⟨(R u107 (R u99 Z2223 99) 107),Z5687,(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨(R u126 Z3200 126),Z6572,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z557,Z4516,Z557,Z557⟩,⟨Z1598,Z5267,Z1598,Z1598⟩,⟨Z2411,Z5823,Z2411,Z2411⟩,⟨Z3415,Z6934,Z3415,Z3415⟩⟩,⟨⟨(R u78 Z788 78),(R Z4802 u76 76),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1752,(R Z5469 u117 117),Z1752,Z1752⟩,⟨Z2613,Z6080,Z2613,Z2613⟩,⟨Z3611,(R Z7491 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,⟨(R Z1128 u118 118),(R (R Z5095 u20 20) u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2041,Z5603,Z2041,Z2041⟩,⟨(R u121 Z2961 121),Z6390,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4215,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1381,(R (R Z5181 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2260,Z5710,Z2260,Z2260⟩,⟨Z3258,(R Z6680 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u78 Z632 78),Z4628,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1637,Z5297,Z1637,Z1637⟩,⟨Z2441,(R Z5853 u117 117),Z2441,Z2441⟩,⟨Z3449,Z7044,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4825 u76 76) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 (R u99 Z1805 99) 107),Z5498,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6136,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3666,(R Z7591 u28 28),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3737,(R Z7733 u28 28),(R u1 Z7 1)⟩,⟨(R Z941 u20 20),(R Z4853 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1871,(R (R Z5528 u93 93) u117 117),Z1871,Z1871⟩,⟨Z2836,Z6232,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3984 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5119 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z5638,Z2136,Z2136⟩,⟨(R u121 Z3057 121),Z6464,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4391 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u30 30),(R (R Z5231 u93 93) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2304,Z5746,Z2304,Z2304⟩,⟨Z3323,(R Z6808 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1668 1),(R Z5430 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2499,Z5988,Z2499,Z2499⟩,⟨Z3524,(R Z7251 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R Z7765 u28 28),(R u65 Z31 65)⟩,⟨Z1049,(R (R Z4885 u76 76) u117 117),Z1049,Z1049⟩,⟨Z1925,(R Z5559 u93 93),Z1925,Z1925⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z6294,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4135 u20 20) u84 84) u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5138 u20 20) u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2171,Z5665,Z2171,Z2171⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6546 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z519 u43 43),Z4443,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1569,Z5251,Z1569,Z1569⟩,⟨(R Z2345 u110 110),(R Z5775 u117 117),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3375,(R Z6891 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z749 71),(R Z4771 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1732,(R Z5450 u117 117),Z1732,Z1732⟩,⟨Z2560,Z6032,Z2560,Z2560⟩,⟨Z3572,(R Z7353 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,(R (R Z5066 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u7 Z1986 7),(R Z5580 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),Z6354,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),(R (R Z5166 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z5692,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3211,Z6592,Z3211,Z3211⟩⟩,⟨⟨(R Z569 u28 28),(R Z4540 u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1603 u93 93),(R Z5273 u117 117),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2426 u43 43),(R Z5834 u117 117),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3424,(R Z6972 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z800 78),(R Z4807 u76 76),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1756,Z5482,Z1756,Z1756⟩,⟨(R u99 Z2651 99),Z6092,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3616,Z7518,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3873,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1137 7),(R (R Z5100 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2054 u56 56),Z5609,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6404,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4237 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1389,(R (R Z5186 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u107 Z2269 107),Z5715,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3263,Z6700,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z681 78),Z4644,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1642,Z5302,Z1642,Z1642⟩,⟨Z2451,Z5862,Z2451,Z2451⟩,⟨Z3472,(R Z7097 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z859,(R Z4830 u76 76),Z859,Z859⟩,⟨Z1829,Z5508,Z1829,Z1829⟩,⟨Z2729,Z6172,Z2729,Z2729⟩,⟨Z3689,(R (R Z7595 u28 28) u116 116),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3750,(R Z7738 u28 28),(R u1 Z13 1)⟩,⟨Z961,(R Z4861 u76 76),Z961,Z961⟩,⟨Z1888,(R Z5534 u93 93),Z1888,Z1888⟩,⟨(R Z2849 u56 56),Z6244,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z270,(R Z3999 u76 76),Z270,Z270⟩,⟨(R Z1203 u20 20),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2145,Z5645,Z2145,Z2145⟩,⟨Z3071,Z6484,Z3071,Z3071⟩⟩,⟨⟨(R u26 Z456 26),(R Z4400 u93 93),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5236,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2313,Z5761,Z2313,Z2313⟩,⟨Z3333,(R Z6844 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z5435,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2504 u104 104) u110 110),Z5998,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3531,(R Z7256 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3783,(R Z7838 u116 116),Z35⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4892 u76 76),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1935,(R Z5564 u93 93),Z1935,Z1935⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z6308,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4144 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R (R Z5143 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2186,Z5670,Z2186,Z2186⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6555 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4456 u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1578,Z5257,Z1578,Z1578⟩,⟨(R u62 Z2354 62),(R Z5784 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,(R Z6896 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z765,(R Z4778 u76 76),Z765,Z765⟩,⟨Z1740,Z5456,Z1740,Z1740⟩,⟨(R Z2584 u58 58),Z6044,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3589,(R Z7406 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1113,(R (R Z5071 u20 20) u84 84),Z1113,Z1113⟩,⟨(R u7 Z1997 7),Z5588,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),(R Z6363 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4187 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1369,(R (R Z5171 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2242,Z5697,Z2242,Z2242⟩,⟨(R Z3233 u64 64),(R Z6610 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z615,Z4559,Z615,Z615⟩,⟨Z1614,Z5286,Z1614,Z1614⟩,⟨(R u107 Z2432 107),Z5841,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3430,Z6988,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4813 u76 76) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1760,Z5488,Z1760,Z1760⟩,⟨Z2657,Z6104,Z2657,Z2657⟩,⟨Z3632,(R Z7528 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3877,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u7 Z1145 7),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z5615,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3019 57),Z6416,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z387,Z4251,Z387,Z387⟩,⟨Z1393,Z5210,Z1393,Z1393⟩,⟨(R u107 Z2274 107),(R Z5728 u117 117),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3294 126),(R Z6712 u116 116),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u78 Z689 78),Z4665,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1649,(R Z5308 u117 117),Z1649,Z1649⟩,⟨Z2458,Z5956,Z2458,Z2458⟩,⟨Z3491,(R (R Z7135 u28 28) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R Z887 u20 20),(R Z4837 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1833,(R Z5514 u93 93),Z1833,Z1833⟩,⟨Z2740,Z6180,Z2740,Z2740⟩,⟨Z3694,Z7639,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3755,(R (R Z7746 u28 28) u116 116),(R u1 Z18 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z4866 u76 76),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1898,(R (R Z5538 u93 93) u117 117),Z1898,Z1898⟩,⟨(R u120 Z2857 120),(R Z6256 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4023 u76 76),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u120 Z1212 120),(R (R Z5128 u20 20) u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2154,Z5652,Z2154,Z2154⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6500,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4415 u93 93),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1555,Z5241,Z1555,Z1555⟩,⟨Z2320,Z5766,Z2320,Z2320⟩,⟨Z3351,Z6852,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),(R Z5439 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),(R Z6012 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,Z7314,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3803,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,(R (R Z4900 u76 76) u117 117),Z1079,Z1079⟩,⟨Z1957,(R (R Z5568 u93 93) u117 117),Z1957,Z1957⟩,⟨(R u57 Z2941 57),Z6318,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4163 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5149 u20 20) u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 (R u99 Z2217 99) 107),Z5682,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨(R u62 Z3191 62),(R (R Z6562 u28 28) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z550,Z4484,Z550,Z550⟩,⟨Z1586,Z5262,Z1586,Z1586⟩,⟨(R u62 Z2365 62),Z5818,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3388,Z6900,Z3388,Z3388⟩⟩,⟨⟨(R Z780 u14 14),(R Z4783 u76 76),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1746,Z5463,Z1746,Z1746⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6062 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3596,(R Z7444 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1124 u118 118),(R (R Z5090 u20 20) u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5596,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2957 121),Z6370,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4203,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,(R (R Z5176 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2256,(R Z5703 u117 117),Z2256,Z2256⟩,⟨Z3254,Z6664,Z3254,Z3254⟩⟩,⟨⟨(R Z623 u14 14),Z4583,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5292,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2437,Z5846,Z2437,Z2437⟩,⟨Z3443,(R Z6997 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4818 u76 76) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,Z5493,Z1764,Z1764⟩,⟨Z2668,Z6116,Z2668,Z2668⟩,⟨Z3641,(R Z7568 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z194,Z3881,Z194,Z194⟩,⟨(R u71 Z1158 71),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),(R Z5628 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3031 57),Z6440,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4328,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5222 u93 93),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2282,Z5733,Z2282,Z2282⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6746 u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4691,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1653,(R Z5419 u93 93),Z1653,Z1653⟩,⟨Z2465,Z5964,Z2465,Z2465⟩,⟨Z3501,(R Z7168 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4842 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1837,(R Z5519 u93 93),Z1837,Z1837⟩,⟨Z2745,(R Z6194 u28 28),Z2745,Z2745⟩,⟨Z3708,(R (R Z7650 u28 28) u116 116),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3732,(R Z7693 u28 28),(R u1 Z4 1)⟩,⟨Z935,(R Z4848 u76 76),Z935,Z935⟩,⟨(R u99 Z1853 99),(R Z5525 u93 93),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u62 Z2790 62),Z6224,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z3979 u20 20) u76 76) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5115 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5634 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3048 121),(R Z6454 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4372 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R Z5228 u93 93),Z1461,Z1461⟩,⟨Z2299,Z5741,Z2299,Z2299⟩,⟨Z3320,(R Z6783 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z705,(R Z4719 u117 117),Z705,Z705⟩,⟨Z1658,(R Z5426 u93 93),Z1658,Z1658⟩,⟨(R Z2477 u64 64),Z5976,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3519,(R Z7200 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,(R (R Z7762 u28 28) u104 104),(R u65 Z28 65)⟩,⟨Z1038,(R Z4881 u76 76),Z1038,Z1038⟩,⟨(R Z1921 u117 117),(R (R Z5547 u93 93) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2869,(R Z6286 u116 116),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4123 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1228 120),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2162 u58 58),(R Z5659 u117 117),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3120,(R Z6534 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R Z515 u43 43),Z4439,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1564,Z5247,Z1564,Z1564⟩,⟨Z2339,Z5772,Z2339,Z2339⟩,⟨Z3359,Z6888,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4767 u20 20) u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,Z5447,Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z6028,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,(R Z7333 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3822,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1098 u30 30),(R (R Z5062 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R Z5576 u93 93),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2946 57),(R Z6342 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4171 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1352,(R (R Z5155 u20 20) u84 84),Z1352,Z1352⟩,⟨(R u107 (R u99 Z2224 99) 107),Z5688,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨(R u126 Z3203 126),Z6580,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z559,Z4524,Z559,Z559⟩,⟨(R Z1600 u93 93),Z5269,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2415,(R Z5824 u117 117),Z2415,Z2415⟩,⟨Z3417,Z6955,Z3417,Z3417⟩⟩,⟨⟨Z794,(R Z4803 u76 76),Z794,Z794⟩,⟨Z1753,Z5471,Z1753,Z1753⟩,⟨Z2618,(R Z6082 u104 104),Z2618,Z2618⟩,⟨Z3613,Z7506,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z159,Z3864,Z159,Z159⟩,⟨Z1129,(R (R Z5096 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2048,(R Z5604 u117 117),Z2048,Z2048⟩,⟨(R u121 Z2962 121),Z6392,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4228,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1384,(R (R Z5182 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2261,Z5711,Z2261,Z2261⟩,⟨Z3259,(R (R Z6682 u104 104) u116 116),Z3259,Z3259⟩⟩,⟨⟨(R Z651 u93 93),Z4632,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1638,Z5298,Z1638,Z1638⟩,⟨Z2443,Z5856,Z2443,Z2443⟩,⟨Z3469,(R Z7051 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z853 65),(R Z4826 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z5499 u117 117),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R (R Z2692 u20 20) u56 56),Z6160,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3670,(R (R Z7592 u28 28) u104 104),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3739,(R Z7735 u28 28),(R u1 Z9 1)⟩,⟨(R Z942 u20 20),(R Z4854 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1874,(R Z5530 u93 93),Z1874,Z1874⟩,⟨Z2837,Z6236,Z2837,Z2837⟩⟩,⟨⟨Z247,(R (R Z3995 u76 76) u93 93),Z247,Z247⟩,⟨(R u71 Z1175 71),(R (R Z5120 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2140,(R Z5639 u117 117),Z2140,Z2140⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6472,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4392 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1471 u30 30),(R Z5233 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2306,(R Z5748 u117 117),Z2306,Z2306⟩,⟨Z3324,(R Z6819 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5431,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z5990 u28 28),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3525,(R (R Z7252 u28 28) u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R Z7767 u28 28),(R u65 Z32 65)⟩,⟨(R Z1070 u93 93),(R Z4887 u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1927,(R Z5560 u93 93),Z1927,Z1927⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6296,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4136 u20 20) u84 84) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5140 u20 20) u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2177,Z5666,Z2177,Z2177⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6548 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z531,Z4447,Z531,Z531⟩,⟨Z1571,Z5252,Z1571,Z1571⟩,⟨(R Z2346 u110 110),Z5777,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3376,Z6892,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z751 71),(R Z4772 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1734,Z5452,Z1734,Z1734⟩,⟨Z2576,Z6036,Z2576,Z2576⟩,⟨Z3574,(R (R Z7360 u28 28) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,(R (R Z5067 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u7 Z1987 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2950 121),Z6356,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1364 u28 28),(R (R Z5167 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 (R u99 Z2232 99) 107),Z5693,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3230,(R Z6594 u116 116),Z3230,Z3230⟩⟩,⟨⟨(R Z570 u28 28),Z4548,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1604,Z5275,Z1604,Z1604⟩,⟨(R Z2427 u43 43),Z5837,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3425,Z6976,Z3425,Z3425⟩⟩,⟨⟨Z804,(R Z4808 u76 76),Z804,Z804⟩,⟨Z1757,Z5483,Z1757,Z1757⟩,⟨Z2652,(R Z6094 u116 116),Z2652,Z2652⟩,⟨Z3618,(R Z7520 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3874,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1139 7),(R (R Z5101 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u56 56),Z5610,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6408,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4239 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1390,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1390,Z1390⟩,⟨(R u107 Z2270 107),Z5716,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3291 126),(R Z6704 u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u78 Z683 78),Z4648,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1643,(R Z5303 u117 117),Z1643,Z1643⟩,⟨Z2454,(R Z5864 u117 117),Z2454,Z2454⟩,⟨Z3475,(R Z7128 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z864,(R Z4831 u76 76),Z864,Z864⟩,⟨Z1830,(R Z5509 u93 93),Z1830,Z1830⟩,⟨Z2732,Z6174,Z2732,Z2732⟩,⟨Z3690,(R Z7596 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3752,(R (R Z7739 u28 28) u116 116),(R u1 Z15 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z4862 u76 76),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1893,(R Z5535 u93 93),Z1893,Z1893⟩,⟨(R Z2850 u56 56),Z6248,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4004 u76 76),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5125 u20 20) u84 84),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2147,Z5646,Z2147,Z2147⟩,⟨Z3079,(R Z6486 u116 116),Z3079,Z3079⟩⟩,⟨⟨(R Z462 u14 14),(R Z4404 u93 93),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5237,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2316,Z5762,Z2316,Z2316⟩,⟨Z3337,(R Z6845 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5436,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2506 u104 104) u110 110),Z6000,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3545,Z7261,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3789,(R Z7851 u116 116),(R u1 Z36 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4893 u76 76),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1936,(R Z5565 u93 93),Z1936,Z1936⟩,⟨(R u57 Z2938 57),(R Z6310 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4149 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2187 u110 110),Z5671,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6556 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4464,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1579,Z5258,Z1579,Z1579⟩,⟨(R u62 Z2356 62),(R Z5785 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3384,Z6897,Z3384,Z3384⟩⟩,⟨⟨Z775,(R Z4779 u76 76),Z775,Z775⟩,⟨Z1741,Z5457,Z1741,Z1741⟩,⟨(R Z2585 u58 58),Z6046,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3591,Z7408,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3839,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R (R Z5072 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5590,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2954 121),(R Z6364 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4197 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1370,(R (R Z5172 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2253,(R Z5698 u117 117),Z2253,Z2253⟩,⟨(R Z3234 u64 64),(R Z6622 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z618,Z4560,Z618,Z618⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5287,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2433 107),Z5842,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3434,(R Z6990 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4814 u76 76) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1761,Z5489,Z1761,Z1761⟩,⟨(R u99 Z2658 99),Z6108,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3633,(R (R Z7529 u28 28) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3878,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1146 7),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2100 57),Z5616,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3020 57),Z6428,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4252,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1427,Z5211,Z1427,Z1427⟩,⟨(R u107 Z2276 107),Z5730,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6713,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u78 Z690 78),Z4667,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1650,(R Z5309 u117 117),Z1650,Z1650⟩,⟨Z2459,Z5958,Z2459,Z2459⟩,⟨Z3495,(R Z7136 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z897,(R Z4838 u76 76),Z897,Z897⟩,⟨Z1834,(R Z5515 u93 93),Z1834,Z1834⟩,⟨Z2741,Z6184,Z2741,Z2741⟩,⟨Z3696,(R Z7641 u116 116),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R Z7755 u28 28),(R u65 Z20 65)⟩,⟨(R Z969 u67 67),(R Z4876 u76 76),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1899,(R Z5540 u93 93),Z1899,Z1899⟩,⟨(R u120 Z2858 120),Z6260,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4024 u76 76),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u120 Z1217 120),(R (R Z5130 u20 20) u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2157 u58 58),Z5653,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6512,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z493,(R Z4416 u93 93),Z493,Z493⟩,⟨Z1556,Z5242,Z1556,Z1556⟩,⟨Z2321,Z5767,Z2321,Z2321⟩,⟨Z3352,Z6884,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),Z5441,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),Z6016,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3551,Z7320,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3805,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1080,(R (R Z5058 u20 20) u84 84),Z1080,Z1080⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z5570 u93 93),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2942 57),Z6328,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4164 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5150 u20 20) u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2219 107),(R Z5683 u117 117),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z6564 u28 28) u116 116),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z551,Z4485,Z551,Z551⟩,⟨Z1588,Z5263,Z1588,Z1588⟩,⟨(R Z2370 u14 14),(R Z5819 u117 117),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3390,Z6905,Z3390,Z3390⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4799 u76 76) u93 93),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1749,Z5466,Z1749,Z1749⟩,⟨(R (R Z2608 u116 116) u118 118),Z6068,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3606,(R (R Z7451 u28 28) u116 116),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1125 u118 118),(R (R Z5091 u20 20) u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5597,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2958 121),Z6380,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4204,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1376,(R (R Z5177 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2257,(R Z5704 u117 117),Z2257,Z2257⟩,⟨Z3255,(R Z6668 u116 116),Z3255,Z3255⟩⟩,⟨⟨Z625,Z4587,Z625,Z625⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5293,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2438 107),(R Z5848 u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3445,(R (R Z6999 u28 28) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4819 u76 76) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 (R u99 Z1796 99) 107),Z5494,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨Z2669,Z6120,Z2669,Z2669⟩,⟨Z3653,(R Z7578 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3882,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z5630,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),(R Z6442 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4340,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5223 u93 93),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2285,(R Z5734 u117 117),Z2285,Z2285⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6754 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4692,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1654,(R Z5420 u93 93),Z1654,Z1654⟩,⟨Z2467,Z5968,Z2467,Z2467⟩,⟨Z3503,Z7176,Z3503,Z3503⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4843 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1838,(R Z5520 u93 93),Z1838,Z1838⟩,⟨(R u62 Z2777 62),(R Z6196 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3710,(R Z7651 u28 28),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R (R Z7695 u28 28) u116 116),(R u1 Z5 1)⟩,⟨(R Z938 u20 20),(R Z4849 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1859,(R Z5526 u93 93),Z1859,Z1859⟩,⟨(R u62 Z2792 62),(R Z6226 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5116 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z5636,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3055 121),(R Z6456 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4380 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1464,(R Z5229 u93 93),Z1464,Z1464⟩,⟨Z2300,Z5742,Z2300,Z2300⟩,⟨Z3321,Z6784,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z707 7),Z4731,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,(R (R Z5427 u93 93) u117 117),Z1659,Z1659⟩,⟨(R Z2480 u64 64),Z5980,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3521,(R Z7217 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R Z7763 u28 28),(R u65 Z29 65)⟩,⟨Z1044,(R Z4883 u76 76),Z1044,Z1044⟩,⟨(R Z1923 u117 117),(R Z5549 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2877 u117 117),(R Z6288 u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4124 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1229 u84 84),(R (R Z5136 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2164,Z5662,Z2164,Z2164⟩,⟨(R Z3121 u116 116),(R Z6536 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z517 u43 43),Z4440,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1566,Z5248,Z1566,Z1566⟩,⟨(R Z2342 u110 110),Z5773,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3372,Z6889,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z746 71),(R Z4769 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,Z5448,Z1726,Z1726⟩,⟨(R u121 Z2548 121),Z6030,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,Z7337,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1101 u30 30),(R (R Z5063 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1977,(R (R Z5577 u93 93) u117 117),Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z6344 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4172 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,(R (R Z5156 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z5689 u117 117),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨(R u126 Z3206 126),(R Z6584 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z561,Z4528,Z561,Z561⟩,⟨(R Z1601 u93 93),Z5270,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2423 u43 43),(R Z5828 u117 117),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3420,(R Z6957 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z798 78),(R Z4805 u76 76),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1754,Z5472,Z1754,Z1754⟩,⟨Z2620,(R Z6084 u104 104),Z2620,Z2620⟩,⟨Z3614,Z7508,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3866,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1132 7),(R (R Z5097 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,Z5606,Z2052,Z2052⟩,⟨(R u121 Z2963 121),(R Z6394 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4232,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1386,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1386,Z1386⟩,⟨Z2262,Z5712,Z2262,Z2262⟩,⟨Z3260,(R Z6688 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u78 Z679 78),(R Z4636 u117 117),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1639,(R Z5299 u117 117),Z1639,Z1639⟩,⟨(R u107 Z2444 107),(R Z5858 u117 117),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3470,(R Z7072 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z854 65),(R Z4827 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5502,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2722,(R Z6162 u116 116),Z2722,Z2722⟩,⟨Z3675,(R Z7593 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3741,(R (R Z7736 u28 28) u104 104),(R u1 Z11 1)⟩,⟨Z943,(R (R Z4855 u76 76) u117 117),Z943,Z943⟩,⟨Z1879,(R Z5531 u93 93),Z1879,Z1879⟩,⟨Z2839,Z6238,Z2839,Z2839⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z3996 u76 76) u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1182,(R (R Z5121 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2141,Z5641,Z2141,Z2141⟩,⟨(R u121 Z3059 121),(R Z6476 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z436,(R Z4396 u93 93),Z436,Z436⟩,⟨(R Z1472 u30 30),(R Z5234 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2308,(R Z5749 u117 117),Z2308,Z2308⟩,⟨Z3325,(R Z6839 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z5432,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z5992 u28 28),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3527,(R Z7254 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R (R Z7768 u28 28) u116 116),(R u65 Z33 65)⟩,⟨(R Z1072 u117 117),(R Z4889 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1928,(R Z5561 u93 93),Z1928,Z1928⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z6300,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4137 u20 20) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5141 u20 20) u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2183 u110 110),Z5667,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6550 u28 28) u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u107 Z532 107),Z4448,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1572,(R Z5254 u117 117),Z1572,Z1572⟩,⟨Z2347,Z5778,Z2347,Z2347⟩,⟨Z3378,Z6893,Z3378,Z3378⟩⟩,⟨⟨Z754,(R Z4774 u76 76),Z754,Z754⟩,⟨Z1735,Z5453,Z1735,Z1735⟩,⟨(R Z2581 u58 58),Z6040,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3575,(R Z7393 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1107,(R (R Z5068 u20 20) u84 84),Z1107,Z1107⟩,⟨(R u7 Z1992 7),(R (R Z5583 u93 93) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),Z6360,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,(R (R Z4183 u20 20) u84 84),Z334,Z334⟩,⟨(R Z1365 u28 28),(R (R (R Z5168 u20 20) u84 84) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z5694 u117 117),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3231,(R Z6596 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R Z572 u28 28),Z4551,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1605 u93 93),Z5276,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u107 Z2428 107),Z5838,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3427,Z6978,Z3427,Z3427⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4809 u76 76) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1758,(R Z5484 u117 117),Z1758,Z1758⟩,⟨(R u99 Z2655 99),(R Z6096 u116 116),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3619,(R Z7522 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3875,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1141 7),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2056 u56 56),Z5611,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6410 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4240 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1391,(R (R (R Z5189 u20 20) u84 84) u117 117),Z1391,Z1391⟩,⟨(R u107 Z2271 107),Z5725,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6708,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u78 Z684 78),Z4652,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1644,Z5305,Z1644,Z1644⟩,⟨Z2455,(R Z5865 u117 117),Z2455,Z2455⟩,⟨Z3488,(R (R Z7132 u28 28) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u26 Z873 26),(R Z4832 u76 76),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1831,(R Z5511 u93 93),Z1831,Z1831⟩,⟨Z2735,Z6176,Z2735,Z2735⟩,⟨Z3691,Z7601,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3753,(R Z7740 u28 28),(R u1 Z16 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4863 u76 76),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1894,(R Z5536 u93 93),Z1894,Z1894⟩,⟨Z2851,Z6252,Z2851,Z2851⟩⟩,⟨⟨(R u78 Z287 78),(R Z4019 u76 76),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5126 u20 20) u84 84),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2149,(R Z5648 u117 117),Z2149,Z2149⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6488 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4407 u93 93) u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1553,Z5239,Z1553,Z1553⟩,⟨Z2318,Z5763,Z2318,Z2318⟩,⟨Z3339,(R (R Z6846 u28 28) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5437,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2507,Z6008,Z2507,Z2507⟩,⟨Z3546,(R Z7288 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R Z4897 u76 76),Z1076,Z1076⟩,⟨Z1937,(R Z5566 u93 93),Z1937,Z1937⟩,⟨(R u57 Z2939 57),(R Z6312 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4160 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5146 u20 20) u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2188 u110 110),Z5680,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u62 Z3181 62),(R Z6558 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z547,Z4467,Z547,Z547⟩,⟨Z1584,Z5260,Z1584,Z1584⟩,⟨(R u62 Z2360 62),Z5788,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3385,Z6898,Z3385,Z3385⟩⟩,⟨⟨Z777,(R (R Z4780 u76 76) u117 117),Z777,Z777⟩,⟨Z1743,Z5459,Z1743,Z1743⟩,⟨(R Z2586 u58 58),Z6052,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3593,(R Z7413 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1116,(R (R (R Z5088 u20 20) u84 84) u93 93),Z1116,Z1116⟩,⟨(R u71 Z2018 71),Z5591,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),Z6366,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4199 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,(R (R Z5173 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2254,Z5700,Z2254,Z2254⟩,⟨(R Z3235 u64 64),(R Z6656 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z620 u14 14),Z4565,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5288 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2434 107),(R Z5843 u117 117),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3437,(R Z6992 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4815 u76 76) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1762,(R Z5490 u117 117),Z1762,Z1762⟩,⟨(R u99 Z2659 99),Z6112,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3635,(R Z7558 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3879,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2105 u43 43),Z5625,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u57 Z3022 57),(R Z6432 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4316 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5216,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2279,Z5731,Z2279,Z2279⟩,⟨(R u126 Z3302 126),(R Z6721 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z692 78),Z4687,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1651,Z5312,Z1651,Z1651⟩,⟨Z2461,Z5960,Z2461,Z2461⟩,⟨Z3498,Z7141,Z3498,Z3498⟩⟩,⟨⟨Z909,(R Z4839 u76 76),Z909,Z909⟩,⟨Z1835,(R Z5516 u93 93),Z1835,Z1835⟩,⟨Z2743,Z6188,Z2743,Z2743⟩,⟨Z3703,(R Z7648 u28 28),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R (R Z7757 u28 28) u116 116),(R u65 Z21 65)⟩,⟨Z1023,(R Z4877 u76 76),Z1023,Z1023⟩,⟨Z1902,(R Z5543 u93 93),Z1902,Z1902⟩,⟨(R u120 Z2859 120),Z6272,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z292,(R Z4027 u76 76),Z292,Z292⟩,⟨Z1222,(R (R Z5131 u20 20) u84 84),Z1222,Z1222⟩,⟨(R Z2159 u58 58),Z5655,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3116,(R Z6516 u104 104),Z3116,Z3116⟩⟩,⟨⟨Z496,(R Z4420 u93 93),Z496,Z496⟩,⟨Z1557,(R Z5243 u117 117),Z1557,Z1557⟩,⟨Z2332,Z5768,Z2332,Z2332⟩,⟨Z3353,Z6885,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,Z5442,Z1712,Z1712⟩,⟨(R u121 Z2535 121),Z6020,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,(R Z7322 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3806,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R (R (R Z5059 u20 20) u84 84) u93 93),Z1082,Z1082⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5571 u93 93),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z2943 57),(R Z6330 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4167 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5151 u20 20) u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u107 (R u99 Z2220 99) 107),Z5685,(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨(R u126 Z3195 126),(R Z6566 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z553,Z4488,Z553,Z553⟩,⟨Z1589,(R Z5264 u117 117),Z1589,Z1589⟩,⟨Z2401,Z5821,Z2401,Z2401⟩,⟨Z3412,Z6920,Z3412,Z3412⟩⟩,⟨⟨Z783,(R Z4800 u76 76),Z783,Z783⟩,⟨Z1750,Z5467,Z1750,Z1750⟩,⟨(R Z2611 u118 118),Z6070,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3609,(R Z7452 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1126 u118 118),(R (R Z5092 u20 20) u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2023 71),Z5600,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2959 121),(R Z6382 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4208,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1378,(R (R Z5178 u20 20) u84 84),Z1378,Z1378⟩,⟨Z2258,Z5707,Z2258,Z2258⟩,⟨Z3256,Z6672,Z3256,Z3256⟩⟩,⟨⟨(R u78 Z626 78),Z4623,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1633,(R Z5294 u117 117),Z1633,Z1633⟩,⟨(R u107 Z2439 107),(R Z5849 u117 117),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3446,(R Z7032 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4820 u76 76) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1797 99),(R Z5495 u117 117),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2674,(R Z6130 u28 28),Z2674,Z2674⟩,⟨Z3661,(R Z7588 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3883,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z5631,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3045 121),(R Z6444 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4347,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5224 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2294 u76 76),Z5736,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 Z3306 126),Z6755,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4696 u117 117),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1655,(R Z5423 u93 93),Z1655,Z1655⟩,⟨Z2469,Z5970,Z2469,Z2469⟩,⟨Z3505,Z7182,Z3505,Z3505⟩⟩,⟨⟨(R Z915 u90 90),(R Z4844 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1839 u35 35),(R Z5521 u93 93),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u62 Z2780 62),Z6200,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3712,(R Z7676 u116 116),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,(R Z7728 u116 116),(R u1 Z6 1)⟩,⟨(R Z940 u20 20),(R Z4852 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5527 u93 93),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2825,(R Z6228 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3983 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5117 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z5637,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6460,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4383 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1469 u30 30),(R Z5230 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2302,(R Z5743 u117 117),Z2302,Z2302⟩,⟨Z3322,(R Z6791 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z710 7),Z4732,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R Z5429 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2487,Z5984,Z2487,Z2487⟩,⟨Z3522,(R Z7248 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,(R (R Z7764 u28 28) u116 116),(R u65 Z30 65)⟩,⟨Z1046,(R Z4884 u76 76),Z1046,Z1046⟩,⟨Z1924,(R Z5550 u93 93),Z1924,Z1924⟩,⟨(R u120 Z2913 120),Z6292,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4131 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1235,(R (R Z5137 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2166,Z5664,Z2166,Z2166⟩,⟨Z3124,(R Z6538 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R Z518 u43 43),Z4441,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1568,Z5250,Z1568,Z1568⟩,⟨(R Z2344 u110 110),Z5774,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3373,Z6890,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4770 u76 76) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,Z5449,Z1729,Z1729⟩,⟨(R Z2556 u117 117),Z6031,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3570,(R Z7341 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1102 u30 30),(R (R Z5065 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1981 7),(R Z5579 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6348,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4173 u20 20) u84 84) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1359,(R (R Z5165 u20 20) u84 84),Z1359,Z1359⟩,⟨(R u107 Z2228 107),Z5691,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R (R Z3210 u110 110) u118 118) 126),Z6588,(R u126 (R (R Z3210 u110 110) u118 118) 126),(R u126 (R (R Z3210 u110 110) u118 118) 126)⟩⟩,⟨⟨Z564,Z4536,Z564,Z564⟩,⟨(R Z1602 u93 93),Z5271,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2425,(R Z5833 u117 117),Z2425,Z2425⟩,⟨Z3422,(R Z6961 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z799 78),(R Z4806 u76 76),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1755,Z5481,Z1755,Z1755⟩,⟨(R Z2634 u35 35),Z6090,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3615,(R Z7510 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z163,Z3868,Z163,Z163⟩,⟨(R u7 Z1135 7),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u56 56),Z5607,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2964 121),Z6400,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4236,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1388,(R (R Z5185 u20 20) u84 84),Z1388,Z1388⟩,⟨(R Z2267 u43 43),(R Z5713 u117 117),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3261,(R Z6696 u116 116),Z3261,Z3261⟩⟩,⟨⟨(R u78 Z680 78),Z4643,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1640,Z5301,Z1640,Z1640⟩,⟨(R u107 Z2446 107),(R Z5859 u117 117),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3471,(R Z7080 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z856 65),(R Z4828 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,(R Z5505 u117 117),Z1818,Z1818⟩,⟨Z2723,(R Z6164 u116 116),Z2723,Z2723⟩,⟨Z3677,(R Z7594 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3749,(R Z7737 u28 28),(R u1 Z12 1)⟩,⟨Z958,(R Z4857 u76 76),Z958,Z958⟩,⟨Z1885,(R Z5532 u93 93),Z1885,Z1885⟩,⟨(R Z2848 u56 56),Z6240,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z269 u14 14),(R Z3997 u76 76),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1184,(R (R Z5122 u20 20) u84 84),Z1184,Z1184⟩,⟨Z2143,Z5642,Z2143,Z2143⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6480,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z440,(R Z4399 u93 93),Z440,Z440⟩,⟨(R u126 Z1541 126),Z5235,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2310,Z5752,Z2310,Z2310⟩,⟨Z3326,(R (R Z6843 u28 28) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z5433,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2503 u110 110),Z5996,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3530,(R (R Z7255 u28 28) u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3782,(R Z7792 u116 116),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z4890 u76 76) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1931,(R (R Z5562 u93 93) u117 117),Z1931,Z1931⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6304,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4139 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1248 57),(R (R Z5142 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2185 u110 110),(R Z5668 u117 117),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6554 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4455 u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1574,Z5256,Z1574,Z1574⟩,⟨(R u62 Z2351 62),Z5782,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3380,Z6895,Z3380,Z3380⟩⟩,⟨⟨Z758,(R Z4777 u76 76),Z758,Z758⟩,⟨Z1738,Z5454,Z1738,Z1738⟩,⟨(R Z2582 u58 58),Z6042,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3579,(R Z7401 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1108,Z1108⟩,⟨(R u7 Z1993 7),(R Z5586 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),(R Z6362 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4184 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1368,(R (R Z5170 u20 20) u84 84),Z1368,Z1368⟩,⟨(R u107 Z2238 107),Z5696,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3232 u64 64),Z6600,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z599,Z4552,Z599,Z599⟩,⟨Z1606,Z5285,Z1606,Z1606⟩,⟨Z2430,(R Z5839 u117 117),Z2430,Z2430⟩,⟨Z3428,(R Z6980 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z811,(R Z4812 u76 76),Z811,Z811⟩,⟨Z1759,Z5487,Z1759,Z1759⟩,⟨(R u99 Z2656 99),Z6098,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3620,(R (R Z7526 u28 28) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3876,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R Z5613 u117 117),Z2083,Z2083⟩,⟨Z3018,(R Z6412 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z386 u104 104),Z4248,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1392,(R (R Z5192 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u107 Z2273 107),Z5726,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3293 126),(R Z6710 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4659 u117 117),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1646,Z5306,Z1646,Z1646⟩,⟨Z2456,(R Z5871 u117 117),Z2456,Z2456⟩,⟨Z3489,(R Z7134 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z4834 u76 76) u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1832,(R Z5513 u93 93),Z1832,Z1832⟩,⟨Z2738,Z6178,Z2738,Z2738⟩,⟨Z3692,(R Z7628 u116 116),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3754,(R Z7744 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z4864 u76 76) u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1897,(R Z5537 u93 93),Z1897,Z1897⟩,⟨(R u120 Z2856 120),(R Z6254 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4020 u76 76),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1210,(R (R Z5127 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2151,(R Z5649 u117 117),Z2151,Z2151⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6492,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4408 u93 93) u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1554,Z5240,Z1554,Z1554⟩,⟨Z2319,(R Z5764 u117 117),Z2319,Z2319⟩,⟨Z3341,(R Z6847 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5438,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u57 Z2509 57),(R Z6010 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,Z7295,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3801,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R (R Z4899 u76 76) u117 117),Z1077,Z1077⟩,⟨Z1945,(R Z5567 u93 93),Z1945,Z1945⟩,⟨(R u57 Z2940 57),Z6316,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4161 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u26 Z1296 26),(R (R Z5147 u20 20) u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u107 Z2216 107),Z5681,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u62 Z3182 62),(R Z6560 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z548,Z4472,Z548,Z548⟩,⟨Z1585,Z5261,Z1585,Z1585⟩,⟨(R u62 Z2362 62),Z5817,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3386,(R Z6899 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z779 u14 14),(R Z4782 u76 76),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1744,(R Z5460 u117 117),Z1744,Z1744⟩,⟨Z2596,Z6056,Z2596,Z2596⟩,⟨Z3594,(R Z7418 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1119,(R (R Z5089 u20 20) u84 84),Z1119,Z1119⟩,⟨(R u71 Z2019 71),Z5592,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z6368,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4200 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1373,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1373,Z1373⟩,⟨Z2255,Z5701,Z2255,Z2255⟩,⟨Z3247,Z6660,Z3247,Z3247⟩⟩,⟨⟨(R Z621 u14 14),(R Z4575 u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5290,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2435,Z5845,Z2435,Z2435⟩,⟨Z3441,(R (R Z6996 u28 28) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4816 u76 76) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,Z5492,Z1763,Z1763⟩,⟨(R Z2661 u116 116),Z6114,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3637,(R Z7562 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3880,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5626,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3029 57),Z6436,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4319,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5218 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2280,Z5732,Z2280,Z2280⟩,⟨(R u126 Z3303 126),(R Z6738 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z695 78),Z4688,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1652,(R Z5418 u93 93),Z1652,Z1652⟩,⟨Z2463,Z5962,Z2463,Z2463⟩,⟨Z3500,(R Z7158 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4841 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1836,(R (R Z5517 u93 93) u117 117),Z1836,Z1836⟩,⟨Z2744,Z6192,Z2744,Z2744⟩,⟨Z3707,(R Z7649 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R (R Z7759 u28 28) u104 104),(R u65 Z22 65)⟩,⟨Z1027,(R Z4878 u76 76),Z1027,Z1027⟩,⟨Z1919,(R Z5544 u93 93),Z1919,Z1919⟩,⟨(R u120 Z2860 120),(R Z6276 u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4028 u76 76),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u120 Z1223 120),(R (R Z5132 u20 20) u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2160 u58 58),Z5656,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3118 u116 116),Z6520,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z499,Z4428,Z499,Z499⟩,⟨Z1558,Z5245,Z1558,Z1558⟩,⟨Z2334,Z5769,Z2334,Z2334⟩,⟨Z3355,Z6886,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1720,Z5444,Z1720,Z1720⟩,⟨(R u121 Z2541 121),(R Z6022 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,Z7326,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3808,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1083,(R (R Z5060 u20 20) u84 84),Z1083,Z1083⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R Z5572 u93 93),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2944 57),(R Z6332 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4168 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5152 u20 20) u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2222 107),Z5686,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3199 126),(R Z6568 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z555,Z4511,Z555,Z555⟩,⟨Z1597,Z5266,Z1597,Z1597⟩,⟨Z2404,Z5822,Z2404,Z2404⟩,⟨Z3413,Z6926,Z3413,Z3413⟩⟩,⟨⟨(R u78 Z787 78),(R Z4801 u76 76),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1751,Z5468,Z1751,Z1751⟩,⟨(R (R Z2612 u116 116) u118 118),Z6078,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3610,Z7457,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1127 u118 118),(R (R Z5094 u20 20) u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2032,Z5601,Z2032,Z2032⟩,⟨(R u121 Z2960 121),Z6386,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4212,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1379,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1379,Z1379⟩,⟨Z2259,Z5709,Z2259,Z2259⟩,⟨Z3257,(R Z6676 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u78 Z629 78),Z4624,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1635,Z5296,Z1635,Z1635⟩,⟨(R u107 Z2440 107),Z5852,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3447,(R Z7043 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z5497,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2680,(R Z6132 u28 28),Z2680,Z2680⟩,⟨Z3663,(R Z7589 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3885,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5632,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3046 121),Z6448,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4356 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5225 u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2295,Z5737,Z2295,Z2295⟩,⟨Z3318,(R Z6762 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4715 u117 117),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1656,(R Z5424 u93 93),Z1656,Z1656⟩,⟨Z2472,Z5972,Z2472,Z2472⟩,⟨Z3506,(R Z7192 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4845 u76 76) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u99 Z1846 99),(R Z5522 u93 93),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u62 Z2781 62),Z6212,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3713,(R Z7683 u116 116),Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40629 ok40629)
