import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s34034 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15436177510) (lf 90117) (lf 90117)) (node (lf 127005338427555) (lf 900814489514475564) (lf 127005338427555) (lf 127005338427555)) (node (lf 130305886871693) (lf 1035951066443415642) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856929895) (lf 7674701306558673305632) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 95117487743109) (lf 94568469331996) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 918834385582129206) (lf 1450033) (lf 1450033)) (node (lf 6241820741) (lf 7453160220494521352200) (lf 6241820741) (lf 6241820741)) (node (lf 140754200363192) (lf 1044949475108126800) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 14295408787) (lf 963856088204754972) (lf 14295408787) (lf 14295408787)) (node (lf 1581121) (lf 1026926274868363328) (lf 1581121) (lf 1581121)) (node (lf 6510338079) (lf 8191029985643268849676) (lf 6510338079) (lf 6510338079)) (lf 3244331)) (node (node (lf 6375596059) (lf 136352864600136) (lf 6375596059) (lf 6375596059)) (node (lf 14430052547) (lf 9150548943038434689100) (lf 14430052547) (lf 14430052547)) (node (lf 1044961022799544484) (lf 8781650059574266019860) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3424615))) (node (node (node (lf 1597587) (lf 100061598367755) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 8412670155297269645356) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 1035951066711900256) (lf 7449747535) (lf 7449747535)) (node (lf 62129454063665) (lf 8560145024297365651492) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81605370723245044590002182) (lf 7895981168451274506268) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416491669) (lf 963870382929657910) (lf 12416491669) (lf 12416491669)) (node (lf 16577716439) (lf 6493992579054663139336) (lf 16577716439) (lf 16577716439)) (lf 17249018049)) (node (node (lf 117659959279767) (lf 8486529180390187106332) (lf 117659959279767) (lf 117659959279767)) (node (lf 141300197630113) (lf 7822338331533634011208) (lf 141300197630113) (lf 141300197630113)) (node (lf 6510338129) (lf 855785093665898508) (lf 6510338129) (lf 6510338129)) (lf 3350935)) (node (node (lf 4362346527) (lf 14227996756) (lf 4362346527) (lf 4362346527)) (node (lf 57729796874309) (lf 1035940071998275660) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 6494019608349008805910) (lf 16577847527) (lf 16577847527)) (lf 3457393))) (node (node (node (lf 11074117765) (lf 112156226453515) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 1116987273641672748) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843418185) (lf 999887086058979360) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859795) (lf 1071957877793341482) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 7822284264148849655836) (lf 5435957261) (lf 5435957261)) (node (lf 135801968320663) (lf 1116992771199991862) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120967241) (lf 8560145008904202862600) (lf 8120967241) (lf 8120967241)) (lf 3260685)) (node (node (lf 10671595675) (lf 11543642156) (lf 10671595675) (lf 10671595675)) (node (lf 15235375299) (lf 963880278534307912) (lf 15235375299) (lf 15235375299)) (node (lf 9445746397716005126304) (lf 8781695091172493295628) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3391821)) (node (node (lf 1008911880453079196) (lf 15033253984) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 114912455598217) (lf 1117009263874228308) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196226605860044872) (lf 8781505945485701529622) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3441021))) (node (node (node (lf 13422952585) (lf 117657073172566) (lf 13422952585) (lf 13422952585)) (node (lf 3154468903) (lf 7822284278442500816950) (lf 3154468903) (lf 3154468903)) (node (lf 8265082710607389065360) (lf 6124985639985762959368) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130775) (lf 8781650074967428808752) (lf 16712130775) (lf 16712130775))) (node (node (lf 7674638256168252833928) (lf 9150485866255372320796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4362575917) (lf 918839884616663104) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 828743704692031500) (lf 6510321749) (lf 6510321749)) (lf 3375389)) (node (node (lf 121506572230805) (lf 12885639232) (lf 121506572230805) (lf 121506572230805)) (node (lf 125907840344261) (lf 9150620998433449492552) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280612) (lf 7010483405318030360596) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473755)) (node (node (lf 1315075282931302404) (lf 8264961094718503436332) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 44535388921869) (lf 1035945568885227606) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 8560027928508030550048) (lf 1941613) (lf 1941613)) (lf 963856091493089308)))) (node (node (node (node (lf 286731) (lf 917515) (lf 286731) (lf 286731)) (node (lf 126455515504802) (lf 9150485875051465343020) (lf 126455515504802) (lf 126455515504802)) (node (lf 121510062301325) (lf 1035953265466703962) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584210991) (lf 8191237162221244547104) (lf 7584210991) (lf 7584210991))) (node (node (lf 95118293049477) (lf 116558702215196) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446929) (lf 9150503894947532996662) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510330785941) (lf 6272586614173472079880) (lf 121510330785941) (lf 121510330785941)) (node (lf 761917) (lf 8560172060188781084734) (lf 761917) (lf 761917))) (node (node (lf 14295408773) (lf 963856089681149980) (lf 14295408773) (lf 14295408773)) (node (lf 1441187619047702560) (lf 1116998268757950528) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 105784551419033653416149022) (lf 828750301761896460) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3440941)) (node (node (lf 10805829787) (lf 123158993305676) (lf 10805829787) (lf 10805829787)) (node (lf 15503909065) (lf 112157300310092) (lf 15503909065) (lf 15503909065)) (node (lf 61029942616103) (lf 7010483406417541988374) (lf 61029942616103) (lf 61029942616103)) (lf 3359083))) (node (node (node (lf 872488965) (lf 900825487919087680) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 9150539918246993887276) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 1117015860944126048) (lf 14027448523) (lf 14027448523)) (node (lf 13577312604388730732592) (lf 855785095410728998) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1695889) (lf 8486276978811053899804) (lf 1695889) (lf 1695889)) (node (lf 1343636) (lf 1026920777310224438) (lf 1343636) (lf 1343636)) (node (lf 8120885333) (lf 6494019600652427411464) (lf 8120885333) (lf 8120885333)) (lf 3318163)) (node (node (lf 188437) (lf 1116978477548830748) (lf 188437) (lf 188437)) (node (lf 1153027620231053472) (lf 918844282260521032) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6510223393) (lf 999900281742016524) (lf 6510223393) (lf 6510223393)) (lf 3473729)) (node (node (lf 53330676293661) (lf 125358687682646) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259970569) (lf 1117004865827897420) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 7453277321781414592534) (lf 1908841) (lf 1908841)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 112157300195339) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 1008900882047959084) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901283135817486237712) (lf 999910175803162698) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958549) (lf 855785096081817648) (lf 958549) (lf 958549))) (node (node (lf 5436088337) (lf 8412580074508629049372) (lf 5436088337) (lf 5436088337)) (node (lf 1107986675685179542) (lf 900825484630753344) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 52233044189259) (lf 8560172030501967134728) (lf 52233044189259) (lf 52233044189259)) (lf 3211535)) (node (node (lf 1286173) (lf 117659958689846) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 109958277054536) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 7010438369321756573716) (lf 6913040483) (lf 6913040483)) (lf 3211601)) (node (node (lf 1335331) (lf 15301689444) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 9150593983432754987092) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 8781532967083465801750) (lf 136904835899593) (lf 136904835899593)) (lf 3359103))) (node (node (node (lf 221195) (lf 123154631229530) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 8412580088802280210486) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229187940496) (lf 7231790284410349322248) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577650871) (lf 936853188446388286) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812127763) (lf 8412634117704157593628) (lf 1812127763) (lf 1812127763)) (node (lf 4362592311) (lf 8412670166292385923136) (lf 4362592311) (lf 4362592311)) (node (lf 6241820701) (lf 7674512144379207122956) (lf 6241820701) (lf 6241820701)) (lf 3522845)) (node (node (lf 720662262378037388) (lf 12885770304) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907571875973) (lf 7896161338824648720460) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307766132963) (lf 7010501419716539875348) (lf 130307766132963) (lf 130307766132963)) (lf 3318163)) (node (node (lf 125905692565667) (lf 7527136367765052981292) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 8412724221582542372950) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742765) (lf 7453250305681208459296) (lf 7315742765) (lf 7315742765)) (lf 85769020735499)))) (node (node (node (node (lf 1138821) (lf 16644137080) (lf 1138821) (lf 1138821)) (node (lf 10994466657705893576714) (lf 8265060173910305767468) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8117504253868195217548) (lf 126450951569498) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040902830) (lf 8560226086891635212320) (lf 16040902830) (lf 16040902830))) (node (node (lf 6346382602072256233604) (lf 126454307012636) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 8412670160794827784246) (lf 106114751783085) (lf 106114751783085)) (node (lf 120960574963860) (lf 828750301493461000) (lf 120960574963860) (lf 120960574963860)) (node (lf 1941725) (lf 8781560013969997512772) (lf 1941725) (lf 1941725))) (node (node (lf 5838921751) (lf 85769021243420) (lf 5838921751) (lf 5838921751)) (node (lf 106115691389105) (lf 1008911877164236864) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926440472734) (lf 8560027917512914272268) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3211569)) (node (node (lf 10671579287) (lf 13691125836) (lf 10671579287) (lf 10671579287)) (node (lf 15503909071) (lf 1008918473831350348) (lf 15503909071) (lf 15503909071)) (node (lf 15638257891) (lf 8781370837496880168982) (lf 15638257891) (lf 15638257891)) (lf 3506539))) (node (node (node (lf 2483134469) (lf 1008911876090232843) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307651620) (lf 963864885371519020) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1695947) (lf 125351842627684) (lf 1695947) (lf 1695947)) (node (lf 958515) (lf 999900283486847014) (lf 958515) (lf 958515))) (node (node (lf 1433759) (lf 7379517370382741323804) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578646) (lf 8486511180285328752694) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120885321) (lf 8560081958509419560968) (lf 8120885321) (lf 8120885321)) (lf 3178761)) (node (node (lf 2214764553) (lf 112161729380396) (lf 2214764553) (lf 2214764553)) (node (lf 1614019) (lf 8265096218100487585864) (lf 1614019) (lf 1614019)) (node (lf 141302345490641) (lf 7453367388276404027404) (lf 141302345490641) (lf 141302345490641)) (lf 3227973)) (node (node (lf 106113677910173) (lf 15033172058) (lf 106113677910173) (lf 106113677910173)) (node (lf 7047028745) (lf 963886875604074580) (lf 7047028745) (lf 7047028745)) (node (lf 66528037642343) (lf 855785094336987158) (lf 66528037642343) (lf 66528037642343)) (lf 3449251))) (node (node (node (lf 319495) (lf 116555346771979) (lf 319495) (lf 319495)) (node (lf 1062946280693907596) (lf 1026915280557473836) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912858317001) (lf 6051162634893771505672) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147479) (lf 1071957878195994672) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 9150449837458353291292) (lf 11879456909) (lf 11879456909)) (node (lf 136902151184567) (lf 900825485704495168) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765570287955624935450) (lf 8781695088973470040072) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3326223)) (node (node (lf 18143888187405) (lf 126456051843126) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681115943860034904068) (lf 1008916275210747976) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369789635) (lf 8559964871516177481748) (lf 15369789635) (lf 15369789635)) (lf 3375445)) (node (node (lf 11208532131) (lf 15435956326) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 9150611997831264501844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080093896) (lf 828750302701420570) (lf 136355080093896) (lf 136355080093896)) (lf 3473791))) (node (node (node (lf 1269899) (lf 7516930059) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 9150449851752004452406) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 8781316786604770230280) (lf 6107619411) (lf 6107619411)) (node (lf 141303956300009) (lf 909834889216999492) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10403111059) (lf 7896161312436369653788) (lf 10403111059) (lf 10403111059)) (node (lf 12953575607) (lf 9150539929242110165056) (lf 12953575607) (lf 12953575607)) (node (lf 15101304989) (lf 6051207673089068548108) (lf 15101304989) (lf 15101304989)) (lf 3162407)) (node (node (lf 990879889489035404) (lf 116561655005256) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377182341) (lf 8486457149184428113996) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497681061) (lf 7010555462912068419604) (lf 130307497681061) (lf 130307497681061)) (lf 3375461)) (node (node (lf 125905692565637) (lf 8412580083304722071596) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344827939107644646129676) (lf 9150593984532266614870) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 8781442900588476366880) (lf 7315693645) (lf 7315693645)) (lf 12885426187)))) (node (node (node (node (lf 1204363) (lf 1026915279751708683) (lf 1204363) (lf 1204363)) (node (lf 11611234467) (lf 9150503889449974857772) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898083468) (lf 136347495776346) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407076245678) (lf 8781695102167609573408) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046286980775231620) (lf 7084324429206577840156) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318457409680) (lf 9150539923744552026166) (lf 97318457409680) (lf 97318457409680)) (node (lf 1761367) (lf 8191075019440519381000) (lf 1761367) (lf 1761367)) (node (lf 210014640652350) (lf 8560289163674697580624) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 118209782210711) (lf 8486511165991677591580) (lf 118209782210711) (lf 118209782210711)) (node (lf 141300197744801) (lf 1026926275673751616) (lf 141300197744801) (lf 141300197744801)) (node (lf 122609909481630) (lf 8560054939110678544396) (lf 122609909481630) (lf 122609909481630)) (lf 3326257)) (node (node (lf 14966579351) (lf 123159530176596) (lf 14966579351) (lf 14966579351)) (node (lf 126458200178888) (lf 1026932872340865100) (lf 126458200178888) (lf 126458200178888)) (node (lf 16577798375) (lf 7674584207470803320854) (lf 16577798375) (lf 16577798375)) (lf 3342703))) (node (node (node (lf 10000343173) (lf 918844280247222283) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 1026915279752085548) (lf 97318390292645) (lf 97318390292645)) (node (lf 1958095) (lf 1117019159479058534) (lf 1958095) (lf 1958095)) (node (lf 679987) (lf 8781559997477323096102) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 8264961085922410414108) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 1026920777712959542) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967253) (lf 936849886690279432) (lf 8120967253) (lf 8120967253)) (lf 3326217)) (node (node (lf 1269787) (lf 123156845821996) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 9150539933640156676168) (lf 1663171) (lf 1663171)) (node (lf 141302345375905) (lf 8560199054298754662412) (lf 141302345375905) (lf 141302345375905)) (lf 3244363)) (node (node (lf 123708011454621) (lf 917594) (lf 123708011454621) (lf 123708011454621)) (node (lf 15638077641) (lf 1026937269984641108) (lf 15638077641) (lf 15638077641)) (node (lf 62129454227529) (lf 1071957876451164182) (lf 62129454227529) (lf 62129454227529)) (lf 3219847))) (node (node (node (lf 9664798852) (lf 117653784674311) (lf 9664798852) (lf 9664798852)) (node (lf 3288719403) (lf 1116987273641803820) (lf 3288719403) (lf 3288719403)) (node (lf 114912724066449) (lf 7453115184498247565320) (lf 114912724066449) (lf 114912724066449)) (node (lf 974903) (lf 8781560002974881234992) (lf 974903) (lf 974903))) (node (node (lf 14026940553) (lf 900805693421453340) (lf 14026940553) (lf 14026940553)) (node (lf 1556650) (lf 918839883140268096) (lf 1556650) (lf 1556650)) (node (lf 6510321755) (lf 6051198665889813790732) (lf 6510321755) (lf 6510321755)) (lf 3162395)) (node (node (lf 85837127663781805736230924) (lf 109964048269376) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117111747289283) (lf 1026930673720262728) (lf 117111747289283) (lf 117111747289283)) (node (lf 1035953273856082082) (lf 7010456383720266088468) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3490133)) (node (node (lf 15235080355) (lf 16643981424) (lf 15235080355) (lf 15235080355)) (node (lf 113263389532298) (lf 1117009263874359380) (lf 113263389532298) (lf 113263389532298)) (node (lf 13355938164705535475754) (lf 7453250302382673575962) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 819740897712504843))) (node (node (node (lf 42334217805837) (lf 125351842578443) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 8265042165009354391606) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 6272568599774962565128) (lf 14430134467) (lf 14430134467)) (node (lf 140754200477928) (lf 936859785516154954) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1220629) (lf 8486457122796149047324) (lf 1220629) (lf 1220629)) (node (lf 106115691372703) (lf 963875880487796800) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 7010438364923710062604) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 4228128799) (lf 125357748158536) (lf 4228128799) (lf 4228128799)) (node (lf 8412670170696942895236) (lf 963882476483821644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474179749) (lf 8560145015501272629268) (lf 128108474179749) (lf 128108474179749)) (lf 3506533)) (node (node (lf 10846928735012479320070) (lf 9150449846254446313516) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130306155323595) (lf 117655261233238) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906676909) (lf 936849888300892192) (lf 15906676909) (lf 15906676909)) (lf 737291))))) (node (node (node (node (node (lf 286725) (lf 868363) (lf 286725) (lf 286725)) (node (lf 127005875298467) (lf 8265042159511796252716) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301381) (lf 123152416637018) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211051) (lf 8191210140623480274976) (lf 7584211051) (lf 7584211051))) (node (node (lf 95118293082253) (lf 105563585773596) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416622125) (lf 8265060179407863906358) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704818709) (lf 7674521149379438624776) (lf 5704818709) (lf 5704818709)) (node (lf 958525) (lf 1044957171689521246) (lf 958525) (lf 958525))) (node (node (lf 10537312389) (lf 8265105201110486532124) (lf 10537312389) (lf 10537312389)) (node (lf 35738356260913) (lf 1035933474257322048) (lf 35738356260913) (lf 35738356260913)) (node (lf 6376087639) (lf 828747003226963980) (lf 6376087639) (lf 6376087639)) (lf 3309867)) (node (node (lf 4228112407) (lf 116561923440716) (lf 4228112407) (lf 4228112407)) (node (lf 15503794371) (lf 1008918473160212556) (lf 15503794371) (lf 15503794371)) (node (lf 1062975421309026468) (lf 8781695095570539806740) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3457383))) (node (node (node (lf 1597603) (lf 1008906378532012043) (lf 1597603) (lf 1597603)) (node (lf 33538393350187) (lf 8486457131592242069548) (lf 33538393350187) (lf 33538393350187)) (node (lf 6375989323) (lf 1035951067114553440) (lf 6375989323) (lf 6375989323)) (node (lf 13577312605488510992464) (lf 8781695104366632828964) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1187979) (lf 774704903854850076) (lf 1187979) (lf 1187979)) (node (lf 1507492) (lf 963870383332311094) (lf 1507492) (lf 1507492)) (node (lf 14967038103) (lf 7010501413119470108680) (lf 14967038103) (lf 14967038103)) (lf 17248821441)) (node (node (lf 963870386419851410) (lf 1026906484061798428) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 869299194036617376) (lf 918844281186779208) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6510338081) (lf 882806691430170636) (lf 6510338081) (lf 6510338081)) (lf 3375425)) (node (node (lf 2214830097) (lf 136353669906516) (lf 2214830097) (lf 2214830097)) (node (lf 44535120437257) (lf 9150621000632472748108) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 828759098526138390) (lf 16040911015) (lf 16040911015)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 112159514902604) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 8412724198492798189612) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192781) (lf 101166881873968) (lf 62128917192781) (lf 62128917192781)) (node (lf 16510632146) (lf 8560145027595900534826) (lf 16510632146) (lf 16510632146))) (node (node (lf 3288473609) (lf 7896071240443822080028) (lf 3288473609) (lf 3288473609)) (node (lf 855785096552431766) (lf 7527172407557188288576) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 794697) (lf 8781505937789120135176) (lf 794697) (lf 794697)) (lf 3293453)) (node (node (lf 10537361555) (lf 136350985551916) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 963880278936961096) (lf 1613893) (lf 1613893)) (node (lf 1153045214564843680) (lf 5903633724897170210836) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3457357)) (node (node (lf 8265006124671624773776) (lf 15033303136) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128106595131529) (lf 8486511196778003169364) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835916005) (lf 7453367393773962166294) (lf 136904835916005) (lf 136904835916005)) (lf 3473789))) (node (node (node (lf 109960827576452) (lf 117655261069323) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228243499) (lf 7896071254737473241142) (lf 4228243499) (lf 4228243499)) (node (lf 941365585509941392) (lf 6272559592575707807752) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712130743) (lf 8781695110963702595632) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 7822338307344378200092) (lf 1204243) (lf 1204243)) (node (lf 4362575901) (lf 7896161332227578953792) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 7010429357724455305228) (lf 6510321741) (lf 6510321741)) (lf 3391773)) (node (node (lf 88521223348365) (lf 123158187999296) (lf 88521223348365) (lf 88521223348365)) (node (lf 112713432342661) (lf 109958679838792) (lf 112713432342661) (lf 112713432342661)) (node (lf 107598678058756990325784612) (lf 7674566191972782178324) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3490139)) (node (node (lf 10773348923200854310916) (lf 819749697295401004) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51132458688581) (lf 117654858448982) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584194667) (lf 828753601639006240) (lf 7584194667) (lf 7584194667)) (lf 85767946993675)))) (node (node (node (node (lf 286739) (lf 1138800) (lf 286739) (lf 286739)) (node (lf 126456052375714) (lf 7822338316140471222316) (lf 126456052375714) (lf 126456052375714)) (node (lf 130306155323533) (lf 125351439925338) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960551) (lf 8560172043696106668064) (lf 7449960551) (lf 7449960551))) (node (node (lf 112710479093893) (lf 10469720092) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215908654132681342992) (lf 7896161326730020814902) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 117112149942421) (lf 828747002958528520) (lf 117112149942421) (lf 117112149942421)) (node (lf 1711431637323710524) (lf 8191291221909447508030) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 954848892909928580) (lf 1008892084881145884) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11806208975238779502624) (lf 8412724209487914467392) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 123710025162959) (lf 7010483400919983849484) (lf 123710025162959) (lf 123710025162959)) (lf 3457325)) (node (node (lf 10805829783) (lf 125358016593996) (lf 10805829783) (lf 10805829783)) (node (lf 14430101699) (lf 112157702963276) (lf 14430101699) (lf 14430101699)) (node (lf 13208400242012188368994) (lf 7231844335302459260950) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3391851))) (node (node (node (lf 2483101701) (lf 954868679756480523) (lf 2483101701) (lf 2483101701)) (node (lf 33538393350181) (lf 963864884297777196) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712335) (lf 1117015860944175200) (lf 1712335) (lf 1712335)) (node (lf 974965) (lf 882806693175001126) (lf 974965) (lf 974965))) (node (node (lf 1302667) (lf 774704904928591900) (lf 1302667) (lf 1302667)) (node (lf 12349374612) (lf 100063075057718) (lf 12349374612) (lf 12349374612)) (node (lf 712789) (lf 828759097586614280) (lf 712789) (lf 712789)) (lf 3350935)) (node (node (lf 2214780937) (lf 100067101294636) (lf 2214780937) (lf 2214780937)) (node (lf 1153027619828400288) (lf 9150503904843137646664) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 12986944728738600452128) (lf 1044936278015803404) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3506497)) (node (node (lf 4362346513) (lf 126458199326806) (lf 4362346513) (lf 4362346513)) (node (lf 7047094345) (lf 963886874530332756) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243941) (lf 7674638250666331865110) (lf 62129454243941) (lf 62129454243941)) (lf 3375481))) (node (node (node (lf 7231862348606289805445) (lf 112159515033676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 9150593961442522431532) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901350691461298487312) (lf 1071971068376105040) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023543) (lf 882806693846089776) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 8486367050803601473564) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974220062870) (lf 8265042170506912530496) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52232909840411) (lf 8781532959386884407304) (lf 52232909840411) (lf 52232909840411)) (lf 3244303)) (node (node (lf 18143888236565) (lf 12214550582) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 1117002666804461640) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 7231799298206673846292) (lf 7181475939) (lf 7181475939)) (lf 3244369)) (node (node (lf 2617548835) (lf 15301738596) (lf 2617548835) (lf 2617548835)) (node (lf 58829174317131) (lf 8486529211176512684116) (lf 58829174317131) (lf 58829174317131)) (node (lf 136355080093924) (lf 7674755344256643710998) (lf 136355080093924) (lf 136355080093924)) (lf 3383707))) (node (node (node (lf 352267) (lf 125351037190151) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 8486367065097252634678) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 7453151213295266594824) (lf 1728595) (lf 1728595)) (node (lf 1117028512710705334) (lf 999903583229689918) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10134659219) (lf 918820093004709916) (lf 10134659219) (lf 10134659219)) (node (lf 4362592287) (lf 8486457142587358347328) (lf 4362592287) (lf 4362592287)) (node (lf 6241755165) (lf 8191020978444014092300) (lf 6241755165) (lf 6241755165)) (lf 3277089)) (node (node (lf 990879889489084564) (lf 12885819456) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125908377247941) (lf 954875277229064268) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474425541) (lf 828753600833699860) (lf 128108474425541) (lf 128108474425541)) (lf 3408225)) (node (node (lf 15369281699) (lf 7822284272944942678060) (lf 15369281699) (lf 15369281699)) (node (lf 59928551661581) (lf 8486511197877514797142) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194661) (lf 7674638256163890004000) (lf 7584194661) (lf 7584194661)) (lf 85769423388683)))) (node (node (node (node (lf 1204357) (lf 819749693805658123) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 8412634126500250615852) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707800064226900869260) (lf 126451354222682) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407076245678) (lf 8781587015776552484896) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7526974222789667537028) (lf 10469851164) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751766673) (lf 8486457137089800208438) (lf 106114751766673) (lf 106114751766673)) (node (lf 117112082825364) (lf 7010483398720960593928) (lf 117112082825364) (lf 117112082825364)) (node (lf 17181802716) (lf 8560226106682844512324) (lf 17181802716) (lf 17181802716))) (node (node (lf 84023517546408279781031942) (lf 85769423896604) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691389089) (lf 9150593972437638709312) (lf 106115691389089) (lf 106115691389089)) (node (lf 123160269340830) (lf 828753600296828940) (lf 123160269340830) (lf 123160269340830)) (lf 3244337)) (node (node (lf 12819095707) (lf 136353133035596) (lf 12819095707) (lf 12819095707)) (node (lf 117661570236610) (lf 1008918474234003532) (lf 117661570236610) (lf 117661570236610)) (node (lf 128108608643239) (lf 6272631657866327261206) (lf 128108608643239) (lf 128108608643239)) (lf 3539307))) (node (node (node (lf 4630618117) (lf 1026926274868150283) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307651596) (lf 963864885774172204) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966972619) (lf 1117018059967381604) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 1044936279760633894) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 7527091322972686172188) (lf 1695903) (lf 1695903)) (node (lf 105015777091751) (lf 1008906379203444790) (lf 105015777091751) (lf 105015777091751)) (node (lf 712777) (lf 855785093397463048) (lf 712777) (lf 712777)) (lf 3211529)) (node (node (lf 270357) (lf 116559775957036) (lf 270357) (lf 270357)) (node (lf 13624713411) (lf 8486457146985404858440) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 8560172032700990390284) (lf 123710025113761) (lf 123710025113761)) (lf 3342661)) (node (node (lf 123705863954589) (lf 15301640282) (lf 123705863954589) (lf 123705863954589)) (node (lf 14027399365) (lf 963886876006727764) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243913) (lf 936849887629803542) (lf 62129454243913) (lf 62129454243913)) (lf 3473785))) (node (node (node (lf 1122313) (lf 116557561544788) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 9150611975841031946284) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573325) (lf 6272523563778688778248) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147447) (lf 7674701315354766327856) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940557) (lf 7527172387765978988572) (lf 14026940557) (lf 14026940557)) (node (lf 16711688377) (lf 900825486107148352) (lf 16711688377) (lf 16711688377)) (node (lf 12765561280206010400794) (lf 5534689831825006821388) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3227927)) (node (node (lf 33537050976269) (lf 12214681654) (lf 33537050976269) (lf 33537050976269)) (node (lf 112713432342723) (lf 9150593976835685220424) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789603) (lf 8781325800401094754324) (lf 15369789603) (lf 15369789603)) (lf 3391829)) (node (node (lf 11476967587) (lf 136354877866086) (lf 11476967587) (lf 11476967587)) (node (lf 113813212455107) (lf 1035944469642133588) (lf 113813212455107) (lf 113813212455107)) (node (lf 136355080077512) (lf 7010483408616565243930) (lf 136355080077512) (lf 136355080077512)) (lf 3506559))) (node (node (node (lf 1400971) (lf 123152416636939) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 7527172402059630149686) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 5903633718300100444168) (lf 14430150867) (lf 14430150867)) (node (lf 141303956299961) (lf 936856486981271620) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14161207443) (lf 954848888949997596) (lf 14161207443) (lf 14161207443)) (node (lf 12953575599) (lf 963875879414054976) (lf 12953575599) (lf 12953575599)) (node (lf 14832804045) (lf 6272568601973985820684) (lf 14832804045) (lf 14832804045)) (lf 3211559)) (node (node (lf 1302559) (lf 117661166649416) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 954875278302806092) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 125909316706469) (lf 8560081965106489327636) (lf 125909316706469) (lf 125909316706469)) (lf 3391845)) (node (node (lf 15369281669) (lf 8486367059599694495788) (lf 15369281669) (lf 15369281669)) (node (lf 100344827939109294114897932) (lf 1026938369899003990) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315693613) (lf 855785095008075808) (lf 7315693613) (lf 7315693613)) (lf 13422911560)))) (node (node (node (node (lf 1335435) (lf 94565113888779) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 7896161321232462676012) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 136347495825498) (lf 1695823) (lf 1695823)) (node (lf 62129856913489) (lf 828753601907441700) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 139275) (lf 7379472334386467536924) (lf 139275) (lf 139275)) (node (lf 864788446912544912) (lf 963870381855916086) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6376054807) (lf 8560009900915381501960) (lf 6376054807) (lf 6376054807)) (lf 210014640521278)) (node (node (lf 100066162565266) (lf 1008892085552283676) (lf 100066162565266) (lf 100066162565266)) (node (lf 106115288670369) (lf 1035933474525855808) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 7453277316283856453644) (lf 1843297) (lf 1843297)) (lf 3424567)) (node (node (lf 14966841503) (lf 125358553464916) (lf 14966841503) (lf 14966841503)) (node (lf 126458200178882) (lf 1026932872743518284) (lf 126458200178882) (lf 126458200178882)) (node (lf 15638257831) (lf 828753600967917590) (lf 15638257831) (lf 15638257831)) (lf 3375473))) (node (node (node (lf 11074084997) (lf 963880280748900424) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 1035922479141044268) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 136347495825514) (lf 16040845519) (lf 16040845519)) (node (lf 13651122103079349665842) (lf 8781695105466144456742) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1140957193) (lf 8412535038512355262492) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 1026920778115612726) (lf 135802102669479) (lf 135802102669479)) (node (lf 794709) (lf 999900281473581064) (lf 794709) (lf 794709)) (lf 3178765)) (node (node (lf 10404098780955983101962) (lf 125355869110316) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1728707) (lf 963880277460566088) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942032) (lf 8781559983183671934988) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293515)) (node (node (lf 123708011454609) (lf 16643981402) (lf 123708011454609) (lf 123708011454609)) (node (lf 14027399305) (lf 1035944469373599828) (lf 14027399305) (lf 14027399305)) (node (lf 66527500738633) (lf 7674701301061115166742) (lf 66527500738633) (lf 66527500738633)) (lf 3375485))) (node (node (node (lf 109960827576452) (lf 117653784674315) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288719399) (lf 1116987273641852972) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 7674476113383164837896) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798679) (lf 8191291214212866113584) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879587985) (lf 8265042150715703230492) (lf 11879587985) (lf 11879587985)) (node (lf 1556634) (lf 8265060184905422045248) (lf 1556634) (lf 1556634)) (node (lf 6241869909) (lf 6124985642184786214924) (lf 6241869909) (lf 6241869909)) (lf 3195163)) (node (node (lf 88521223397525) (lf 112163071557696) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840311491) (lf 9150611991234194735176) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 7453178241490100633620) (lf 1876069) (lf 1876069)) (lf 3359067)) (node (node (lf 15235113123) (lf 7527091331768779194412) (lf 15235113123) (lf 15235113123)) (node (lf 113263322349706) (lf 1117009263874408532) (lf 113263322349706) (lf 113263322349706)) (node (lf 13355938164705535279146) (lf 828759098794573850) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 864776894657298443))) (node (node (node (lf 80999653353768227677749252) (lf 7517061131) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 8412616117599299239990) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 6493929528659879837704) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410315186360) (lf 999910180299456586) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5704491029) (lf 954848890023739420) (lf 5704491029) (lf 5704491029)) (node (lf 12819292335) (lf 963875880890449984) (lf 12819292335) (lf 12819292335)) (node (lf 53332690034775) (lf 7231799293808627335180) (lf 53332690034775) (lf 53332690034775)) (lf 3326247)) (node (node (lf 6375612447) (lf 126457259802696) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172895966150788) (lf 8265105227498765598796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497435301) (lf 7453367392674450538516) (lf 130307497435301) (lf 130307497435301)) (lf 3539301)) (node (node (lf 10847144907794593103878) (lf 7527172396562072010796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082829) (lf 1117010363385987158) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906480301) (lf 999900283084193824) (lf 15906480301) (lf 15906480301)) (lf 1138778))))) (node (node (node (node (node (lf 548869) (lf 1138794) (lf 548869) (lf 548869)) (node (lf 127005875364007) (lf 900814490588217388) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323589) (lf 123152819290202) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211047) (lf 8560145022098342395936) (lf 7584211047) (lf 7584211047))) (node (node (lf 112710479126669) (lf 109961632350236) (lf 112710479126669) (lf 112710479126669)) (node (lf 62126769446957) (lf 8412634131997808754742) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726246480931749908) (lf 8559964864919107715080) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 893021) (lf 1071978769453793374) (lf 893021) (lf 893021))) (node (node (lf 117108525670533) (lf 8412679153700431380508) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356162593) (lf 105560230543424) (lf 35738356162593) (lf 35738356162593)) (node (lf 6376087631) (lf 7010456379322219577356) (lf 6376087631) (lf 6376087631)) (lf 3375405)) (node (node (lf 6375596055) (lf 117661435084876) (lf 6375596055) (lf 6375596055)) (node (lf 14430101705) (lf 1026932871938129996) (lf 14430101705) (lf 14430101705)) (node (lf 1062977070777794724) (lf 6493974572352735019030) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3309929))) (node (node (node (lf 873787397950750852) (lf 100064887128118) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 26941055131661) (lf 954857686116761644) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 9150621011627589025888) (lf 7449731147) (lf 7449731147)) (node (lf 13577312605488510992432) (lf 828755801064947750) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1302673) (lf 8264916049926136627228) (lf 1302673) (lf 1302673)) (node (lf 1507476) (lf 9150548930943806783542) (lf 1507476) (lf 1507476)) (node (lf 1108007568553951382) (lf 828753600028393480) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141303889002688)) (node (node (lf 2214780949) (lf 1035913683316555804) (lf 2214780949) (lf 2214780949)) (node (lf 1153027620231119024) (lf 8265060189303468556360) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332689952801) (lf 909828289194442764) (lf 53332689952801) (lf 53332689952801)) (lf 3408193)) (node (node (lf 4362346525) (lf 14362034262) (lf 4362346525) (lf 4362346525)) (node (lf 7047028805) (lf 112157703094348) (lf 7047028805) (lf 7047028805)) (node (lf 16577781927) (lf 7010555464011580047382) (lf 16577781927) (lf 16577781927)) (lf 3539313))) (node (node (node (lf 11074183301) (lf 1008918473160097803) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 8486511174787770613804) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 855780694075883568) (lf 62128917192777) (lf 62128917192777)) (node (lf 991349) (lf 8191264189316566958122) (lf 991349) (lf 991349))) (node (node (lf 5435957257) (lf 864776896402423836) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974287311014) (lf 7822320312737077985344) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 991329) (lf 7453367386077380771848) (lf 991329) (lf 991329)) (lf 3326221)) (node (node (lf 10671579283) (lf 109963377180726) (lf 10671579283) (lf 10671579283)) (node (lf 46734412161093) (lf 9150548940839411433544) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214430625952) (lf 6272568606372032331796) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3490125)) (node (node (lf 1008911880453079184) (lf 136354475212896) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107132035209) (lf 1008922871877861460) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608659657) (lf 7674728322658879438870) (lf 128108608659657) (lf 128108608659657)) (lf 3506557))) (node (node (node (lf 1138699) (lf 123151745499143) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 864791190053584950) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 6493920521460625080328) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577781975) (lf 882809992917844030) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 7896125283639350624284) (lf 1543675923) (lf 1543675923)) (node (lf 4094009373) (lf 954868680159297600) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 7231790286609372577804) (lf 6510321693) (lf 6510321693)) (lf 3440925)) (node (node (lf 121506840682645) (lf 125357211287616) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377215173) (lf 1117002666804592712) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076771388835266596) (lf 8560009907512451268628) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539291)) (node (node (lf 1315106069256880132) (lf 9150404810258172526636) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 42336231399437) (lf 117655261102166) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742821) (lf 7674593220167616217120) (lf 7315742821) (lf 7315742821)) (lf 1008892084880637963)))) (node (node (node (node (lf 548899) (lf 16643981319) (lf 548899) (lf 548899)) (node (lf 126456052433063) (lf 7896125292435443646508) (lf 126456052433063) (lf 126456052433063)) (node (lf 130305886822541) (lf 125351842578522) (lf 130305886822541) (lf 130305886822541)) (node (lf 110620845065368920025317422) (lf 8781532972581023940640) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112711552835717) (lf 123155772080156) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124826914795126800) (lf 954863182601158710) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510330671253) (lf 7453178234893030866952) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105581) (lf 8560226103384309628990) (lf 2105581) (lf 2105581))) (node (node (lf 1237015) (lf 1026906483659063324) (lf 1237015) (lf 1237015)) (node (lf 1441187619047604256) (lf 8486511185782886891584) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025162911) (lf 7453205258689818394636) (lf 123710025162911) (lf 123710025162911)) (lf 3522861)) (node (node (lf 12819112095) (lf 126457528238156) (lf 12819112095) (lf 12819112095)) (node (lf 15503843523) (lf 1117004865827717196) (lf 15503843523) (lf 15503843523)) (node (lf 108203214782563847118798886) (lf 7674566193072293806102) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3441003))) (node (node (node (lf 4630585349) (lf 963875879145439243) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 8265105209906579554348) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 1035953266137808996) (lf 14966989007) (lf 14966989007)) (node (lf 958563) (lf 909828290939273254) (lf 958563) (lf 958563))) (node (node (lf 1433739) (lf 774704905331245084) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 1116992771199811638) (lf 1499191) (lf 1499191)) (node (lf 8120967255) (lf 7010555456314998652936) (lf 8120967255) (lf 8120967255)) (lf 3482023)) (node (node (lf 270359) (lf 105564659515436) (lf 270359) (lf 270359)) (node (lf 1597507) (lf 7896161336625625464904) (lf 1597507) (lf 1597507)) (node (lf 123710025212113) (lf 7453340366678639755276) (lf 123710025212113) (lf 123710025212113)) (lf 3522881)) (node (node (lf 6510092321) (lf 14362214486) (lf 6510092321) (lf 6510092321)) (node (lf 5436416009) (lf 8265105231896812109908) (lf 5436416009) (lf 5436416009)) (node (lf 66527500755045) (lf 8560081966206000955414) (lf 66527500755045) (lf 66527500755045)) (lf 3408249))) (node (node (node (lf 73735) (lf 112157702848523) (lf 73735) (lf 73735)) (node (lf 792728653582860428) (lf 8486529189186280128556) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901350691461298454544) (lf 5460866824533992112136) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 991351) (lf 936849889374634032) (lf 991351) (lf 991351))) (node (node (lf 9731940489) (lf 864776897476165660) (lf 9731940489) (lf 9731940489)) (node (lf 12953526455) (lf 8412616123096857378880) (lf 12953526455) (lf 12953526455)) (node (lf 12765570287955625001034) (lf 7674755336560062316552) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3260687)) (node (node (lf 18143888236557) (lf 123157516910646) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926090784102505085681668) (lf 8412724213885960978504) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181492323) (lf 7453160227091591118868) (lf 7181492323) (lf 7181492323)) (lf 3293521)) (node (node (lf 2885984291) (lf 136354743648356) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 1026937270387376212) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108541542600) (lf 8191291199919214952470) (lf 128108541542600) (lf 128108541542600)) (lf 3408255))) (node (node (node (lf 614411) (lf 125351037190155) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 864791191127326774) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 7674512142180183867400) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 1044939579503476798) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 918820093407363100) (lf 10403094675) (lf 10403094675)) (node (lf 4228309039) (lf 954868681233039424) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 8559955859918876213260) (lf 15101305045) (lf 15101305045)) (lf 3195173)) (node (node (lf 990879889489084556) (lf 136352327729216) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747289221) (lf 8265096220299510841420) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474425509) (lf 7010510426915794632724) (lf 128108474425509) (lf 128108474425509)) (lf 3490145)) (node (node (lf 11611185285) (lf 7896071249239915102252) (lf 11611185285) (lf 11611185285)) (node (lf 100344827939109294114947140) (lf 1008923971389489238) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194637) (lf 8191147090228696973344) (lf 7584194637) (lf 7584194637)) (lf 12214255627)))) (node (node (node (node (lf 1335429) (lf 94564040146955) (lf 1335429) (lf 1335429)) (node (lf 10994736874783047434250) (lf 918828889097732140) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8707854109071898132620) (lf 1117019159478976602) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040706222) (lf 8560289137286418513952) (lf 16040706222) (lf 16040706222))) (node (node (lf 7527046280383705464964) (lf 10469900316) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 954863183674900534) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990909030104334484) (lf 7231844327605877866504) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7449862207) (lf 8781695121958818873412) (lf 7449862207) (lf 7449862207))) (node (node (lf 118208171532435) (lf 1116978477548650524) (lf 118208171532435) (lf 118208171532435)) (node (lf 141300197744825) (lf 8486529200181396406336) (lf 141300197744825) (lf 141300197744825)) (node (lf 123160269275294) (lf 7453232280287582666764) (lf 123160269275294) (lf 123160269275294)) (lf 3260721)) (node (node (lf 14966579355) (lf 117661971955796) (lf 14966579355) (lf 14966579355)) (node (lf 126457663258818) (lf 9150593979034708475980) (lf 126457663258818) (lf 126457663258818)) (node (lf 16040927463) (lf 6493992586751244533782) (lf 16040927463) (lf 16040927463)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 105560230330379) (lf 4630814725) (lf 4630814725)) (node (lf 90673421238057828838834188) (lf 9150548925446248644652) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040714443) (lf 1117018059967430756) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 1071957877524906022) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 7822239228152575868956) (lf 1695919) (lf 1695919)) (node (lf 105015777091735) (lf 1008906379606097974) (lf 105015777091735) (lf 105015777091735)) (node (lf 991319) (lf 882806691161735176) (lf 991319) (lf 991319)) (lf 3227913)) (node (node (lf 172041) (lf 117659287601196) (lf 172041) (lf 172041)) (node (lf 14161584323) (lf 954873079279550536) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490593) (lf 7674755338759085572108) (lf 141302345490593) (lf 141302345490593)) (lf 3162443)) (node (node (lf 123708011454623) (lf 15435874394) (lf 123708011454623) (lf 123708011454623)) (node (lf 15638012101) (lf 9150548947436481200212) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755017) (lf 999900282413105174) (lf 66527500755017) (lf 66527500755017)) (lf 3539321))) (node (node (node (lf 9740205138888510980100) (lf 116555749425163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062946280693858444) (lf 9150620983040286703660) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085573321) (lf 6493884492663606050824) (lf 123709085573321) (lf 123709085573321)) (node (lf 974951) (lf 8560145030894435418160) (lf 974951) (lf 974951))) (node (node (lf 10805715081) (lf 7822320292945868685340) (lf 10805715081) (lf 10805715081)) (node (lf 136352328261814) (lf 9150485886046581620800) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765570287405265141786) (lf 5682263784414951669772) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3277079)) (node (node (lf 85837127663781805736280084) (lf 12214730806) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111478853827) (lf 8486529204579442917448) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 6272586620770541846548) (lf 15504007363) (lf 15504007363)) (lf 3424597)) (node (node (lf 15235063971) (lf 917610) (lf 15235063971) (lf 15235063971)) (node (lf 927853687049044106) (lf 1035944470044786772) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076604459) (lf 8560009910810986151962) (lf 61030076604459) (lf 61030076604459)) (lf 3539327))) (node (node (node (lf 1663115) (lf 123152819290123) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 7822320307239519846454) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 6051207670890045292552) (lf 14295916739) (lf 14295916739)) (node (lf 136905775456441) (lf 1044942878038360132) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161240211) (lf 8265096193911231774748) (lf 14161240211) (lf 14161240211)) (node (lf 12953575583) (lf 8265105220901695832128) (lf 12953575583) (lf 12953575583)) (node (lf 14832803997) (lf 6493929530858903093260) (lf 14832803997) (lf 14832803997)) (lf 3227943)) (node (node (lf 2214846491) (lf 13422510152) (lf 2214846491) (lf 2214846491)) (node (lf 7822338331541218279556) (lf 954875278705459276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307766132933) (lf 855785094202769428) (lf 130307766132933) (lf 130307766132933)) (lf 3424613)) (node (node (lf 1026915284114751620) (lf 864785693569187884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082885) (lf 1026938370301657174) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 882806692772347936) (lf 7315497005) (lf 7315497005)) (lf 14227767303)))) (node (node (node (node (lf 1597579) (lf 94567328989228) (lf 1597579) (lf 1597579)) (node (lf 783720904639398026) (lf 954857685043019820) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 1026943867457142880) (lf 5436465227) (lf 5436465227)) (node (lf 62129856913457) (lf 8560054952304818077732) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 253969) (lf 7527046286976412385308) (lf 253969) (lf 253969)) (node (lf 105564995960976) (lf 8265105215404137693238) (lf 105564995960976) (lf 105564995960976)) (node (lf 14967038163) (lf 8781370829800298774536) (lf 14967038163) (lf 14967038163)) (lf 210014103650366)) (node (node (lf 117658348609682) (lf 1008892085954936860) (lf 117658348609682) (lf 117658348609682)) (node (lf 141300197695665) (lf 1116998268758081600) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338141) (lf 8560081960708442816524) (lf 6510338141) (lf 6510338141)) (lf 3277119)) (node (node (lf 8191210140627843104918) (lf 126458065109076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 9150611993433217990732) (lf 1646665) (lf 1646665)) (node (lf 16040911075) (lf 7674593214670058078230) (lf 16040911075) (lf 16040911075)) (lf 3408241))) (node (node (node (lf 13221568645) (lf 1008916274136809483) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577771) (lf 94565114265644) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712209) (lf 999876090942701580) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 8560081977201117233194) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 7379562406379015110684) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669463) (lf 1035927976967716918) (lf 135802102669463) (lf 135802102669463)) (node (lf 696393) (lf 1044936277747367944) (lf 696393) (lf 696393)) (lf 3195149)) (node (node (lf 85232590831888008332066826) (lf 126455380754476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1859779) (lf 8265105225299742343240) (lf 1859779) (lf 1859779)) (node (lf 1013431976714698912) (lf 8781587004781436207116) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3342667)) (node (node (lf 864779649745649808) (lf 125359358771296) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15638012041) (lf 116555346821204) (lf 15638012041) (lf 15638012041)) (node (lf 66528037642313) (lf 8191210135125922136086) (lf 66528037642313) (lf 66528037642313)) (lf 3391869))) (node (node (node (lf 109960827576452) (lf 1008923970718318603) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228259887) (lf 7379562420672666271798) (lf 4228259887) (lf 4228259887)) (node (lf 123709085524113) (lf 5534689829625983565832) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986798647) (lf 8781587024572645507120) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027071633) (lf 900805694495195164) (lf 14027071633) (lf 14027071633)) (node (lf 12752076954) (lf 8412634137495366893632) (lf 12752076954) (lf 12752076954)) (node (lf 6241869901) (lf 6272559594774731063308) (lf 6241869901) (lf 6241869901)) (lf 3277083)) (node (node (lf 88521223397517) (lf 116561118134336) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182403) (lf 1035937872572366920) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139018789) (lf 6493974571253223391252) (lf 57731139018789) (lf 57731139018789)) (lf 3391835)) (node (node (lf 1017906985415508131) (lf 7822239236948668891180) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1679437) (lf 1008923970718351446) (lf 1679437) (lf 1679437)) (node (lf 13355929156955920744490) (lf 855785094605422618) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 954848888546885643))) (node (node (node (lf 81000833945388945089052676) (lf 9329049706) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 900819988146356278) (lf 16040452263) (lf 16040452263)) (node (lf 963886882651390098) (lf 828744803935240200) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 140754200477880) (lf 1044946176573243466) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10537312403) (lf 954848890426392604) (lf 10537312403) (lf 10537312403)) (node (lf 12819292319) (lf 9150548936441364922432) (lf 12819292319) (lf 12819292319)) (node (lf 6510338139) (lf 7453160222693544607756) (lf 6510338139) (lf 6510338139)) (lf 3162411)) (node (node (lf 2080595991) (lf 13422641224) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172896167501956) (lf 8412679180088710447180) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1062977070778040516) (lf 7674728321559367811092) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3359079)) (node (node (lf 10847144912193109417990) (lf 7822320301741961707564) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 121509793849541) (lf 1117010363386036310) (lf 121509793849541) (lf 121509793849541)) (node (lf 130307430383788) (lf 1044936279357980704) (lf 130307430383788) (lf 130307430383788)) (lf 15033171975))))) (node (node (node (node (node (lf 155659) (lf 917511) (lf 155659) (lf 155659)) (node (lf 100067236438178) (lf 900814490990870572) (lf 100067236438178) (lf 100067236438178)) (node (lf 114912724033677) (lf 1117015860944044122) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211023) (lf 8781505950983259668512) (lf 7584211023) (lf 7584211023))) (node (node (lf 112711552868493) (lf 112160655638556) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695672337) (lf 918834386655871030) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510330785989) (lf 8781325793804024987656) (lf 121510330785989) (lf 121510330785989)) (node (lf 892989) (lf 1071984267011932264) (lf 892989) (lf 892989))) (node (node (lf 14295474325) (lf 963856089278496796) (lf 14295474325) (lf 14295474325)) (node (lf 1441187619047702576) (lf 105560633196608) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6376087583) (lf 7453178237092054122508) (lf 6376087583) (lf 6376087583)) (lf 3391789)) (node (node (lf 6375858207) (lf 13690945612) (lf 6375858207) (lf 6375858207)) (node (lf 15503843529) (lf 1035940071327088716) (lf 15503843529) (lf 15503843529)) (node (lf 1892455) (lf 828750302432985110) (lf 1892455) (lf 1892455)) (lf 3342697))) (node (node (node (lf 1089541) (lf 100063074762763) (lf 1089541) (lf 1089541)) (node (lf 33538124898341) (lf 954857686519414828) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449862223) (lf 123152819372128) (lf 7449862223) (lf 7449862223)) (node (lf 13577312605488510795824) (lf 828759099599880230) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1433745) (lf 8412490002516081475612) (lf 1433745) (lf 1433745)) (node (lf 12349374612) (lf 1008906378532306998) (lf 12349374612) (lf 12349374612)) (node (lf 6510272597) (lf 8560036922513145774088) (lf 6510272597) (lf 6510272597)) (lf 3195139)) (node (node (lf 1543675913) (lf 1116978477548781596) (lf 1543675913) (lf 1543675913)) (node (lf 1153027620231119008) (lf 8486421118188385828936) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 53332555735073) (lf 936849886958714892) (lf 53332555735073) (lf 53332555735073)) (lf 3440961)) (node (node (lf 6509830173) (lf 123159664394326) (lf 6509830173) (lf 6509830173)) (node (lf 4899512329) (lf 1117004865827848268) (lf 4899512329) (lf 4899512329)) (node (lf 9076870068535266394278) (lf 7231916392896497319958) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424627))) (node (node (node (lf 13221666949) (lf 1008918476045942860) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 1008900881645305900) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553310987325458780586000) (lf 122058139672670) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958565) (lf 8781559999676346351658) (lf 958565) (lf 958565))) (node (node (lf 3288604689) (lf 8265006121918684200988) (lf 3288604689) (lf 3288604689)) (node (lf 1107989974287310998) (lf 7896107289032050409536) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 991305) (lf 7674728314962298044424) (lf 991305) (lf 991305)) (lf 3162383)) (node (node (lf 711654513434574986) (lf 116560447045686) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55530505183301) (lf 1008916274136957000) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 6493929535256949604372) (lf 1859683) (lf 1859683)) (lf 3178833)) (node (node (lf 1008911880453062800) (lf 126459138850916) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1044949476249731208) (lf 1008922872280514644) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835915977) (lf 8560172038198548529174) (lf 136904835915977) (lf 136904835915977)) (lf 3539325))) (node (node (node (lf 106507) (lf 123151745499147) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 8265006136212335362102) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322158224) (lf 7010429355525432049672) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577781943) (lf 909831590682116158) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 918820091930968092) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 8265096213702441074752) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 7453151215494289850380) (lf 6241820749) (lf 6241820749)) (lf 3490077)) (node (node (lf 121506572181645) (lf 126456722931776) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111478853765) (lf 1117002666804641864) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678076773038304034852) (lf 8781370836397368541204) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3277151)) (node (node (lf 11611185315) (lf 7379562415175108132908) (lf 11611185315) (lf 11611185315)) (node (lf 59928820162629) (lf 1117010363385856086) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742797) (lf 8560036935707285307424) (lf 7315742797) (lf 7315742797)) (lf 1026906483658555403)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16643981323) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 918828888023990316) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 1117018059967332442) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040902862) (lf 8191291205416773091360) (lf 16040902862) (lf 16040902862))) (node (node (lf 112711552966797) (lf 125354795368476) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124835161333678096) (lf 8265096208204882935862) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 120960574963908) (lf 6493974564656153624584) (lf 120960574963908) (lf 120960574963908)) (node (lf 2105565) (lf 8560199085085080240196) (lf 2105565) (lf 2105565))) (node (node (lf 3691241495) (lf 1035913683048022044) (lf 3691241495) (lf 3691241495)) (node (lf 1441187618913386528) (lf 1008911876761583680) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123160269340878) (lf 8560009903114404757516) (lf 123160269340878) (lf 123160269340878)) (lf 3178801)) (node (node (lf 14966595743) (lf 13691076684) (lf 14966595743) (lf 14966595743)) (node (lf 15503909059) (lf 8412724216084984234060) (lf 15503909059) (lf 15503909059)) (node (lf 131407277777123) (lf 8560009908611962896406) (lf 131407277777123) (lf 131407277777123)) (lf 3457387))) (node (node (node (lf 1409392645) (lf 105559156588555) (lf 1409392645) (lf 1409392645)) (node (lf 33538124849165) (lf 8412679162496524402732) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040730831) (lf 9150621013826612281444) (lf 16040730831) (lf 16040730831)) (node (lf 958547) (lf 936849888703545382) (lf 958547) (lf 958547))) (node (node (lf 1695883) (lf 9150359765465805717532) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 8412724203990356328502) (lf 34638307581975) (lf 34638307581975)) (node (lf 794711) (lf 7674638242969750470664) (lf 794711) (lf 794711)) (lf 3383707)) (node (node (lf 188425) (lf 109962706092076) (lf 188425) (lf 188425)) (node (lf 5033730115) (lf 954873078205808712) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212065) (lf 8560145011103226118156) (lf 123710025212065) (lf 123710025212065)) (lf 3547567)) (node (node (lf 87046201075363972919820304) (lf 136353804124246) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729796874249) (lf 8412679184486756958292) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273498697) (lf 8781442895090918227990) (lf 57731273498697) (lf 57731273498697)) (lf 3424633))) (node (node (node (lf 188423) (lf 116555346771975) (lf 188423) (lf 188423)) (node (lf 1062946280693907620) (lf 1026915280154820652) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901350691461164236816) (lf 5534653800828964536328) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121147495) (lf 1044936280431722544) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 864776897878818844) (lf 10805715085) (lf 10805715085)) (node (lf 16711622839) (lf 8486403099391829803072) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287955625000986) (lf 8560226073697495678984) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3293455)) (node (node (lf 15944730714125) (lf 125356540198966) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 1008916274808094792) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 7674521155976508391444) (lf 15504023779) (lf 15504023779)) (lf 3342673)) (node (node (lf 2886000675) (lf 15435907174) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 1026937270790029396) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117020816129425608) (lf 8781695096670051434518) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3441023))) (node (node (node (lf 1155211) (lf 7114276875) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 864791191529979958) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 8559955857719852957704) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583272) (lf 1071961177267748926) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161191059) (lf 9150503880653881835548) (lf 14161191059) (lf 14161191059)) (node (lf 11732417495893667069982) (lf 954868681635692608) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101305037) (lf 8781316788803793485836) (lf 15101305037) (lf 15101305037)) (lf 3227941)) (node (node (lf 990878240020267148) (lf 112163608428616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840311429) (lf 8412670172889455689804) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307497681093) (lf 7453250299084138692628) (lf 130307497681093) (lf 130307497681093)) (lf 3514795)) (node (node (lf 15369347237) (lf 8265006130714777223212) (lf 15369347237) (lf 15369347237)) (node (lf 100344827939109294114947084) (lf 1008923971792142422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194605) (lf 8560081971703559094304) (lf 7584194605) (lf 7584194605)) (lf 12885426183)))) (node (node (node (node (lf 1597573) (lf 1008900880973791243) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 918828889500385324) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 7517061210) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407076245678) (lf 8781650066171335786528) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046286980976582794) (lf 136349911810076) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105564995961004) (lf 954863184077553718) (lf 105564995961004) (lf 105564995961004)) (node (lf 120960574849172) (lf 7674566185375712411656) (lf 120960574849172) (lf 120960574849172)) (node (lf 210014640652382) (lf 8781650089261079969866) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 118209782145171) (lf 8412724189696705167388) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691323553) (lf 1026926275271098432) (lf 106115691323553) (lf 106115691323553)) (node (lf 1008928926440472734) (lf 7453250294686092181516) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3309873)) (node (node (lf 12819095703) (lf 14227816532) (lf 12819095703) (lf 12819095703)) (node (lf 126458200129730) (lf 8486529206778466173004) (lf 126458200129730) (lf 126458200129730)) (node (lf 131407277777063) (lf 7010501420816051503126) (lf 131407277777063) (lf 131407277777063)) (lf 3309935))) (node (node (node (lf 9463472261) (lf 105560632983563) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307602444) (lf 1008900880974168108) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1827023) (lf 1117019159479009382) (lf 1827023) (lf 1827023)) (node (lf 811091) (lf 8560145025396877279270) (lf 811091) (lf 811091))) (node (node (lf 927837191354318986) (lf 7896026204447548293148) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 135802505339063) (lf 8486529194683838267446) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510256201) (lf 909828288926007304) (lf 6510256201) (lf 6510256201)) (lf 3293449)) (node (node (lf 270345) (lf 11543461932) (lf 270345) (lf 270345)) (node (lf 15235326147) (lf 954873079682203720) (lf 15235326147) (lf 15235326147)) (node (lf 123709890896033) (lf 8191264172823892541452) (lf 123709890896033) (lf 123709890896033)) (lf 3195211)) (node (node (lf 123705863938193) (lf 868442) (lf 123705863938193) (lf 123705863938193)) (node (lf 13490495625) (lf 1008922871206723668) (lf 13490495625) (lf 13490495625)) (node (lf 66528037642341) (lf 1044936278686892054) (lf 66528037642341) (lf 66528037642341)) (lf 3187075))) (node (node (node (lf 110510650499205) (lf 1117009263874179079) (lf 110510650499205) (lf 110510650499205)) (node (lf 1433647) (lf 94565517049900) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 7231754255613330292744) (lf 123709085556937) (lf 123709085556937)) (node (lf 974935) (lf 8560172052492199690288) (lf 974935) (lf 974935))) (node (node (lf 11879456905) (lf 7896107269240841109532) (lf 11879456905) (lf 11879456905)) (node (lf 12819194011) (lf 7822338327135587500096) (lf 12819194011) (lf 12819194011)) (node (lf 1810525) (lf 5903624713299868942348) (lf 1810525) (lf 1810525)) (lf 3293463)) (node (node (lf 85837127663781805736280076) (lf 136351656640566) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125907571876035) (lf 1026930673317609544) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 828747003763834900) (lf 15504007331) (lf 15504007331)) (lf 3473749)) (node (node (lf 11476983971) (lf 16643981418) (lf 11476983971) (lf 11476983971)) (node (lf 927853687049044106) (lf 116555749605460) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13355938164705535475786) (lf 828753601236353050) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 10469212171))) (node (node (node (lf 1155085) (lf 125351439925259) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 7896107283534492270646) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 6124994647185017716744) (lf 14295916691) (lf 14295916691)) (node (lf 141303956185273) (lf 1071964475802632260) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 945840594210685075) (lf 8412670146501176623132) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 106115691372719) (lf 8412679173491640680512) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832738461) (lf 828744804203675660) (lf 14832738461) (lf 14832738461)) (lf 3260711)) (node (node (lf 2214846487) (lf 123158724870216) (lf 2214846487) (lf 2214846487)) (node (lf 8412634141899923931268) (lf 9150539935839179931724) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307766132901) (lf 7674701299961603538964) (lf 130307766132901) (lf 130307766132901)) (lf 3457381)) (node (node (lf 1368103) (lf 864785693971841068) (lf 1368103) (lf 1368103)) (node (lf 121510062301387) (lf 1035945569556414550) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676941) (lf 909828290536620064) (lf 15906676941) (lf 15906676941)) (lf 14227767307)))) (node (node (node (node (lf 1335443) (lf 94567329038380) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 8265096202707324796972) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 9150612004428334268512) (lf 6376005711) (lf 6376005711)) (node (lf 62129856716849) (lf 8560081973902582349860) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 647199) (lf 7822194192156302082076) (lf 647199) (lf 647199)) (node (lf 105564995944592) (lf 8412679167994082541622) (lf 105564995944592) (lf 105564995944592)) (node (lf 14430134423) (lf 6272631650169745866760) (lf 14430134423) (lf 14430134423)) (lf 17249018081)) (node (node (lf 117659959222418) (lf 9150593952646429409308) (lf 117659959222418) (lf 117659959222418)) (node (lf 141300197695649) (lf 1116998268758130752) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332690051153) (lf 8781442889593360089100) (lf 53332690051153) (lf 53332690051153)) (lf 3309887)) (node (node (lf 1318945) (lf 14227947604) (lf 1318945) (lf 1318945)) (node (lf 5436416069) (lf 1035940071595622476) (lf 5436416069) (lf 5436416069)) (node (lf 15504007335) (lf 8560036930209727168534) (lf 15504007335) (lf 15504007335)) (lf 3441009))) (node (node (node (lf 10000375941) (lf 109958276907019) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 94565516918828) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 101165808132128) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023635) (lf 1044936280029069354) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 7527136358968959959068) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 1116992771199942710) (lf 105015642742935) (lf 105015642742935)) (node (lf 991317) (lf 7674701293364533772296) (lf 991317) (lf 991317)) (lf 3244301)) (node (node (lf 10404368998033136959498) (lf 11543593004) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161633475) (lf 8412679177889687191624) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564941984) (lf 8781650055176219508748) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3375437)) (node (node (lf 1008894837821505680) (lf 126458870415456) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 128107132035269) (lf 116555749474388) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960349040712) (lf 8560145016600784257046) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3416479))) (node (node (node (lf 13422895236) (lf 117654858416139) (lf 13422895236) (lf 13422895236)) (node (lf 7449485359) (lf 7527136373262611120182) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322191048) (lf 5903624711100845686792) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130791) (lf 8560289146082511536176) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 900805694897848348) (lf 14027202705) (lf 14027202705)) (node (lf 1392794) (lf 918839884214009920) (lf 1392794) (lf 1392794)) (node (lf 6241869853) (lf 6493920523659648335884) (lf 6241869853) (lf 6241869853)) (lf 3326235)) (node (node (lf 86322065875085) (lf 117660629778496) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747322053) (lf 1035937872975020104) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304280644) (lf 828750302298767380) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440987)) (node (node (lf 1351717) (lf 7896026213243641315372) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 1026938369496268886) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355938164155175485482) (lf 8191093047033168429088) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 963856087935844363))) (node (node (node (lf 81000834017446539126980612) (lf 136348770959472) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 9150485880549023481910) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 7010438362724686807048) (lf 1744981) (lf 1744981)) (node (lf 136905708339384) (lf 999913478834339920) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 117108525670547) (lf 9150539909450900865052) (lf 117108525670547) (lf 117108525670547)) (node (lf 864796144030826654) (lf 1008911876090445888) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338135) (lf 7674521151578461880332) (lf 6510338135) (lf 6510338135)) (lf 3195179)) (node (node (lf 4228112411) (lf 13422690376) (lf 4228112411) (lf 4228112411)) (node (lf 13893181635) (lf 963882477557563468) (lf 13893181635) (lf 13893181635)) (node (lf 1062977070778040484) (lf 7674755343157132083220) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3408231)) (node (node (lf 88859811120685952352403462) (lf 7896107278036934131756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871749) (lf 1026943867054456922) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 1071957877122252832) (lf 1957999) (lf 1957999)) (lf 15435874315))))))
set_option maxRecDepth 524288 in
private def p34034 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40be27f8a2a8e7b1c8439e46d98f6e1b62816c067017e08b4018807aa0570164814c0390551409e0c582b90235409606d826f0531408e0c580b6a04307440fa461984f21862363c03b00b90286050861f0d8e1edc387828ea03f10e405b46cd8d9a028280ec03b1de9406e01d8f24a033037c21580b6a02f037c7fe46d18da201fa80ac3b700b9018e01e80628e2300dc388501384e60a72808c61f0891403e05a8392a01b0f344ba500b8f4a4026397872d061d401e1dc859b073140161ee84628d93028439b86c89d63191475850039806182c60041fd83fa02827bac2611ee91cde3dc8736a00301cc13680b687b301d41ec4fff809a028436387b70d6201540018f769ffb10b405b43db80ea0f6a7fdc9d10c1627527fcc26f016d3fde1d184469feb02a405a82988f171e2c3df8ff38f9a1a5a7f8c42d0a313fbe054829c9fdb156c0fa4feb805201fa365c6cb01413fa621c86189fcf09e430a46cb8d961ad402a4fe5814a02c414c4fe38a4a3f3a7f0c35b0b053f7e2cd82089fbb1b1c0504f779eee07ea7edc0b3016218527ecc33107253f5e182828e9f0b149422647178b2e18620fec71703f91c763ca871c8d4f0294058829c801f003c0508f850d4d3f5607582a48e071da438147318f521cc27e9c0eb1ef51b4636880a09fa31b240504ee581423b942234fcf81421134772cee50d8d3f3635a86be9f97136423884fb099d084603582109f6f19147db4fc980723bd27e3c0db05393f163a787210d891b0e38187690d853e6e03780d1048a3e6a7e1c7af0e4d1aae355874e9f83077c1544fbf8cde1a2c3d687bf0f793ef601d82a89f7702947c64fb984de3daa7dbc64d0cdd3ed63e6875d8f7e1d727d9c3b908c51ebe3d887ae8d9f1b3c05047538f7e1d4a7d8c0d71f193ebe0dc83289f5b195c27f869a9f5716b47624fa986563dbe0678f6e9f4f07d41544fa5885e18527d1c42f016d3e8613f86149ef7065c7bd46fd8f6e1bf27cfc0d90776018237ac7a90de91ad63d486b48e23033402c46d3809e028436981128dff1bfc388828c80b700e402d46bd8f721af27b8cf7105193b1e34d87c98d163b1c3e44f9d9d5e1dc27cdc04101213e663798f978f721bfa38bc7170de93e560dc832a9f2301447c846d18d8e1edc35d46ab81421aac3684f938d9602827c8c1cf03f53e3e0b181bc8e231ee43884f8d807201627c5c075085202da369c6d30e2f1ea436546a98d521c5a7b7c06f02c63dba36ec7950db93e061d983768de33e043784f898f6e1bc236dc7b90db53e1e05086db1f0b1ee43644f8381d6046a36ac6d50f2a1bda7c0c7b70d613c1603a8f048df31aa437c4f7f8f9a3df63df878a9ef70ad408d4f7981a20a627bbc6f901421aa43674f75839e07e27b9c28b1ee3028438787b70d8d3dbe01f80909edb09ec7b5c1d1040d3da613d8f6783a208227b2c7d10f431894356c6ad0f410f0601e83c09ec710dc28c4eb18c9a3ac27b0c4370a753d7e1af8f5d89e6123a7adc1d90c853d662e386788d5f1eac35787c91eaf193434d4f5585020c1a3b5c68b0a561dac3de4f538cc60b3c33e4f518cc61a84168867c9e9f195434d4f4d9e120092391c7230d5e1f247a44f4b83a601040fa4f4388e63d0a7a4c6590d353d1e2398f4589ea3d0e08384908f4f066c17f476b8f7e1daa31dc7a70c751d563d887548eb71d6c3e586e09e8301140fa4f3f8f961d6a79ec6431e77007c010855883570a240d5830e9e7309d410e4f3789e617dc1b5840e9e6b1a7c33c44698d2e188c3e487cb0f35117e22f80a908d13cce2be8f318d22123a797c01300420dd2796c1d305bd3cae16d82df1e5301cc0e9827704393c9e251849d01ed3c9606b80589e471a3c27681c1037e06341924f2186720f5278fc07508620ce41ed4f1d8b22190a78dc69f0d013c6614686f10f6e1c3a78bc0a9016606fa78ac3950cca0e4a02dc0d500b53c4e1ca8f118b2216643214f0f815e0092786c5eb0c8e159c785c68b0eea1ec43e04f0983aa190a783c43107253c1621983da9e0710ec05b4f0181de11f277fc4ef08293bf631e8641094914460c785109df71a843404ef98cbe19fa77bc4fd0a553bd606a80589de703ac08541c789de10620e0c1c7014a0702778c3c500b93bbe2fd86929ddb0a7405881c29dd7174c2e6865f0c853ba606b805c9dcf0f0c02e4ee58f6e1d1a771c2730c2d0f5603a843107a914c629c85370d2514b6298852d0d253b862168467014a1452297c18f037a06fc351852f0d253b7e25286651db93b5e03a83331dad3b7621583b30a270cc41ca450f8a2602cc2874edb831e14cc21685149db310ac1dd8394878303641e0805a9daf0fd421483d49dab10ac1dd83929da711e423d8ecf05453b4634583070f7a1efc3924ecf83e607ac0124cf9825a33e2766c4f70d253b2e26e83cd0bce3b26266868b0eb63b1e3e587ba9d8b191433785611d871eb43b9c7bf0ee53b061188ebf8d161c2c3d187c29d7b17ec75dc4ef0d253ae626e83cd09a53ade08182a49d6b13642674eb388aa117405b4eb18cde1a643d58eaf8f961f22756c0f5028d3aae57782e1144d27de17182e513ed3aa646782e111593a9e23a847700493a962f489d49d4717bc14286289d43136427d847109993a7e2f684e307d93a7614285ef04613a6e22084451729) (ReplayFast.packedGroup 6 0x6f427886930cc219e40a48533077212942318f1f08e617ec20280611a8a319463b8c4d18c631c46358c6118d202fc112803300f531de0948c4f18f231dc6438c81017e00bc112807b8baa01ea632cc7b025231926a2cd451a96049c6d08daf1b52369c2ea90709a9704bc6a34d45826a04bc6698d451aa6352c6a68225074e1754502513b8baa1bfa89cc4cb079d44de13882fea26b01cc13b80b681cb03940748cd4a2670cc4021840d012a17e41bd5131844a073c108512f80920092896c5552257199c3215129816a02a4104801500b9048e0c880f10245442e218910aa24f1764892c2e72247083c16c429f8ec61f4c3b0878f0c06175c3198696852f0a7c0538296a2430bc416c511f89ee023c0b850178656405c2a2477d8a9215822c6c58d0efa1dc288ec76d0fa5446e27690baa23313b424751178c061a6288ac35f092d444e24791118c8215f2887c18d221b09dc17f510b86720e52884c55f220f1dd43c6437da1ba0fc21b9c373002e0df2882c7c30d5a18a2881c0d30129440633c863d0afd43fe34f8692a18b179486250fd89ce0d2c1f844d58a0613522edc5e30bb543ee0f782a8a1f30dac24a50f78cd20b1a87ac36521e711cc24950f186ca125a877c6a30a7543b617482b0a1d71f0c3c785dca1d319042bf857d00920cd41ba50e788e61242382c7890e09439627c8f56a1c70dac2c145db8c06176a870c6a303720c9a86fc2e705b543763c4873ea1b70d9479950d98aa6009286bc4fd09a10fbe22185ed07dd43561a1855ea1a7154c2a88024a17f139485f50d18f121eea85cc4db21713f0e7e18308a19f06dc0d980b6a19b077c865c107055108ce1428232a193178434950c783a60872860c06d00ce4302862c06d00d642f2861c7af0f19430622183eea17f01a403382e30352055a85ec54b0bb942ee3518692a17311bc26950b780da109439a50b580de033c05b50b38086024a858c3d907b60ccc0e346d981ba1b62857c18f01ba3ff2856c02d01860ea402a50ab89e205c2854c0370125184e21786128a8717ec20b453d8a861a3c29e4ee7807a3b9a853c1910235419619884a320c901ee13081cf00f54296060803307d201fa37fc221039a1bfa851c299016a118a850c18d0389427e24d8112a13b066c28b45a18b3a1684321509b8ab2190a84cc06f02dd425e15e9095867a0cec321508f9ede058c01f8249211d1bc637881faa11f059c298908f0381424e29881c0a1230cdc1ba5071874e41c2847c3210d2542362158394a11711cc247463b8c761d7c2665089863a1a4a843c0df0539421621b839aa1070ed41ca508181a20a7283fc199023541f60088058a0f702c40de5079862e09c47e346d98a66070a131c4f30d2504ee13186d90dfa04ec0058214827705fc09d507784e20a7283ac2f5016d405e138819b202d41a60cd9068a0e711cc7af507189062cd2837c33706f141b6273868aa0d7096c2c4861d0c1941a613f8f02a0cf10dc2518398a0cb10dc1c9506389ba3b42830c3e900f93bc606c8ef087870f0c02f505f89e61242204c42b0725092e125869282cf034c0b38409012541761988374a0b7008c1bb50599e1207d278cc25b0b12187478c81faa0af09fc30b505586620e6a829c6b500a9414601d8058a09f10ac1cd5047832e3e0a7fbc72d0d153fae13f901e8dff096437f82129fbb0eec3634fd78bd61dba7c2c331076a0de27bbc747088d3c8e19883768d87034c203809480f701ec36182129ddb1a2c754c72d06110cde19b83350c853a7e020824b081a025274ec0dd08c127de3e3811c8e031c0437a8f748f9700fc0b190468f8f19a416246d180ce1b423dfc0511eed07f602881fc8f7b03147fb47b9883e3e123dbc25d1fad1ec627a8f228f53036c77647a380ce3faa02ac04d00a9158e32385628acb191c2b2413b80d204ea0fcc05103f101fe033807e842701ac109413d80d204f209fc069027d01ee033807a87a301b41e841ff80a207fa0fdc05103f5044e0278112879f01b41e7407d80ce01f23ccc4431d3d12163248484842b01ac10a466f8c8a19ba3cbc9f71d511e561708e9c8acf191c2b3455f8c8e157a2b0c6470ac118ee3d8863a8f031ec43c0471b8f621c6a3bac7b10ee91dbe3df87bc8e831efc3a047078f7e1c1a371c7bf0dc51bbe3d486ee8e6b1edc7ee472f8f6e1cd2396c72f0e591c36397870c8dd31cbc374476d8ede1db23b1c76f0ec51d663b787588e8b1dbc3a246e78ede1b9a3c7c7a30f1d1e0e3d187828e871e8c3a147778f461dda3c4c7cb0f111df63e5877c8e431c843cc47878e421e1a3a7c7210e9d1cce39087328ed31da43cb47858ed21e123b3c7950ecd1bae3ca86ea8ddb1ee4376468b8f8e1a2a3e2c7c50d151ef63de868a8f771eec34547c38f861a2a3e0c7c10d153dd60288f74a00f10ac803504d8cbe3d62825c6610cf93ce60398f38813301bc04c409580de02521ebc07507ad0876039821c812701bc049409180de024204bc06f012d3ab60388eac828f01c40a34f0786723c1a774c03b1dd141260c58f828e171e8c3855047819e01bc0498091037e40ec0de50458d463aea821c18b023541062fd824ea07f198433c503d84ba031c182828aa0771a8c75e5039814e185a81bc5fb081d40d60c78518a0670374231471f8ed21c7a818c68f0649)) (q (ReplayFast.packedGroup 6 0x16328ddc5ad2375483632a920ca4eb035403052578bca495a908c03124211e2e301878aa3a306048e851b18bca46c284fc185213d0a7e2f1829ea29f00ac8a750718b5a41c2830c0c120c148de06f913ca28f09c48a344d588e2135286bc4d921ad43062f690c08f7303243dc47b7818e1eda77bc4d91ded48ce20e9236817b0654919402f805e02f28fec4f723f949ce0c5811c8acb17942b251a18bc646827a1c5ab1e8549c61748f48a14f03c485346d9831e1b623d1c0bb0f4549be34f904aa4d706547564167807e059a933c4010486499c9358094a4db0ddc247526b802a005c10e80b507ad49a631b84d2a4cf029c054821d00460f5a932c43b04f202da931c06d10be3a84437526180d201b423584d310cd15060dc8540a4bf09bc106525d81d6004c010837924020dda92dc1d1041501ee189807a812f034c04b5259844240f2929c19b0a29471e0e791c69d0f136c9294e7d9cfa3a1c2ea8e3ea4af0d2c2b24b9b9736495c2f685eb1731495e5cd8c310be22e925cdc5e30bce17945cd5255944a17bc5eb525389d2139c473525189da1242921c5b92485493e3348667072d30be2dc85b30b7a30ba926c6050c062d72925c9810b6225ea924c0d70539491e16f82391e5549164bc92438b7a2732920c34b069225ba5b0c5ab0b7216dc5b04b5996b62d645aa4f63893a3d8a854c0cd215148fe0e981f4a47b190c19b923b8aae009291cc331081148de19783df079d48d62ca91d89e73075c79c4f8f8316033c7c7523388661452918c0f11ef518460cb82fe8c1f183c05a86108b1b15247a186050b193f3e12e80cb0c423f3a0f2c1cb03f20794917c6ed0de503a60218090801f01a4074817d001d48b625584af096a2f22915c06100be02a400b8392a45317c42af51bb8c9e15248dd866ea44f17c476246ef89ee05c20f1c6bf0dde078a912c4f30929488e0e591eaa44308443819154a43f0c4417f521d8bee3b3290dc63f0595486617386aea42f0a14170830e817b054405e807ca42b190424a52138aee174a908c22d00fd112e355844aa41f072c0fc520d8c0a162a905c60505d24522904d18308cd3e460e787be999b09847c846af8d5e3eda62dcccd07ca316a903c54b0bca1582902c54f0afd480e2e985d10a9e160a900c4f321cd43e623984f321f147fe3268696a3fb17ec0478418a32f198c168919698fb17e434946d5825a31f2089c1ff0daa044a8fdc12b1bf547e61748f4923ef0c1c8fac72d0fa947ce1578e04852b08e414a51f183de0a8a8f7c5f90b0947b600a8206a3d7096c3df51e98c8207728f3c1cb04d207ea8f2c4f5091d414e22390530e95478e00b801d004647867538492a3bf0f3c1a691dd8e621ce28edcf0f0729476621c8394a3af02cc05481c4a3ab02a481c51d386660f5a8e8c4cb027d473e02781850d9d473618982d8a39711e48e4c3410c85471e13081fea38b3acc29d51c38f861e3c2eb51c18f1e1d828dfc11d059546f6104801b016d46ee3d687730abd1d6e3ad8156a37311cc8dbc6690c8546b62f891aca09f413c1e351b58072017a8d9c47506ed46c61a491af8a96157a2a0c4f10a8146b61a385bb0abd46ae0c691348f17178c27e91ab0c6e18d43c585d6a35713f42f1829f234546a6348816d02d600fc04a51958a9e46528d3c7c30e860fca884c5eb0c06152c88485d6a34b040415451a389b213f426651a18c0215342eb519f8bf6023c128519d86ae0da4012519b85d2369a8ccc325050218923cfc7750f3d465e350867a8de31bc402a51958b8a15f28c9c4410c4537166e28cff07be33ea6e2c3e107ca37128c8c1111b69463e14c832aa31b115c2a2518b9d5e1a628c4c4f70829355e6af8d57029a33828c3c06f00e6342e2fc8d0aa30b01bc03884f5020e05ba8bdc06f00e245ea8c1c4ed21cd41f6051907ca30334bc1148e20a2ff152c2b0517d85320ca28bdc4f1037205b28bcc3cd0bad45de1e684cca2eb0f342ee51738d2205b2158c71b021a0ac28b8c7c30d5a188a3d0c7a10f8545be3e187770abd459e3c785d89ba709446b0c0ad01460a72685c1ef04a521f686885d8903f1f0c3568626903b207c43e85ef1039207e2f185e9103d341668291671ac2053c6854d059a0a374a8b6c467082945ae27e84cea2d30064055811a9ab302b405182989a0b35640a88d04a2cf052c0a68ce2a2cb09d40eb8208a2c70ea42ae8978a2c309bc7b3515f9336260c1a38970a2bb10dc789515b8bd2182c3b787cd229145660ed8642a2af190c0ed82dea2ab01ac12c86cea2a7037c23250838662420a8a8c06d08461cd28a7c1cb03c1453624f833b0735452e0c6818b1b75452632a8698a28f036c8a2c18d016d450e06d818f016d450621c8398a27f09b414c513d8856118a7f6c21f1fd9443e010912d1d4e042a838c5bb0b6e2d7a7a1c5eb0ef92d662d885b50b5a2d62761c46f099d36a6761866e9b4f0b841844d4d88f2128419e86429a970e040124d4589e23d0a2b2c54b0ac93206024906e98f30f841ef8ce480f701ec16a4c7785c20a147684c6b8c4a31a635687b280f7443c0c681bd05be056c0ae814305fe02d413d827104fe01ea631c12f19a5318680e82a88ad33ed4267407b8cc2071434f9043037a13c4349867900f614ec24e86430b2215a419e82a91e12156203dc1c50d3e) (q (ReplayFast.packedGroup 6 0x4c7698e93e4a7e309b419453ef850a0c3a9f6c46f1d694fae0b5816f019e02529f4c46f1d714a7694e821d27cf00540118374a7cb4f9427184d916d54f965b684dd176d4f8e9e98f2b0afd4f862a7912aa72f4e5c2f385e9141d45ae237916aa7bf4f7c2f385e914214f7e5c885f5148d495692a85e30bd2289a9eec4f70bee005c045836f25bd4f6e25d84bd16a54f6603893d78aa615449d853d5a0923b7a9e9c55326a54f461599354a79f0a14882516d80de01d405180af22d94f365df8fcb17654b1e96393b0a797077410d80b6a79301c400d9352a78f4c0c1788141023a0b0a9e2d3bb06e20d7427a810721320aa40f593b0a787153430085d8a7831a342be534d879a4d329dfd3a905b64ef60c6816a9ef309b47bc53bb820e4ee627a8496a76f12bc51a53b580e201cc16e53b3895e2f9a9d8c025275f050c9a94e8b896a131c59e4e03a75e3a2c2948e02a75f148c2908e00a13301c484c53ad8aa607729d5c1c502d94ea60b5816f019e07129d3cc3b050a296296fd2df082d4e96136821ca0c72e945c88c27148e300c587828520c54e8e30191fea743154c321539f879a1e2a5d2cba50bce17a42f18a16a73b15343059127229128f651e8c170bd228fa51ec5e30bde28f29b8d3710bd2178c52d539ba736179c2f48a18a73729642fa8ba6a733193430285b108d14e5e51e85f517114e5627f8af2a7270f3499253918c7e19e28fbd1f70d314dde2a9854f23b54c6e3019391079a4ddc98d865926f62bd29c8cadb25962a0a9c7cf2b0b0943461e684dd21a21f0c3dd820f0f1e3abc16c82e726e94e366358fb6a7170b9c8df53898c0a16c4311538784064e162d3938388720e4a9c0c19b05b54dfe2fb92c2a6fb4b2c17491f6a69b13643dd8f3f0f861e3c27e90d7234604e431b86350bba3b1c107934ca6f7140c34b5377956a2a9c30185db26ea175c10782e70c6e0b7409c84d2a637176c9ba820f05ce4c6c9bb52e388e24b8a8dfc66305b20b6c79c8141028646fa9bcc6030cae1a629bbc2e9154e135454e53758c06175c31986988e130a1438487270f2a08dc107807705b205c4173819f06154dce3b78725061d4dc661d85ef14b14db627084d917792e969b68ba50bea295a9b7c4e509c623aa9b6c5ed0bde2852618cc310bde17ac5274c31986217cc52b536b807e02429b4c4e309b22e229b3c4e509b2244296bc4fd25ad4d960af82dca6c717949975361955a0ba4584535f8cce155c321535d807e4d6e0688090a6b3140c27e8bf0a6af4d5c60384df123d4d5e26c84e512294d5679c82d8a6a70b7c16d935184ee08729a7c4d911154d3617382dca697140c5f45349868636a29a3c333268b011c1bb53438432094a9a0c495267f0d0c2b2533d8cca190a99dc2fb05b11c8e3918308a66f4cdc27184e511d14ce6275888ca66f2e3c2758916a66b199c91e53338092011424a475f89fa1d7c3e790d726633d5c09c90de97770ba47684b71977613745b8532f8c164c14996cf7f22914cae3318642a53b4a7410e532989ba238a993c2ff05b136a62f28da9235d4c969828f7f26414c8e2f9876ea53b154c94e53218c16195434b531f85c21f1298ec4db09ce13845c151cb8cd2472a98dc13905b94c663308642a61f083c85e42d1a2420bc433182d1261d4c5e27f86969f5715243278faaa1b316142bf836f21b13d561738f54a62b47dc96553138cce0b22988c2e71d8d4c3e79c82c4a61b449434c530b85ce0b62983ca0b1446179c98353098082026293cc34b0bce19243e287c124f21d143ba83f10452495a8e4c33f23914c1e3e1878f26093afe2f28ebea60b153430585d6a6070bc416d4c1d8a4a3072980d3010be617c450a5301949e17d45cc4ebf8bd2179c50942359d7e08d297fc1a91dd94bf61748a8ea5f70ba418452f98bce17945c752f781a6024a97ac5e70bca23a2979c43d0a754bc621483d6a5df01dc12a52ed8be246ea754cea90fa94bae0a382de951b0ba454652e985fa0b628e1c54b0bca3c2e78585609a83152c2f291c29a7b0cfc07a8f0f07b5347e69e8d1f0c423502973c0a907b54b965f28aab09fe4642971c50309994b8632b85031d8d4b7e1ed842908314b760d388c8969b131c5a652db81660bfa96cc02107b54b5e27f8bdea5ab1e343ba91aea5a7480c2c252d188b202da967c2e70d354b3623c8024a17b179485e52cb8cb20ba434c52c9828205b2934c34107b543ae3ac87788c5b43ac316862f0bba470426950eb8f7643ac79f9268a58f076c0e9857ea58b16c49589291a5221f3a961c36123294b0616392bf832203c40a352bd81ba119a95dc5b70c494ae68e583daa56f0d0c24252b59efa4ace3ce8622a56319543028696a55f2f5c3028bd2a55b180c3058c22a557180c3058bd4a55313f427f8baaa54f0094952c47b0c852fae2818beaa547179458552a18a06464294fc0b10389177e2a6860b0bbd4a760e98582a537115c29d52998b8e169a94bc36308314a563c787d10d314a4e0f88582a5231ebc7db528f8c0a4522946c189016d4a2e3b787ad1f6d4a262a59282a50f441c2b052858bc630d2868c5db0bc64342941c64d1d894a06136829ca4ff430c2ed527d8c8e49e28d8c5b9236149ee2f185e5179d49e62f2854b21d549de61d85eb1865414e0629052886b10d41ed458d8b56) (ReplayFast.packedGroup 6 0x1c949f25395850a0b849f25341a68213644b05341a85e4e5432393410ede1eec3e68f3f286612bc75a8af90c6a50c2a19caf3160a195ca18c6030d2d4d069a0942f895e2bea9a0c4f7285a12bc57c9341059e12ec152810715c54d06301939514c64fec3e687730eba3df48b58eb528424f642358227020e4d02a16c4af15e550a62dc9428a857195c32c8a9ea8531114805502f89fa40ba9cac4fd2729398630182851cc1509e9a982df03b6509c995910d0046455c32f80b307354a5694a9420a84f13dc9df93530046007c083847ca843152c2ec5157a2ae4d4aa0dc2cf0545505e27084d91771402e8058628a82b0a147519063060d50360888daca81310f420851678f86152c8b3511589ee041c88a540796020b8451c52d188a24b429ffd0b927c747042eb53dd890a43ac8d75301866e0dda75fcebf26014f662578ae2a78b4d4c16f801f27894f5e79f8770a7a742541cd53cf81fa05849a982df278b008c23e9158a733191c8e15397894a4e4e21b851496430b4c590538f898612bc596531f897a12ac59e53078152145a961c5e9263d4ade2618b38a0c71ab43944ecb89b611bc154858301f24ada625c0b308c10a6e8a980df016a0a6a614c4791d9d2cbe079811e960702cc2324a47850a2572500ca01278a266425f8a4694032c0c5008a47278a2db459785f725860d8427b84fd097249544d0878b0792103c21e939913392c0e52393c516062db625c899e96074f145238b03165f12e44cb4b03a78a291c25c8c4a948f28049e28b0316da30a46018bc50b9219245978a470d420b44169903f15660a8c2878bed1e56140c08881231b69291e5238b0f05c2418c17382e905b24e4c5594b6d96064f145afc4bb133d2c0e5b689b116da280458183610bee3b2c4dd4b0396da2c0c4dd481f850a0b8440f4b0394024f1498e89970b922c0c350903f094e2692581c9b91606110c4c34b038c9224dc301941f279217249cb8e910c4e1e743cd91271efa1dbc75784ff28360b849ce903f16061a349eb8b5e9d230a144b04b6d94023a4498393dd138a17dc1b085c9271e15f4038855116d94c1e74889c5278a266450085c92832270c9838988a7273ce433182cf05894c1e32493df258f4344755c93905c2258a748d3c51d223aac90e86a121d312ec4d14eaba78a43a425d8eaaa1d33a4450085c928313a465008e9106c248742fb86a51d9717249c7857d0b0a01c40a185511d9d3aae5bb83cd0f162f6a748d3c50976312a72ec6611a7b0b3c33f4c4b93064e7c4d04b5f8cbe43a43214b5188f2190a214c42907b128069e28a01098313045984b4f8c064e32260c4b9098225c2599c15f05512cc625f8998940328044e293c5130212dc4d14b2f8bee4f8c0a1941f27924f5c2be857f06b63b3a593c3c90686103a590cf2b05452bae7be8ac99d5e4e72500cb3114021a8416982a3054a3cac2bb81610d251e8614287a094032cc4a0f8a0109ee48742fb86770ce20a8c152856d03d615e4795815f0c8634f420b4a019662170c30793c514022b245e292ab27fd2b265008b31174a4f1498e85a90c922b245a38a3715fe2e0c60282e108824f3a564ca0113822cc450086491592170c956898914024f145af941f1662170c3078ecb079a0d14a1083d506ea3a42564cba5169e2b2c5928a0316a20b848684a019662117c9e282970b86183c5008ac915ca2cbc5b59415177e2ef421f86031cb92b265d2860f09fa2b244cf92ab13060f3421f878b18963aaca0b4ac9966a2c849c98b3294034f1459885a90b864c745af81390c922c9c25b8b4914022b241708aea964f12dc593529d859e0a92593cb2722d52d7e16d8f2b253a0a8c1679306964f2e943b087630f1e1ab43e992c7273a2d7c59352c7940a2b44a038b6296bf1d8c3e987610f1e0f349ce878b16bd2cc659884f727ba17dc8b6940906b62db62fb92c705be050c76790d896632cc4a0c93c5263a50349ef8b6d14222e0c56d93d90c9211bc17093d316f61eec09c8503284b3cfc267540da78a2cc425d84c316412cc6a0c93c507ba4f64a069425175a12cc59854259d9612f45a34ecb8c9211bc25e8b4f15962cf4501850305c23b2aa06d3c5281a12ec2619426a7b3507c9e293d302864f249ec94212849509e59a83cd0f162cdaa12c3751d9e1602a10c4792841508e9e48024a81b4f1425d940ca84319849ec8642a83f040ca0ec1f30551506e57982e11455506635082d30d01505e9a68bbea82b2efc1428a1ca8274faca08c04302dd503e2578bb0a81b130c59753d3a7a64d4c795801500460dd42c0540b8c064b2aa04d3dd0bee4f5c2be53f385660b62983d10d014a06348d44aeb974a1f143b18aeb27e65022575caeb260e282c1e68a1ca21b0b7c88682daa81313848b58936a80f0a147518625088a49329f9c4e10f761e243e2876327e645ac4da4aeb8f761e243b7879d27e64aac5ea8aeb280b0a14312540386d21602804d0090fa94ffe22f8297143e2db45e38b3127fe110472e540192724ffe1428962a1d3170c1c490e8a7fb183c72851278f3a1e6c7be8eaf0d2e1a743199126a6eb1e743cd8f7d1d5e176c8929374a7f7180c32c86969fe71dbc7f953f988660f5a94ec2df05b609dc94e53f78c060a149c653a583a64e929fac54f0b014fce8ad860b0a9a449a9f2c1ad061d)))) (q (q (ReplayFast.packedGroup 6 0x1f443b987071efa1ab42b282370bae149c313470997ba4de460246838bca191c18587090d0613d45af8a91178e198c16793cf05491a0e384830b130a1a0c0838139054a0aa416781df12c630c451b8a1113c228b41e6850309aa3ed49384c319362293c17085e50c8e4b0c3e187630eee15941a1849508d63ae461884ce95232a4450f4c318a062dea5e3d31d05c21eec3c48eaf25861d8c7d68c7726363982384c30b09ee1c244c2c30b16be2f1c6188985027228dc50f89e1145a292430192cb08de136c2818568978f280433191bf059e0bf49e282a3054a050c0229008930b0c2c5af895b186205045e382d9041e36bc4c28e6109b64bf2730c2e9154d26164c28bdd154e30140888285052e36924c2c4db175a140c4c24daf85c2179432387c30f761e3c75794210c063eb25e3c50f05ce0bfc13f8271232236bc26d8bad178e140c7304daf97ba2a9c6028e910222180c6d7519185c2179432387bb1d5e31dc7d6cab5180a2fbc624c50324e130c688693c526a602cc32f802307352d7e57a84ab15cd2a462558a2c949f262426e89b08e13041c15481df222a24e452789c305c21794384877522fe16e44bb4a5198ee270a527caf509662b2a341c4f50d05284e3ba8f42930b17945e386030a3d1a0e08393be8c574c7c4cc430b861628344c2830b05a21a8450082d316424f244ad82a3054a05040af815b03be041c0b0850f06560c9c349828104e20b9c2f086830c562f8c2538bbc941b1a84169904a930b0c2c16886a114020b4c590895b054a04e4083815b0a1e0c9c173898525ae50ac34d87cd0eba4fb47e58bae930b2aa45ef92d72321256e091811f003e4d4a3d2c11112551a0e18582d10d4228041698b2105460a9409c81df02c2041c0ad815f0d260c9c17387a50d0617f23d2c4fd0f4a1f343ae93ed281d1e967d68f4915411a0e350832b05020c9c17384fd0d061e943e6875d27da4f323d2cfad1e922a8a341c4fd0f16180c1e4869d224e189c3e6843d0ee64cfc208462b8bfa4b942a586030d061a7489387cd0c4e1dcc7be843d0c551a0e301854b09fe4aa454d84b70cb22cec34c92d10f9a1dcc7be862b8aca175c1a183c90821147ea108f7f0d390c2e500830b12b6147c3418ebf141a18ac7a3931116be19243d28bce8c573afc7a3862b18191a0ea03868305c2284c527939f14a11a0e58b898515b9147e500830b1d7e256c2878a0d15224b5c58c851f0d0612bc5f946838c5e0f3499291a318921d8c1ea833f06821f4c321932b24e2197c55b451f94020c2c75f895b0d062a4458c851f18612c662578b7c952312bc5ef4a0d962e2b745808985879a1e2c58c46839402256c341851f250e2c6228fc95b0616280428f8b1715ba4e7c580495b941a28041858ebf12b62a444c28f472622191c5af82e127292d7e9a68b5ea62312ec4c149858c8e2614618928785c24d02618c4af269a2fe24c2c4af13092ee608382a4952328344dc4a6f85c23fdc8cd495b941a256c7a384bb15dd256e5dc8a9106162834500854b12b60f3425d8c3114de198c8df82cf05fa0a8c152804501fa402608e9021059130c627e8a0106163afc32c93d909ea041c9df813921ae1d843b1878f0fa61774892869a95232c1c506c64714020c2c75f8a910a3e3d1c98e92872715147e500830b1d7e147c26c93e5141a12bc5184a0d8f160f342578a0c8a3f4c449f284e326d2147c5bc865728612a46618942d15222ee62578af895231e2c1e6895a86172804222830b20122a447a384bb179d2a468048a01088a0c2c7a389650c5612ec3d2c66114422f3414282e109fa06b430187a50c4a16a433f82cf23f22a42315d41714722ee417081ad0c9218aa9cac4bb144d4026500844506163d1c804936d89762682817c79d0f9a1894181869ca0132804222830b20123d1c817936d271712ec499536d89b24a1e32393e4a05f24dc32382e1132e13843b78725035a4fba3d2c2e1272a1e92111c54b0c4a088c1159287284140265008445061630c67a38abb8976257240fc3c9050a0b84323868b0e1a08dc03b87950f861ddc2b285d50686502440f462b8ede1c949f744459862178c2f485e514a10c2ea13813914020c2c96b8445163230345fa86571f961d8c3e992710d364e2c55d444586162804a13813925ae40bc80484d9088a4f94315862f1d6a1d8c3e992710d2e1a6c30182e7237e2ae2804d2d71472302c5ef82e1050a06b4301865720121a5a817c4af15ed149e03b834307925022185d42702720c2c293902f268312bc519502f888a13649884445a05e4c449a08a31035a180c9b687cd0fa61d743b6916b1d6a3bdc50d846b088a3d7c4ff536da4e21a749c589dea683195c7e587630fa649c47d6869705ce180c8df89e2a62312bc5154527895e27b2185c647284e04e49a0931109b226e426c82e1050a147c9b68be30c06149c0d68659153646fc173869d23ea0c2a9b6c51f0cae4db2293c6030d2e1f343e887d51efa1ab439694210c4e083c293930b06154db614284d905c250c49b681ad222a50a45a45431850a0b8430191270d2e189c3ea8527272b1cb49f7451f850a136427f851f17c6180c31387a50e5a4e52988c2e10ede1eec3e68f3f27ca50bc93894311f963ad45518635262246faa18c4af17c950be27e84ff17c94f9614282e10ede) (ReplayFast.packedGroup 6 0x45fc3b8878928421bbc25e870d8c06289a118c2370d3e19e42d484f104621c3425e8ad116c64bcc53e470d95da2a549798bd684631a7c33c85a90c8e45fc3b8877b0eea1e24396870d28422d0411887c105c212f43018ad29683180c4d04a7794ee24cc25e84ab13fd29de53b931b097a12ac5a0531b976212cc59a4a77a63612f42558ac716864cc453b531b932e4d042598ae326362eca9a0cac5166e4cc453a52c3976a12cc59c4b3397b212f45b24b098a4e111411b845716660d8c100853d134613e497e910d1612296455f8b1d274e0b848fc4b0982722ab44fc8a4114b6136c237860326812ab63238aad09b611bc26787630fa64b0c58f93fb14e12ab65568b0886c708dc22b8b3309e206cca04910d054a0aa498a815d28460b6405a821b05aa198495c81f506c61042599c23709e250942a2853d0d1a4bf48868519016a10cca118b331dfd509611b84f10366502488682a902ba508c05a85190a761a348588414a8470bfca0bd0c705b1505651484ab14694f1611b84f10d461a4c0dc85450a7e101420592fd091e05b423993c4a35b152c8d6540f89e20d7c22b8f5f092e11d4a07868d0832103c0b18f050a79503e27885450a76058c78284108bbb083c2ee53c589e21a3494393c4a81306cc0ad910ca7cb10142a24985930a3ae22eec3c90bb94f6605380a505fd4f1627893c502b614fa9ebc331072d4d969e794210792083c9b28410a79f152c2eb53cd8b5e30e29e5c4dd15214f1e2dd85b712fd149e11b85270d3e4c9e0838a368a4f041c1548f2b0282149c11b8d4509e21a4c2fe9251092e4f1423a836d0a32508c05a81d3264d4f1624b84050a754efe23689a4a75f13744c153958cce169a9c5cbbf09ba2dd2397c72f15dd4de61a191baa37f0d2c8df51b18c0646c47ce92caa6eb1a8c1684a49841e292260dd3fb14fd2d2e60d860326c210f422b8b4b236216e4959c77325654c7e5148bc117b6180c9b0843d08ae2ce42dc931f04454d863519355837213c42a2534d8a7a1514285868d25723bfa9a0c13913ca196417492cb252a1f34107875d05b2133c98a933f89f214f2967c15d0a892ab61709361155a306c32c92cea6630b84995c65905d24b3a98dc5b9050a180c11192a10c491bbe3018a06840308dc937869f0cc219e427890ff0a4e4f2493c853f0a8a173428592fd08b6102c377931b02060a84320847928464f2c10090d084631a2426d82311d222c1c8cd8aaaa5e70b8414282e923f2505427c92f2a63f4a84311531b8c8635342c8908ca62b06dc0ad807b05494c4635184f105a14bf60a09380a5cb50943dd52d589f214fa967c603050a47da963c6570cb22a92954c2d3064d4a86301912709924dd27acc65f1eb14a1e28c84530a893d6634f8f588d2f083ca1045698cae140c23885690d2d49e634f918ca47702a428c47c985d21f24947522185d231da8e1d103215546fe1a48b2aa323057420a518b88de11c45da50eb820628da868c45b08a602da5a6c4b517d241cc5a64a5589ea1242141d1c11d7108de52a8283098a08da500c2e9152108de52a823714022732804c4dd17213fde320847527093eb633286431663155491d4a5594aa2cc44e04c31a6be0092598cc311662041c2f2854b0c9a0aa40ef8ec50b6e29544e14b31986229545984eab8a062f1a730c04906ee36be01181f4986308dc52a89c48e5f180c3974bc78f5a1eac3ae8eaf2662133a270c4e1132d295652a84c5020e0aa411b8bc713ae13f427a8a011b5e11cc6184daf83be12541a180490aca07d43b881d31e123abc16c864b259d30c611b84af135d2f1e11b89ba976f012482c4a55898a29525c1c5b713412d7e86190bc94ab08dc52a89c492b7149c4ad4b2188f2155499e4a5589762952553c4792259256e89082f1059a3ce44ad8669278d2a3e3018bda94ab08dc4d1472f8b6e088a35dc72f0d7529460ef89e0844f16ac2dc8a5507122822111c5f30c8e088c3b787bb23861e743c4862504425082111c2230f3a1dcc7be917f044e5082524d2d5284129160e78259244128de16a82a494230b847fb8da693c30b541514985a7ae15923cdd0eb24ad1d9e8c5879a8d070b3c5dc43cb85d20c1a185c2e90c064c5211bc23706160a0e50089bc846f08dc18589c0846f1a0c11b85e50c8e0c2c7a38a0d050628dc50892c713850a0e98e86610c8e3aac14182cf0546077c8e185a90cfd0a0e75584990506270c2f2864721a22622141d31d0bca191c57f886710ca2e0c5538e61176e0b8493c86591d8e0f2c5378ed1018e068414185098d9a1d9c284495ba6aa0b12341c2370bca191c1858f47141a3aac3418a3713de292450f860309b61eec25e8eaf0f12280c965939d13c2291440fc2cf0e13171c77c4683938626c47a384f70e120b3c15181df0d06136c4cc47098e12136c3018ae7151e0a149be47098bca191c4b18a5105d22532341c6470bca258c40f86031a8108de11b86830d4228041698b21054a0584168c5fd0d2508de27b86830a1e0b44350830b05a62c844ad82a3054a04e40ef810702b60cac193828105ce2614344823709b62eb49508a8e846f28dc3848237180926162f2898515222a745f786590c061a643e6877322fe16a477d4a918cae11c428185690d3526165ee84ab176d149e00f93ae846f180c2a585e50f9a)) (q (ReplayFast.packedGroup 6 0xa92a14c2cd05453dce065841f1ee51dde2a587770f1e50a42b052878c064a1c194828127194ad695a85d6a88701248bf51678c8e459aa20c97b12fa18044bf543f85b603c4012543d842e08daa1dc5fb052d40460659010a873057c0a346cb809a1b2aa1bc59b21053ff606c819b1ff950d60398275016d50ce1d9906486330c64349543181860152a16c731069d47ee6da91fb197531a6634866e824b049c0928c9aa85718f41645429a422077c107824ea84f0a04192542586ca4652a10c5a317054a6e277929a8b1b19542c649e5811e279293cc4ef24f14f3e2f293cea4231794a1045418d4615028d7c5e5235d438e2fb90e2817f02fc9085331877248da860c4e3218149ce2fc9330a21f03ac93944138046443a208c4130d221042a11c03b1e994c8e3239322a813191c3b753ef85260a4405b53db89ba1f02797c0471e5e042a1bac04706e93e8e06e8fa2a793077c2b34fc39f8619ba8a1c27322854f160dd8328974f4f1461d85ed174d4f162f185e717513d2627e8f48a57301c403792b8a76f01bc03a8416a757045c9d3d07509494e3e08b82c8812b033404a53658aa20d742be53598b0a15fc2a88374907712d4263883aa69b06e4855534188de1212998c55303d215fa98fc0ef02dd301e053929e94db4d645368c06a63700940a182da96a319a45a8531589fa2f1a97ec15b25e70b6c0c6910ca58f4edc52552c386ba11d424a52a58cca4a9295dc07100e60b7a95cc0a301564eaa8bfc07522fd4ade0a180fd02dd4a8606d81c4a52300f402f4c4b814a312a943c2e71d61492e0c8811ca4770adc16d5221809215f28ffc2e123ed41860199060a3630c4c16d51919e7e435a8bfc333004944fe2ea8212a24f0cfc1eb510585920b140cb811c985346dc5a58c28a1d7029491d50b184f6082283ac437072927de4fb82c2a05f3b3c07e82a49d1713147454ee5859230960798642983715fc2a8855305521b0e07e80248087010c3614c1581660e525fdc02b03c92e0e13e820896cb39a42948df294db13fc5f34a6ba7b64adc5e4460794da182c53545278a4e181a5a5c66925492d066fe8cbd025636da599c4f51d4e009407f8490963b07bc12a4af18d3a452460a84fd18492b8e047918895a712ec9c74aad89fe13f44d24a5b808e424252cc4f121fd292607786429483193496349e589ee150a427d24b12fd1d6622085ed22091cbe94891fe8e1b0bcc83a460989e242ea100c609097a0802304cae309662b12303cad315e1149e25f8526844f12fc113420189562b1a042c08512b60214100823709e21a8c0dc853f0a8a13e411b81b908ae116c35193c724320ca4118d13f05b1080611b84f1010a1a8c0dc854508ae4f141008231141a2cca118c23709e2021435181b90a7e08042a2844525fa13e422b845308b610f49e28a0d04624c7c09c8b4b155a11bc26d8603099e449c3b186230fa616e460d4201846e13c435181b90a7e4bf494341ab8c9a36a2042c237010a503c1008d45020e1a0c15292510c7e190423a85d327a206869c28396810b1114100870d0342289425f808483431c342228759046e146c1ee84bf17ae2bb42db828505c2213c42884c71f6e4e343d987b50c0e1824356872d1d464fbc0d581a11dc91c3622282370eb21cbc25f8a270e1a16dc326854b09e229dc22b8fb71d8a36a475887ad03be0d0c1738f7d26ca0aa2397c4bf134216dc9fb8ae50e5e180c9508a4725751d66100844501091a5e25f89e48a4f12d45714227896a2eaa042d3c9046e13c41e9869714b227e452d8a29282a180c33484bd1412115c293918d269a14f4346808525fa142c95c80b7081e0bec1a1822714920b62293c23707a6290426d846f14b2180c32381b703661d6427c850b046204e429384cf044e1d748174759846e115c33484f10a761a341c28237036606dc27892b9232208c234bc23707a6191c278869717b230ec58e8c1905c212f4255846f09b62d945fd87c50d16115c334875896134b0c25e84ab16890d8e1b18efe8d2f08dc1e989a313b208dc1e986470c0625b417089bb09b631dc3dd82e70f121a5c16c4afd97b612ac5fe4ad389562bf23acc7590e5a4fbc0cf8133231a14f4242868d0a160d0c95c840e87a71a7c7a94363a1620f4c7824201840219b49938ad3040229dc1b184bf144929de25f84c713f90d8e5698201088a08dc278845706c614f42a292fd0d1a443425f8a77144d2b4e1008ad3161212fc2638b34961312fc263934095a708dc100844509e2115c1b1853d231a13e497e868d221a2b4c25f8aed152a2f5c17485b70d5d2b4e25f845715a62a5c53bc5b70c9a29da569c4570ca62e0c53bc54b1d8a36a40ef83430552057c0e34a1b897e12d450d49e5896a2ec2377c3f90d25149e23784db25c908c616d913505bd08062228527161229dc118820113461bbc52c89f914b627948d88a088ddf11142938b0914ee08c410089a30c8e1bbc60c8abf18762c7426d9220955b12f45b346ef888a149c5848a770462080416a86ee8ef719942d346ef888a149c5848a77046208044d1823721d613c415182a51e5607d40af813900462ab41bc84f925be1a3429f4231846e11142938b0914ee502415282d5046e06cca0482a9221a4c5416c820f03be067c222869f0cc219e42d482310dde289425e8a048ddf) (q (ReplayFast.packedGroup 6 0x8843108940a13f09cc06a94ab05391da6670827b056647b477a46d7877a49d2072c43901aa01cc8d5827919c602dc8118267031e06246698ceb055e039484f86d70df2483c3b44feba57616247f58cee8ed3407466c46d384fa33bc05a80b10d2a07de28c8cea800f33bc30f84210196161c12b80b509320e24a6f8cd3009e060c0038cdb04ea33748aa81138ed207da003c183009e0abc0038f930da61bd400581fe800f001c0048112a9bf0e3ca6f550780ba3132a82c1cd04c207eaa81cc4d01b604ac66b55018236334aa7fc4a319d53f8e20f8fe2a9fb0354a7dc12d19ad53e606b80b6a9ef05e412e87349dab0ce476a512f866e44baa7ac61719dd53ce0159350a9e30c4467054ef83a20aa2a76c1d903ae33740ef80a901aa036406b8cdf049a0884a7683bd076e33b42c08ca9127553b60eb8cdd044233a466b852900460e4c6a1853d127153361e28060a9570c6c6705351818a0152934c0cb0c421132857c22105193ff615c8ce09f230e747834433886652aa7abc2b319c11e1e1db80628ef701ac7c8460d85ae337466686fb0e4207de3bd860c813b02742c48ccd0df61c840fb877b8baa170678f8ce683ef0b9c95d906b08361084213842519d233ac67381f7039e337413b90af1ffa335c09b8c4c83ef0ce430e85890bfe16a412d81f71e3207ec2e08c4d1daa3b64934877a8b831bec3c385c11eae1f5439686f50e260a3c09b8da69ee318742c48f7100d601a466e82d719a93dc612d80510f7e3dc40e481cf043e4d4466e4fdd8b120004a6643f58862162489a8cdd039e333478c8f8904421ac466c8f2107ea33948568fdd18991bc69188ce08003000400486f0a9d701b420e8ffea9d30f7479054e7857e046aa72c5210899538e0b994e319ae410c078812119aa05fc671831300f74f6403d54e382ea429c66a54e1877a0182a6fc39329bb128ca6dc69519d540f695d861b0c3a33a466f8271203106be81e830502f206ba91ac5c50bf2480a535c3b52469020e0418170898313045354d9585460a946abc04502152bc634c864d15e1052e0a58d569a8712742508f5a992332440978d8699eb04bc09a81371a850ff61fe908899e333c4114822119e933c667882251b29513e50f944ea9b30464a6bc669094935f663c8d7c9aff535c6bf83e519d1535e1f483df19cd535600b8394a9a701241bd54d187be11242ea94cf8e921cdc1e8444987be1122a66c2691ffd532e16f819305b13a7629b8e9ca3e7363c8f98de6a99353240d681a7110553264b181a51119235646a88f1097a235a46ac4b30956235244dc2e105c6226aa63c0d700c14476239933c9def447477b53e38bee4f8a0aac7c50dce0552888c365222244629f1c4f306d64eda434c3652115211e27690f0908721a442384d9108521a626e84e310d113361e685e727c613326a0c68f257132863238d40993f17ec7664c778bde31da62ac663015a028c0378073059e0a7464f867a98a701bc03881690156028c0e284f12131133e23884ce98a3314c6508c5104423152650c22504523282654ccd90aba339264fc68d04a1314e6298c9f045a32a286cc5f721b153162fb857ca42b13cc1b5921521c54da62f384eb0edd442620c841506860f24884500984320b62601d3692012300a949c5f906e24a4aa61c253298303440495367a6ce246c26f8c02a97f0b94272876ea97b406c19554bb842e0b62a5cc1b90a7d52de12d81faa96b101c859516f8a9245ba7e1c6531f852f0e2628bc28143032c05054b38cce0b2aa58c77b0712174a7ced1171f3a481aa57ce331b6e0abc7364f55849e3d5416c477785021ddaa56c047055152ae19f83daa953292401254a7858a0b240cb8ee523720472a52c21905bd416e00a905aa94700fc04c54a185c20c1aa4fc5f903de4812a4ec5f90afd526e06a81bea93313cc1b5848ea92f2d2c01251438876450a9c0c195270147762788146869f13d4a254095865e0f448ee834e806f00dc04a54958082440aa49d18309da5246023848ea91f11c48bb54898c061762634c43b1f41052ea448c690295078637986ed03c152362fb8584a91713d424a44698b56181432a84689f4701cc13c8fa2a91305440a554878c7e0b12a42c0bb00a9520e2158398a90313cc24b547f8a76037429f547d8c9213a43b74d03802e01720a5cd090296340a634c14f1ba11c562d689cd13b216ac4e946eb98d218a22d6c5ad139616c44e345ad8b5a16dc4e841e3806208b40f180be835f06bc37587148dab04dc36a4c7b826e04b463d4c75826e04b463a547b803a0ddaa3cc0df08c551de1d99238a8eb02940598462a8df004ca375473a0020b62a38c1990241028612f80a0a8df00841bb47338e661b1248cc919035a232aa36c69f0a8951ae2a785c30afd51a60eb8275040d519e0758fbb023551967b5803b014e01629d4d3a9031605aa925c0f12495518e06a81c4a8c310c419c839aa8bf4084a2ec2cd008a0a92a2dc58923ce1bec3c385bea8b30ccc9fc545781d6047aa2ac1970241112620e8448a8a71a7c81f54518cc219fa97dc2e325f5513e51484bb1495287e26284bf143d505650d9414a89b180c9599206a33318143be94470ee60b9c3ce9198a84f445c1739426a8973a9c247544985ce07dc16242ed830e0bb47b95447a51e3e747a15445859a) (ReplayFast.packedGroup 6 0x82c66f826d04de337466d82770de616fc2c38ccc8b7f07dc1058cdf01e209c467180b500420e6c79394da84ef07dc1058cdf04da33741378cdb039e02d483580211f2e08542ea94fa841707dc05a80f30042007c13b8cdb0b4a0e6c08b820a84ef54440bf81f7016a03c466a806920d600842df8ceb084e1e1462682770b0e1624a2d839484ef1b5c66b80512a221b3c35480a724461dec66c8cdd04ee338c3db861d28b61b1a3c2c17f01e23354034906b03ee02d407980210d9a0e7478983b119d91b367ff86cb1fba161c0168ced210633922dfd51120d60084009801f0d9a108421294e719d2339c2c384a3081250cc76a8177073a33946268ced0c3a42b484f86b70d521e141468fed0b7d1b36028951102fe07dc0788cd500d203cc835802100261b3c35486cd19c63dc462686d719ae1edc30e861f19da3bc46744f7182fe03c466a806920d607dc05a802109460e6c1c98587073a3ffa366d511016a029c7b88ced29c21b320bfc1f7016a029c0788cd501e6008400c809f030205d40bf8ceb19ae338c83486d719de1b3662680e5013a128c6768f11073507dea6781f725b2339a0fbd50719de109400c80e5299e02dc05c942119b601440788cd500d241ac07181f71e4e1b3467541f7aa0e33bc212801901ca533c05b80b92842336c0788cd520d6038ca8181f6aa0f533c30a550380a201a4366c1810d9a1b748e854cfa99e47aca71c42b19d1533ea678ce32a06338415a94e2aa0710c40788cd500d241ac20d942119b6014436686dd01c6339c8e8843719d553ee1ed8ce6a9d3128ca8554e781e2109c2128ceb19ce3c9ca3054cf81e2437aa10cffd284116962cf85a50c85508600f8206a0d7508412b801f040e5084a678cef04d641aaa67d42104ae007c2d18208a843095c66d826919de185466d8269249b10e4677407b81ca318c09b8ce119ae0ad4189807b0241487e0c394e3056a338a6a1c39d0a42107c8f5874f29f51bc60c28181030e334c66a86f119c53076072811c8f7b0134290841f23d61cd43a387bd29d25082355c1ff1a8633ac2908cef03ae337401180150d560e54a1b839d19ca3c7c5a4c421087a339c6bf94210baa0cbca6746ab99de3374132806b23d602a4218838519ce1754a838521084201341d6924d1692113428386aa83ff008c1cd94612a160e5c20d843719ce33bc675806d03fe336c0eb8cdd0baa30741de83b5189a339463c8521065e533c3de4c1d83ae337413281d119b2076467591eb19da3074626802b05ba06140c38cd329ce338a60ecced19d610f436b83b719ae14f42c08ca9183907fe036843719d60e7420d91eb0392014413481ff19da186c37d8c4d0dae335c7f1c17b1fc51bee2c4826903f61bec3a7950c83ff0e741de83b5189a339463c8521005a414a0bbc3b90811044e00f80e52a0210848f58587009e05dc0ff8cdb03ae166c66e8ced00d6099430d81130d9d07fe0bb801b01ca07fc035806d19ba339c136843129f2540c05b41ff84d2013c21091eb039203947c986f503fe0abc6708ce304e2487a0bbc01b030a05dc0c18ceb19ae338c21b9146a9f753a422354f58942190aa10d1eb087a339c6bf841d088d44fe21c80e504e64aeca7c4d0384ca44fa0d1c0d900c10646072825704be53e466f40e5aa1e3134072839d2a250396a8a8ce901ca107c675819919a6063ca7d40e581ca335c0c88ce3032e04b4669419181ca335c0968cd30332064467540e5aa2a33a48f58d030346336c0b980e5031206346268cd519c601a41338ffea3d7031406494209a07161c0d18cdb016602c4a878c4d1a060ef4676858929e9340e05980a51a060e520c8c19123d633baa8ad50f189a0eeca878c4d2a2702940304fdd84d23f7216ec3af05b9544606380c32843335c36b8c4c87eb097c1fa4feb9dba33920d1c1a31ffa3faa0d1d509034541ae7ab8ce28347068c677906b1899068ea1080a5002a01640d18c4d1f9f04ac66942dd883e1b2a0d1ccd7031a06240eb82dc83230294058950f189a1b5c66b8059025a00546698ce10322336c15c82068323543c62686d719ae04b4669819119aa01a40b480a500b200ec66c803d02e6099c0e5951119da32a47e787bf0346223c9fa88909f9f543c62680a50dae335c0968cd303223354a888ced00a201a4030839d0a4605cc0598587077633a47e78ee319bd544609b94e11899543e63181370316335a835d06b0256334c8f5c19719c60664a6d506b99ae0634671818f29b53fae05894ef040d1c8611c829887eb1874147409da57602dc89a825704f609c466e8cdb19be01ac0e78feb03f6030c8f586fb013a1c841d7906b19d217541fa8ce6aa1b09a420d8437085610c46758ce919ce0ebc06294eb0a021132a73c01f032e539aa85c4390735542666994df8dae53eaa55c0db2045516e1de8cec8ed3536c67746d78dae33b407280d50ed233ac0c792bb086e02dc13e8cef1ff2337c30e943519ba407466c824d044225023b4d45b0ed13b661dd8d031db1516e07294ef28411da667780e50ed247b634a8ce281cb336c36b8ced01aa039467791ed19be406c030805919b20e7401e8ca928b6186c93ac3bb19d147b636b8ced0c3a0354030901d073a0edc84fccd91952516a072ccdb0dae33b406a909f19be039466e8061203a0eec66c824d19d2))))) (q (q (q (ReplayFast.packedGroup 6 0x339c0318c4d19ba02546729083016a0a7204ac5d5087a109401683a31afe02542ad85cc82270e740898cdb00a633b4007901319de09a41dc83b519d233940ba80e5200233740c88075016e07fe13882d8832333a40728b490a3614a413b4175886e10c46758ce700da081a007c00f053209c413682d8801f044c66d858700a633b40318c4d009a0394148819119d247ac0ba83b519ca00b40ff8cdd00d609840e7820719d610dc05b8071003a01d466a839b19ce128c20e832f001e334a103c3b519ca0e740318c4d0de21ef20ffc05319da0ed403180e301ca08e4800804b06fe0e140ff8f0e82eb0a442c380e502ea10dc9268ceb29e247b20bac175016d06462c38ced01ca10ac80c83b902eb00741ca41138b0e039413781752379014e0318c4d2576014c2c3811319b63f740bac26f00c6313479394e28227014c95d80e50b1205d46774053832233bc95d8063189a03940898cdb00a61e1405b4113840e064467792bb01ca3fe420d826f2576038c0729019086e0e346748ceb0892009c7878203022511260318c4d04de4aec072901919d20ebc30d91eb1f9d081e95d8063189a03941038cdb04de40647938ce884e73d6c1044207832233bc95d80e500a602dc1388ce300c61da4626405384d24aec0318c4d01ca02d40299019086e10c46748ceb19ce186c1d794eb0df606040c381cf19aa338c16b8cdc80a7018c0298c4c83234aec072817584e6407a031cfdf19da018c677913f19be05d406c8ce90c4206443a686a91fda53f4669419183223f7c676806319de44fc66f817501b233a4310951108721b5c66b8207072a542c1ce94fd0f7207eea7f8cd283233f7c676806319de44fc66f817501b233a431095112576038c2c385a319b6096c0c887130e321bd43a781fb0392072c66c803b06730094103c3310672339467383a1089106460318cef227e337c7ef8ced02ea036467486210e3905d60318cef227e337c21c8fdf19da4aec36b8cd701ca02dc12b827d04f209fc66d8cdd19c6073c0ba858703f61bd438992590f6e336431092750d8d05d636b8cd700c633bc13f8ce302f209e466e806b227e337c7ef8ced04fa336c02882572a22028467486210f6e1c4c38786f50e6a3dd420e841f055e339c6758cd3067253a2031cfdf19da4aec07180630b0e162466d916519ba028467491eb0842186c0c88cd9007607447b38025014e0cb4198833902ea3394673839d29a106467ef8ced00c6162466d85870322029ca76820883233f7c67680630b0e0284674861b084247ac2c48cdb22ca337413292bb0dae335c0728175073a0edc6728529089a2d243a684310d523fe48578cde82eb017489494d48143036476c409f84da1c82031c09f1fbe33b42158ce90c36028466f89d10862339c2158ce901523f7c67683871dd2018c654841118f24fd44c540a1813e10c4673806d0dae335c21b8ceb02f610ac67485251fbe33b430d91eb083602a412f89d1100e0e1c225806318f1027e95d80e5013e336c0508cdf01ae3fe2050c09f19b653bc36b8cd7040e338c0bc83051f3e33a42108fdf19da18746748809100e028204fcfdf19da4aec0c886d719ae0394369809f02f205d46718cd5207a1832369cfdf19da4aec0c886d319be544430e86f70e3b3fb4a8446f780a24aec07187130e1e1bd485b81fb23ce339c0e48cd9067200ec01246d3a576064407280d7200253e466e827119c61bdc15786d319a51bde66686f70e3a0bbc1808ccd0de63e5c0e78211043e0a5a7f6c6d719ae038c3db8ce31ef633827efcfdf2a110f161e281a2983b038c60e4fdf877a0184915805f0152127c00b8f12878700f41e141d799be1884a888439086233bc673820903a2075c66c913b19b93c9e5c18ceb083e47ac8b08cd900563c9c21c8cef0d5633b41d7861b1f9f015435c874f29c91aae3558fde9e4f3f3c07291bc9707039421b8b8304de3f3c8de4b83886e337c5c18f2707352e0e1d691eb00460cb4198833919ca339c20e916517063374677861f29a13f760728ff91f9f497c06d8cd719c20ae47e7400384b6038c07286b50dea000c63182ad023529ae198951124d21134676861f14d633ba6a1c6b9221651846a18ceb1e4f128c6314717874e33942159082885f10bc2ca8cec885f1c5c21790388e2f33b46708f2719be533462687171f0f04dc66b4f71a57602da38bd511085e3dc47ee8cdd0d623e1c66d827d0e2d3f7636b8c4d01ba10bc07180e51fba01546318027005a00ac821811d19ca336415e83bf0af248248374fdd874e33942ca90829f0f038c7c48ccd1eea161c156904319a60abc82b8ce29ee303947d14f57866229aa793cced085e037c13983b908c63b5467080df210e42242fd82989dab118c277846680a74aeca888cdf23d633a4072805320323134a888cdf04e633bc3c2c27119c61da663186d381c60394a6e811c8b7f039435b86a90d62013495d80b71ff209f413d8cdf19de338ca8890b705d60fd2103c27b1eae081a21ac3890da5082e671913519b9000ea18800303f1038e07181f799a6537c6318c4c82ff10dc21c876881e710dc2188ceb0996339a071d06b01c600840788cd500d207dc0bf820b19de09cc13e8cdf19b6544402880f329d233ac21a8ce723a2108c7c34277838a335a079c20b19de03cc2d0420b83ee) (ReplayFast.packedGroup 6 0x3e0769438800b107c06083e1099604f436f86dd0e7a1b041e7800500f9002e0058e3d0452387a005c22d044a3872003c68f02e1000e5ac907116c22d9a000c1f70002018c626800301b63e1a001c063189a000c1d6800b19d1000e60e84a319d6018c6268cdf000e336c00080b900061d2c0058ce9083e1484223844d14d649a463c861f19ca33b46738cef013a16546a1400b80c6313400080dd1f0d001e07180e51ffa046a000c063189a318c60e800119c6018c03d8c4c800300040c1818703f5000604a8ce9017a003c0298cdb04b6018c626951101c603940878cdd0002339401683a3013a1b2c358806d00123e2467381f908620ab489a81fe8003043c66e8073012a33a405e800f00a6336c12d8063189a544402680e50662002c7c9806d19ce10c489a80b719c609e4677809f0b0e001c7c88000813f01b4673843100a6336c84187ff0b1233b2005c10f19ba01cc04a8ce9001e039404f800b072a44d405b839319c609e4003400b8dea018c626804d001e544405e805319b6096c2188ce700da3f4436d843719d64544387809519d210e4677861f051e0c0405a810f19ba03940bf8ce305fe0ab416b81f919aa002c079813e821f025467480bd001e014c66d825b00c63134a88804d00d6073c3bd91551f26161c38186b5013a3394198809f221647646738cef0baa085204fc063189a003c0298cdb073a000a04ec02d07464d4204ac0bd001e014c66d825b00c63134a88804d01ca10ac04a842f257602dc13c8cdd00d602747c9877b0d6a161c8568fea813b025421580e5257602dc13f8112812b10ac0298cdb01ca0274089913519ba027c39c86f5012a3dd204fc10f0856027c2c38395065a3c7c6738cef01ca0274089913519ba175405e900507a1027e78f8ce719de10ac072809d022644d466e85d500a6336c0e7800f04b633343798f970429027678f8ce700da10ac05e800f00a6336c12d951101ca02743bd809f04150276007805319b6096ca888f1f19ce01b40318c4d017a33bc21586cd013a33b42c38716813f02f4007805319b6096ca8880e301ca07f4156809e813b3c7c673806d19de10ac05e800f00a6336c12d8063189a544402680e50b1202746718113216e07f4174870f07e9044e671842b01ca060c0c3817919a633ac66b84a30a66145a087cf1f19ce01b4677842b017a003c0298cdb04b6018c626951101ca0e741dc80030d9a33b4389809d07ea0bac67140bd80c631346318063189a003c0298cdb01c6039408d811d055a127c2518ceb083e109c2118ce919de339c21792bb1f160ec413c8cdd1eea3e243589431215a009c67293351db9025615680e301ca043ca804053822602f4674805304ea337413e8cef016a018c626813b286e166c672910b012a339a09dc11300a609f4677800f017a33a430f8063189a33b41d7897e8227014c13e8cef001e02f4674861f084209d466e806b04f6338c12b80ad2a22018c626839d039a33640e8811319da04ec6758435170504ee0318c4d009a038c0c382dd0e6a009c3a383388227018c626859b040e2e0c67540bd80a6003c089827d19de075c12b827519ba09ec67180b500c6313407180bd02761c3c3db8ce119ae409c631413b80d654440318c4d009a039439a94f7030e335c67585330a2902f612b827d19de09d466e827b19c608440318c4d2a2210942138ce719d60ee41d98ced19ca42b435886b70d521edc1478cd7060214cc36c8149027602f466a421180c63134a88839d00d6013407185d519ce3b5c672802d00aa1ac435b86a903ae0a343db828f043e338466b8301204e334c0c18735084e33ac29982370db1075e30e83b919d907360158221039a015435886fd0421044e029827519ba09f4677800f2a22018c62681d719da18741328cd90dfe044c2ea871319ce1ad476b90ad19c90996007805304fa33bc0eb8ced0c3a018c62680e303a20994a218ce5075225fa132c1d1001e018c626805304ae02d405680e319ce16fc8568ce500920cc401241d780a609d466e827d19de003c2cd9007211a442c19e8ce70baa075c5a8925a83af33741408cd9049a088449f405380a633a4072842b1ee1014e007828101ca014c67692bb016e075c0318c4d19da0ebc0078621070e25fa089c259215d014e2cd86ab0b36039421c91bc801f018c6268cdf00a633b40898ce9001e336c137859b1e4d07fe671809f855e5402007c11319d247ac66f800f01ca33840ff9001013e106c21b8431087233646758ce719de072c03691e704d21be414a87be83ff33840898ce923d6337c007805319da018c626804d01ca33740358261199a1be40ff8265016e106c21b86cf19d60a5690f91cf19a5099666e80751002339c2ca8cef0baa201204fc09f19bd044e66f80e500a633b4215826519b6044c8008cdd039e0ee42338ed5085e33bc998800f052e50ec10f82950de63e5c68185c0852b0a5ca828cd921fe07bc2e9426584de166c8de411380a633b421583b9085e33bc072900119ba099476a933107ba073c08983f9080a339c67284250baa0cbc1e8873b0e06085213bc4631daa119c2fd90ba82eb09b414a4113a1123382007c58700a633b40078113221605d467493311dba10ac14b8ed50a8505d6007928102e906461d68fce82eb014c676800f202633bc2c381132216)) (q (ReplayFast.packedGroup 6 0x3ffe2e483650cf21a3434791129ffb19e431e858087cf0f9c3114ff98bda464a7f6d3a1254d3fae524848b19213f7e8d79107279d242e485850312053f76038928c9f9f13b423e4fc59f8a4f1c92289ca9f8b276492189809b8b371421a4d0780ce01b4683441da1d614f203fc41d07c2111c7e2807e9f7f01ac033806d1a2d3e5e33682649f2713b424b4f919d4e125260fcb51292d1bbe60f8c3518661e2c60743f787ee1bba7b1c4b913413716a32803b00b2029c7b3881f1b89372e19f912c9b8b00ec02c80a3014e3d9ca32901d0cce036405281d10b3e0e243218ea704ca3d8c29e46df9b8a1b7c67e83e91b953e2629e8f879c062232471c8e311de12a44724f8585d20b8c7764f8193b2250c142896c889b108430f844c9e4f03ac7dd811c995f421c05a8f26970715140c7853a84c313742a686010999088633787ad1efa2e0c11085d88427138c99c41cf839e0984109461b8c3632c430f8cce8c37186c30e8cae9ef31724a284f758c8a3efa7b8c07324c93d6e05280b308cd0f9e1f383df0bad3d3683a8efc9b3f013c0288d9e9e9700e4a544a998db239d2545ca8b095612fc5524a8b951612d454c4f2781be119a754c4991d1612bc5a9415585c605525a2cea9251d294e7458b4509862fc2074c41501d2103a50cca19173a17d45294a198be617c450c4ee98be63b7e2f889309db317b43dd4ed5a93219048714eab8caa13f434d4629888618a274cc01128f5397e2e292049c9b2f5c2f38b749c971434a6c4c6798ce04bc6a44c5d825a317271ec11701ed387e02485791f091c8e17487228a1301a426584230a111b461f086d09c3b11cc88c46d1883a1b42709c39d00a937aea3f81bd0a7d370e2398edf223136860cf92d49b27139497f4d4b853a09326a1c1a925f5347675791489a3335940928d8e9a2334446f5861d1c253446310861b1be1340e5b985e316e933de9518b0e99e7160c1da857e99e351bc24a4c37986e2c3c0d2891a99df17bca0245258b661492676c25b226133ae32b931698a70b4c6294ce98bc65222673c4dd291d11a62f5846899cb108480840858ab60212671c3af29e52cb63518b2c99c30424a0e423b84763de266fc23f1e953376014948499b71a7c94d45bf82c616fa2e0c15b0b813366239949299af034ca5a4413803a104a66ac5e52529147e2f2851e99a713149d94b098f3e2c22666c4ef23190fbe27183ee998b15449bb4b4789b645aa59dcb3b09fe2d1a655cf0724721052654c5211cd132460228f4c98f306540768161028d31ae13c90c698c713b4626c69f0a7530ee27785f708ae0d842074c3986623e0261bc1a7035a2332618cc9f046d30be27f88088807100c8444c1d89ea422a5f0d055078d20260d48808885f17b42174bc3840607725d6c6a309e2405c8704b8398d619ba5b0c54f21c52d663028eb0969319149454b2d89e252e2571c2e50bde1f02569c2e30f811dee3bd911894d715242d7858a901349c48fa92fa900f044467b4805a8fe118c29d41e183c230e43058c3a83c3180c3028c368063072c116803103c120064fb811a8f7f198489386428f7b17d4a5f47b98bd6180c95991ae8f6f1d9c31141fd8c0a07f23cfc4c70f0b12d425f8b2c8c572b4c31546fb8df633c467941ff89ba07fa3bdc53b27aa14fa3b4c54f26791d3616382c904f609ca39ed46905b20b7c13d819305fd1cee2ba85cc8e730b4c1514283879a0a0c2eb47338a920f3a390c47321ce123c38ec0471e450d36019834d0e6601f238cc4e71d8d1c5e35092a88e1f0d84a464703a9ae045c6a546ff85ca0b8c4f746fd998e0f8466246df9b8a370a36cc6d90dbe262a37dc07719e2364c1168da08df342541c946f7802a007c08546f1814e41ea36fd15f0db20d144bc46dd820603f459846db808e41ba36cd24122bd1b5e1ed84108da7180c90846cd884644e2365c16d007e05aa360c045008205ba35bc34b27b91ac607792cc8afb15f42a892de8d5744b461846a9a1a607bc0bf460d81da051a2eac03f25ed17060768189028d16fe0678093807e024a2ddd095072d168e2d185ab0b6625e22d1c97b0b72271a292c5af1395000e0018c2f0a4a16ec2da8c2c8a4b30bc61a855b185e4f3228bccab1c9a0e8c7254449803e004c0fa44358076017a218d0d30b0110be221862288370d041ea44198bca459a1fcc9b70a9626ca1fad30322420bc407883d1a2ca0b2a1e7c34b24510e362a785c528050ce63478418864f5174a1442eb83da0b7608182a8852b0a8c87b81ed022e0092147c2cd064a0c9c81282c4851b0a14a504265a45a099425f84c5175909f625f8bc28017002c68e8d110442346213ac68d06490996916826517e1071e22b81c684cb48b425d8bb484af095c74c861d1cb5095e30d861f1cbd08d65f084ff180108a6a178c04842b18142b442118312526a105c0b10411081e2fd846283ff0f3414f84d083fb17ac2d585490c461e7c2af41fb8daa32420fcc473293107de07e90fa83af0b942fa807909d608d20e6c5e32785060e1af948082ff17e42c1413f8c7a18fc86d413d88e23aaa09dc34307922792089c2a906864f22087c2e1264503ce00980fd27d503960f3934281c707b408482a8817b009475383592915027e2fd8236812b034c048407b8bf62b8a031c41f030e1cd2029c27f2289) (q (ReplayFast.packedGroup 6 0x340e68185ed1c9944ae020804502e1444601290d316a13d8623d93aa9e6317dca104c258bf242ea3c2d2b30b523cc43c284ed1ec230942da9111108e0d9488c868d08ea413c670cfc90a8a11747c64c25a5663cc43c28f610a9e4aec2d493e108ea338423b912b1d9e080c61294909ec313b4959886908e64f842da47858f0a296e25f94a68f0b1e149598f310d1a1a44a5c85a90a9e4aec52d8c29291210ac7b047858f0a52e61c49496a96b139c5c54785a56616a490292bb0a9e30a4a5485bd0f0952a64d084a91359529e4ce85b11341528624e853ea937445c7fd8698984b153c33385a7070e3092a4bc4bf292712d44ca548f897e131c4b84f97930613ac4444f31a5663e5c2da948f06ca50440f992bb03d63a9c79894378542124a798cf970b6a4acca478365282207cc798805901b2407480d860f177250dca648dff1a223feaa1bd2bb0b5250dc195868d26c92c762fc8b1ca91f3e5ca494f319f2e16d495992bb0b52524c1b2813f078e10ac798948f27a53cc62c085850c823cc2a49cf630b6209f27b1cf631385523e87a81012861504695d85a90b020aa4137c55128210826104826f049d3a9675289409fb7029c05a84648b6b16d4336884e8b6b16f42da89d09f2f4acca4785a90a9e0e2433383871f2e30942d34f97a91e4acc7cb83650b52153c2c092bb040607cc8954f97a91e0e247cb4c258cce3f6c7d08c252965523ea478e8aa923153c33392bb0b524fd41b8835d270e44aaa47d2b30a9e19b48dc84c094b7153c333857f27ea17dc52d82a8a913199c37c54858a9e0dc4895547ba52a43eaa32c0ed05b5517694a84949c9711cc72553598b0a4d6402390faa8b712940cd9396a887518420853ab8cd24eaaa1cc1a5123150dea14944502023b3aa19c0eb1d9d50c676785511851508695d85a90b0a0d6c86c54118aa64a52a02c5511e99070e05480b303852e6675f8b97273a2e625d7c4b5097e2eba79dc2e105c6229a5a5cf3b1695500e6a69074a7bb0d5459953d58046005c0fa53cd89d62dba9a5d34b17fd4f2688782c2a78f3b7484553c3859a50a4a2f82c4a77b136c2738986a77313744795307814a4c1a9d0c36727420f1a9d9d335004944ae753912aa7530d9c1e38039092d4e8601c8492a72b0b8c9b4537785f60bf405b4413802e104a9a8d24b05b53f5615a8fd502394d0e3208555267b124494ac109252945168a282daa6731b0c0b85335a922124298fccd906ee387298bc42b0df14ace3368715256619b41c48fc4a5ff13144e152b3a56616dc97bc4b513594b6675983c6a5ab0bc49609302a59b0b345dc52b38cda1c543368fc525530e2494052a3897e266a94dc4b517e94a560808024a51b2b8c49d528b8bda4f6a940c4b5135149d616d924b0595499626289bca4b303ac164524d9dca4412922c2f9016d490e45884eb14e54906171947ca4133f1490452398d624cf2916c4791f594826904897ea4471eac75787ad1efa1b4c90fd125222d2c8e076810a91b33a9c67648d39646234c46c520992f23edc3d58eaf0f5a3df4326920905b20b9c88b897ca413083c369897ca3db193427881b90d4647b459b82810dd610f42a251ed85ce27f2763c70d05b136867768da11d8d1dee23984ed0ef541a61a18e1c8ef71dec8c14faf85ca4c8a59ec4ef0a892cee59d84fd0a062cf25d6c08f09ee05b259bc6a31f5d1dde3018776958b06e48bd8bad165929d625f8a7493fb41a435743cb966e2b144fe8285079547ae95f82caa3cf51bc7c84cf19d5a051c3068cf0900f01e440351d1886e1be28e7c4e51ee946fe0248ea6a37b4554795475b8eb6134a8d9c7710f1248428ccc4731f59426675384909fa31a4412a4e7991c2131446d4b2389be13ac59148d389ba234a738ce7109d613945924e7191b6138c4694d27892a0aa423b847503da079c01245978dda3f422c7c5970b1e529a692c18b0241348e05480b30379316e6938c5b07c20f7c6914c5b9ce20fa469246fd8dfa316c1ef83e918b1349e6938e7907ca39ca3b5d1030a8913ee27d876a817b13d4047816f0286426417582a903ce02f28c9c10721964ee4928804923652cfe5ad84b5167d463660a8f82a103093c8408252a2f3429c9d4516b845a24ba8b3c1932779457e37b82a8a2ab051c30684490551454617181a5061d4036806897ca28b492c163513f811a094a45ec5e50bd62d8a44dc89b117a0b944f3513b9dde021289cc1df240d44c615a9454a25317ec04782528eef1ab42f587770c49449e3298f749fbf0f347ef4155834a0552889c43d09f21502883c0d308c543de01f8041055143860ef90b781f20aa2857c5d10afd2ce659c91bf16b5418e142892e9d53485c8318cee94a73aa4529433f843213dc04790af066a0cfc2a150afa636009416b931ea15b06240ad81bc99db0d647ae47018e0233b2361c1030d85427e06d9280a0f7080c9ca4c5781d60472612cc2502391bf637e8c56a0e316ac8cc506b8bee41127cac6a31f2941a627c8b2ca0af179c8bc4315862a1a4a821c6571f39092e150824b269940f608582a88ef31de403c86e702b140e6647812f1b091bee628812f0df5409e79a863f24a128462f98a10a04b31cc0948c5ea03f023c80cc5fb04a9405e32f867ca02713b429d50118a9216ac2af5007808e5042802c3612989) (ReplayFast.packedGroup 6 0x19bc3d58eaf0f5a3df43b9868714b638741c48343235e4e7458a4a5b8b5a19b45288af69193230c83488c891eb131425f955d14b62b9c25f84c511ea0b8c0d285ad16170ba47e14a5b898a131c25a955d0ca616b43228b0b0cde1eb452d81ef1daa5594592939511b5296e329866f0f6a1cb452d953911b5296e3298a5b17d241cc97c912709ae4cdc9a4908a97d319bc3da872d0f5a19144818be926d217942a58ec516f6077c2fd951904323d5252dc66d0d0e294452d4b0b898a131c25a86530b5a2bd456595652ac62c2aab2c1ef06ca1aa2ab1d07315b6179caaf555d8cda2fac5b1c6532aba16b425f866f0f563abc33693272ac22d8c5e755618b5a194c2f2955f8a963b140ef954894a3152c5288ec4aabb19b499394e5897e2572577c6530b5a19bca728aeeaab7179c5a4555995ea21a45655069a0d236a2aabc9c90bd62752aaac1a713dd554e0d2919aaaa3153c88e554f834a233aaa6c4352a9746d4154509fa03e427c89455498cda27828b3c14322ce44328fecf6d28d20b628bfd1fd22fe01eaaa3c03f16452496a9c892495cb2f5c9058bd295a7178c5694ad795ae0f345725545a9ee449a60dd1870bf2306aaa1c12328aa0b6aa3dc6f1216917760ef83430bb94d9617182e1113d306ea0f8c1aa42b27b44618af71f5e137c57950e39d4e08648f4481d903a2e94871826f2429233e46781ad12391aa68d280e30d514b768c385f926ca49cca3d4917922e069496e8b0aa9bf0cec247414580320512a02c54f280948263369208817b041c05e513b89ee44ea226c0cb089943669e290d8a9ab4614a6f4e4b9c96535283dc55720f540462f59010a89b172409f53c58aa24f12683c0691a0d465e38694728d6f17c435b4191818a064262ad19718a94ad62f192b48507179c141457d8bee15f20d7c0c7035d00160c08004899b1374266543f8bd651329dad3b5287d1aa68c386a8a05f40bc15145dda25217744f24cf7986e179448b81a525ba33da48bc8c9035a245aaa0d457054954fe46084b513d527d637f88c693d727b417288c293d3131458748c185c20b8c25a88a0917f27ac17288c0913b227445f82e513d1227617082e3113922ae45589f505ca2332455c2e105c622aaa9ec63f0df10d4e5d8813d1779071e1a981c6aa7723ac5439539834a4beaa9bc5bf0655149e326866d29522a2c34b8b630a4d54d619b9533808e0deaa98cfb70eee1eca980c0e326010dd6321833709160dd2a97d51f223154b6239918319b204047d6552b85423e42a94d2bb054a04048cc55279d5a4432a92d2231f6d548e3018cd497574aec91e48f191e2137c5d55521a24e2abaa13c6030f3a1f34a138624a9cb488c576536fa6de53942758b90aa3f0d9c1aa92951d4e4942a8ec5ad1691546e26b88432a2f123ca8b8496aa3313cc1af8f5f03064edca8bc4752529545644482e5126552f680e94bcaa2706e4278934d01da05b2a88c8fd05c62bbaa87c2e10a4d543674f92a2942f23b41728a16aa07245c1728a42a823288417288f6a553057c1264ceb85aa278415281e70dba48e252dc91705c62c2a2dec60319d516b6a8185bd14b616dc95485ac94b7504452d550b897e13144cc4b69896a2da2a84c10108ea3b3a52dc5bd292e0e2452d54b589b652d2a83c35f1a4d537e08390cb291607cca6f4e9f89ea041c99390cb1f261a8c0dc934d26aa1a4c0418e9eaa0b21ec8628878aa07540ca8294118b7a0d94a0881eb03e64aec75385a921b70d9424990db0aa24a52a82ca5b0b7a0e24a5455038cda1c542de838925ed540608f945708ee4942a7fc4bf134153f625f8a96948f291c499438d83e60e32a7dc21903b9238e74388e309d6137c5b554f9a9f2221c26e888aa9f313ac9dcc4df130d238e74393b911c553de44784eb13152a7e25a8a9ea9e712d455154bba97602daa78cdb1025e32caa77d2950551533e1b38045092d52e616c94cb05fd50f696b934aa79b0b6c16c8141287a02da040c1ed010209528bbc3c707060dea5f5c2d523e1051616c82db042e051405b49f3828a0b6a08ac47b022a051407b48e991d227ca11ac23509fa2faa79dc46f22ed27ce9e688f691973ceca6788c8910352e444182e1110122a64f988a905c2232a4f9c2e305ca27ca8ded1bd054540f60118021002e07d481e54ed8d860aa2a75c6c3054922ce45984e509d62a0a109c2131312139444348e989d2139c4744d578546355c15254e981620874a734d578892355aa73c2f505b122ce45984e3117153969b7891a9f2f3a1c7cb54e3931e13ac44945bd8b7a16d24c6c89109d62632a6fc1eb1d4d4b0e1b8835d0049281695d84f5020e4b0c865849108ee3b3a2dec4c70b7a2814263866d241216f495d84b51fda25ca502c66d2412153c88e8a5293f753744fd85e7140953762f485f51651536e25a8972a9b317ec13154d7971623b426e8912971713ac26f8b8a9fdb153c332847319b238741ae8feca9ab14343bd54d181da4432a67c2e513e116f625f8971097e16f44d054cd85ba4242a62c89505ca25025b1c2e9222d281ea628b630bd2281a9aad35500864d32a62c5e30bde2812a5cc2e505c624b2a0bc0b105ea505aa53c4e71315524659885a6a25744ac8818170a91317e4a10c1ef0b094f161ad94c48413459410452b39492042a726d3ef2789)))) (q (q (ReplayFast.packedGroup 6 0xe64534c0b501523c5c8c74229a85e08a2532c5550aae298e94a82a494c318ac3518b090e720b4c33e865f054a01140858021072d297e4ab8111135d29764c983cd1375296e27484db122910fe21f8ba884532fbc281822894a30a8c15280451de523d62cf82c8871b0d942e2838d284a4fd434882a111e928ce62d8b2887533a0465c83a91ce51cee16986a10cfa197c31f8efb09da446439d869294470d2c2af4a0389da514c1da908a93ff2efc26f88fc93f752d49c549f5a1a646e2472cb7909be23924f7c54d0c16162a4f6c4b516f9279e44584db111124963b98f7d235e2c9c9e7491b911a137c4d84425a17a4844197842523bd23de26284bf15cd064620f819091eb07ac7c848dd80e601bc6e9455f8ee61d4c2af86370909236e039806f04a517762a58da90bba481a469c5d5078d232698d9167004922ee1e683f09173086445bc2df29961832459d3c51d9e4362458cf932a3e1f860f382a88a4f17dc901948c899346740bf43cb8796132425a84c7097e13145508a7d152a2acc83984ed1c3a0e24543886906862af49768ab889930f2c2d684bf0fc2132457688fb034a0b8c58544c98fc2132426284c70796194c2d685270cde1ed439688b1116654e446e48b39c3a0d0c27686530b5a19bc3da872d20e60e24434953b124a4bb4a9c89229163194c2d6866f0f6a1cb461b92fb1235149e1e58ad1161e41cc1c484ed1c3a2b7c58d88690686149a3f0c4c5097e131c1e586530b5a191447b8aed166a2f1433787af05d22ef435784f90fc23f0c0cf853d17ae115c9458b728fc3194c1e585ad097e23dc576866f0f563abc26488530cda0b8451282eb19d62b92293d2ed162d132625f84b50796194c2d6866d15f22ec433787b50e5a4c9ca9c890687970f2c2d6866d098e12fc3f085271516298453a88c9116a0b8c5a4838909922a4a293c7e1098a131c25a83cb0b5a149c45d88b703f222cc27688691162490c53982e32ab522ce0fc88b914f222cc54182e30bce236a45bc4b5116e0b8c54d84df29e6178c5a448bb94c62974533860789da21a2293c7e1098a131c25a83cb0b5a181c46985271c3a0d0c45d81ab14f522ee70e83430c8a41cc326866f1b521eb445d93951509149e55788b914f2149c2f282e309ae236e7ba864f07122ac2469c4b5116e234c26f8a9a91a70b8c54f85e51691181e5318a5d14ce29a470e907307120d0c52f86071fbe29923f0c4bf11ee1f82464c5e329f913267db87ab1d5e1eb47be860b260a4c8475884c915191f861e589468a4f2abc54e8a790bca0e24845937915610f2e2d688f50fc20f2c46486530cde1ed439684bf0a4e16b4329866f0f6a1cb43d58eaf05d2466c88b81a511f9149e25f9539113d0f2e25f84c70fc223d432985ad119219bc3d587b51d5e1cb429388d305c20f2c2d688c911ea1f8425f86530cde1eac757823709e22d8c29388d30bd20b847ba866d11b617dc1b093b705aa0e0481748dba596182c1c48b7091a729dc965860b0712288a293c7e10b5a194c33787ab1d5e149a464c4bf0fc22572414d3e31daa52641b5950929011f8647a86530b5a19b425a84c7098a232441488db09da1f840fc886913f64c9c44d88d31ee91f8647a84b5098e20a42d686530cde1ed4396866d0fc227fc99388d7034a485c5a147e191ea12d426384c5119220a42d688db0ca619bc3da872d0f5e19144238365223203bc23a88f72a7e279c2f48f750fc2069426f921717c91f863f089011d9e4f6c76a88e493cf28ac4508a3309be2b4a47bc66d264d236e32985ad0cde1eb432288f703f24f7c4f38a03164a0b8411b936911b5279e1b28869183a135c89382e305c2229247bc5ad145a0b842f482371eea230e47b89029053232426284c7096a23d432985ad13de13b4461886903f2279c41494dd0cde1eb43d58f7d1d5e2b3a461c6530cda19144f68af315f619bc3d793271186137c57149ef8b5a27bcaac85e909ae13d44fa8f749193131c47a86530b5a19b4322866f0f5a1dcc9938a51119238741a191af2412232c8398ebf29ee1dba464c66d264e194c2d688c90cde1ed439684b511ea55845178905034a485c5fa4a518cda4c9c32985ad119219bc3da872d0f5a131426384b511ea294452d8a032aa639e252dc5ad20e63afc52d88cb266e548252dc6530cde1eb46d483432116135c087912705c62292528ca2d24ca240c08788f789be2f72464c4c5098e12d447a86530b5a19b4322866f0f5a1eac3b98f7d1d5e23dc99388c9242a38741a191af11962b349b4907307122e6247bcacb15ea41cc7a38adb13ea4da446348f591ea19b45f548f58b5a296c329866f0f6a1cb447a84bf2aba54e42d6866d14a223da52dc8f5097e2bbc57448f58cda2fac26392090ca616b452d866f0f6a1cb4a9c86530b5a19bc3d6877311ea12d4aae8ac3158e3874839834325ea46bcaa24ac78b5a19b44828a518bca2942561c6530b5a19bc3d58eaf0f5a3df43b988f52aba1a1c5618e1d07120d0c8d7939d12412b0e34384b52aba194c2d6955f1209296e47a84c7096a194c2d6866f0f5a1eac7be8eaf14b607bc8c38ed52aca2b0c56385e7159f3fb49ce8ace94b7131c90485ad0ca6557425a88f5119219bc3d687730c8a2c549b48a5b1c3a41cc1a191af15b9296e25a865315ee179452d4b158b5a) (ReplayFast.packedGroup 6 0xdbc6bd4d7f94ba275a6bdcc5b02ee0b4c293831d1a323cbc18d85d1240648d43488a7b0a8a130268cd5510ba12a2e3328f1c94130cc478a45279412149c15082d302ee2a2c87c8cc7a0d613025b1cd7b1a312a2e29382a105a605dc5b18cc7151535ee098812b1aa1331e8c18d7a96c7149c50482a105a605dc585d201098128262938d7f03de07ac0f98b63141205dc6d781bb0542460c95d82d3199e44f45858c51a0ba0e9662883b1074a0eac6634b638a4e316c0f581f302ee4aec5b14db58dbe04a453e4daf8a4e35fc0bb8a0903e64aec0f58ccf1b5e500c29e4daf82ee4aec50486a3065235fc29381f303d607bc66794751e520b7c0a3802121192d8e6678b629aff149c50482a102ee460c169837318b63f145458c510a4e0b4c150817714122a2c7e281df087a460c25e84c717b22f44a1f8bda9afb3caca0b91549af7131c675c4bd134528261698a090981333e2a78be895eb4f541ca4a0985a6149c50481ef02ee554457a4cb5854243ca504c527054205dc50481ed194f3c8c8794c3798b607cc0f5856d186d316e16985d2986f17445f4d2a5245a0092585c9810b6a2c2a5b1c2d30ba129f66bf8d7d1af5282673090f28a4f149c504906b0552282453e85270d464aec166817717d206ec82494050b0244f47978b6320252fa60bb8527141229f416686a325760ca47e994050b023cbc3bd8b6386ba54b483a4a7d8552149c5048a7d22be0b4c2e88f2f246a068253ec17714fa3872504c2a90a4e0b4c3518a091d7a41140bb8be916c613bc7e285d30d460ca429f85450a1a142c22d840b151644d40058a2897d31a8c95d82cd02ee46943bd8cd91c3a466428583590729282615482d30a4e1a8c5f48a09186d314662883a7073e333a628ccc9075a3a4a504c3130d46282261bc3731f8a174c1948fd30db233240978dc697d3149c0bb8b2999b23c8c70e4a7780160ec46284a2994ee12f4514452785a62ca45f48ed509810dbe2fb852706b60dbc01282a901d6501495290ae97eb1544a02918d05512fa61698b26973317942f189ca96e300841bc4b2996520aa25b1c31314112d6e24786910b052d0e7058cc90256371a594c2d309824aec169817708e646940848b2901323eb42e892dd164d2ca608491a502ee11cc95d82d31f5a2c9c58e8af5974a2bd44278aee964f2a2c57ac4c7098627120bbc17715ea0b4c56282a5020e18aa57ac17716522d0c5938af502ee0a8452981b90d46447c9aa4b4382ee432c5844b2795ea05dc5938b3594c20dcc74c905b020e432c8df849096532b145294b27940a2c22592c581162f0aa42a985510d852c5627f897695eb05dc9dd8b0895d32d9c595844316a5298627a84f706e504960928c8494130ca42e082da83434d4ca74860c82ef2bd40bb8ae914c2068450482d3151649cc1b58b0b161f16b44c04b0b940e2bba57ac17715d206841698a6114fa10c64c084c512ed05de5748a09003e05dc21881d305be539c0a344318342007c00a92bb05a610c454541779412008c0bb81a105a6298452985d30aa607ac2c18691091e1a34809854524d646c2577c96f125e260444284eb15070b945a44a7d85a629f2504ca6103424aec5048ae915de012475382a115052bbe53081a125760b4c8d292c315152ba60d082d3150d2a0e169925114a5282653092bb14122a745414ae789d63eba550cc85055e329a54ec47529dd2a0e0d082d314c244645294a758212512a504c1a125760b4c53082a123c2004c00b8493092e3f3c52941a18556068239dd20914122d6c59588e10c8e075a13ad24b058506861518a6103424aec53a827514c21cec0d084ed1cc242ec2028a82951748244c041a194c21cec13a911908ea18fc32086a30cfa13b485d8a8b24262a740d04a8b8d46446431f84750c8213b415281010212493414781d105f23c3c28c880520d607d2519ce7d14651cee39d8a5294eb07ac1ae8a6284eb09d4151473b8e76298213aca6114ea2a840f781df0b9a3c6c001911b048e09d41738a8b150f131c5434a75954207bc2e6941914a729d45294aa19e0e07b40f78aa115ce17ec7914a8b951625f2573ca612236298415281ed03ce07bc791848d06b245b494a4aa195ce07b40f38a6115421a3434882750656063457482a50202446431f8a8c95d307b40f381bf0146512a550ca6122362b9c0f681e714c22ba41528aa100de3a9c2478f5d0d1e54da550c1ef15ba174c7e281ed03ce077c572825100e63a9c247903105ce2a841d08a8a95d3298422f84f3276e512a573c1ed03ce08e4573954103f60c5c16c4a759d1629d2573ca61288a199c0808a8c95cb13cc20b4add8d42405a569c12f1b352b468989350959f405c2e64acd85a61a841954acb808e4aca563c047207a0de2561c04706f12af611f82de957301147848643192215440fa4ab39cd636d41578e309543316c4c74a9f9b5e0de254ecfb91eda0c9254dc021002e042a549c23927492a3684a8f0f0df12a2e4bf8973208625e2543c4b3135d2a16216853e950743bc21b8fd894fb13b42e98575217529ee06f90a28c3717f49ad8410875f07ac0f9952a8753186c66843a1875229ec1d783a1196929ee65e83a31ce929e630187b694eb130c2598bf0855746d421a82aa94e70dac22f473b85a61a8439c867d1df6197c39d85cd03de)) (q (ReplayFast.packedGroup 6 0xdbc5d44dc78dee29fa4c2c34b130936be2df85d50a891ac601286b101d612926bdc3c7070a11921fecd4d21d60ff45b74d5986ba4a526a6c805016637aa68cc03f0215236608488d925292cfe2a390d484eb09d416d4ab98cda131c59f4a9f82020424012833714e9247ea2394490b191cee0d6891e8c6718cc39d4095812a103a510c623087a24924ffc9ff09d2136c489489f913e13a426f8a1c91475184207489f913e136c451491f834a2292345c5f10d15234654f88d1035a247a4fccab9144227e2667c8b703b629fa56ac64722dd29fe9a98cc70c19288655c8a2091a32a7c46848e195aa29fc7c288e0998f02c410e94ca994f51f43924c93a14e44340cb82da8f430b843d04c6fa70231e48864a7da18e52e237ec6fd026e04b463f46fd992604bc6c446df94fa1bf409386de986f0d5494a4afda9522bf261ac4370a792fd654e8ced25292d8e24890e70c7e3fda092cb63024a31ba098ccc11c0a04c46bc4bd195362b0a03fce891c423a346978e43006a03048c0807e9727422c5294b7b88ba15125b7cb83037a15125b4c10914f52d4e26d84e912012cf60e192bc915b17ac2f988ac964f02d496d447988f24c62589d2ab255d2a6654c8af518692c2e6978e8d07d23a22510c2e3115d282e51085f10be6282a57ac5eb0be22ea2574d4c3049d296e5748af517a1288651085f516dd23fe52d8bc109be23fa57ac34506922e72574c34706922dda563ce9b15d122fe9b288be95730b9417088d0953f069c0d28b128f9317ac3e44a998bda17ac5ce4a7b9d4e54ba534c5190a7928ce0968db091eb1a7c33e473b8c8e3c2a30dd0a7208e0b6a2b7d3a32562150e61084b917a5149e5c984b916e905de0bb8228898304dc6fe438b897e2da2191d3c906450dbe1a58bda851f0504131c2f505b505de0bb82350b564b5a0bbc2350b564d2a074c4b5098a2dea073d54d01d2039c562817683430a8c0f394ea82ef0684073817706de13020d0c0e901ce2ee2074c0e90d46039c0bb81a128525114193828f04c50c5e70e8337263d0a3e3348ebd03de0a3c6ca8a5108f6114c3a6428fa6023872131c0e90d46039c131832502ee06843348327288a50a414782c903a20c5c858854f223a4aca18bc1a1285205dc33480e701d20a3ca2f82c8851f05dca148669064e29442398e1d23723c242b981f484c705dc0d08669285203a435180e704c60c5c1c5828f1c3a3af40f7930084c7068407486a301ce05dc131838b8cd20c9ca22942925662944164859f22c1098e2768e1d04c64f94349432b8a1614f20d0c0e90d46039c0bb926f0656068475e81ef0ba63f14594838a8343039c15280e701d21a8c1958177008a149c0f581a08a4f07d46ab81d508e653d43bd44038ba63f141c5c3731531098e276840281d3039c0bb836f0982098c07381772576149c2e882a3054a05dc293910b09e6042408088b307160e548ed908d0152079c074868d14d10e2e279835927aa0e2c2b78543010e09da2b7c40f08221a342fd861b1f51149e532911c88a74acc52888f484c7039c0bb826306df1a8482542638982039c152836f04c6039c0bb81090202114c8f88d5921a617448f88d5908e60a8c767835d1e65114e7e2826302125304080836f0ba2039c22f81770546442c229823903ce476c198838b1dc60e9451944539fea2bd21b7c0e7054a039c0bb81092a510cae07382a284c71304073817704c63c5c195868f05460a940808045015e11cc1c58ecf24d9098e13180e70549098e07382a304c607bc593426381ce0a8c080810902ee11cc95d91991572174431e839506623ccc9ea40e781ce4aec0bb826306de1a8c75e84531fea1a8c0dc84f70a8a14fc06f850d232d114e13180e706de4aec59b86a3037213dc2a2845b08a61c32201c5450a7e037c1fec42d08c50dbe07382d302ee3d1c260431da91e2602131c0e705a605dc7a3826326c21302131c17701ce4aec22f81b909e21a8c29f842d093a118c069934d2a26040c7d68d4d2119039e29382d306de039c20183fd04c63cdc66342638a4e0dbc0738403063a0c6c1698b3d04c6039c1b781770ade0a840249201153d15be293831b063a0dbc0738403167a4aec0bb856f02ee0b4c585836e87fb0ffc1fe456f808e2b1c8d28359233215ba201c4050805039e1b78527063a0b4c0738ebd04c717ec13184c081cf0dbc293873b1f36039a39dc2a90a4e4d741b780e781ce0a6678f841081cf149c21580df25760a640589196800b039c002436f8a4e4aec0bb873b14f60dbc0f981eb03de333c198856f9fea0e521b7ca7b0e760dbc29392bb059a05dc5a9856f0bf20aa4797955106ba497c94a81dd04da0a64054839496a715fc9028bf494f71cec1b7852706364aec16982cd02ee2d4c15081f303d6333c53d83a5186e14f42858ee3109e51046c1813519a130de1b78177059a1cec5a982a121e60b4c2604a7b82ee0b341b7873b16a607bc53d852696a716049fa8bf48e7705dc5a982a10e760dcc0248ca68e77149c5a981df06de0c441698c37074a0b6410782390e752d4e15492bb16a60dcc82d833125292d4e1b7852706220c7418d82d302ee30dc1d282db01da316c7e2920915d22d4c47081a71c21316e2a2853d0a1a477261bd2370a4d0dbe95d82d302ee30dc1548c5b25760b4c0bb8d1922be) (q (ReplayFast.packedGroup 6 0x4e224c4cc2309722c4a375cc2709722f5a131c22b04c60a0435182f5173650a432682a305520c6c188861b1f620b6c16c898901da08f4a3490bb18f228b4375843d0a7928b63368afd18b64cc4a7e8aa1026e47ca131c22b131208ac1548a2f0546098c3488a2c945f0934aa382de945b4aec35180e7042e224429f8f0b03360ca2131c2a925760a8c073824f04aa085c01f8b2304c5288e07e82a887cf180c1f346338b5a50a431982f524c918ce115866d0c663a7c4c4c0e705521ef695d88b916d118ce17a862905460aa435186330f7a4a1c448c5c123611ef625f8bce8c6712fc5e6462985ea2e6a117c6331ee908ae2d6822b045e039c31490cb07121ef43228fb70f5a22442f98989297e240a4c4c98915ce2232448c0e7071228b23dec64d05ea191433787ad1122288c58c87bd111d288e99b8b8f2a06411a448ca43095e28ba314c22f05ea08dc511422f85ea08bc1f9c4ed26e908be07382f51d7e08ac4488629144608bc8f68990845f0bd45118fb70f5a1dcc75f83f3045e431c2b343f389ce42ba117c2f514463edc3d687411d7e3b7c11783f3218f0d2c857d1ed13410fce1f9843d26c1288e7cb8edf13fb12fca8a4891a15e4aec17a84bf112250444748b489123039c4fe9361165a0b9c216845d166e0a3c8cb46298712286a115c2f50cda1c5451182f5218e432c1098ebf1f6e3b7c3d986ad21a20b94447888d110e22447d5822b0c525312868c4c51271431e51184ed05ea4dd2511c2f50cda1c54a8582f51d7e3edc3d986ad144612fc4ce89a1258a444c9c44a239f6e1ebc3d682f51d7e19147cb82a9169203e4a8a94c5218e288c571c88715c624c2863d28d111d42be17a8ebe9d8f1c347634a0b897e282a851c0a90df1426e08b874ca0d33c2c82ed1c50a16433a542ca850a89411e2fa8b488657348c1955043a2f63acc9b050038c821d32681d121260645946814d938cd209d2368c5e3169d0dc6239835d27560dc44fa40c584d6013406281790da1340e95f82c291af131c25a88d6931f2704221898e931b0efc29d456f86ca17149fa433f8bf20952189c195016d0bd617a91870412306c58b817f06260ed4073431385ea082433683cb283e0a8c8c38b1702fe07dc60d90cb0626171433386ab21220cfc894431382fe174445594fb2339082617a85ad0cda0c4c354817f0c82151c31e854f05520824a14861b1f6e1eac757898d20d609947b184a509f215ba4c6cfb70f5a3df445b820f097e2632131c2db2362098c1738eb3267e1aba4c6cb131a0617644cf42098cda0bd48c3831302fe154c2a886a917d617e42a782090b0a480c8f8863d0a8e19042d68fb70f661e0c4c68f63241a09f24c6c81d05ce0bec17e82b50d5e3acc27c853d094a348c1cd481da3d60b6a189c2f50bf216b418980e72aca3cdc8f883690552042c59180eb05b646c41738311062a09540b38fb70d5e3ac44c687ad09f22c4c3a9853d09723b2c80143138cda0bd42d682a9008e0a8caa4881d02162c8c18980eb05b60b9c4c6c66d0d5e3ac427c8efd0d2e180c57e481da30e3d546ac848b26bd0c4e0238b2324762b2a17ac2f5219616b495d8b17131a160418985c501ce2072189c2f525762c5c4c685830d221a3411b866d0626364c14781b926c23c2c22e845505e63b1e8cb8b369b2716b417a90cb1039263617a90cb0b5a263417a82a901fa4aecaa480e7051e467411b84f10d4606e49b08f0b08ba115410d8ec695df3acc29e498da852207640e84bf133e26844ae93f7126522ae8b293f285eb0bd46e382a8903b12fc92a42f585ea50a476a8aef103a153c9fa85c50b061a34348955107fa3a2a40eced505ea50a42d6881d1f6e1eb43d58f7d1d5e26345a488a9273a22aa4c6c98d273a538a577c2f506e24aec1b285ad234a27d43368ed5103a2bba189c5d10b010bd61548dc705460aa495d866d0b5a27848d2810901ce434c1b2838d0b061a3434888690cd62a7c45b821b1b260b9c17a83131e163ac435782350c0a08a26c9cd9305b53b7e3268fb71eea1eb482193231dbd410e49d85f513152bbe5438aee9b9703f40f386c3225e372c4f24b03814a2c0a81ed0e9138940c619b8f9a97332e64aab48d38e22234a6a5c07300de028c0568d4a9fef2dec8da4ff5945a4b1a7f6c711203609427efc33718593e667ed9086839f3e640e74ead9d5a4afc2524aa19542330277dcefb1fb326bc25789c49f9f225c4c980791285364e30685c1014a45f2619c2e31b25303e4ec89d30b6626025cecb9d181e0f346194fc3a366481a7dcd353198e3ab27d4c2df299645527cdcf0921353db68c281071a4e0d9c1aa8ee38fc20092527cee3149d30b6a9994d305512e865d085f118593d56ab285d125b92e365c6891509ba23ba5c6c4eb09be2e3279bc5c5293d3cce2f785eb12753cbe49f89c1297e224a791c46f277d3c7692d82a2920713144814f1785220c6c785ceb30a892dd62f88b749dff0a8c0f38a62920712d44814a2d898a12d45164efb898a12d44d34ee389b2138c4c349e793ce137c274899696f73f245bd80589d3712d45f64e7d88ae4bc25e4cbc906962e5273cc109233139ce1428a2e8f4317bc3d04e61a1a23bfa721d2770bca4a12702d1c9082d284e50987c09ba70a049774b39886e2f8202ec0a300b9296e52d8b3886df) (ReplayFast.packedGroup 6 0x4a5a190cfcd19b90c7e2d68353063e08ac190852704971a8c278824b1589149e18f822b064207b40f383530a4e461427a81072131149e18f822b03be149c3268fb71d8a1eb42a5877303be149c2b38543098a2f122a1c4b906962e42190c31f06a6156c9888890863f19b41a9889320763edc3d6877301ce226c7b182650bd6221c64f831f0642407c8cf81df03ce07b40398543104a53aa443c08f09ee039c88f816d00e2221c1c081a0913713dc8c281072a0d224e1a980e711221a8c0dc8ccc912308dc1a945438efa481c2a148878bf613dc84482a1203d214e7e9923102d50d4e1a983ca90970b5477f43538b5a0d4a3dec3c9261d10ce22b84ef06be404c88c8f930a8a10cc7b7841086a70d4c7db87ad0f661eac3b98f7d1d5e1ef42fd884b0bca481c3bb81df01ce214c8398a2d0551214e1a987bd10963edc3d985fb0eee41147b1484b8f7a0d4c81d84c513811ef67db884b0f7a19349118940909724fc3dec7bd1f6e1eb43b98faf09be212c2a59207044226e2425cfb70f5a156c22286471e5e1ef47db87ad1f5e135c2ad844501ce0d4c351845710960d7c2a29481170622448de484b9f6e1eb4172947d133d088632682208f7b3edc449864d24462252110c603044112b648d84e5269d0fce1f984d909be24721f9cc0509ca244a1a9c55b07e6316c18b81df10a61a1c7d5855b0f7a07b40f383f306a6193476285470a96212c5c88b9f17d212b45bf48538ab60c5c0ef8353110e214c11748878ab62e6a3dec55b07e6316c2ad83f306a61ef2429c31703be4a249b747bd910e084c4988ee915050fce2d6831707e6077c2f883530c9a489c2a3854b098a079c0f692bb03be3eac6108be911a5194e27f890087e70c5c1a981df0be219143268fb7244e1eb42a58f2e86a70d4c62d83cb01ce0c5c1f981e703da214c1a9831703be2e6c3268ec50a9612fc5b943f387e60d4c3228fb70f5e194c3448ae3142d194e18b81df1d7e3e5c1174353879616b43de865301ce17c418b81df1f56489c33785470a961eb43b985670696538c6be81e703da0d4c429d2bb14f50d4e0f681e717a6214c5f483528f7b039c18b81df1afa079c0f687bc904b008457347bd8be219347db92270f5a152c3b988250ace29ec1a58a948d6f1df468e8770862f0bd418b898b0c5318a411582f5062e1adc344864d0b5a19bc3de82e3120a04f448647bd8b5a19343378af7027a2c02314c2f5062e53dc11583cb0f0a18a45a446b78d6e1ef444d82f5062e53dc2d682a9234a2d2417192bb12463edc73c87ad0f562bac490489b862e0bd447487bd0b5a1adc5a482e3111d1ef62d686b7062e0bd434385e10d0a179c75f89231f6e0aa43d687b501f21b8c39681a522a2374c0ac46b784560bd44b28317862e2b7c1158c270f0a1adc1718fb70c9a23aa35bc64d11da3eda18bcadf062e226c35b82a911820b8c46f87bd1205237e6138adf0f0a3edc44d82e30f5a1dcc3268893244646b446f46b795be1adc44dc22b184e1e1456f8317113627a4344864d1f6e488c57d813d095a2bfa44dce4d25762b7c1548ad7062e08ac5b488b92a7d0d1e3269524862f309c15482a316be11cc8d2810925761aac4558317068e226a454c3430355226e3348bcc868f46e495d810914f6076c45b43178456309c3c28adf0cda2c6c5af92bb234a0aa408484730d5619a434382f5062e173c0e0889b260222a41a391bb145e382a454cadf16360b8c442489b913622a41a392ec96bf2b7c58d86b785c6309c15480f90f0a08ac5af86b70c9a3edc911951096bf12fc47d4b1b984e19a415182a916362d7c8d292bb1cf222ac5e6c81d1fa62f325afcb1b045623da58dcc270cd22b7c15486870f0a08ac56b8473234a042470e834323762eac0d58b1a95af309c15480f90f0a08ac45b820f1d361adc56b8b5f1f6d1ade1a586b70c6a36a274dc4bf15d939366138785045625a40d5834712b109f6281827c967f387459f91b895c30d2c2424adf8c52309c72687851d362d22476cadf24462b82475c8ed11d53a6e9dc888691db488c4764e4d9c9a1374275888a9c9b309c2f88ced8f0a2d2263cc4eb045d316e2db8990984f08ac1e545278be217ac2934c2380423d824c7c197131d2f0e2ab8bc2983707bc60d46a983de1aa25fbc47519d92f3ea268ffe844317a41104bcd88e6516a2c7c6670b1d2e3e2f1928696db17ac8384ae7803a48b23adc0a31c99142626f875a830306042844aa181923f8a53ac389278d28be1809438931f3f54a2a49898aae4d0a375ca0523251ade27386b68c67152c266427d88e21332131c2d722e508ae2d6863304c6039c86582f517363edc3d58eaf0f5a3df4326822b05464aec15482eb01fa263c375820f0432009413e921124464e741c1898884fb4aec336827d0dba48e413246eb85520a8c16c82df06224aa213ec6eb1f6e1ecc356827c931f0a3c95d80e709e21a8c8218f1705e62cda469c4c51d35098e31980e704564aec154898f04c622e451742638456098c4c7866d05ea2a8415492bb01ce172c45c8c3711a629d2550c0e305524aec15180e728520c447d882db05b251a410c90e3186e18340599153078e3c442e54a2da73a28b445b92bb043228be1c19294945b12d45fb48d391a63f424c7cfb70c9a098c7b1922316da270213ec27d131e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25fc302860f1bfd10c63cf8430909f13144c0479f909e23d44c094db0f3e336470e918308e619943f991b503f603ac91e479f8f3e213e62785d1109e37f2627c97f12f649bc30291411bfd1e7e627879f130223d632f88f4989f49bc18e4c35823e048400980a500b12dee8eb91d5253e185a5b1ccf5167604a40998c72967733d462e8c5e8b472cec46a85a2967719dc1698099167613c497e946d0a7e115428cd3810a312cee33a80990b92171c54d86f70ab2292423e864294fb42b497948d5895612bc4cc46fb89e22dea2d1c9a70976265204cc0e705aa026437d85a30a9e170c61a82a88b471bec07382d516c6026453e90cb189e314c32f8b3b0092168c0fa902103aa2352627c4f50cee1a4c8658a55277611d40248377080a10340b8816f1862318c0db900f086e3f7253ec6fb01ce0b545b18c530132197c63f8c4f0cf21a3c8fe88d50aae155407388c905d629f2627c0e705aa19dc04c8c4f16c532ae12382968817102c2a24c358cbe23546558f6a96c71bec07382d50132197c63f8d110cf21a3c61a8b63167612440e8804908ee2a326bed3170749344663f80e705aa026437d8677186a039c2e1865f1a22012419b837729b2347691f8fa89a23197c24986f90166549a61acc350c55340e49a895f050a26b253eca7d195702d437c4c3581ce0b5404c865f01ce32ac37c9317186932ae69186f898ff1bec15448d58c860cec9c246fb8df6041c07382d50132197c46a80e705aa026437d8677020e313e315865f09e24c5c8e8853a8df746d4a2b82a101ce313c05680a300de01cc6a5829d0df61fca61dc297210e037c61d4c4f81ce0b5404c865f189e19e43478c7f13122a7c011938528d222da63fc09901ce0b5432f88d4989f039c16a80990542197c62791a502122cc432180e72a4e02cca9e4c4f989e026263acc6f0a7a17049794c67816a3fba627ca9b1e023c4204cc099003a0e5a37dc4b30df624d25e6cc6714c304d40948c7e81334f5c04c45a38092079c5308b3506da327c339906e813302645e680e705aa168c21a8c4f01322f342d180e703be31d264cd2a101623f1a63ac97912fe25144ac897b05d2511a62dc129026a321261dc0b5040d168e2d1954b01ce313c16a45a3855230ec86580e705aa515c62d862b2a96432c5d085cd12fe1b642d18b4298b7056c31581b3221930ee15480e7052e515c49785cd12fe25144ac89730b460a14a064bc592fe25645a2897a81334f5c04c4ba18d3e3af25b8c01316e11b7e16c82712971149632386491335080629285a313a102665e685cd01ce0b5404c8b3b18ea039c16a85cd055210d46278b3b174218ac75e80e7086a324c10080e7192610d469186f1206652e466f83d90dbd2e869ea83969677124c24b863f0d1e19e246acc750cf102665d08bcd01ce0b5404c86730b75026604c91b50542173407382d50cf2536431f91190382143c22f8bc51676235204cd45701ce0b545d080990c7e16ea46ad4c9187502660738297236a0a842e681092232123c27981c10a1e026422f8bc5125e2cec46a8c3b9c12377c64c91631c292f369eb8bcc984f331c0a39352979b30ec5e68c272906039ca6a82d518b631d634f862a98b743ec073823714fa13c42a2853b016a40d2627d483178b2f141d24c3b81ce2f3487d8c2703e607ac8f08435192629f43788200984f2f341544c218cb236825e6c0e705aa0a845e6868d0cee16125e6c2a101ce0b547fe8bc58cea16ea5e1c5f71d752e8654d839691ab04dc0968c7518f608b46274201840233d446a81a520492e7e4bf89591d5224ba36fc6df12dd2e76009906e97231a3c003816f0312518a5b9c7851d612b96152804503d62b946144b6792760a144e54b5f9a22384470c861f1bdd1bbe5ce86ee84fb274c4eb854d04f92cce33182a7054a040447582a295bf2b8c56f9118963718f48014afb84322f0a57bd0b504a92bae8b290b105b12b96320855115c9194e27e865295cf49cc01281f121b12b96334909b00492b8e2fc855303d2160a56fc64125263a9a56bcf0911812b1e334938e84fb26bc4c989bb04fa275a54ac66311e9292e9bf9461187521f62a6887c945b3a942f785e3127d288638a85cb1f020a5c4984a1792da0b8c44b49e9820239e2498c60f03c2398a491c49f236d2476178891b9a06199c96a42a7854e0a9410587b983ce0a8a270c4e11332136c4d844e189b2138209dc7b902764ad2476c6550cae26aa153c77d0d6e0a9c22488eba20a3da47b382c7016204723bec2a3054a040c07e902122091ade37b820b841642c492c910484170b1c162820b18ad182e2f585f312811636a23899c8a03182c34386b7224a3f0a133c6870b561df430294470b1a1dc43b982671d5e1e7495886230c4a14047b9465b8b56196a1ead1c907a922be52581a7115d041627a8105200e522a474c10506ce522a46fc60b1fe51e6e3cd8ae086db2fdc599836d020a125a3b3c76719dd196e302917089ff196c30284fe882f3c1c655841689ff13fc7f9443f958e30ac21f8b6691834564574409589e60254572489b81520e6a449c47b1c790946039806f04a10a5633482a303ce0a9454d8a51052a3da4164489184064412443c5eb0c0628822b1c2f105890d3e9ee834e8a87156c2b185670a9217ac5d04527863e0f2a045c4f70116) (ReplayFast.packedGroup 6 0x38bc7ab809d1c55033e2258d211c5e02e422383e107be344c71580d11c4e097c3fe404f809e344c06680cf00ab3414652404f9a4238bc718841f089602e403380551b36013c0c28d4880ab34847178e31083e112c05c80a9014e028c0bd8de301aa52ac6528e270052015482986b907d21d3c715844d0ffb49a46978e3482f738c40bd80671a4238bc20f844b01721ff46a4c7350e8e352422347fd833e348429e87fc8897348471780a9073a0eb41cf83ab194a38ac71980d7019a03541988f571c4e344c6f183931c6a187c294825f1ad238c40bd8f130896127c0278d9a9ad3348471783ad194a0e7c715839d01aa378c832812d1b35112e6908e2f083e019c05c844b1a930f741f08f211c5934be7ab8e329a4f18346eb4c6b98d63892690c0d9194a0374682c1371bc500be0178d6a99f3191c2f587ba8277152c0479109087a04ea660c65d05d218148fb4c4f85a62b725d1c2ad07951abe3c286ae95c72b8c93985c927cd2dce2d384391fcd2d9e140904096bb3b3c10442a78cc60b3c82582a693cb197c33c435b9a461bc47ee902301ed01ee1d6905280c7018c7bb407580ea2eb4038835a80eb01d40f7909e80eb0d6c03a80a3015e45ec03d89e506c2119a1adc5f903de43ec0fb9129162e160c081835b043200925abc5ef18ee44947604abd89ea041c6934a2382864adc55e8a2296ab08640424b3983de4d62045c5fb25a2022c8bf4b25a5a201ea147d361165a10b41474b0b85e244845858669288a0b34a14916515260c8a585d12105e20b348b282c4851f039c147845d1d8d2a864de84af135129a6253899a8d77195c301937a87cb0ba44a2407d865e0f9436686bb00f9290ea298cdb08ae2ce2519cba325622ea22b1c2f11b26158a48dc2f1059a246a517c5f721a63f8498d49ef9e8e1a0c04c8bb8915f11c4281863a8e270c248fa91488df707bc17a46f59302000ca2089730cae19bc5b987ad0f663df43c186f513de2d5c2a4858a8deb0b9c5aa8b5d0a96179489185d88de70b3c04c46b78d6e0a921e2c1df04550ce6333948521210af62d692828517178c2d68b4e84e7026433d41cba7b241da0bbc6031eca502a063cb6712c90176008805c81433b3c2bf405192b22024442403181ce0b52003c71100a2001c05081770062031a0e4c25b241d031e1568d491bbe0ae41e2825b241e1bcc37a86bd0e26031c0998000806300c41de843482ef00c41de91b4818f031c116902d034a0a2a018cf9f006101fe02c8f8d1f7900c603f80070062067c0bb8e8d025a1e146dd8f270946380c29e89c480ff09cc050800700a200c4388819f087a0ce47448d2f161628bc8da80391f1a04b4294839f0396028c0548dbf212e0e6c8a682bd01d6009425194230392456429e89c11c42078c03f9363137d0ce6310878513b109ce1db9290814302847d8901b055105de0998d768143001c018819f014204cc6b891b51f1a3c9c06c8e530a520ef42518e550a7a1e144e2405f8d1a0ce2003c05f000e519c05080510062001c15082d502ee432c0cf805f06521c44346825528ce1a8c6278cf9045a513a0bbc19f00a200c416a805f06521a34388800705420954a3386a3189e33e4050822d115e0d4c10488a7034e290a050c12d1b49001e388819f1a92429c6828c3500a200c416a805f0652001c35180e70776128c7c3405f80a200c416a80e70e22067c7d880d700b2004c6a48a69214e30d483f8d05071202847c440518e2204cc0968d751b6246d47dd8f831e4e3e3433480a70152035c06c8e69073a0e241de84a3229a39b41398050806300c451981331aea46d479383bd28a101467248d211c5239ac310806700a100c60bb805f0061072e1c48133025a35e47938dbe80bf10d47ac85c70cbe1c440cf86790d425324150800680a3014412d8aa0806300c42d481770cbe1c440cf86790d3e1a84a6480071f1a029c02f82cf28d252e202fc0310b5205dc32f86790e22067c34f86a12992001c7c680a9014e1a3c0b680ed00724aec30a9490806305dc2c387110396171c02f91b500c2352406b82b9078a04cc0008d71006235a21e2c1331ad9072e0bb85870e2234bc71081cb1caa00c471b8cc1025a0ae46df41cb9f6228ba018c1cb006252da0bbc2cf078a1c4402f8a6928ce0a8401c8f8d014602a46e986fb1c12198433a9307198241545928177025a36f2704c05f1ba60ef433c4dd38e220f145348fb105421a3434f8255046d29a60cf8d49214e05a21e2cdd30d3e067c1e2867928a6198c61a8d491f1a3eec05480d914d10f166e9819f078a14f41de91b520ce35226efc1331ad1374e0cf8717299128be0998d789233246451781a71619017e030805f236a0294009811b1a9304b40998d48998304dc099812d198235e4a338dbe919f233c0d3954f16210ac615884a49b43170ca4e4d97948606a44f84cbba5761aaa5c2c06f00ea10525becb850a062df2645ccbb0996322a688c785045d33d6096812f1935328e24e8f1298ff42341d24a138bd6284a639cf3701cd1c66324871898bf0d94a6a4c5d9d3251bc82d912e989f04b409981371b2e35a4a338ca28f3f16548a0443188621e7c4bb8c4f0cfe12bc3308972989f1e7c4bb84af12e6313c3f98c53209611cc347848f0922173499a929103f603ac8cc4c53897625c2627c5c312f6)) (q (ReplayFast.packedGroup 6 0x3ec447409d813a3fea078c1750dbd035e27790fe819f08e436f40c3850a0b84180821f05460a5c0ef8c4316ad03066298976817f0ed49eb407d8e1e0bd402a807d13ae27644c9838913a6153430080bf0b021614320863d0d2221a44d189bb08de0a0c09c9156817f015438782f50712274c03e83651346264c273834313ae2764300854d128626ec0608a5d08de098414180771f9e468427c81390f1a1e4c3c887550e5a1d14242879901f227140b48b2d033e485c4b6407d80aa1c3c17a91ef293a17e41a1836906ca0d5c2a789d300fa02fc60d8ae881832e9c4eb89d913262974300837d0bad02fe03b8ba7041e275c4ec89931346073427387910e8a29741f8407d8bf249cca4e854f05ea274c31e92bb174e0cfc1298281041e275c4ec8993039a18043c78f7d0fa21e7431392b10caa1a6421e844309f20b9c4e282db263614f40c48eac80af4aec1db807d0b0a1a4443491ef0b0240ac2a980a700ae087458b82a916460b7a03ec07d0076016405183811d9d01f61db807c813b181430189ce80fb01f401d8059014e007c8f8821d013902861e581e11f02394204ec2a501da0b7a03ec47b0032007c6e28389007601541dd807d0cd2045c38182cb09f20084150849321f63c1415082e7203a1abc050407d80fa03ac07890fb1e5501f60f7838908f601f425283bb203a008400c801f00aa0a8486d8f05013a02860f0860f0e22406c20880a11b6a2ea2050cd1f207a42ac7e7409d88f6129415080f7032a13e480e85ad0796406c04e86a324320ca204ec47b272d01f61dd901d0712015409f84a10a7a183c150807d013a542c0f0409d9b0604a46e7407d8b5a40f202ace5d00aa0e0481f868d0d42198495d8c93094a3bf423d80a080ab0e14a2993810a29013e21583b91e2501360858045054500ce2158fb2805f174c7e28e32801b01546f1800d1c5e0134017842b257900be01780551bc602746528ad3031604d46b580eb209202fc6eb804d221e19a40198d13005202ec0068e2f0a6614e4718804f029214c406082a3257650c46408e2b00fa38b41fb8428818314dc29c85331c3a10142158804817f158c856404d80aa378c04e8ca515a604d46b59049001a38bc01780c308aa02fc026807126ed01360608e2700aa378c04e8ca515a6062c0068e2f0186115401780bf226a389412c85331c62146c09a8d6b221e126482480331a2602ec0268dd7030238b48e58e7c818701546f1809d194a2b4c0c581351ad6412407589f700aa378c04e8ca5026a35ac0178ad3031606fc0ad8dd702ca05240e2910f209219a40198d13005202ec0068e2f05ee0c647c58e2d1db638c453a807d1c561014a9a857b0545030602a8de320f202fe02a8de3013a329456981351ad603ac0c58800813b003471783bb013900ce02a8de3017e058c6b58135006502fe0068e2f00aa378c0178711194a02fc0df8ad3026a35ac2df8457009102fe3888ca5009a00347178cd71c5601546f181730312063c0c6818b1bae38c47148d9b00d2049c6b5908f0b7e389c1ee83fb01860974716832f08461b2436640338e223292006c00d0e2200ca024c0e71f1d00ce00680551bc601246b58f6f02c616fc01780bf03163e3c81d81be801b00cc00680bf95a63292006c00d1c5600bc3c3403380aa378c019910f1ad6012402a8de30316047400980ce806701546f1818b001a38ac017803302363e0c0098d6b026a40546524049826a3292019c03300aa378c83c87c6806700347158d13005e389c3c38ca500520cc40248e330c4200ca024c049005e00347158787194a04d46b583ad076a02fc0838ac2817f389c68985790aea386c12a916a809300347158e270092187c3108e351c6600bc3c38ca500aa378c5698135031635ac0df81bd221e41240238ef3152a11cc8db858f0f6250a485d85710b95013e07381bc809300bc0068e2b0f0e344c65280290067329402a8de315a604d40c88d6b1c62013c887400d805e00341ce83a300c23292006cd13001a00cc6528049043e0c84852404980aa378c83c802f046100ce0068ca51c4e344c02483e90d7e1d2c3d180bf19ca087c1128e1b18d638d2006cd1307d200cc0678011007600e470d8d6b029a38cc2ae80c11c4e02fc0f186bf001a50b2060c3e9006601546f180d701821cc4241835081830fa406080551bc61afc3a59061088e05240a7851b0422375a0a6c02f29c1035e210841f1c6a450c71840cf805e0162066c3e90699015602a81331ad50276017806080ab04dc652802f1f19013e2518ad2805f00bc0278ca5014a2b4c09a8d6b0946315a027c0a5019a03546898de3009e05240a8814d1a4e35aa027c0cd1a263484717804f1c560fa406a8de30a52035c713802f089602e483086c50e9e113c67286211c6a38cc09683bd0f3e128c6cd404f81ae389c017844b1a4238bc0548331076e0e4c6518e330c4225fa017cd211c5e38c42908e31009e00bc78f8e2c80931ad466e402f9a4238bc20f80cf0e961d2435a87370d7a00bc71380db01ae0152017c44b1a4238bc12e825f04b238a471a8e25013a344c1f080bf1c36074c0c28e2b0092337465280d502f600bc6f14185a466132c16b8dd682f702a40518331076e00941ca8f150b3a292204ece251a4238bc0668ca5013a38cc6718e1b047e3ca204ece351a42) (q (ReplayFast.packedGroup 6 0x25f215fc92f130200bc2d6897f057717bc5a7897c853f0b2c17386ae84eb17942ee42698ab63f144c0897f0bd62d24134888504e7137c4ba42699f6e1ecc35687ad12fe13bc89d868d110e25f2130c5c304c251ac346903f0b86197c130946b0d1a09ca130c9450cb225fc12f80e703de2564017892f05d247fa12fc60312f9096e95d93b081971e3c56440638196107c03142458f0a3eda112cab105d22c320f2c54d20ad072614f8ce682fb179c8ba41318cba1814174876681a30d5c8ca40a186d613cc753945c810f49ac321405f86be41cc22b843300be4dac7b7841c8057049415a8130804f003c15485d303d6507415280310ba24f842b681ef2576307c33382a91e5603d4546400f801e0a8401385d305ea00ac675831c8057003c15080270ba600ac01893e101ce28145b095510916122452992d30d1a0ff2013c00f006200ac33382a1236a009c95d80a1225a4d7c9f08643252a1b0c5618fc5199e0c746be80d10bf6031412a808702fa0acca32417d8cce20741c8937681a31b641ea83171afe3a3a050c00f006200ac33382a1257619040688fc501422a7423a8473270d0346077864125764fd445983748143039c18e80ef001e00c40158667054246d401392bb0db602e40508afb018a1b641ea8e8f1afa35fc55386c3062d03162fd901f1a320952050c0a11f0102e665883a71cad0286263802f92fe418c4ac402b801e00c415682a1236a22ac013802f1f8a174407380a10056273c4e88347138d00ae07380270ba200bc7e280a11732183c327866f0f5a1eac7be8eaf013a388c015939d12f900ae327866f0f661e0c7318cd11c76096c0158a6b03c902863078a2103c224c410f8e2319a238ec0e4922f229d00be2e8855b05ea274c4c089d903c2183c2d98e631c46334471d825b17f5003e8da80e70546011401780a11926003c59192f3018a07bc6e3400f814200bc151800f03a6011495d8a630172209406881ef14fd03460738c930ba63f146db83cb14bd02e6151800f03a6039c050802f041e29fc1e581ef1376225c4e689d703c2285c26f8418814300bc151800f03a64aec0508a5101a2298a050c2a3001e074c02292bb017250ac98980a1183e298c0be835d150e1bd20bec0b9262617441518045001e074c95d942b183e00bc8da8a7f03de089437a40b9805e0a8c00781d3008a4aec575866708264a54229402f8546003c0e992bb020e53ac01780d10171028695d80a081a30a8c0e980cd01a2037e334909481a3263c13a40cd95d60afc1608aa7228902e615181d3008a4aec0508aeb154e2c22050d42b183e2c22017c2a3001e074c95d804529d6041c8da80e725fa039c649802f104a2c22017c5d1168216d4607400f854601148da80272576039c16c94cb05be22dc00785c101da041c05c8b09005e324ca5c827f018a3b4c3b480a0818b174c7e28b40805f0a8c01392bb055a50c42e98fc5204238fc7278d2b0e0200ba05cc2a3004e07bc8cf8402804f4aec07394c7052e1a9c6338027054a0a8c0228245047207bc0f382d905be1b7c2e98fc526ee03b406f8d2b01720094740832d018a18340a48bb906e639d41d08a5b097e0332062c2a505be03b415181e7008a45fc45b402781ce0a5c95d86a718ce00c412f80d1004e342c2e98fc501b60b6415a80c50542531c09240c581ce0a5c95d86a718ce00c412f80d1004e342c16f82530d2217ec06290cb19e103160738c6725761a9c018825f014e0a5c0688615004e094c2fd82df055203b46858fc50ba60b6415a82b3056e036c06f94c7018a0c5c175832f29220cfc1ca40c586e60c82013c03101ce0a5c95d823d04720864154817d05b603b401385d324061744a428047067228bc085402781ce0a5c11e8239055205f416d80ed04c2319c95d86a70062097c05386150432034406d80df043e531c13482ed06320dcc15d86c3004a0f5c18b802714b63a4c7448e0b1a66332474a80c51d1d0aee95d80e7052e08f411c82a902fa0b6c076826918ce00c406f86a704be034410c82ed063209840538615298e005c19f832f05764252197c32f2882199ca48433f802e3142197c3730db23a5218cc0e7052e1a9c11c82a921961832176c2a925762fd4176801722fe2a6a176cac30dad09a696e8b39278a2b9a130c5a91f8a3cc496e8b3882fb039c63392bb0d4e00c412f80a7052e185411c82a9043208f406880db0172037c15b82b3056a0b5c130817d04d23f120bec0e7052e087c63394c702fa0bb418c85a70aaa1b7494a8bd10dae0c5c190ca5b16850c66a63809d19a204ac6e742ed81ce319c14b8269a5ba481459c93c50729098615492bb0ba6480c2b58047183e428a0becc9b1bc2367c6878e191baa38446f38d8f00ce10840be914f04d2165a12fd37728e5037e63386a701be421c800933a84b3319ca3c417385ca05ca118c5c3293d07f680887730f3a1dc475785eb0c0a4a3c0fe92b124160bb43124225a9060e82108c6050b624e320f1c15d28f507161ee862880ab172402a41bf8b8627920c8c4571145061631f847711d506064938915079a23ba0bdd2210afd05d62a8858282e713ac2fa87c082cb086c99d415191660de20a7cbf72765022e10b808a8277180c27b85fb0275053645887b916d102562d68da881234b7c04892e7012904fe3318d3c824f) (ReplayFast.packedGroup 6 0x5472031c5e30b5a3edc3268603051654743d991cf1d621cbc12e84eb0d5a018c31143eb8c7e11cc1f4c6f30cf90f961f282d129f10f9e21e84f918c50b465e7869f09da461408388b105a10f9637594f887bf0d0c9dd43d78bd605ea089d3bb020e044a1eac5b702f50d863b9855f21c2159a0c8d37f06c206421d3c5c924f21c3c80e836a8747197c2e18f3486fb507c8694159979e056215fc2cf166505ee134896b014205ec4aa426984d2276450682bf1359028615f80a113590dd6572854f1851028613489d90cc60b3c05089c3101619f4a0d868f253a4db41b8c4731e122a7a15fc0a1057d09a697f80a1814209a21b6c4dd1e75078e0c481e286d73d645214201873a08021a8c36515bd0d3627a836c867f139c5704339a59a3a7a197c4f51ed908ce170823283871a8c0e1432d8a9e3682190c4db26810c762f194268633178c1f342ed86ca0dc2160c0391fed08ce2f782328577178c53c42b1873a28a2130d51b2639082695d93cc838702943ad40a183860f4c05041c3841225ac13082b11342070c4aa82bb152a276215dd4ff05632ee4130c26104d32554104817b12d5098616789d929fe0b3c6a292f713b10826104880b051d082644a86a31016028413080f9141a0b4c62780e713a23d4478d87390cfa55042d485c903be52f431f82690daa272c4d08549029a3d7c4a0860b298a26442b084eb0ef102864ec94ff13b24bdc4ec80a113960d4c12287ad0ee61e1432689d5240e36a40ef8343062e38742799073172502864ec80a10b5a3eda050c6fb128208240f581f30c8a225440587af02e626440508021184d098616982a482f705ec0d681a5138622540e189a104c235144d64261838626840bd81ad1386069444a84f1033e0c0415684b513b21a7c4f78c93020e4eec2a2813308ba409c7738b3a8387070c1304273897a00ba0bdc2bb135a09cc0bd89c284e70aec4d68301055a26e413984f90a1a49c439187cd0d120b8c3ae88951a8a44344d081391d8509ce15d89ad04e626840e1c4bf13b212f40e1802e84e70c04156877b0d3e0ac20bdc273134205ec4048f4711290aee15d82bf895e270a15dc80b1372140c39184b309560b84171802f1342250444a810711610ac61e589d884e712ec4e14269941a098625589ac8187030c33d41c38386270c5018f591342098404e92ca84c33d644e886611e6a16a402a89cb05d21f343ea87730e5a1ccc4c884ef08ae49e40cf8da7013a27544a085fb1249070e0bd8809112a3d1c9b6417b89fa26e2061c2cf1eb2514c04c40c18a9e17e4939817b17d10146285842b189900be13480e712b200bc4bc80c303be25fc0e1894507ca1964130809900a2514c2d48f9d12f9014602881c304c202647a380c084c301441308bb912e1098623f80c104d2030c0ef802f12fe25e4073895903860f94a2388f512f5070e4bf80c303be00bc4bc805104d21fcc3318683059e4a744b8891f01f2040c07e897b0d5611ac0e1877d1b9625bc273879b12f9070e13482cf00a21a0c93780c0819b0b1416381d1019a4ed2061c97f04d2506c061896f005e25e44a280e712b225f4a0586030f9a3df480693ce8187030c497802f00a209a4a0d89450cb2039c4ac83e512f244a4107952312f9030e134941b128a039c4ac82e1050a0c2c4be402f81ce256413480c3283625fc4a2826112f6070c497802f04bf0b8466041c384d20144061941b0386026433087f3162e056403a94cd02fd070e15180c384d201440ac80e712b2070c0f7892f018616a42bb85c312fe296427094410f41030e3f981eb00a2097ca7580e712b207bc497826902b225c49e2896f09ce030c4bf425f83de24bc134805102b20b3c04c825f28a613844bf80e712b2070c1f28c7684bf09a4167826112f625140f7892f01ce25642d4813112fd070e02882690c8e19244bc897102b353548658bb90af20afa028c051128a070ca0d826880a3039c4ac888502b225dc0d482690cb20ba41398971057625cc330847304be014497d8c3309f21c9c31882b0857722140ac897701ce256458a880884e7039c4ac888502b225dc0d484e50c923e1412fc0e712b20ba4156888502b225dc0d482e304d225fc5e285eb04c225e20acc1c302b2097c04c82a282b305644b884ed04d2039c4428959034a1a7c1718e4b1bd613e43918f5312890566073888512b20694134869f05c6192427480fb12ea097c4a292fb1f0a1c942f086e30ea61a4c0ac934109de0fac4b7425f87a609a20e1c1c304be22f44bc425f83de281a0e1c0e7110a09a412f85a9057609cc4b881c3057f0b3c150809904af439c347903e838725644bf888505c609a4a288f1b086225cc4bb87a9167a070c2888657162a139412b8c471fe50aee07381a512b109ce073895904be16a444292410e4a09a497d813f1289097e0738959110a06940738959110a0b8c0ef825f03de25e44be82732731097e4bf825f173d09a64c0826912de039c4ac897d0bce0aec44282e309d6547215dc26912de25f42f389810b5a039c1e582bb03be09143d68773240e25e437d802f169e25fa15dc26912fa26042d682f512f219346d490cb0db109a6073898104d22c3c497897f005e0aea134c959057e2214171884f12ee260437d826912f10afe4c082bf0bf601d44bc85270f0a09143d9897f0eee)))) (q (q (ReplayFast.packedGroup 6 0x46e406f84f5096613b417685931b8a0a9407382b9038214be7e28124896701140808cba81bf11cc06f8495257627a206fc01908e609bc99980e7225a0ddc2fd8eef008e23744f4404785da460c35240199e8e011c00c942908e6037c247933506aa14bc6a584b28a5f09bc8dc88b90ab1037e023801904de1a4446d91b9117227a419e8558803341cc137866908e6439c29790f32372295434883670032236c8cc8542808f0aa402385fb0d2209bc3348473212a4d14247404781be236c94a80472372037c2ab8f4c896711cc25986aa808f236c3348473022e14dc0238337004a45641518f7b05b114de21182a3022e19a415c8f7b103909be87d91b90bf207bc46d826e85db15442fc853708e646e43b4857311b60bb22a8c55121ce19a4a0d92bb06e1154629b866908e61a4434784f309ea19e48dc83371e22150e2ac8f9b002a230229bd08b0d1e3d4a297c35521e512a61d0802e80330e245a5852f0026007c00c84a9183d14be0098019003e15cc60f44b38966045c334847b071214bc150874c8a5f12cc33483b508f60e2403e8f3c8a3b25b444b8c33138913a615084b48967008425981011585091e67a8246896b11ec2d28ac6896711ec9f08c228963402411b44a98ad601f2240ce43174e01d49b8442f831e3c0a1c5c3bd24550d1e69294710a7d0c762e4910084d30ee4a214263a8d2497c1274247990a04dc6c740e985a603a2113c57919010886929832883d34f5c1d2419184aa098c126414d8e22414412a40e98d421a0407385c903222b1407481e91aad03a656e860f0d42412c074868101ce172439c81df04d22db40a68191135219f430285a90c96088417386990f9e1e042c5854d13910886350904b1ea25504562873915ba3c7438b83251b7206ec123849b0a5e2aca0f4c6a10d02039c0c8867d0c7e0ed488c41918e72077c07486a104d22db434080e70b92412c4d4873901d21a8413486050cfa192c0c8869905ce0c9454982d883231ce40ef80e90d4209a45b6868101ce172433e85a90c7e412c0c88a691379064630280e71ebe26f43e886ad085e2c620a6c73903be03a4350826916da1a0407385c91ea2253a074c6a10d0216a456e819101ce1ce42e481df01d22f2c0a6920717a505360748add03221a843408bd50b5219f43258773063a2f4a074c73903be1a8434080e70b9219f41528f5115ba4aec0f48ac501d216a4325863f223213b4110952f029a3d7c1a1898d03a6528c27c8227156e24845268807172d089e2a187711d5e4c2c34d42218d42412c7a8950083d32b744df84af01d1064625580e98d42412c56e89aa80c7018c2d6866d292e064407481e924ca281437d89031fea17a454141e9a92e07a417a84ed140a1bec0f581f314fe1244878883b1d4d07a6074819100c616b40f48b490bc64a6a0f4c191098e536ca4b84ed01d2018c0f483cb048a1eb43ae8221281e432c0838227299e12449f5940708d604e45e38eb916f9089e8658423230a079ca8f4221919607c695d83fd117222c20f4c5ad292e064407481e90372131ca6d86a3036a07c481d831703ce4aec1fe41f188664554795831683d31a8c5c7929a81d3525c46984c729b606440748365223211dc23a82f5096a2184767419180c616b40c881e9096a2d242f58bf883d3064426394db03d2234ca4b80630b5a07c4328813d0cdd07c634385ad1f6e1eb43b981f115f20b8c089890683e3218434385270b5a50a408983fd120e079c1728a30832306442d6834683231794a4b85ad03223edc3d68773022506460c885e500c616b45a489030a961794336949705ca3fd495d82bd03be0c5c0d582a88323152c2f28527292e16b40c8864d1b523b141a181df1f26432ca148797062e352c0d5c8b911b106462f280632a3903a625a8bf280c703a40f881ab09ba064403184b516fe4eec1a1864d012903a607480630322503c26394da83e30644074806303e2503c5028ab883e306440318a05035613744f641ab8356018c2d6864d0cde1eb43b9819103d2433490341e9896a2f8a0d5c19100c6281425a8bde8323089c26e838b035603a426b866d175e2c242fb819083571a5c2d69493090206aa031c5ad03e2018c25884a903d212c4328866f0f5a1dcc903854b0f661ab433688e309ae27fc11088870bf6227a0f4cbbd09be23ea031c4b50d1207a425984df098e216442d806317c912ce0f481f101d216b448084dd11ca235c0c1805f121217eca9841f1896a12c42598901120a13740f888e4896712c427584df16f207c45ef44b196a623c21f9c86d00c630320f8cbf727c6526423b8b5c83d3241c26f8be281d307a474584e103e212d45ee84dd222a03a20f8c66d09b2334a0f4c1e90b5a1cbc9b3860307e507a6344851d096212cc270866d09d2210c29b943d05ea07a40f8834f14a514de2748c0309c21a142a590cd057913a6259851d09c2135c2d68075011e17ec5fb84b5169a4b7c4548bec896708dc28e868909634d9c48588c309be12c4433886500c608a2244cdc9199604ac706444f98863b42226c17b29922d7a026c0ed02b60132225cc95025e362a218cc9d025e3642214c73b2aaa2262211d1851579107633086db07d62a2c2e641e383c6057469144138c8e3f5a202c5c91835100e273875887fb13b4a8f951687f707bca0d43f78bca) (ReplayFast.packedGroup 6 0x82e278869f02ba51b4542910682e308bc1b94043838a058c278869f044209a4a09826f02e2010c967417189e201b40338171000206dc3c3820a84df1a7ca2c833325e214ea134c1c504420b440b1929d14b213c4033826902de0004853806704de04a467d426f89061fda134c06900d600dc134815d0472499c6aa8135191109a6278946d2206525416e423980d201b411c422182c6296434f806900da115c66681b704420a640ae84010e2208e664681351ab50886036806707fe10343c38001041704d462c416394b21a7c11082390416058c66683ff02b6341a11cc221020e296434f822f06e6075e89d81d6845f15d42bd94530de60a8a110c107044200bc25e87f682c713c40b1840a844313c434f8f5919c2082c22b8ccd19b60dac5c1815b0f9609a421b8d0707020f6a105c69f09e23384081822f0442056c2a2853f150a082c0ca93f906821efc7f8422f8b7e1daa110cf211a0d082e03680671a1a04dc62c41d780da019c0358819106621e443b82330e0a176a0e2c0e9101d059e036806700d60fbc86e85da8297052c4e9941b253a011433182cf2576059c0f38aeb059203ac84a80248317000c15f416782ce052c4e9941b253a01140fa923f1e5a4ba43068663059e1df4937823682cf052c4e9941b253a198c16792bb03d60dd4105414b831624f40a582450f6a1cb4170816705ce071418341678296059c17a81df048a1eb438382d9041e1e5405041c5850a02820c5c6fb02cf271c4e782450c9a488c050414b9616259a08dc1670236052c1a982450f5a220c256810e8297052c32685f3020e0aa40ef83d50cde1eb43b983df0acd052e0a58167863e087c2ad9429064e48fc890414b8a4e052c17088f682971e1427085f31691046e0a483530be6046c172878503be2d240a484e5285253244b182450f6a1cb490b817a823705241a9878505ca17cc11784e51f6e1eb43b99207138104560e281df022a0d4c2f887850236052c1728c788297046c08a888d038a077c2f883530f0a138c68882e10c9a09149138637262a231208dc1c503be04541a987850cda17c408d88a50c9a138c25c92271eea22fc2a391b91fe9046e1a987850be207140ef84eb1a221bfc171864d0972489c45f8547237212bc4f5411587ba232c99b8115114e27c46cb80c707ba191418787251d7e1dba08ac1c503be223c32281d7041e3ea206fc2f72489012670e91831e8e011c001847301be012429e90490229012606f8003009207e4023918328ea3e0c6e140df809207e470e804706ba17e466c91831e8e11cc83a84a10a9e2b5c52488dd0049012678f80031e8e460c06f80490a1a18348864049800a38742038f472306011c239853d00920456691822081bf00142fd84ed082a14b427680050bf610547a38cd91c3a011c0018dc324ba4afc8b4800517ee0062002c005008e1c7406f8f471c3a070206fc00305aa0014023871d022a3d1c0018e1d01bd04560028f47008e000c61f8115268e38740a589791ce2046c1a985f111c1052e02393471c3a117c0b34115822a34240028f47008e000c6fb814b1bf20f8408d81679bf21c741cf8df48297011c594845e823725e41a98b2a800b460c08a8f47008e000c23990f328de059c00281470236052c110411b808e43cca378f4708e6000c08a918302ce001408d414b964e0b6a002c0b31896474c11090a701be062c16a814b1abe37e46fd8d091ba200146fb4221941212920b3d1831e8e000c0b38199031e0b5406f8d5f0252361a0b3d183272504567a390a9000604542df8093014a059c7c181fa82cf000c16a4115800628da070c6590575037e4688353122d0176a6c804718fa1c82023d2bb0712059c0f3804706aa4a54152800306ca11cc7cd866105aa439c3488367004a037c2e587150c1e0e1408a805d044208fc10b80b701c240748d890a702f60ea462d812f1aa103861db80e084431c542e582d51fda0b7c8e690a70249059e15492bb008e0d5494a8f471171037e1d9804680bb08e418882d8808f422c348805d04a243cc02382a107023bfa02ec04707123874839901b00ba03a41498d7b2aca172a02ed0f321161a3c023805d20360e2470e90730d523e642e583c680bb0a848254047a1161a3c70e800308e6017406f816720964694353811b008d059e00189e101bf0174839838921e6387407482931eaa172c7c68d7a80bb422c3488c1d20e643cc3478003071211cc70e82552152059c04985bf078e02942d48f8303f6011c12a85bf06520b9c18b80e913a6024c05482210caa3bf40f08cf30dde15242c587830fa22bc2023c2d50cc24e5a00cd4a50049000e00c826f000619a4239838907023e6a001c047003209bc33484732062108c023801904de0bb4334847301ce46e481885471c3a01740e081df0006173c15e8dfc80bb11cc334826f0032011c8188cb4808f00640f680df04ee011c56382a10031011e334805d29b209dc06f8117059617ec2798ac7062a011a13bc05d0bf613cc239912d0cd2006478491991e1e028c5c2827711b90176239912d0cd20064784826f05da4c7c1bb852f092a04046488f0f01461184648805d0542174c25442bd91a2245c67b82bc8a5f11cc89680190cd21a442978101192201c492382508a5f11cc896826f06ee43ca259cf110a5d037e239826f0032)) (q (ReplayFast.packedGroup 6 0x26c0358009109200043d6874100ca055c428400182560002032c09b00d6002442485f100da019c3a0806506860fc426e886e80cb1d74034911900c901a60358009109201a4036846b10de1374269406581360024000811b10e6043440d400981360004032830100120f2a035c09b0002019418083cb001201ac43d410d8002019418083cb00c612e4001885080d700040328301079619b4033806b048a1eb437187070466206c2fd810d10e61a9485f8ecd0fd10436000806506020f2c03482450f5a1d743b9809b0bd616b4036886f217213544288b3f10bd026e000806506020f2c0868877048a1eb4383809b0df6206a086c00100ca0c041e5810d0f1a1ebc122410d8002019418083cb021a000403283010796057c3ff806900da21e412287ad0eba21c485c84d510aa5544431415f80da01ac2ef415d8bc61dba032c00100ca04ae095866f0b5a0002095c64d000101963f887ad1efa04ac032950482af01b403385f121f901963d6875d0f5e000407382f503d607cc438800100ca01a403690b90ebe215453d887482571eb47be806d00d6176c401410d800201b4035927f0489002612290c3218900060e287f10002002408682e300d2019c0d2812b10264bec39286e302ae137c40a412b8012000440782cf02562a5440b412b80120004086806900da42fc3708f3f0255000608681a5021a0b8c03480670002055c26f87f880031b9c39580010fda4bec0864001821a0b8c004880f00020714034806700d6198c0bd828504660a5c3858729060e0b9c16792c11bb5043600087d680bb0b3c6ab400982ba203c0e2806900da057c02e883110ce137c0b1899900121b94370871b1e7e135426884d324c2217427c86350c72198400184a510460434876400982ba01740af886709be071441882e300d2019c004416390ce071441882e300d201b4033846f034a142202ec80f0d3e057c034806d00d605c43c8876303ae058c0d784df2172135402e82e30c5a49f42f1887880bb203c34f81c51056017441641af838a01b4035882f10da0b8c93e84d709d63bbc420416382be203c34f81710f261ba40e281af105e058c5e18840835f17e40af880f0d3e05c43c8876303ae1e240e2806900da137c85c84d30c5e06bc2768692835f20ac42a82e30bc61eea0b8c80f0d3e01b4035817103ae177c0d781bf0ffd075e034806d10de137c85c84d509a2214442f84f900061dea0d7c06d00d6075a0b8c06d00d63cfc0b881af03af176ca8241af838a20d4437887705c6137c67c887a82e33cfc407869f038a17e40b8883510de21ec17184df0d262f0c276884910a2192476c4171901e01b403585df02e1057e0ae800100da01ac3f2815f0ec21e3c3f485db0fd5057e407869f00021f8c034806d217213543ee87df00bb13b402e415d80020714034806d02ba1f6c3f190d702be1d843ec878f101e00041fd87e7218a1fa20aec1c500d201b40ae82e3105e435c3b0878f106a203c0e2806d00d643142ef883302e308c43ff415d89ca0714034806d00ce057441790d70eca1ba40d3815682bb1394407806900da01ac85f81a90dc21b9c79f872b21ae05741fd886d24fa21ba0aec15d0611059e323868a82c701a403382e309d600260d281568003203c0e280090001057e174806900da435c7da8f4882bb0ba44104001800208da095d0d71029026e033806b10f608cc41a40898cbe4a62021c60502f500ce361816e800300cc0008f1f013e0194036806700d6462468b8d07042e050416b8fa5164a34b469d8ee101110006790803300ce010c000806d0136475c0998d0c813700cc033806d1a0e01ac68b82d71a5a050404d4043806601b4033806b1e42345c68382d7028234b4021809b80ce01b40358d171fce145469d80898d2a34da021c0331a0e01b4033806b1a2e050c0a0821900ca02a4361833d00da019c68385c11a1a11e408e8cfd02563e3462c403785420682019c033006e023c034806d00d6010c43388730112176c281815d0f21010e036815f008500de034806d10ea21c486b87610ec61e3c3e982db05be0b9c11f95051d560cb43ff4033811e01b401984f90a1e3d1c044809b02be21ec42a85e7096e4c9401b83890ffd057e034806d00ce0fbc0b3873f232221ba044c069108a21cc43a81ff10cd00ce019808f00d201b40358089108a21cc43a88670bb6180c26e87910ad205763b1885d217205267a389988113057c047809b02921984044886f02ce21c2044c14301120194034806d00d6435c27e87611c8a1d0c3c7823f05ae086486095052636434c19b817e82934a74271815d029220da0aec06d00ce0fbc0b3873f1e7e498a0a4c06910e2209c5008862813701b4426804390921e2c4204037907a20e441f816712fd00ce0478f20801301a4036806b006e29640048243008637640af815d1ade04cc6f440098d3e327c0048f211f7d0026021806d00ce296411e8d1b0d3e327c278821f029214fc29d947f03663e8c69d809b001201b4033842b006650d469c8f191a290526033806d0086341c52c823d1a36087c28d8149032a0b5c69681af1a1a06dc2998f711a6a34ec30f817a80871a7c64f8f20806f1a7c0e28043006e48740eb403794b2058c2fe86eb02e21a7c0df910b044200dc10582388443183c0368067000234c469d84831625) (q (ReplayFast.packedGroup 6 0x9dc0a589b7050f17949ce427784de0d4c12287ad0ee61e1495d864d04d226dc911920707ee077ca6b89ff05522bec46c426f84d208141ce826f10d624341f98c0a84df081437d826f0b5a3edc3d58eaf0f5a3df41348a3d1226305ca8e939d17164dfc609426f85ea07ac37d8a7f1f7209a451e951d04de0f2ca7c906b095909be37d944527c205c4108814a84d309bc4d9826904ee26ea13ec603240e073e3ba81ce84d3222c171835304fa0a8c48e8269160909f61a9824511160b8c1668b070c9a488c582427781d22584171888a84df222c13b826f0df647c44888c1905c60b4c582426f84fa09bc44582e3137647c4169896084fb222c13bc2e5126d09be95d8687040a193417a86fb0b5a07cc0f58a7f054a19bc3d687ab1efa3abc9ce826f071a012c44582e5143a12ac515426f94760b944874269848a1eb43b985ad03be481c134890d05c6246c58042698d0e09143d58eaf0f5a3df437d81eb273a3ee49f0814a822b045444e426783a60c5a131c5b116b1097604d801c84b304ec04242518de619dc20e4243903e0072120ca8f17b108e64e689a30696264a033c067168d08ce52c8236845f16ac09842078cf21a0433086f2840b039c00e83ca8407180c0e7c78d0f9e4c3436941a3866e38120cec35f0821065e77b8eaa830f194c4854175839e471a0b4c389003902ae96281870bde08449c4825d050e107c05582ee82a316ac2a482450f661e0c906414586ba05d208ec4ef184903d621a92910b0503be9e8927481571c7c05540018002099a05cc0010e6902ae00086ce80df0a8c2a792bb0cce0e0c7678a49054900ae07e88ea803b00740174021976e0aa200ec0210039009e63d903880430cc4927802b004e0084663935301ea03b40a18643055215cc8aa40278056009c0378439003e005495d833120f60e5c05591b913ea07540ed90cb1f5102ae00f801502a24f9a013c3312576493c013941b253a07547f58e1e80df007c00a92bb06620e541c9935f040611cc24f931327ce0de41678027116500ae198924f00de02a41ca8393005602360f38afa8057000c010802b0ed22e72037c331249e01bc05982fd25d2051410c802080df0cc404692bb2522493c073806f05b20b7c05582a5055243ec3f082b5225e03d40a1903106b612ca055c331001e023695d82cf253a0fec0d08eff17a101be19892bb249e086410b80b70042004c015864300de0b3c94e94eb1dfe29442298b1a80df0cc49278219004200ac007801306620aa487d8cdf02a640c45b88377072213cc20b402ba576058c07790fb1739008695d8025225e52b200ec02b0046008400e833b002e1aac19e8c1f073202a40309483074a00ac117909480834574252402b823a00ac02082cf004d013e278853a808355341d2402b823a0b3c2158409211a068c01581970466013c02080ad040a52cc24f811727c24d7c01284631f8a02e403781ed011a4062037c0e7098e3e02027cf110b36127ca594041805610ac233804108120474846802b0856068c0cb823302d20b3c3468691009e02dc286853f1fba0b6a027ce1d003601cc008806f047207d42be846280830474015842b059e010405b84c71021010608e8409211a00ac073842b032e02ac08c94b30406167c2d28be9093a081c15080410482067402790928483068c7ee8b62840f0b3c11e41698856081c12880b7023252cc101859f17d207b40b4803f055108ce0738233015a421a119c0e7052e039c0cb908d081200ac11991b7093e52cc102829c8467039c61d908d081210ac2ab859f2966045c08c8025200207b489f8258832f00ac21592bb26ed05a61038254809f040c16e86c102d213dc74e404b97d2153c0fa402b81ba068c8468409023a0b3c119804b08f6045c02793e129660b9c11e84e91f8a00aa025c0a3211a102408e82cf00961aac24f8197047b003c154404b823a012c0f682a1002a029c11e80dd03462d8a11ec2b5043a0b62025c0d303460474167800f009508ce05280a3211a102408e924f0406167c2d282b317d2127411982dd1d5a0b6a11cca77056108ce15c819781ba068c1508b62823b04740cb908d08124aec25a82030b3e009488e8eb71b29065e927908d08124aec25a9313093e0a9464882a2823b0aac1d08233023a17341cb8395015e0dd4a0d411d8742493c78885910b363b94a439313032e127c08e42338742493c07385d10ba6153c2cd91f11dca0a5c95d8517205e2d747c0422f8cc616642e84221a4b6098a105cb27213907f634f83eb2231075e26189b0834f069c0d28afe838b16bc4da41bd930e0d2c4cb41af89624c6a0c0cc091eb22ffa0b8ce91126d058e0718ea680d717bc0d494bf00d5057e16e81bc82a7090491f412b885a0c4a086c1431125026e95d809b0202043423a84731d9e20a42b781e104f9026e87a8365055207cc0f58f910d2250944e986552aca317c753922526123e4c53693570a1e4e6c0958157059a19ac321841b0c1e078474b809b1b0234fc7f981530301055e46881c11f020a5c6f6412b98be55941b28f9321ea143c53681eb03e63a9c91293091f9e34a2086c10106ca0424869810d1d9e2d6a086cc5f2aca008c53f409b9f9e30f2036c00103f901ae392921680d319248364067a38205f2032c0e32196079c1a74009886204b409b8c868003) (ReplayFast.packedGroup 6 0x1a0ca0d929d059e040c3be81c5052e057482c902124de521c27082e7089e0b8449b41a189ee17ec04781a703464ae40d041cf9296019611082e100ca0c040ae81cf038a04ec3238bbb03ee293a110c065126d073e0328085006901960bd8065006a0ba432c82ad0602261c4db860319aa083c36f919e80cb00d403284e7132e0f742ad8423166a06f6083832f08ee2952032c3dd027600d40bd87fb044226940de81cf0b5216ac2dc89b5005e197c79a89b1094e01944cb41bd806a0d0c21181bc839f05ec32c855b07f226dc9148603039d08860bd85f107ba00d47a38997037a08841b089b70f9a502a110c997027616a4a2984bb136107de9de83e5132d075e3238a10838b17cc2f58a3e836316cc01741ab898600ba0d3c08f0bf6336c22b8362827726ec0d386fb136606ac4db89bb02760f2c12287ad0ee616b490381df235e00d486581bc835726ec326813b034e0f2c12287ad1efa1dcc2d6803504ea26da0d3c9bb02f604ec2d6815d0da226da0b8c8e9069d04ee0b8813b13760c7c0a882450f5a1dcc3c281a6827726ec0b8831f048a1eb43b987850276069ea1481df240e305a09dc9bb02e20c7c2ad8035136a04ec0d380e6827726ec0b88035136e0c7c12287ad0ee61e14903813b0789069e33382cd07121df20b8c9b3006a05c40c0d17b051d05c60b88237006905c637d89ba821b2cc436e810c819b0b3458582f10cce033204cc01d0131059e0f78b1703ee17e4151823d1e6e132410c93ad1156088206bc5c5018101ae0d892c880bb0d240174035856603a406b80350566222c02e816702e2191c7ac806b1296258449b89b105d217cc619417183022aa20b3c0d7136605c402e826913ce059a0b8c1a7006a18fc7af805d00d6035c134815d02e22c046068c0919822aa20b8c05d02e1069e159805d00d6035c0d386790b5206ac0bd8961129626d41178936835728e45808c0d181204c455441a785661a7c02e80d704d226cc256816680bb01ac15980d7059e198c121805d2576506c7a98b330d1e0dc4873406b856600d41288f59189e075c03585fb11ba069c4898aab160e3014617838917c9069e01a806b034e06ac0c141a7838a17ac1598251189e00d47ac81d70c8e138444581a712c23e144a54251856603a415981d7038a01ac1348167174212b20ebc1c500d617ec15980d71ea20b3c331941b11ba077c0eb818b132e0a9c34f8251180a129c14a8be484a3247c4da41d784860aca0e2c0d7136501ae06b806b136506062c38c4f03022c04617838917bd01ae0e2821300d609a40bd85eb0c8e26c44c389b50886196a0e2c06b05661a7c7a980e902e309a4a7c81678c8e05ec4b0894b0f9226d20a2c3c717c20dfc1bd413f802e07b461682a90072413a035c2b3006a3d641098987056600d47ac85c704d2059c396806b111626c409f8d43129501ae6278960806b00d44dd806b005e12f44cb406b80d616a40a280e7003a00bc06b888b126e26cc4b0894b0be6191c0e281a514de197c79a84ac80d70514073801d01ae09a414b815d02e2310c445893702f626cc4b0860b129601ac0d2900b23f20f9c4d8417182e2035c01781d7003a026470e82512305080655689b082e30514073829702ba00740178e4f0132514c0eb415d82e226e20a2c14501ae057495d802f0402197c33f801d013227a412b415daa9a051406b92bb01ce05740e08d2317421a7c2769453206a35320aec01d048e081c347869f02ba026412b84732116497439081091f060d647d68c1482bb00bca2881211df23d6c0f441458ff6035c0a2868d0d2217ec39085cd0de6405a0a2c14503ce0574150843505021a3c3388a9e8503039c00e904b0d26515c2768277838207ea0aec0d7028a05740f681e71d4e124c152867518b905760f681e71d4e236482f41458546469400e80990cea19dc1f594d9055204247d68ad7212a476a06bc27703de17e48c380d725ba559487d86a91daa051400e81091ab2122c77f8ae9006219d48ac40d782f609dc0f7803504d20a0406b8f370e1e16a42e488ff1782274c0f08c190c9205742f1887d0f3a083c5b3862481af09dc14085f90532035c0eb802e8533039c00e8bea850309dc14c829d005e007407382b905620a044cb42b98b5216cca4f89b485031924134876f0f9a09dc159823105022e1c540920b15b10a063248441068a100c8d3828100ee2c72159c03513750a7601a829d00aa26ea14ec2b1053a265a158c5e30bda2e2214ec277053200d413486490f821d5414e85c909562f9a14ec5f921f6508407c83431e46121213bc035137609dc1348bcf00aa0a749bf8a4b147a138415882b30c92265a159c9a50ede1f341598c010b7a3042159c4ff13610ac62708bbf17ca305c60982290c92195c46f429d84ee01545e782b1053a2efc2558be485630b4c39c81eb14fe0a9214ec277179e015414e895d09562bca14ec17104ee2f3c134829d141e239c5b585ef194e454214ec17104ee09a444585ed179e265c034872d22a10a667438b6b09d623ca13bc26904df039c00e817b129625840b8830b136d02561af8f1f206d017e02f8182806b09bc1a982450f5a3df43b9801d073a1e142ad864d04d209dc7d4820f136e025490383f7217a077c01a83e30552109453f847f0ded09de1378353048a1eac75787ad1efa))))) (q (q (q (ReplayFast.packedGroup 6 0x1dcc3c2801b0172481a00dc0c90036002c18f82450f5a1dcc3c282ad0ab619b4a149445064e0b340ef945f03ea48fc7a1800d03aa05d471f85cb0cce01fc9e182f9020617fca588c5682071e1471f85951c81032600d800b063e09143d687730f0a02e49038a568173077ca14401b8236002c18f82450f563abc2ad820528520c9c05c844903ea0b9c17c82f700363acc87282cd0d4615048098d9481731a8ca1482cd064a517c22482c31fca2002005c5270f0a156c00580b9088a2d2205cc0b9046e13840818527048a1eb43b98785062e44e49b740b98016156c32280b900c600d42d683cb010a091475f87ad0f5e1dcc59f811327b6260a05cc353048a1eb43b987850ab6032405c8445167d02e601a8353048a1eb4005855b0c8a02e40c38a0b0edd02e601a8353048a1eb400580b909be104c99184bf144d02e61ee851b006a0d4c00588ad19da044c44f80b913fd040e01c8204819303242ad820503b23ea401c826681df4f6c01a40c986a609143d680c9143617cc081895d1f2e043a064c0c9126612ac49a40c98a360d4c05083dd06a603bc05cc205073a09143da872d0f661ab43c2895d051a33bc751921704d61084064844702f21d1c3fa80b881df002c2ad83531aae17cc12287ad28fa0d4c122864d244605440a58667048a1ed439688cd01de0b9c146411389b633b2081c00b08fe0d4c12287ad1f2e5022005c8810a4e09143d687730f0a044c343855b00160aa40ef844927aa3eac2b0814b0a8e199c321847d0a4e1a1c0ef8fab02960e24102400b81fa4aec08181130a4e002c01282050cda0e04a8794148017002c16c8f3900c6076c491921b236d002e0b28023257608142ad866d05fa08dc042800b00c630b496c83890b95044e343855b040a00e40e785270f0a09143d68773022604520e7c64d0ab607641ea81ce83b3081401c83fd002246140fa8316839f081401c86870ab6005433787ad0ee6044c68e8316832306348a38af682572b0455f939f1511037e06f84f1184903865ec8b77048218ca06fc6a309e2037c38882c12699037e06f84f1025606e459b8f9510a6009a06fc12b166e2cb407380e905ce40ec8bd81910b52092c1159361087a10b422e80df02f6255c07089d6832306449b08b2d09e2039c09581b901d22cdc7ca8853207645ec216845d048e037c2d68e9f039d06460958b37165a13c407381b901d231a485d8f9510a645ec0fb8715070e4d8422e8b6301be0a8474f8191226607640bd41f782562cdc27881b91f2a214c12341d996861874244412b85220a4c8bd81b909e242ec124816d26c204ac59641cf984a08e20e2c039001d069e1748c20801f039c00e800f146d068600f91e6833b038c771415982b20072045d33b210101ae27b808f00d640ec16c84b10115062e2458ac2809b039c152804d25e5061e26f84db265106167be87730a960c648d7418398be0812048cf591355017e0948d8880730d7c01c81831ebe11d4083805f209a1a34048405f807203a402f8cdb06be41cc0c18107006a3d7c23a846b179e024445b85e10bf650ec10784ad030a062c32388810f8a1eec76481870ec61db475783c91d6a04e444d82db26d60b9c0ce843d0a563d3c48c418b8382245c0638dec830f41cc01c8bcf01d2060c083805f19b60d7c7af8475012217842fd88b7041e12b40c2846b006a191c76483c911364dac0ce843d02f611a44df4185806a061ca1e8229046a191c27e86ff0f861e3c0e689c080bf00e40c1810701d213cc839850f21d61a7c22b8b6e807300e402f81850a4e20a49324185830a017e02f868d0bf610ca02fc4f306be4edc5fb911500724114425805e830b41cc7ec4091821213cc9db9295117202420aec60f14be07846e74039830a41cc01c815784860afa01cd0730072115c0ae818b0342018c2878156830b0d7c27993e3030a0ebc76a41a1831600e422b86830d4a30c20c2d37f06be13cc839848f030a3b520c5c15d0072114422c9073288a04240809429059a20a40fa945f0036037c4fb8fe50645057601c845706be13cc2fd93b702b20254a1481e72a2d0566ab282430315025635294d8807300e4279809480ff0c9ca1482cd20424c4a01cc03900fe41cc77d403986be060c7af847502b200e4388805925ce10420accbcf06be41cc1e385c7057d055e536815680ff503c02f40578c82307a005c063001611cc1dd849d00fe035429e950a80170ef403180570cd20e041c483b707762d2c0ac81a1236e1c4403186690f0a15640ae81db03b23bd4792800b049a287c29e84f909460a7a0d0d073183a0c5a0aec015002e15620acd0510146508a09dd0510551030e2f58b7480cb001c6f94035827600d40748960806b019401a89b280eb197c34f80c2806b00d409d8075046224dc170826e806b00d409d815902ba0ba432c80750746153c2e1823100aa401449b8201132e261c5d282e10e3105760d3894a80eb069c4a581a1060226d40bd920b0c0a1f44356807502ba097c49b4075827600d403a8c1b080a261c2d48ff9005d069e09d82cf003a069c7bc81a0834f00d409d929d01fa0b3c00e941b0cc623ac03781a1936601964db80350276073c331855b00ca1a0c180801d059e06847ef8997130e0b3c1a58243152a183c73b84bb25590196032894b006a04ec2ad83010cc6) (ReplayFast.packedGroup 6 0x71c007406d80c607bc036807d08ba018c2fc80eb023a037c3518c7d01860ee42c240c38bf2236c1b483bf21662ba49398fd1233a0af44f993ee80fb018c2fc807d051a02ac061854d03c2057414981c3049e0b9c10786550bb21e3c3e8949a82bb018c2fc807d11b603ac0ae8195270214f20aec1bb036a1c34a5d40eb80c605740f780ea82bb0a34055854d015e018c0368351023a13e4285803504720784266818281d70a34055854d00da115405480af00c604742fc81e10c1e03ac31e8553217600d41c2865502ba16142d4858b0efe1e0c7be87d103ca0a2c281820082bb047406f90b3233a3f4429e83f52a86091418d8db881d717e4679406d851a17440d8806c80fb07bc031406d80c649cc06981e10c1e360c073918723e252240f782cd233a01f4075815c80c7018c81d871500c61a8c055817b02a20a74111913b0389018e14e85cb0e2a018c0c1817b039e087c14680e7161604f4036834b0236011ca80815c80c71c542e5824b051a0a742a486470d4605ec021818302a205cc80883cf0686046c2768f932232422c23a82c100c505ce3b887730eea3abc3ce81732562188c88981f28373039c04d85fc81a703a418180d30235065605b86a305e64fc416c40d381d2034c07d81f281a72cb407c81b90d460c44194934d26c206e4278816b032a1a8c54280d322f6465a188d34d26c2034c35184f103722a148bd870c861f180c0fb430389da03e407392bb0072211c458937485eb245c16588ce85a70c0c1b280e7003a0bd42d482d505a50c2e0c181c902e90bd617a830387663f12180c1871d4208a217cc367186e3e9a17bd3d9164e119a17ac36514e50bbe2d487151e6a198c16ec95102f616ac4a741b1836205ea169c3c105564aec169842b066251dc2898f152306336423982dd03f6128c3588ed726be00d465b90a719150b762398cd9230614cc29c877b26be1ac2155c2ab078232f426085330a7251dc00e877a85573a0415582dd19790bb626c84dd03e900be1d5802e85bb0eb401742d3876200ba168c4b7005d0b2e2dc802e8593195c45742c3859e168a02bc0570e050af6039870c82cf4aec0b3418b866a062a15dc0e90671070e05481c281372f3c04d42b989b213ea159c6471425053e279814e83930f3428181c88447180c11142b1a43e33a2137c25d13c109260fb85bd0155071613781c5049107a60f4802e80c7413c03142ad88de26120a2d17702890a7e0f093fc82570694776400b801604aa070c00b01c10a7600589cc82bb002c0ae425d8016097204dc00b01350a66005851c8523002c240428f80162342146c00b13a50a2e0058a328503002c50b427580162f22137c00b171909ae00589f884d3002c21f426780160dba131c00b14b5097e0058af484a3002c9cd424b80162a62124c00b11fd09160058a5e8483002c7c0423d801628620f0c00b03c108e6005918a846b002c9b842318016390a117c00b10fd08ae0058bb48453002c5fe422180162a92109c00b17e108460058b1e840b002c5bb420180162e020fbc00b175107d60058b9483e7002c44b41db801624a20ecc00b14e1075600589c4839f002c4064187801630aa0c2c00b1581060e005899282f3002c51a4175801626ba0a8c00b1285052e005896c827b002c4ab411b8016268a08ac00b17b503be00588568187002c061811d1c85030e0058ba68173002c042921d139902ae00589d680c731fc017400b898a002c05c8063137a1bec0bd940105162702031c3cb018605ec17a81eb03e61bec95d80ef00c6052c34382450f661ab4156826304220c0c3f780ab1259018e025806281df081406182f503d607cc95d8a7b29ca081417a81eb03e64aec53d82450f563abc3d986ad0f5a3df43c2820502f61bec516951d01de4dfc04e814b19de4e7449f40ef806a4ef49d740c38016030c447866d01de0914a86410f847e53b2077c00b0186223c2788965040a03bc170893b14460cbc95140ef8f5e1eb40058645021e2e6c077898a821f002c10286450072266c5cc876f0207136c01a40c38016259410282e31746253c12287ad018600e44cd8b9928f9030e005864513164da44e440b9840a002c0bd80b9137a1bec32689390bde030c081888d04260b942d68f74820702e400589bd0306542a061c0392a1502e600580b90df64a0400586fb040a011c95140b980c616b4102817b001602e449d8f331f6e1eb43d780c3111e351495140c380161914172817328fa262c01c899a81730bd40f9906b01722b140dc93610542470a05cc64d040a181c5d28f9713fa3dd2005c00b00fe0c7a005c0b90186156c336800b000a018a061c527097e030c05c8982818702e412287ab1d5e1eb47be87730f0a002c06192bb02062f5c903828703be2f5457d803513f604f40878bb2820700d4061810303be137400592bb048a1ecc35687ad0f0a05440c2813d17a62ec4089cafb021f2c84a764103848a1eb43b98785240e267a061c7850172030c12287ad0ee60c5c0ef92070f5e191401a891b27b623ec1718aec819b3ec43888254819344a410c834c817302e42938785048a1eb43b9920703be002c10280391efa46bc1a180c90bf654c47b140c9a85217ec2778457081e1ef404540b9840a00e425f899e80ff50a419380cc8037039451180248017002c18f82450f5a)) (q (ReplayFast.packedGroup 6 0x190a011c0b31f064e9a001c00300462f3c00e402384ba000e334800308e6008c084803320b250a414e80031e8e11cc3348023021200cc135864708e6000c3348023003a3d1c08481010066071401c823d0f763abc3c48cbb051a4e740554033a0b2506a011c669000611cc01090f2803700d400c801b00164aec035895b04820a5c019809b283e019c11b807d0d221a3404282db01e64d4c17d82b721a6008c759864308fa41742a2408580d60064a0f92bb0016006c033823700fa1a443468143010a44440b29068810b01ac00d80ab00ce0c2c050406b801608dc0c08019283e002c00d8067046e01f4120829713c207ac12d838102420b541228da2806701bc14f401b806a021408d84db0c92002c11b8609052200cc3e186ad0f761e2475780ab011e006400d806b042207643018659222e0b9c9ce828d0a9e199416c8f3916e616a4120862480d700d4042811b09b6023c0558291006619243dd8eaf02f6502c09e401b80d6006c0c28c490451006e35d801a80d7084435d895e8067002c11b860900d600ca047c08f260600cc0358291010a046c324803509b6023c16d82e70066002c98180a504823b42052c2110bde1eec9708eaf12be4a3c0b4828c811f00d4042811b09b619240058019006604e4052808f16a200741ab80d100fe160c146824103be02e41708b57014102e6108821512bd02960a192bb06fa0062047c143006a021408d92bb003202ac148801d1d9e3b2c72f87570ea2032c146408589ea4aec00c941f29aa432c12e809b020e0d740f580e7119101de27e81d4803301dc00c407d814a06cc0a091a880ef01dc0058085053901de01a818300164c4405583cd09ba0a74019817b0c063284035c2e10295019e346800b017100ce0058150803308dc005c0ab0032002c06f803305ae0b9c01a81410272059c14e806b164e0bfc89b8fa104f6467c1ec806700ee01245208183079a180c88b8f7f279d01de2a585e5043e060c30183cd03fe4ffc72c8e471c72141c282895d01de0a2452240678032002c06f803305ae05040359137233e0bfc13d8b271f42059c14e85e505ce050c01a8139257607dc03383cd265e0a341758b31296101ae0b3829d0a96179400c80330016037c16b8035028204e495d82fb00d60124334807d00ee07dc08a83cd055a4ffc0ef811303c101f627880df0bf6023c8cf81a31cc2319c1ed407782ce0a742a585e500660b9c00c8143006a04e43018183079a0a0c997846b051a0bac65d406b82ce0a742a5803305ce00640a180350272002c95d807d023a08e403386030506060a033c229279607da019c019028600cc08e800b01be4c9c019c019006a04e400592bb02ce0a7416c80ab0462083c2a5803300fa019c3c887631d72060a019c46f0235006600c82da8037502c11040198016006400d8ebd0a6a2eb200dc00b003200cc0b3829d0156152c11884f9006a4aec00d846b05be083c10c80671d4e1e44070876306da060a00dc00b003200cc2788a23003500ce0cd80df257613c436581b7221a10dc9bb401b8016059c06f8019033613e4173829d221a02ac65d82df041e078428f401980164aec0b3801b0066041403580770032008c0b8800e80ef13c400f80ff02e20682035c4f10bf6023c5d680c90a6205bc79680ff22fd00ce00592bb00fa0b9c01a8167053a092c019826304ce01dc03580aa80ef059c14e834b030501ae10283cd03924cbc1158389051900ce00580df0066067c0b3824b05ce00d414e82df041e02ac2a580670f1a1e4c3c887750eaa1cb43a291af0aca4384190820512ba045426e83cd07da18841864033801613c40b6816b01f200cc03b8167049600d414e82df0156083c2a580670f1a1e443aa87450642081426e88ba80cf17640be830e8067002c01992bb02ce098c03382fb15dd019e005803301be4432019c00b03660bf400584f102da002c06f82df047e278200dc63f212a002c95d82df0432043c2788032801700d40b3829d0156006c12f82ed00d6002c117818703ee13f41e69325051a019c0c282df041e086485e87910ec60bac180810d17d1019e0fb83cd09fa059c14e854b0c8e1964033863923460b6c3b182e70fa63d22035c01b0016059c14e80ab0c0601ac0fa83cd03924f3c109878d1e8e1dd43aa82751332495c870832080d702ac3018167053a13f416f820f21be147a005c00b03a9019e0fb83cd0c760b2423782291e8e0452005c06b028604e400d84d909fa02ac00580670f9a1d749f68fcb01d6030a033c167053a152c27e927127f63d2410881f705ce0b64073820f065e019c08a406b89fa050c09c806b023a02ac0ff84bb022901ae26c84fd027201c40358f47029208041248fb5099d05260b3829d18621a948908b55069901ae0a1813900e2059c14e814918621a9405582f100d60b4408a82cb04b1052627e820527da1d843b1878f0fa602ac0fb830f0da6449434e411d865e0072075c3cd21ae4b8c9f481490425030e1008f47040902f606180e7007202f2072c2810831030e35294d9017b075405bc4bb023500060bd896712ca1fbc4b180010565006e95d85fb09ee023c64f82eb256e02f4072801b22fe068c061845108b2082407580b7226a09c48cf40eb8282532c8d58bac8187039c35286610c5501f604784f70bf6288c17580e5004a) (q (ReplayFast.packedGroup 6 0x16ac30287a112bd0066005868f002219e427a80e909da0704331865f0006008400c83c717c21234059812116c50086005868f002219e431f868109ea003c27680e90006197c14b8099274200f402c401b919e246430284d7122e10a432385f30a06006c1708ff28037140c28784af15b6231c53380790222324c680401180161a3c00d867d0cc6000c27680e909ea0704008802128ae0ef40fd4021854a006e005801b09ea0044074867505421a3c8268003283604049e980b3164e051c16d401b8552002c27a80030036478c3478011209a0e6c24980af08ee0674002401b801619d427a8011179e121c246800f00410046035800b002213b434780e909ea070400186910cfa18fc31e866301ea006c01784928037002c008868f000606fc05f401180161a3c0358ace801f006c24690fb0022006c0018ad100161a3c007904d09da03a40e0848d16c60f0402c83c31e4a00f68ea8046801f002c07484ed038212340019291001e2d8a00dc00b091e1a4488c8f5d0926479400880e90036175401e8f990542095201ec00b0d1e000c074867d0d02198c77881c1005f515c0fd402380162f3c22f401b8016123c34791190926479400d867d0d02002c074866300060704a2b838b03f5006ea1b800b091e1a3c34884930006006c33c865f004603341e34023a36a07a200dc00300360264151401b8016123c7ae91e509261a3c001904d0036024c054839b067a005e00b800a8037002c247868f209a000c0748fd118ce0e6c19e8017854619d432140118016000c0748017266a1a3c008904d06ce124c022803f1fa2319c1cd401180164cd43488017000603a40088493008a00fc7e88253072609b47f74011a66a13b400a80110026053c22f800b266a00f427a84ed0d1e004c001801907d2002c00180e90cc619d402d4019801619e432f81e8801f002c279946f02b2047a005c01b0016026c007400b8032002c1188035053a191c01181c504d600bc173806d08e2140c972813905b500be005802304d60714118803500ce0a74323801b00064b84017817880db006c001817480d7000c04c400b8046002a033c023029500be0f981c5053a06940eb4023804600bc00d4023803613b415d80e7007242ec0dc81f10037046c00d8023095605d200dc0670036039c05b81d5071201b2033c01b02ea019c14e806b01a60992033c11b0036019c25381d480d7046c2368083027a1964035818302f60cfc3aa8076810701fc00d4077840602aa035c5fb0036411405e406798e601b200dc17b0236006c0f9814b0036071407d800b00ce192463b815080cf0b9c16d813900360714033864902a9019e0bd85e30155018e0db808280b7047c13b404783821132018cd651ace18746ae402f80063bea005c02f0006011c018829d015608c400582810a96191c00581c50f861eec3c78eaf0562195c0ba402f808e00c411880ab005e016c018829d0c8e002c0e287c30f1e152c674820f05b20b9c14c405b80160a02017c02f008e00c414e800b038a0a04209402f80b6257401784ab12bd016e005805b05c607ca02dc031053a191c118800b038a1f0c3c787cd008e02ac2a582b10cae00bc0ba4047806208c4055829d0c8e002c0e281db04220b8c3e187bb0f1e3abc0238287051a08bc00e808d00b6000c0718a7b045212bc0c3405b803a0e2457e4047806208c400581c5053a191c10881db05c60614174812a806347c416a81ef015617e4005801d01163cdc107828d03c200c41738047265a0732023c1db04220b8c0d28712806343ec018800b05b603b459190f7163a1a9c0a3403183de09ba017c0230016000c95d800f005e00c402d90fb0bf207bc06b80cd0116078430782171d660cac02382db28ca051a023c0470322002202dc00f0006008c01780310712000c011802f00160a740e2805b05be083c05581e101c9016e5a58146808f0ad452840318cd2532c08c82fd07120f42017c00b05aa324c15182a503da2c8c88692f31f7607ea011c0230037006c00740238006008c0a881c5023601ac324828d015608d40f0915b224a21f2011c389001d00167958063198e051a001c023005e0a740238003059605ea001c077000a00bc02380230006039c2e98241052e00c472740498cb2080a002c02f004600140248094805f008c023800300620a940fc81070046019c023808506ba0a8404782d3014a00bc02d40a5a57650ca042c023008e000c70e845f04d2039c042408f8af20a84155845f04d23a02042c2d503820a3c6fc4077808e039a02dcdb3025e04b465c805b1bf1019e0018047004600c41514063803e3cb40e994cb028d011e01180670c0e0e24031828d053a38741a180470072094438a8f47038a09ac56a40678712008c023803904a20a3404d8f47038a019c035c15105ca07ca033c655053a191c01a804300ee3fca019d4cb25d5008e001866100ce03a4011803908e600cc7a3810900d6280c0238297010a422c30d8c6f0949021607481c118720ed40bd94c90c1e2d7a011c06b000619840338473010a0cc40118512810b01ac019908b0d1e173481f406b88e60e241c7839100d6422c3478f13207d01ae330806708e604040848baa80cf00cc33090f32402019c62e82a880cf43cc1da8256806700cc12b90f30af20aa2019cbcf0cc211cc0848101198a) (ReplayFast.packedGroup 6 0x481c3ba8048802f25244a684a7128d0036008800d004226fc00b80030976267200bc021002200344d584af137d0046005870900090036002800b002200840068a0d002e1e9c01583850a2900ae0008199031e36c40968df2802f002c0068a0d0cc200441c080170c224aec17f82a51dfa064c1518f2d008a4a9a00bc00b0b0e0034307945100aa000c00080211cde39ac1c283bd21060ee42138cb31cca39a40168521133226f41a5807a801b161c0088fe9001603a40088587041a00340008021002e082c21b85111cde37cc2c481371cda0ef465940178016161ca3080e90022000400b81230c2237747338e6b099600d200bc02b0022161c106800d000200f42c480171b62126c735401780160044a3080e900420bfc0c9818d006a005c7418e7b1bf60ef409b8c8a807b36e424d8e848057161c015800b0022000401080e90c2e269c3098b2708760102015d5410056002c0088587041a0034000802101d2082c4d38e6f0b1210dc736851107722d92015c0110b0e08340068021134e00ac01e85890a463a0c29483b91cfd00f62918e848057002c0748011000200f4737802b1bfd00f600580e90022161c106800d0002162401e83bd077200fc020cca91cd500fe00580e900220bfc0c681fa807b00440008e6d1bfa00ae0c682fe802300d400880210056005a008c00b016202d401085150022002c0008e6b04e2029c56682a3192641448fd402b801628340108c07014e0a8c8288c9303f500460748c068003002c074800b0002090c005800105ce198c16382c50016004400e8021057e000c82581170232506c3478d9503a23d9c95c929d016a011428a80568023002c00e866300de3de45e782a3253a00ac528400180160a8c152804505ce0b640e982db01da001495d8001233a172486993c10d010006005800525760a9417382db01da0a8c16c81d3008a00940ef802119be3d040a9821f00221a3c01e85c70ce244bc0d18261007e0ba4000403f8016001401e85c70b520b9c16c82a303be083c04e89531f86253a01ec00b05ce0a8c16c81df28d20b6c01094510cfe048c325803d295e05ec4a9827d154100f600594511df200840bd8aa10b5626ac25782248023002c17382d9054a0a8c0e9804502a64aec16d80ed004a1a04349801102c22a6a010c00b0546008417380051e36172416d82d9054a4aec07681d3008a29ec012815314b22a6a010c021004703a400540218016008c151926f004251549ec82a520a229f40fd40318016008c34f8c750a890086010802387a6002a010c2a5001649bca2b94f11f92019200fc00b0d3e0b0200bc50309fa269a009c1ad12990016005801f00260aa400b80990cc2425400294530006553400e80e719264aec103868f004232bc36f823b18ce0a5c10c9339072a030478f86db0822091c17a803c8043002c00282070d1a005c04c8661003e004c84a94532a9a00740738c9302f6009c123861d059600248ec9205035626f200fc00b00260aa400280170132514c073801d25e6006e0ad81c08027002c00b80990cc24254002945301ce4aec15080130046006c11b81c08037039c00b82a12a9a00746498b628027002c00b82a1000a0264a29801d01ce324c23d80f70286004c054842b087203c402340138016005c04c8661003e425495d8013254e11ec1ca85a10a9e012c00d800b01ce001404c9453003a324c23d82a101ee050c0e080032a9a5324092817b059600c4093899a8037039c00e80ce802f002c002945100160a8c1528045000a039c00e873d2576005c32f839927ae520c05486c70951005e84a85bb0df24e0c05994d129210016073801d1926002c073801d0e7a4aecaa6801b013219dc33a8003212a001400b85cd1e9a4e9c01094ed243a4eb4571821b046e13c402890cf005f183c04e800880430aa4524800301ce00748af80332a4e2b2c058817f0439005e00580050552006c04c8675212a000c33b954d01ce007439e85c30b221b6c95280170042042c01f952701664e0401786a7018a3f4440281c1299200f636c844a805f002c00d80990b224a9433b8005002e039c00e873d0cea4254010800322be309a010c00b257653b40ee821b043208dc2788051219e5282002c00b0036026433a909525760a840108691005e11ec01182330016006c04c8675005e425495d847b0542008c002402fa12a0102010c00b00360a8404c8675212a19dc2d480e7003a4aec34985e10aee17342c892a5004600840178051007a013489d80c702f625944a7817713910136819912a807b4a94002402f81ce007417b845f1eb60b6c04f81468043002c95d801b013219d484a82a10cee1a4c2bb85cd0b224a940118643093a3134010402383da3b8a010c0e700365534150823703822d8a00dc0210036002c152818b05464aec2e68eeb0cbe2994113401baa9a006a010c2a32a9a15e400dc1fb0016039c00e804d13de07f40e04019801e515c5978490801f002c34780e9000613cc27684f5006a004434086790c7e192c32f86630a1e07040078019087a008c7ed80970c260a6c75f801b004200bc2818e151bda187470b402f801603a40e087970a0600bc62082b9162100be2818c410e460ae455a402192be26ac0108bef15460ba40cb40218c0a38646f885ab1ce5006e26b8917119e2464214801b0c8e)))) (q (q (ReplayFast.packedGroup 6 0x51c05e80c2806700cc27a8031008900ce0188033008b123c04c8044806713b40424031802a02d400cc00f008a00642488477002a125c1aa83670072026c34992bb1dc617f200cc0450032025c083848b06aa4aec94a810122b200ca00cc00f091e011401c809b002a01ac349805b2576042487185fc802b006402280a1002a00c421580e50c1e027c0de804680330114050868f002a00c421593a9003a034c05480af013e025408580bb00b20f1c00c915905b1005602280390142027c1c38015014602b48c280f308ca18540234015808a0e1c047868f0142025400a89890216190c00c849700d6016c2d38fe723d10066001801d003201141db848b16c5042e022809b0d1e0be4a8b4015808a0e0c01c801d0d1e028404a868d037a262400a81632679005600a81e715d251a45b940df835a2aba067c17b0c06254a039c0bd0f0d013e039808f23aa09e430c80df085e184c067809f009d032e6388129190d02661aa8003011e0e6c76e9085019602ea000c0990001035e06b8000818b2b440004097812e000204ac095000100fe00e803e811f023c03f8004811f007404780a5013e042c04280c500ca0bac84a81ae819b027c042868f019900364998947001a1494537410b811e029404f8237010903f604380fd1265041604f81a681ff24f403b80fd850a05ea07bc139152200d2066d0490199019605e80648187402407b84b10bfa116c06140fba01217f2050c0a10001004600888f88133024404c4031801e000c1cd905529bd008e011803080eb008ca9340478046011a005c075001503de119800a8113022400540f58046340a079c0231ac103c60118a4681df0e9c00540eb8046078a02ac0550015031e01180c681d3008c64c40e7804632aa072c02318cd038e5d0800a81c3008c7e340df80462dea06dc0231721035e161800a81ab008c6a540d380462c9a068c0231925033e0118d22819b008c8bc40cb98c6002a064c023249103160118d40818751b400540c19e6a002a05fd453001502f601193d88177008c8eb40b994b2002a05bcf59001502d69c8800a8163008c88640aba07e002a053d04d0015029633c800a814319dc005409f8d3e002a04bc67500150256339800a8127198c00540918cc2002a047c65f0015023601189648117008c4af408780462572042c0230381020e011896880ff171c005407b80460a5a03cc02312c501de011896680df1724005406d8046072a035c2a1000101460059453012100860118020809b004447e40298022222200dc0111169005e01480170046013400e851b19260b6c00d80511f1a3eec054803509fa14546e6812d1c1d0146011851b009a0b6c00d801d1926014409781371b190146011851b009a0b6c00d801d1926320c0968c968037008c00d402d85b60b6495d82190ab21b0c04340178052002c01182a9009a0b6495d80051526005c330909500ce07b4016803502f613f425d8a471cb500b6005800507120154330849d1f35005e011804d00a20074649851b0046005c01682e91799019e00581d30cc2015484a83890ab24a9a028c0230552407400e8c9300ce01446c6404d8046146c00e93d900ca324c035804d1b1901ae0118067835a2aea032c0232141016e011801d0e79015e011801d27b229f2028c129025a358a014c023000a0074649802905ce4f6402680511b1a04dc0998c831f1a353a028c023003a452c97990ad00ae353c09a8c82809b008c00e8129025e04b4026818d25e642b402b8c6c809b325c7c68d628053008c00e873d05b601340148129025a01446f28d63055e00c44a64051825e04a40c4805718da056c30640298046013416d801d0e7a00046ce80510312078c67f8057190604d405d80291a9e384c15090ad0d66366406d86ed1b5608b48a7405780463bd406a901d02bd01460118d8d026e04cc6418d4f1f6200c46d5830512c501366dd8129025e04b46bb8cbf1f923802025c5190a79012613981ab1331011600180418132000201fc00b00461a7c0078bcf00724aec34983fd0bfa22c40f382191b5e1b7c126401180462574008801d007e26646178946807f00744a38023001600fc323895d05d2004424c82e3000202640d283d70e463bb427c8cdb1f2d00fe0058023002212644ae82e3133605ec1d1803d148e33044ce403d801617e434f8001013207bc18e40218de23f1a008c01109be00d200ec00b059e0002008c99500160084008899b00aa00744a340218022266c0bd89950046002c4ae81a505c60ba45a2899d0b86514c4cc838903550046011800b12ba191c008899900420b3c4a381a507ae3e12008c023001625740d486470ab600041678011152e00f47c24011804625740d486470bd6004201ed27b17ad00467c28946801b24cc2f9899a8003002c006801d002251442e3941b000200f401f80a103be015425d80378b1a266a008c00b001a0044a0d82a501fa007433188eb112201bc2e38f4118aa0e0c01b40118016003412180110016003403f91f1007e0a9c34688dd052a0afa008c00b007e003400e8663002201047bc86b68083355c01fc00b001a00740018bcf02ad00f6005800d0142008401e89bd0002506c0ef9447048626fa01ec00b0042003403f89630142007400083fb179e0a5c49c940109c2310c63b402d92ba257c25389628057) (q (ReplayFast.packedGroup 5 0x3e000800e800700c4001803900b203640548ef50046009416c8219042e0324019804b002900e60f6902880671c4458e92bb012202ac84a868d0ab2053404092a6806300c401280230c1e007400180d1257600240198091017e425404282eb035d00ce00080030066009416d801d01a2008c3078031001203ac58e818905b2085c95d8005002a038c759813f028900ce0188003004a0b6410b80230c1e007406880e1001100c6011809c804b008c04e801d004a019403680bd0046183c00180d1006202ac004868d029900c600a80258002007405e82e70046183c00180d1000a05ec05f803d01c623b409f8b9b00b2051404e843d00121edc02b82ef006604446a94023800a02dc1c48015801a000446a84bb134d00360008999095e2652001c17b0006009400e807b001a02fc05b801500620bbc0198111095601ec01180c51a8d008e0008087016e0bbc03d801d28ae00e40138f8d08ba008a01cc05705d23692019c0bf00a216ac4d440319ae6515c6d6812d025e37bc7e48cb0802b000400680bf002a03f2006c00d0002021c009c4bb00f1003600084e1003a000c0068649006217ac019828505c24dcc5dd80128067003425d893880631924063893b000213842f782e11776037c9b9400d8002138400e8003133206b4006402580020092001c0010006009602080bf009100661428c4518ed000e001800100aa003e04584ab010d000e0008055003a05ec001800f0bde0a1400c80252656330402884e1177619245d8402580aa252200cc00102f6003c001801d003212ac4a34019850a47e42818034801f000402a817b001e03c400ac4ab01e9003e0018055003a05ec00789df19824df44d585ff00b6153c044400f8002007400782e909562772007c05502f6007403d80030cae031418391f70e5a180c007806b0f4a351a007c0010e1e2e9451280691429000e00e817b00aa000c00082e105c6545425588a080070b8402a823701de000c174803513be276c0e489e28007027c278869305c224d4344807d01ee02c2000c0150002000c05380408003006400780c1000200c47a2803f001f003c0018399001e00940548060801f00cc00780310922123c1aa80390136005434992bb01f64a52019c025001e00c400a8019014a024c039848e804b000c020803100320054001800f014a123c99a849101260d54012803317c10096018800f091e0d5400a8019014a024c2489335004a00ce05780b301a606bc3068019002a029404980d305b500960128015003202940498039160602c2012c031001e123c1aa8015003202940498491266a00e404d803300e203b40128b0308ca) (ReplayFast.packedGroup 4 0x40c4a3400b800205ec001801d128e002c4a7806f04e5002e00e85a90016001403f89530a022542005c001128e16a41598f0d12a201fc02e40038006002c00980bf001d000e0018007803a0342001c00d000603e45b180030016007407c907d2a9a004400382e905520b6c16c80cf006a00ec09c84db0ad2019c4a44011803a02f409d4007801a000c003805e801b000c07c8c61000200440bd800d050a023c00e800301f2316c30e8621002e037400d801505d224ac87d82dc80374aec00e80f901a6014c09a80ca802b0044530800280230074008400d801a005480e8003003a00440114015a16e000a008c0cd01563492006c07b003a000c07c80e9004202fc69280110551002e000800301f2002c87d8087003a05ec4a382e9000a0aa40ef8037016e0e24006401181f202e4278806301ce4144011400b8002007400180f900f603f400a80bf0016009401187110022318485540118002021ca8a801b009a330400840258002027c00e834709e200a2011c0f90061005600080fd00f6021c00e800301f226640d6801501220aa401180251a4a00c609a8c64804b007400180f901a22d8a011cc35203a04a46c240158046000c07c80150e22036c0524023800200a200ac001010e26640d680fd00f6007400180f9026a319405280cd191d))) (q (ReplayFast.packedGroup 3 0x3f0400540098016077c00180d5000a01fc037809d0c1e001c1548001003a025c00782db05b2035c84a8219005a15643618f4b094a00240c48074801f007405e80571f1a0022006cdc1025a04bc7038fc91985002e005800d05d219640bd80030b52001403f806f001e0004001800500de14940bd800b001a0ba403f8037014216a4098928f288e1f5449d872d00220c240d681a5137a223c2788ebd2192529c082401182f6002c00682e9251e1f347be80030b5204c4002806f288e24ec02180a105c6223c64f898b1392079401a400f938e3e744e7400d801605ec00185a9000a01bc046802b0105002e000800b003a) (q (ReplayFast.packedGroup 2 0x4047807f2a9a1bf2000c0010022002c007800d0086002403d817b00ee03fc4ce893d1b4a12ec00c812f137e135c00f8cac801f002c004807b003a000c00280bd00ae003c03f8f8d004e010c07f4011803a000c008800501a609fc03f86168023002c00886fd009e0b62008c0032a9a3e3403f91d48017) (ReplayFast.packedGroup 1 0x1c001800b00020b9c16d80ed001200140c4815b028d0016001800500fe00ba004c3bd000900060018011001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34034 : (runProg 6 (evenMask 217) (s34034,get4 s34034 0) p34034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h63 h64 h76 h84 h89 h90 h93 h94 h99 h108 h109 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34034 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4172 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z956,(R Z5250 u109 109),Z956,Z956⟩,⟨Z1960,(R Z5818 u109 109),Z1960,Z1960⟩,⟨Z2826,Z7456,Z2826,Z2826⟩⟩,⟨⟨Z285,(R (R Z4904 u20 20) u84 84),Z285,Z285⟩,⟨Z1182,(R Z5456 u109 109),Z1182,Z1182⟩,⟨(R u44 Z2147 44),Z6758,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7761 u28 28),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z476 90),(R Z5021 u109 109),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1606,(R Z5626 u109 109),Z1606,Z1606⟩,⟨(R u63 Z2411 63),Z6914,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3521⟩,⟨⟨(R u7 Z720 7),(R (R Z5136 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 Z1793 99),Z5723,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R Z2610 u122 122),Z7171,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4339 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,Z5271,Z1077,Z1077⟩,⟨(R u7 Z1987 7),(R Z5843 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2897,Z7537,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z317 7),Z4928,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1328 90),(R Z5477 u117 117),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u99 Z2232 99),Z6795,(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u126 Z3303 126)⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5042,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1652,Z5653,Z1652,Z1652⟩,⟨(R u44 Z2459 44),(R Z6992 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3613⟩,⟨⟨(R u12 Z764 12),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1830,(R Z5744 u120 120),Z1830,Z1830⟩,⟨(R u99 Z2656 99),Z7227,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4523 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1109,(R Z5290 u109 109),Z1109,Z1109⟩,⟨Z2042,Z6337,Z2042,Z2042⟩,⟨(R u121 Z2961 121),(R Z7651 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4981,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1387,(R Z5506 u120 120),Z1387,Z1387⟩,⟨(R u44 Z2259 44),Z6854,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3376⟩,⟨⟨(R u93 Z628 93),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1704 65),(R Z5676 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2504,Z7036,Z2504,Z2504⟩,Z3672⟩,⟨⟨(R Z807 u76 76),(R (R (R Z5174 u20 20) u84 84) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1857,(R Z5766 u109 109),Z1857,Z1857⟩,⟨(R Z2691 u20 20),Z7264,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3876⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z4608 u117 117),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1141 7),Z5433,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2078,Z6735,Z2078,Z2078⟩,⟨(R u121 Z3047 121),Z7731,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z386,Z5000,Z386,Z386⟩,⟨(R u62 Z1515 62),(R Z5605 u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2360 62),(R Z6891 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3451⟩,⟨⟨Z685,(R (R (R Z5119 u20 20) u84 84) u109 109),Z685,Z685⟩,⟨Z1750,Z5700,Z1750,Z1750⟩,⟨Z2582,Z7073,Z2582,Z2582⟩,Z3738⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z5215,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1928,(R Z5791 u109 109),Z1928,Z1928⟩,⟨Z2772,Z7409,Z2772,Z2772⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4179 u20 20) u84 84) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z5256,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1965,(R Z5823 u109 109),Z1965,Z1965⟩,⟨(R u63 Z2834 63),Z7465,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z290,(R (R Z4911 u20 20) u84 84),Z290,Z290⟩,⟨Z1202,Z5462,Z1202,Z1202⟩,⟨Z2169,Z6767,Z2169,Z2169⟩,⟨(R u62 Z3193 62),Z7774,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u90 Z486 90),(R Z5026 u120 120),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5630 u109 109),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2423,(R Z6936 u28 28),Z2423,Z2423⟩,Z3530⟩,⟨⟨(R u71 Z733 71),(R (R Z5141 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u99 Z1799 99),(R (R Z5728 u109 109) u117 117),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2620,Z7193,Z2620,Z2620⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4424,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,Z5275,Z1082,Z1082⟩,⟨(R u71 Z2007 71),(R Z5848 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2904 u64 64),(R Z7588 u28 28),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4932,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5482 u109 109),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u44 Z2245 44),Z6818,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3326⟩,⟨⟨(R u44 (R u12 Z550 12) 44),(R Z5054 u120 120),(R u44 (R u12 Z550 12) 44),(R u44 (R u12 Z550 12) 44)⟩,⟨(R Z1656 u94 94),(R Z5659 u117 117),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u44 Z2472 44),(R Z6998 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3617⟩,⟨⟨Z774,(R (R Z5159 u20 20) u84 84),Z774,Z774⟩,⟨Z1834,(R Z5750 u120 120),Z1834,Z1834⟩,⟨Z2666,Z7242,Z2666,Z2666⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4539 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1118,(R Z5295 u120 120),Z1118,Z1118⟩,⟨Z2053,Z6661,Z2053,Z2053⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7688 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4985,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1391 u89 89),(R Z5590 u109 109),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2297,Z6861,Z2297,Z2297⟩,Z3384⟩,⟨⟨Z652,(R (R Z5093 u20 20) u84 84),Z652,Z652⟩,⟨Z1726,(R (R Z5683 u109 109) u117 117),Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z7044,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3690⟩,⟨⟨Z811,(R (R (R Z5179 u20 20) u84 84) u117 117),Z811,Z811⟩,⟨Z1871,Z5772,Z1871,Z1871⟩,⟨Z2706,Z7271,Z2706,Z2706⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4624 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),Z5437,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2082 u120 120),Z6740,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3060 121),(R Z7736 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z398 1),Z5006,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u63 Z1560 63),Z5611,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 Z2367 62),Z6896,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3458⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1754,Z5708,Z1754,Z1754⟩,⟨Z2587,Z7086,Z2587,Z2587⟩,Z3756⟩,⟨⟨Z897,Z5236,Z897,Z897⟩,⟨Z1937,Z5796,Z1937,Z1937⟩,⟨(R u62 Z2781 62),Z7428,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4184 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1044 u29 29),Z5261,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1972,(R (R Z5828 u109 109) u117 117),Z1972,Z1972⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7481,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z294,(R (R Z4916 u20 20) u84 84),Z294,Z294⟩,⟨Z1210,Z5467,Z1210,Z1210⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6783 u28 28),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u126 Z3207 126),Z7807,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5032 u109 109) u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1637,(R Z5635 u120 120),Z1637,Z1637⟩,⟨(R Z2449 u109 109),Z6957,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3546⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 Z1808 99),(R Z5734 u117 117),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u99 Z2642 99),Z7201,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4443,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1098,(R Z5281 u117 117),Z1098,Z1098⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5857 u117 117) u120 120),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z2937 57),(R Z7594 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4954,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),Z5489,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2250 44),Z6837,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3351⟩,⟨⟨(R u12 Z557 12),(R (R Z5062 u20 20) u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5665,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2488,Z7010,Z2488,Z2488⟩,Z3635⟩,⟨⟨Z787,(R (R (R Z5165 u20 20) u84 84) u109 109),Z787,Z787⟩,⟨(R u44 Z1838 44),(R Z5757 u117 117),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2671,(R Z7248 u28 28),Z2671,Z2671⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4575 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5300 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2057,Z6717,Z2057,Z2057⟩,⟨(R u57 Z3021 57),(R Z7696 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4989,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1427,(R Z5594 u117 117),Z1427,Z1427⟩,⟨(R Z2319 u61 61),Z6883,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3390⟩,⟨⟨Z663,(R (R Z5097 u20 20) u84 84),Z663,Z663⟩,⟨Z1738,(R Z5690 u120 120),Z1738,Z1738⟩,⟨(R u121 Z2541 121),Z7051,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3707⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,Z5777,Z1894,Z1894⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7297 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4639 u109 109) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),Z5441,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z6747,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3102,(R Z7742 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z424 65),Z5012,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1580 93),Z5615,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 Z2390 126),Z6903,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3498⟩,⟨⟨(R Z704 u94 94),(R (R Z5128 u20 20) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1758,Z5712,Z1758,Z1758⟩,⟨Z2593,Z7119,Z2593,Z2593⟩,Z3775⟩,⟨⟨Z909,Z5241,Z909,Z909⟩,⟨Z1949,Z5800,Z1949,Z1949⟩,⟨(R u62 Z2789 62),Z7443,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4231,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1054 93),Z5266,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1976,(R (R Z5833 u109 109) u117 117),Z1976,Z1976⟩,⟨(R (R Z2877 u117 117) u127 127),Z7488,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z298,Z4924,Z298,Z298⟩,⟨(R (R Z1231 u84 84) u120 120),Z5471,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2189,Z6790,Z2189,Z2189⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7846,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z538,Z5037,Z538,Z538⟩,⟨Z1642,(R Z5640 u120 120),Z1642,Z1642⟩,⟨(R (R Z2453 u109 109) u127 127),Z6980,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3551⟩,⟨⟨(R u71 Z749 71),(R (R Z5150 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5739 u117 117),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u99 Z2647 99),Z7210,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4471,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,(R Z5286 u109 109),Z1103,Z1103⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5866 u120 120),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z2947 57),Z7622,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,Z4959,Z334,Z334⟩,⟨Z1375,(R Z5495 u117 117),Z1375,Z1375⟩,⟨(R u44 Z2254 44),(R Z6843 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3359⟩,⟨⟨Z599,(R (R Z5066 u20 20) u84 84),Z599,Z599⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5670,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2500,Z7025,Z2500,Z2500⟩,Z3665⟩,⟨⟨Z800,(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),Z800,Z800⟩,⟨(R u99 Z1850 99),(R Z5762 u109 109),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2678,(R Z7256 u28 28),Z2678,Z2678⟩,Z3868⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z4589 u109 109),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z5308 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2069,Z6725,Z2069,Z2069⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7722,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4994 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5600 u109 109),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u62 Z2351 62),Z6887,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3441⟩,⟨⟨Z678,(R (R Z5115 u20 20) u84 84),Z678,Z678⟩,⟨Z1743,(R Z5695 u120 120),Z1743,Z1743⟩,⟨(R Z2556 u117 117),Z7059,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3713⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5784 u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R Z2741 u61 61),Z7337,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z4063⟩⟩,⟨⟨⟨Z267,(R Z4683 u120 120),Z267,Z267⟩,⟨(R u71 Z1171 71),Z5447,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),Z6752,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7754 u28 28),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z440,Z5016,Z440,Z440⟩,⟨Z1585,(R Z5621 u117 117),Z1585,Z1585⟩,⟨Z2401,Z6908,Z2401,Z2401⟩,Z3505⟩,⟨⟨(R u7 Z713 7),(R (R Z5132 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1762,(R Z5717 u109 109),Z1762,Z1762⟩,⟨Z2602,Z7143,Z2602,Z2602⟩,Z3782⟩,⟨⟨(R Z938 u20 20),Z5245,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1953,(R (R Z5811 u117 117) u120 120),Z1953,Z1953⟩,⟨(R u126 Z2816 126),(R Z7448 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z4159 u20 20) u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z958,Z5251,Z958,Z958⟩,⟨Z1961,(R (R Z5819 u109 109) u117 117),Z1961,Z1961⟩,⟨(R u63 Z2827 63),Z7458,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z287,(R (R Z4908 u20 20) u84 84),Z287,Z287⟩,⟨Z1184,Z5457,Z1184,Z1184⟩,⟨(R u44 Z2151 44),Z6759,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u62 Z3190 62),(R Z7766 u28 28),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u90 Z483 90),Z5022,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1608,(R Z5627 u109 109),Z1608,Z1608⟩,⟨(R u63 Z2413 63),(R Z6922 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3524⟩,⟨⟨(R u7 Z722 7),(R (R Z5138 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 Z1794 99),(R Z5725 u109 109),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R Z2611 u122 122),Z7172,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4343,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1078,Z5272,Z1078,Z1078⟩,⟨(R u7 Z1992 7),(R Z5844 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2899 u64 64),Z7566,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4929 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z5478 u120 120),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u99 Z2233 99),Z6797,(R u99 Z2233 99),(R u99 Z2233 99)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z545 u67 67),(R Z5043 u117 117),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1653 u94 94),(R Z5655 u109 109),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u44 Z2461 44),(R Z6993 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3614⟩,⟨⟨(R u12 Z769 12),(R (R Z5155 u20 20) u84 84),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1831,Z5745,Z1831,Z1831⟩,⟨(R u99 Z2658 99),(R Z7238 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4524 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1112,Z5292,Z1112,Z1112⟩,⟨Z2044,(R Z6493 u28 28),Z2044,Z2044⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7658,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4982,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1388 u89 89),Z5587,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6855,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,Z3378⟩,⟨⟨(R u93 Z631 93),(R (R Z5071 u20 20) u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1712,(R Z5677 u120 120),Z1712,Z1712⟩,⟨(R Z2505 u108 108),Z7038,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3675⟩,⟨⟨Z808,(R (R (R Z5175 u20 20) u84 84) u120 120),Z808,Z808⟩,⟨Z1860,Z5769,Z1860,Z1860⟩,⟨Z2694,Z7266,Z2694,Z2694⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4611 u120 120),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z5434,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u120 120),Z6736,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3048 121),Z7732,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,Z5002,Z387,Z387⟩,⟨(R u62 Z1516 62),Z5608,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2362 62),Z6892,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3452⟩,⟨⟨Z689,(R (R Z5120 u20 20) u84 84),Z689,Z689⟩,⟨Z1751,(R (R Z5702 u117 117) u120 120),Z1751,Z1751⟩,⟨Z2584,Z7077,Z2584,Z2584⟩,Z3739⟩,⟨⟨(R Z887 u20 20),(R Z5218 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1929,(R (R Z5792 u109 109) u117 117),Z1929,Z1929⟩,⟨(R u62 Z2774 62),(R Z7413 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z5258,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1966,(R (R Z5824 u109 109) u117 117),Z1966,Z1966⟩,⟨(R u63 Z2836 63),Z7466,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z291,(R (R (R Z4913 u20 20) u84 84) u109 109),Z291,Z291⟩,⟨(R Z1203 u20 20),Z5464,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2171,(R Z6769 u28 28),Z2171,Z2171⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7788,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z5029 u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1630 u64 64),Z5632,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2432,Z6937,Z2432,Z2432⟩,Z3531⟩,⟨⟨(R u71 Z736 71),(R (R Z5142 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u99 Z1802 99),(R (R Z5729 u109 109) u120 120),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R Z2634 u35 35),Z7194,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4431,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1087,(R Z5277 u109 109),Z1087,Z1087⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5850 u120 120),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z2933 57),(R Z7589 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4933 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5485 u109 109) u120 120),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z6829 u28 28),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,Z3328⟩,⟨⟨(R u12 Z551 12),(R (R Z5058 u20 20) u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1658 u94 94),Z5661,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2478 u64 64),(R Z6999 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3618⟩,⟨⟨(R u12 Z775 12),(R (R Z5160 u20 20) u84 84),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u44 Z1835 44),(R Z5753 u109 109),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2667,Z7243,Z2667,Z2667⟩,Z3858⟩⟩,⟨⟨⟨Z87,(R Z4540 u117 117),Z87,Z87⟩,⟨Z1121,Z5296,Z1121,Z1121⟩,⟨Z2054,Z6685,Z2054,Z2054⟩,⟨Z3018,(R Z7689 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),Z4986,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1393 u89 89),Z5591,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2310,Z6862,Z2310,Z2310⟩,Z3385⟩,⟨⟨Z653,(R (R (R Z5094 u20 20) u84 84) u109 109),Z653,Z653⟩,⟨Z1729,(R Z5685 u109 109),Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z7045,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3691⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1874,Z5774,Z1874,Z1874⟩,⟨(R (R Z2714 u84 84) u120 120),Z7278,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4625 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),Z5438,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z6742,Z2083,Z2083⟩,⟨(R Z3069 u127 127),(R Z7738 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5008 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u63 Z1563 63),Z5612,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u62 Z2368 62),Z6898,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3472⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5124 u20 20) u84 84) u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1755,(R Z5709 u109 109),Z1755,Z1755⟩,⟨Z2589,(R Z7097 u28 28),Z2589,Z2589⟩,Z3759⟩,⟨⟨(R u90 Z899 90),Z5237,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1943,Z5797,Z1943,Z1943⟩,⟨(R u62 Z2783 62),Z7439,(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R Z4111 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4195,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,Z5262,Z1046,Z1046⟩,⟨Z1973,(R (R Z5829 u109 109) u120 120),Z1973,Z1973⟩,⟨(R (R Z2874 u117 117) u120 120),Z7482,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z295,(R (R (R Z4917 u20 20) u84 84) u117 117),Z295,Z295⟩,⟨Z1222,Z5468,Z1222,Z1222⟩,⟨(R (R Z2186 u108 108) u122 122),Z6784,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7810,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z519,(R (R Z5033 u109 109) u120 120),Z519,Z519⟩,⟨Z1638,Z5636,Z1638,Z1638⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6961 u28 28),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3547⟩,⟨⟨(R u71 Z745 71),(R (R Z5146 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5735 u120 120),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2643,Z7203,Z2643,Z2643⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4447,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1100,(R Z5282 u120 120),Z1100,Z1100⟩,⟨(R u71 Z2018 71),(R Z5858 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),(R Z7595 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4955,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1372,(R Z5490 u117 117),Z1372,Z1372⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z6839 u28 28),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,Z3352⟩,⟨⟨(R u44 (R u12 Z559 12) 44),(R (R Z5063 u20 20) u84 84),(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z559 12) 44)⟩,⟨(R u65 Z1692 65),Z5667,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,Z7014,Z2489,Z2489⟩,Z3641⟩,⟨⟨Z788,(R (R (R Z5166 u20 20) u84 84) u109 109),Z788,Z788⟩,⟨(R u99 Z1845 99),(R Z5758 u120 120),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2672,(R Z7252 u28 28),Z2672,Z2672⟩,Z3862⟩⟩,⟨⟨⟨Z141,(R Z4576 u117 117),Z141,Z141⟩,⟨(R Z1127 u94 94),Z5301,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2058,Z6719,Z2058,Z2058⟩,⟨(R u57 Z3022 57),Z7700,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4991,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 Z1433 90),(R Z5595 u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2320 u61 61),Z6884,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3425⟩,⟨⟨Z669,(R (R (R Z5098 u20 20) u84 84) u117 117),Z669,Z669⟩,⟨Z1739,Z5691,Z1739,Z1739⟩,⟨(R u121 Z2542 121),Z7052,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3708⟩,⟨⟨(R u65 Z843 65),(R (R Z5185 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1898,(R Z5779 u117 117),Z1898,Z1898⟩,⟨(R (R Z2718 u84 84) u120 120),Z7298,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4659 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),Z5443,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),Z6749,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3104,(R Z7743 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u65 Z428 65),(R Z5013 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1581 93),(R Z5617 u109 109),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 Z2391 126),Z6905,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3500⟩,⟨⟨Z705,(R (R Z5129 u20 20) u84 84),Z705,Z705⟩,⟨Z1759,(R Z5713 u117 117),Z1759,Z1759⟩,⟨Z2596,Z7126,Z2596,Z2596⟩,Z3776⟩,⟨⟨(R u90 Z910 90),Z5242,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1950,(R Z5803 u117 117),Z1950,Z1950⟩,⟨(R u62 Z2790 62),(R Z7444 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4144 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4239 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1060 93),Z5268,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1977,(R (R Z5835 u109 109) u120 120),Z1977,Z1977⟩,⟨Z2884,(R Z7491 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z302 7),Z4925,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1232 u120 120),(R Z5473 u109 109),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u44 Z2196 44),Z6791,(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z5038 u117 117),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1649,(R Z5643 u117 117),Z1649,Z1649⟩,⟨Z2454,Z6986,Z2454,Z2454⟩,Z3575⟩,⟨⟨(R u71 Z751 71),(R (R Z5151 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5740 u120 120),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u99 Z2649 99),(R Z7217 u28 28),(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4480,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,(R Z5287 u109 109),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R (R Z5869 u117 117) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7632,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4960,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1376,(R Z5496 u120 120),Z1376,Z1376⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z6845 u28 28),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,Z3372⟩,⟨⟨(R Z620 u29 29),(R (R Z5067 u20 20) u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5672 u109 109),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2501 u108 108),Z7026,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3668⟩,⟨⟨Z804,(R (R (R Z5170 u20 20) u84 84) u109 109),Z804,Z804⟩,⟨(R u99 Z1851 99),(R Z5763 u109 109),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2680,Z7260,Z2680,Z2680⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4591 u109 109),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u7 Z1135 7),(R Z5310 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,Z6726,Z2071,Z2071⟩,⟨(R u57 Z3032 57),Z7724,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4995,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5601,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u62 Z2354 62),Z6888,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3443⟩,⟨⟨Z679,(R (R Z5116 u20 20) u84 84),Z679,Z679⟩,⟨Z1744,Z5696,Z1744,Z1744⟩,⟨Z2560,Z7062,Z2560,Z2560⟩,Z3733⟩,⟨⟨(R u65 Z856 65),Z5211,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5786 u120 120),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R Z2743 u61 61),(R Z7343 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z4071⟩⟩,⟨⟨⟨Z268,(R (R Z4711 u117 117) u120 120),Z268,Z268⟩,⟨(R u71 Z1172 71),Z5448,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),Z6753,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3119 u122 122),(R Z7756 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u12 Z453 12),(R Z5017 u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u93 Z1590 93),(R Z5622 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2402,Z6909,Z2402,Z2402⟩,Z3506⟩,⟨⟨(R u7 Z714 7),(R (R Z5133 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1763,Z5718,Z1763,Z1763⟩,⟨Z2605,Z7146,Z2605,Z2605⟩,Z3783⟩,⟨⟨(R Z940 u20 20),Z5247,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1954,(R Z5812 u117 117),Z1954,Z1954⟩,⟨(R u126 Z2818 126),(R Z7450 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z4160 u20 20) u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z961,(R Z5254 u117 117),Z961,Z961⟩,⟨Z1962,(R (R Z5820 u109 109) u120 120),Z1962,Z1962⟩,⟨(R u63 Z2830 63),Z7459,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z288,(R (R Z4909 u20 20) u84 84),Z288,Z288⟩,⟨Z1197,Z5458,Z1197,Z1197⟩,⟨Z2161,Z6762,Z2161,Z2161⟩,⟨(R u62 Z3191 62),(R Z7767 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z484,Z5023,Z484,Z484⟩,⟨Z1614,(R (R Z5628 u109 109) u117 117),Z1614,Z1614⟩,⟨(R u63 Z2415 63),Z6923,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3527⟩,⟨⟨(R u7 Z723 7),(R (R Z5139 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 Z1796 99),(R Z5726 u109 109),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R Z2612 u122 122),Z7191,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3799⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4356 u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1079,(R Z5273 u117 117),Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z5845,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2900 u64 64),(R Z7568 u28 28),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4930,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5479,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2238 u108 108),(R Z6808 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u12 Z547 12),(R Z5047 u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1654 u94 94),Z5656,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2463,(R Z6995 u28 28),Z2463,Z2463⟩,Z3615⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5157 u20 20) u84 84) u109 109),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u44 Z1832 44),(R (R Z5747 u117 117) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u99 Z2659 99),Z7239,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4527,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,Z5293,Z1114,Z1114⟩,⟨Z2047,Z6497,Z2047,Z2047⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7675,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4983 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1389 u89 89),Z5588,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6857,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,Z3380⟩,⟨⟨(R u93 Z637 93),(R (R Z5090 u20 20) u84 84),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1723,Z5678,Z1723,Z1723⟩,⟨(R Z2506 u108 108),Z7041,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3677⟩,⟨⟨(R Z809 u76 76),(R (R Z5176 u20 20) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1863,(R Z5770 u117 117),Z1863,Z1863⟩,⟨Z2695,Z7267,Z2695,Z2695⟩,Z3878⟩⟩,⟨⟨⟨Z194,(R Z4621 u109 109),Z194,Z194⟩,⟨(R u7 Z1145 7),(R Z5435 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2080 u120 120),Z6737,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3058 121),(R Z7733 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z389 1),Z5003,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1520 62),(R Z5609 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2364 62),Z6893,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3454⟩,⟨⟨Z691,(R (R Z5121 u20 20) u84 84),Z691,Z691⟩,⟨Z1752,(R Z5703 u117 117),Z1752,Z1752⟩,⟨Z2585,Z7080,Z2585,Z2585⟩,Z3741⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z5220,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1931,(R (R Z5793 u109 109) u120 120),Z1931,Z1931⟩,⟨(R u62 Z2777 62),Z7418,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4181 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z968 u67 67) u84 84),Z5259,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1969,(R (R Z5825 u109 109) u120 120),Z1969,Z1969⟩,⟨Z2848,Z7467,Z2848,Z2848⟩⟩,⟨⟨Z292,(R (R Z4914 u20 20) u84 84),Z292,Z292⟩,⟨(R Z1205 u20 20),(R Z5465 u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2180,Z6773,Z2180,Z2180⟩,⟨(R u126 Z3201 126),Z7789,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z493,(R Z5030 u109 109),Z493,Z493⟩,⟨(R (R Z1631 u28 28) u64 64),Z5633,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2434,Z6940,Z2434,Z2434⟩,Z3534⟩,⟨⟨(R u71 Z739 71),(R (R Z5143 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u99 Z1803 99),(R Z5730 u109 109),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2635,Z7197,Z2635,Z2635⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4435,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,Z5278,Z1088,Z1088⟩,⟨(R u71 Z2012 71),(R Z5854 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2935 57),(R Z7591 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4934 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,(R Z5486 u109 109),Z1341,Z1341⟩,⟨(R u44 Z2248 44),Z6830,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3335⟩,⟨⟨(R u44 (R u12 Z553 12) 44),(R (R Z5060 u20 20) u84 84),(R u44 (R u12 Z553 12) 44),(R u44 (R u12 Z553 12) 44)⟩,⟨Z1659,Z5663,Z1659,Z1659⟩,⟨Z2482,Z7003,Z2482,Z2482⟩,Z3619⟩,⟨⟨(R u12 Z777 12),(R (R (R Z5162 u20 20) u84 84) u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u44 Z1836 44),Z5754,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2668,Z7246,Z2668,Z2668⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4543 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1123 u94 94),Z5298,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2055,Z6713,Z2055,Z2055⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7692 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4987 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 Z1421 90),Z5592,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2316 u61 61),Z6869,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3386⟩,⟨⟨Z654,(R (R Z5095 u20 20) u84 84),Z654,Z654⟩,⟨Z1734,Z5687,Z1734,Z1734⟩,⟨(R u57 Z2518 57),Z7047,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3694⟩,⟨⟨(R u1 Z817 1),(R (R Z5181 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,(R Z5775 u117 117),Z1879,Z1879⟩,⟨(R (R Z2715 u84 84) u120 120),Z7284,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4627 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5439 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z6743,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,(R Z7739 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),(R Z5009 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u63 Z1571 63),(R Z5613 u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u126 Z2386 126),Z6899,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3489⟩,⟨⟨(R Z702 u94 94),(R (R Z5125 u20 20) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1756,Z5710,Z1756,Z1756⟩,⟨Z2590,Z7098,Z2590,Z2590⟩,Z3762⟩,⟨⟨(R u90 Z907 90),Z5238,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1945,(R Z5798 u117 117),Z1945,Z1945⟩,⟨(R u62 Z2786 62),Z7441,(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R (R Z4131 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4223 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1049 u29 29),(R Z5264 u117 117),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1974,(R Z5830 u109 109),Z1974,Z1974⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7486,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z296,(R (R (R Z4918 u20 20) u84 84) u120 120),Z296,Z296⟩,⟨(R Z1229 u84 84),(R Z5469 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2187 u122 122),Z6785,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 Z3231 63),Z7817,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z532,(R Z5034 u109 109),Z532,Z532⟩,⟨Z1639,Z5638,Z1639,Z1639⟩,⟨(R (R Z2451 u109 109) u127 127),Z6965,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3548⟩,⟨⟨(R u71 Z746 71),(R (R Z5148 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5736,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u99 Z2645 99),Z7204,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4455 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1101,Z5283,Z1101,Z1101⟩,⟨(R u71 Z2019 71),(R Z5860 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),(R Z7596 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4956,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1373,(R Z5491 u120 120),Z1373,Z1373⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z6840 u28 28),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,Z3353⟩,⟨⟨(R u44 (R u12 Z561 12) 44),(R (R Z5064 u20 20) u84 84),(R u44 (R u12 Z561 12) 44),(R u44 (R u12 Z561 12) 44)⟩,⟨(R u65 Z1694 65),(R Z5668 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2490,Z7022,Z2490,Z2490⟩,Z3661⟩,⟨⟨Z794,(R (R (R Z5167 u20 20) u84 84) u109 109),Z794,Z794⟩,⟨(R u99 Z1847 99),Z5759,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2674,(R Z7254 u28 28),Z2674,Z2674⟩,Z3864⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4579 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1128 u94 94),Z5305,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2061,Z6720,Z2061,Z2061⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7703,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z365 71),Z4992,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5596,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2321 u61 61),Z6885,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3427⟩,⟨⟨Z675,(R (R (R Z5099 u20 20) u84 84) u120 120),Z675,Z675⟩,⟨Z1740,Z5693,Z1740,Z1740⟩,⟨(R u121 Z2547 121),Z7056,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3710⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1919 u109 109),(R Z5780 u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2735,Z7305,Z2735,Z2735⟩,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4663 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),Z5444,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z6750,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3106,(R Z7746 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z431 65),Z5014,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1582 93),Z5618,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u126 Z2393 126),Z6906,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3501⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1760,(R Z5714 u120 120),Z1760,Z1760⟩,⟨Z2598,(R Z7128 u28 28),Z2598,Z2598⟩,Z3778⟩,⟨⟨(R Z913 u84 84),(R Z5243 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1951,(R Z5804 u120 120),Z1951,Z1951⟩,⟨(R u62 Z2792 62),(R Z7445 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4149 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4240 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1072 u117 117),(R Z5269 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),(R Z5839 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2885,Z7510,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z304 7),Z4926,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5474,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u99 Z2226 99),Z6792,(R u99 Z2226 99),(R u99 Z2226 99)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5039 u120 120),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1650,(R Z5648 u117 117),Z1650,Z1650⟩,⟨(R u44 Z2455 44),Z6990,(R u44 Z2455 44),(R u44 Z2455 44)⟩,Z3610⟩,⟨⟨Z754,(R (R Z5152 u20 20) u84 84),Z754,Z754⟩,⟨Z1818,Z5741,Z1818,Z1818⟩,⟨(R u99 Z2651 99),Z7222,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4487,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1106,(R (R Z5288 u109 109) u117 117),Z1106,Z1106⟩,⟨Z2030,Z6089,Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z7641,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4979,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1377,(R Z5499 u117 117),Z1377,Z1377⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z6846 u28 28),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,Z3373⟩,⟨⟨Z621,(R (R Z5068 u20 20) u84 84),Z621,Z621⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5673,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2502 u108 108),Z7030,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3670⟩,⟨⟨(R Z805 u76 76),(R (R Z5172 u20 20) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u99 Z1854 99),(R (R Z5764 u109 109) u117 117),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2683,Z7262,Z2683,Z2683⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4595,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1137 7),Z5431,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2074,Z6731,Z2074,Z2074⟩,⟨(R u57 Z3033 57),Z7726,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4998 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5602,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u62 Z2356 62),Z6889,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3446⟩,⟨⟨Z680,(R (R Z5117 u20 20) u84 84),Z680,Z680⟩,⟨Z1746,(R Z5698 u117 117),Z1746,Z1746⟩,⟨Z2576,Z7071,Z2576,Z2576⟩,Z3735⟩,⟨⟨(R Z859 u89 89),Z5212,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1924,(R Z5789 u109 109),Z1924,Z1924⟩,⟨(R Z2744 u61 61),(R Z7353 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z4083⟩⟩,⟨⟨⟨Z269,(R (R Z4712 u117 117) u120 120),Z269,Z269⟩,⟨(R u71 Z1174 71),(R Z5450 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2131 u109 109),(R Z6754 u28 28),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7757 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z472 90),(R Z5018 u120 120),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u93 Z1591 93),Z5623,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u63 Z2404 63),Z6911,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3517⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1764,Z5719,Z1764,Z1764⟩,⟨(R Z2607 u122 122),Z7147,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3784⟩,⟨⟨(R Z942 u20 20),Z5248,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1955,(R Z5814 u120 120),Z1955,Z1955⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7451 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R Z4161 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4177 u20 20) u84 84) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5255 u120 120),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1963,(R Z5821 u109 109),Z1963,Z1963⟩,⟨(R u63 Z2833 63),Z7460,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z289,(R (R Z4910 u20 20) u84 84),Z289,Z289⟩,⟨Z1198,(R Z5460 u117 117),Z1198,Z1198⟩,⟨Z2167,Z6763,Z2167,Z2167⟩,⟨(R u62 Z3192 62),(R Z7768 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u90 Z485 90),(R Z5025 u117 117),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5629 u109 109) u120 120),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u63 Z2417 63),Z6926,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3528⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 Z1797 99),(R Z5727 u109 109),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2613,(R Z7192 u28 28),Z2613,Z2613⟩,Z3800⟩⟩,⟨⟨⟨Z35,(R Z4359 u120 120),Z35,Z35⟩,⟨Z1081,(R Z5274 u120 120),Z1081,Z1081⟩,⟨(R u7 Z1997 7),(R (R Z5847 u117 117) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2902 u64 64),(R Z7578 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4931,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z5481 u109 109),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u44 Z2243 44),Z6816,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3319⟩,⟨⟨(R u12 Z548 12),(R Z5052 u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1655 u94 94),Z5658,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2469,(R Z6996 u28 28),Z2469,Z2469⟩,Z3616⟩,⟨⟨(R u12 Z771 12),(R (R Z5158 u20 20) u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u44 Z1833 44),(R Z5748 u117 117),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2661,Z7240,Z2661,Z2661⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4528,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1115,(R Z5294 u117 117),Z1115,Z1115⟩,⟨Z2052,(R Z6557 u28 28),Z2052,Z2052⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7677,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4984,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1390 u89 89),Z5589,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6858,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,Z3382⟩,⟨⟨(R Z647 u109 109),(R (R Z5092 u20 20) u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1724,(R Z5680 u109 109),Z1724,Z1724⟩,⟨Z2507,Z7042,Z2507,Z2507⟩,Z3689⟩,⟨⟨(R Z810 u76 76),(R (R Z5178 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1870 u108 108),(R Z5771 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2700,Z7270,Z2700,Z2700⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4623 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),Z5436,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u120 120),Z6739,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3059 121),(R Z7735 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5004 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,Z5610,Z1553,Z1553⟩,⟨(R u62 Z2365 62),Z6895,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3456⟩,⟨⟨Z696,(R (R Z5122 u20 20) u84 84),Z696,Z696⟩,⟨Z1753,(R Z5705 u120 120),Z1753,Z1753⟩,⟨Z2586,Z7081,Z2586,Z2586⟩,Z3754⟩,⟨⟨(R u90 Z895 90),Z5235,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1936,(R Z5794 u109 109),Z1936,Z1936⟩,⟨(R u62 Z2780 62),Z7421,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4183 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z5260 u109 109),Z1023,Z1023⟩,⟨Z1971,(R Z5826 u109 109),Z1971,Z1971⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7480,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z293,(R (R Z4915 u20 20) u84 84),Z293,Z293⟩,⟨(R Z1207 u20 20),Z5466,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6782,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u126 Z3202 126),Z7806,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u12 Z499 12),(R Z5031 u109 109),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5634 u117 117),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6944,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3545⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u99 Z1805 99),Z5732,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2640,Z7200,Z2640,Z2640⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4439 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1093,Z5279,Z1093,Z1093⟩,⟨(R u71 Z2013 71),Z5855,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2936 57),(R Z7592 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4935,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,Z5488,Z1358,Z1358⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6834,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,Z3341⟩,⟨⟨(R u44 (R u12 Z555 12) 44),(R (R Z5061 u20 20) u84 84),(R u44 (R u12 Z555 12) 44),(R u44 (R u12 Z555 12) 44)⟩,⟨(R u1 Z1666 1),(R Z5664 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2484,Z7007,Z2484,Z2484⟩,Z3620⟩,⟨⟨Z782,(R (R Z5163 u20 20) u84 84),Z782,Z782⟩,⟨Z1837,Z5755,Z1837,Z1837⟩,⟨Z2669,Z7247,Z2669,Z2669⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4573 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5299 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2056,Z6714,Z2056,Z2056⟩,⟨(R u57 Z3020 57),(R Z7695 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4988 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1424 90),Z5593,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2318 u61 61),Z6876,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3388⟩,⟨⟨Z657,(R (R Z5096 u20 20) u84 84),Z657,Z657⟩,⟨Z1735,(R Z5689 u117 117),Z1735,Z1735⟩,⟨(R u121 Z2535 121),Z7048,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3696⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,(R Z5776 u120 120),Z1893,Z1893⟩,⟨(R Z2716 u84 84),Z7292,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4635 u109 109) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5440 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z6746,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7740 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z5010,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1574 u29 29),(R Z5614 u120 120),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 Z2388 126),Z6900,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3491⟩,⟨⟨(R Z703 u94 94),(R (R Z5127 u20 20) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1757,Z5711,Z1757,Z1757⟩,⟨Z2592,Z7112,Z2592,Z2592⟩,Z3763⟩,⟨⟨(R u90 Z908 90),Z5240,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1948,(R Z5799 u120 120),Z1948,Z1948⟩,⟨(R u62 Z2787 62),Z7442,(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R (R Z4137 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4227,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1051 93),(R Z5265 u120 120),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1975,(R (R (R Z5832 u109 109) u117 117) u120 120),Z1975,Z1975⟩,⟨(R (R Z2876 u120 120) u127 127),Z7487,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z297,(R (R Z4919 u20 20) u84 84),Z297,Z297⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5470 u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6788,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7841,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z535,Z5036,Z535,Z535⟩,⟨Z1640,(R Z5639 u117 117),Z1640,Z1640⟩,⟨(R Z2452 u127 127),Z6976,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3550⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5738,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2646,Z7206,Z2646,Z2646⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4459 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1102,(R Z5285 u109 109),Z1102,Z1102⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5864 u117 117),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z2945 57),Z7603,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4957,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1374,Z5494,Z1374,Z1374⟩,⟨(R u44 Z2253 44),(R Z6842 u28 28),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3357⟩,⟨⟨(R u44 (R u12 Z564 12) 44),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z564 12) 44)⟩,⟨(R u65 Z1695 65),(R Z5669 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2495,Z7024,Z2495,Z2495⟩,Z3663⟩,⟨⟨Z799,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z799,Z799⟩,⟨(R u99 Z1848 99),(R Z5761 u109 109),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2677,(R Z7255 u28 28),Z2677,Z2677⟩,Z3866⟩⟩,⟨⟨⟨Z180,Z4581,Z180,Z180⟩,⟨Z1129,(R (R Z5307 u117 117) u120 120),Z1129,Z1129⟩,⟨Z2067,Z6723,Z2067,Z2067⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7710,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4993,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u93 Z1487 93),Z5598,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2348,Z6886,Z2348,Z2348⟩,Z3428⟩,⟨⟨Z676,(R (R Z5100 u20 20) u84 84),Z676,Z676⟩,⟨Z1741,(R Z5694 u117 117),Z1741,Z1741⟩,⟨(R u121 Z2548 121),(R Z7058 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3712⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1920 u117 117),(R (R Z5783 u117 117) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2740 u61 61),(R Z7322 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨⟨Z247,(R Z4679 u117 117),Z247,Z247⟩,⟨(R u71 Z1169 71),Z5445,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z6751,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3115,(R Z7747 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R Z436 u89 89),Z5015,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1584,Z5619,Z1584,Z1584⟩,⟨(R u126 Z2394 126),(R Z6907 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3503⟩,⟨⟨(R u7 Z710 7),(R (R Z5131 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1761,Z5715,Z1761,Z1761⟩,⟨Z2599,Z7140,Z2599,Z2599⟩,Z3780⟩,⟨⟨Z917,(R Z5244 u120 120),Z917,Z917⟩,⟨Z1952,(R Z5808 u120 120),Z1952,Z1952⟩,⟨(R u126 Z2815 126),(R Z7447 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4151 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4244 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,Z5270,Z1076,Z1076⟩,⟨(R u7 Z1986 7),Z5841,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2888,Z7520,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z315 7),Z4927,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5475,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u99 Z2230 99),Z6794,(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R u126 Z3302 126)⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5040,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1651,(R Z5650 u120 120),Z1651,Z1651⟩,⟨Z2456,Z6991,Z2456,Z2456⟩,Z3611⟩,⟨⟨Z758,(R (R (R Z5153 u20 20) u84 84) u117 117),Z758,Z758⟩,⟨(R u44 Z1829 44),(R Z5743 u117 117),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u99 Z2655 99),Z7225,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4499 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R (R Z5289 u109 109) u120 120),Z1108,Z1108⟩,⟨Z2041,(R Z6309 u28 28),Z2041,Z2041⟩,⟨(R u121 Z2956 121),(R Z7650 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4980,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,(R Z5504 u117 117),Z1384,Z1384⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6851,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,Z3375⟩,⟨⟨(R Z625 u29 29),(R (R (R Z5069 u20 20) u84 84) u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1703 65),Z5674,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2503 u108 108),Z7035,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3671⟩,⟨⟨(R Z806 u76 76),(R (R Z5173 u20 20) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1856,(R (R Z5765 u109 109) u120 120),Z1856,Z1856⟩,⟨(R Z2689 u20 20),Z7263,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3875⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4607 u117 117),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1139 7),Z5432,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u120 120),Z6733,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3046 121),Z7730,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4999 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5604 u117 117),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u62 Z2358 62),Z6890,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3449⟩,⟨⟨Z683,(R (R Z5118 u20 20) u84 84),Z683,Z683⟩,⟨Z1749,(R Z5699 u120 120),Z1749,Z1749⟩,⟨Z2581,(R Z7072 u28 28),Z2581,Z2581⟩,Z3737⟩,⟨⟨Z864,Z5213,Z864,Z864⟩,⟨Z1925,(R Z5790 u109 109),Z1925,Z1925⟩,⟨(R Z2745 u61 61),Z7408,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4087⟩⟩,⟨⟨⟨Z270,(R Z4724 u120 120),Z270,Z270⟩,⟨(R u71 Z1175 71),Z5452,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z6755,Z2136,Z2136⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7760 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z473,Z5019,Z473,Z473⟩,⟨(R Z1604 u127 127),(R Z5625 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2407 63),Z6912,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3519⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5135 u20 20) u84 84) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 Z1792 99),(R Z5721 u117 117),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R Z2608 u122 122),Z7158,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3786⟩,⟨⟨Z943,Z5249,Z943,Z943⟩,⟨Z1956,(R Z5817 u109 109),Z1956,Z1956⟩,⟨Z2825,(R Z7452 u28 28),Z2825,Z2825⟩,(R (R Z4171 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34034 ok34034)
