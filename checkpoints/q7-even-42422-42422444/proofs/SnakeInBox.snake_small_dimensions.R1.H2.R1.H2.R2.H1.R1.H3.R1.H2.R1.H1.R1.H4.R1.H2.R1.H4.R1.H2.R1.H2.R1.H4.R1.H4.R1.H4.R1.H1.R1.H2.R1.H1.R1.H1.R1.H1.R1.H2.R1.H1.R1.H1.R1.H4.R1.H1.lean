import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s29757 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6711623691) (lf 90117) (lf 90117)) (node (lf 8633859947400709554314) (lf 9150666019036560490540) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1008921229322190992) (lf 8855401042256591503444) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958565) (lf 8191327260602071187536) (lf 958565) (lf 958565))) (node (node (lf 112711552835717) (lf 9150503880653881835548) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170915) (lf 8486511179185817124916) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930389) (lf 9150666053121420951658) (lf 136904298930389) (lf 136904298930389)) (lf 3391773)) (node (node (lf 954862087519248516) (lf 963875879145439272) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362575901) (lf 8855491097756464660534) (lf 4362575901) (lf 4362575901)) (node (lf 57731139018789) (lf 7231799293808627335180) (lf 57731139018789) (lf 57731139018789)) (lf 3424613)) (node (node (lf 123158188531868) (lf 8264961094718503436332) (lf 123158188531868) (lf 123158188531868)) (node (lf 58829979623499) (lf 117661971955796) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 8191327228716233981974) (lf 15906480301) (lf 15906480301)) (lf 864785690750451723))) (node (node (node (lf 1597579) (lf 10469310492) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 864790090541957172) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 8855491114249139077204) (lf 48933972254741) (lf 48933972254741)) (lf 16712130775)) (node (node (lf 1433735) (lf 8634085118581622439964) (lf 1433735) (lf 1433735)) (node (lf 93091568025196665124454420) (lf 7822284278442500816950) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101304989) (lf 7969660047360073564168) (lf 15101304989) (lf 15101304989)) (lf 3277107)) (node (node (lf 729109) (lf 16107044904) (lf 729109) (lf 729109)) (node (lf 35738356260897) (lf 8265060184905422045248) (lf 35738356260897) (lf 35738356260897)) (node (lf 131407277777063) (lf 6493992581253686394892) (lf 131407277777063) (lf 131407277777063)) (lf 3375473)) (node (node (lf 1351717) (lf 9150449846254446313516) (lf 1351717) (lf 1351717)) (node (lf 1495239061920104460) (lf 819290) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1080995317913796782) (lf 8560172043696106668064) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 98962757812235))) (node (node (node (lf 7231862348606289805445) (lf 7084360458003596869660) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040468655) (lf 136351522422836) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721031) (lf 8634112172065223917654) (lf 52232775721031) (lf 52232775721031)) (lf 2007277)) (node (node (lf 14027202705) (lf 918828887084204072) (lf 14027202705) (lf 14027202705)) (node (lf 1107986125593821334) (lf 8265060179407863906358) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843297) (lf 8560027915313891016712) (lf 1843297) (lf 1843297)) (lf 3293515)) (node (node (lf 10478020867438799962132) (lf 1117010363385823272) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13624713411) (lf 8634040102376557953088) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 7969669061156398088212) (lf 66528037642343) (lf 66528037642343)) (lf 3506553)) (node (node (lf 88858040197222780681601030) (lf 8486421102795223040044) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465223) (lf 131957099724906) (lf 5436465223) (lf 5436465223)) (node (lf 132507192074417) (lf 7674728330355460833316) (lf 132507192074417) (lf 132507192074417)) (lf 1053947873035026443))) (node (node (node (lf 352267) (lf 864776896402423836) (lf 352267) (lf 352267)) (node (lf 106114751766673) (lf 8855392017465150701620) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798002144061472918) (lf 1035951066443448416) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3514795)) (node (node (lf 5704491029) (lf 98962757812264) (lf 5704491029) (lf 5704491029)) (node (lf 8120606761) (lf 8855401025763917086774) (lf 8120606761) (lf 8120606761)) (node (lf 1013431976714764448) (lf 8781442887394336833544) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3408215)) (node (node (lf 2080595991) (lf 7527082324569524437036) (lf 2080595991) (lf 2080595991)) (node (lf 116561924366530) (lf 1080969471202197568) (lf 116561924366530) (lf 116561924366530)) (node (lf 61030076604459) (lf 6125039690877872898070) (lf 61030076604459) (lf 61030076604459)) (lf 3539327)) (node (node (lf 7046766631) (lf 94564711612460) (lf 7046766631) (lf 7046766631)) (node (lf 8781650092566125297862) (lf 1117004865827717196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811059) (lf 7674755355251759988778) (lf 811059) (lf 811059)) (lf 16107233392)))) (node (node (node (node (lf 548899) (lf 123152013983755) (lf 548899) (lf 548899)) (node (lf 33538124898341) (lf 7822239241346715402292) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728595) (lf 1053958868151517268) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 8560289168072744091736) (lf 2007253) (lf 2007253))) (node (node (lf 7527046280383705464964) (lf 8486457122796149047324) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 1035926877187637300) (lf 12282388627) (lf 12282388627)) (node (lf 136354006221012) (lf 1103503964429336596) (lf 136354006221012) (lf 136354006221012)) (lf 3522845)) (node (node (lf 100065692762246) (lf 1035933474257109032) (lf 100065692762246) (lf 100065692762246)) (node (lf 11658630518499183001628) (lf 116561118134336) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 13134604255219358924836) (lf 6051225687487578062860) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3359079)) (node (node (lf 2885984291) (lf 8855256905078282829868) (lf 2885984291) (lf 2885984291)) (node (lf 129206375243971) (lf 126458065109076) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584211051) (lf 7969732114849716273178) (lf 7584211051) (lf 7584211051)) (lf 94564040146951))) (node (node (node (lf 7158066364012550996100) (lf 1116978477548240924) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693907620) (lf 8633941016587685855284) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308434414017740820) (lf 117654455795798) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16577650871)) (node (node (lf 3288473613) (lf 1053928081826021404) (lf 3288473613) (lf 3288473613)) (node (lf 1098977826827436180) (lf 8633941017687197483062) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008927826794610844) (lf 7453160220494521352200) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3309887)) (node (node (lf 1269787) (lf 1008918473160097832) (lf 1269787) (lf 1269787)) (node (lf 11806208975238779502624) (lf 7896161332227578953792) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 135805726941383) (lf 7453223273088327909388) (lf 135805726941383) (lf 135805726941383)) (lf 3482023)) (node (node (lf 55528894341157) (lf 11543461932) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082829) (lf 16643981402) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 8191327234213792120864) (lf 1974385) (lf 1974385)) (lf 1053941278180196404))) (node (node (node (lf 581639) (lf 7896017197248293535772) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 8265060178308352278580) (lf 12819226791) (lf 12819226791)) (node (lf 119311441748119) (lf 1035951066443415642) (lf 119311441748119) (lf 119311441748119)) (lf 7986864223)) (node (node (lf 1812127763) (lf 1008900880973791272) (lf 1812127763) (lf 1812127763)) (node (lf 3691421737) (lf 7896161326730020814902) (lf 3691421737) (lf 3691421737)) (node (lf 53332287299617) (lf 7305658325498614562824) (lf 53332287299617) (lf 53332287299617)) (lf 3457357)) (node (node (lf 88521223397525) (lf 136347495645224) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161600707) (lf 105559827890240) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227497) (lf 7231862348601457147924) (lf 62129454227497) (lf 62129454227497)) (lf 3391869)) (node (node (lf 819750800901554310) (lf 954857685043019820) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731147) (lf 954875277900152908) (lf 7449731147) (lf 7449731147)) (node (lf 132506789224625) (lf 8191264186018032074788) (lf 132506789224625) (lf 132506789224625)) (lf 13691347020))) (node (node (node (lf 1400971) (lf 8855301932278463594524) (lf 1400971) (lf 1400971)) (node (lf 864788446912544912) (lf 963869283015376948) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882133) (lf 8634112177562782056544) (lf 66526426882133) (lf 66526426882133)) (lf 3326217)) (node (node (lf 99516339626131) (lf 1116991671687872552) (lf 99516339626131) (lf 99516339626131)) (node (lf 991297) (lf 1053942375477100598) (lf 991297) (lf 991297)) (node (lf 1859683) (lf 8781541966586139164680) (lf 1859683) (lf 1859683)) (lf 3391835)) (node (node (lf 6509830175) (lf 8264952087519248678956) (lf 6509830175) (lf 6509830175)) (node (lf 954875284410613892) (lf 8855491103254022799424) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1630361895557480490) (lf 7969714098252183502870) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 954848888546885643)) (node (node (lf 7046766629) (lf 1008900881242652716) (lf 7046766629) (lf 7046766629)) (node (lf 62128917192721) (lf 9150593979034708475980) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007267) (lf 8781623053369664536624) (lf 2007267) (lf 2007267)) (lf 16643981323)))) (node (node (node (node (lf 1204357) (lf 128649974808587) (lf 1204357) (lf 1204357)) (node (lf 33538124849165) (lf 819754094939258932) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430150867) (lf 8634085149367948017748) (lf 14430150867) (lf 14430150867)) (lf 8121147495)) (node (node (lf 385035) (lf 9150548916650155622428) (lf 385035) (lf 385035)) (node (lf 4094074931) (lf 8634112153373526245428) (lf 4094074931) (lf 4094074931)) (node (lf 50033349713947) (lf 6051162634893771505672) (lf 50033349713947) (lf 50033349713947)) (lf 3244331)) (node (node (lf 188437) (lf 13690830888) (lf 188437) (lf 188437)) (node (lf 11732417495893667069982) (lf 12885721152) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029808136231) (lf 7453178237092054122508) (lf 61029808136231) (lf 61029808136231)) (lf 3359083)) (node (node (lf 12013838499) (lf 7822284272944942678060) (lf 12013838499) (lf 12013838499)) (node (lf 1053954476615417994) (lf 14362034262) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449960527) (lf 7453223284083444187168) (lf 7449960527) (lf 7449960527)) (lf 1053936880133685292))) (node (node (node (lf 10000343173) (lf 7822194192156302082076) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 116560312827956) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 1008923970986836054) (lf 119311307415701) (lf 119311307415701)) (lf 136905775456473)) (node (node (lf 9731940489) (lf 9150620974244193681436) (lf 9731940489) (lf 9731940489)) (node (lf 4228309015) (lf 116560447045686) (lf 4228309015) (lf 4228309015)) (node (lf 6510338135) (lf 8781325793804024987656) (lf 6510338135) (lf 6510338135)) (lf 3547567)) (node (node (lf 1286173) (lf 116554273030184) (lf 1286173) (lf 1286173)) (node (lf 12953567392) (lf 8486457142587358347328) (lf 12953567392) (lf 12953567392)) (node (lf 8781695141208057757862) (lf 7453232280287582666764) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473779)) (node (node (lf 99517413499013) (lf 128654404042796) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306155323533) (lf 136354475212896) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454063665) (lf 6494001601647080685604) (lf 62129454063665) (lf 62129454063665)) (lf 1080963975187660854))) (node (node (node (lf 1630343) (lf 8486313007608072929308) (lf 1630343) (lf 1630343)) (node (lf 35737416605737) (lf 8855355988668131672116) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804250415303) (lf 126450683117658) (lf 135804250415303) (lf 135804250415303)) (lf 210014640521278)) (node (node (lf 14161191059) (lf 819754091852234792) (lf 14161191059) (lf 14161191059)) (node (lf 8120705079) (lf 8486457137089800208438) (lf 8120705079) (lf 8120705079)) (node (lf 1585320401054597152) (lf 8560036922513145774088) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3244369)) (node (node (lf 88521223348365) (lf 128649974808616) (lf 88521223348365) (lf 88521223348365)) (node (lf 8338874188302428700867) (lf 1116998268757950528) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136905372803303) (lf 8191093040436098662420) (lf 136905372803303) (lf 136905372803303)) (lf 3506557)) (node (node (lf 8486322024707295297670) (lf 9150539918246993887276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966989007) (lf 963882477154910284) (lf 14966989007) (lf 14966989007)) (node (lf 1085498367650955440) (lf 7969786164642314584102) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 1138778))) (node (node (node (lf 42334217805837) (lf 123155772080156) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080969475564863632) (lf 9150548929844295155764) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8120901719) (lf 9150666047623862812768) (lf 8120901719) (lf 8120901719)) (lf 3162383)) (node (node (lf 117108525670533) (lf 954863182198259752) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819194011) (lf 8634085132875273601078) (lf 12819194011) (lf 12819194011)) (node (lf 7181459491) (lf 8560262102494514708488) (lf 7181459491) (lf 7181459491)) (lf 3318163)) (node (node (lf 6509830161) (lf 8855247897879028072492) (lf 6509830161) (lf 6509830161)) (node (lf 118211393151171) (lf 117661435084876) (lf 118211393151171) (lf 118211393151171)) (node (lf 1071986469458690218) (lf 7969732112650693017622) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 94560953106443)) (node (node (lf 1400875) (lf 9150593961442522431532) (lf 1400875) (lf 1400875)) (node (lf 123709085573325) (lf 8634112166567665778764) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023635) (lf 8191327250706466537534) (lf 2023635) (lf 2023635)) (lf 1008922871206674443)))) (node (node (node (node (lf 1335431) (lf 1117021358502264843) (lf 1335431) (lf 1335431)) (node (lf 97318390292645) (lf 105565196386356) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 1080980466318475348) (lf 14430134419) (lf 14430134419)) (lf 974935)) (node (node (lf 1187975) (lf 1080949679992815644) (lf 1187975) (lf 1187975)) (node (lf 4094074917) (lf 9150639001836842729524) (lf 4094074917) (lf 4094074917)) (node (lf 1558295504352788506) (lf 7453115184498247565320) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3457325)) (node (node (lf 729111) (lf 15033172008) (lf 729111) (lf 729111)) (node (lf 12819292335) (lf 136352327729216) (lf 12819292335) (lf 12819292335)) (node (lf 128108608643271) (lf 6272613637970259607564) (lf 128108608643271) (lf 128108608643271)) (lf 3506539)) (node (node (lf 15235080355) (lf 864785693166534700) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 128657222615126) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192058063) (lf 8191210140623480274976) (lf 132507192058063) (lf 132507192058063)) (lf 954862082686615559))) (node (node (node (lf 11074117765) (lf 8486276978811053899804) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 12080414772) (lf 7449600047) (lf 7449600047)) (node (lf 9002984002601856041108) (lf 1035945568885309526) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1121531563521933528)) (node (node (lf 10805715081) (lf 810742494416699432) (lf 10805715081) (lf 10805715081)) (node (lf 105015642742935) (lf 136351656640566) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025162959) (lf 8560009900915381501960) (lf 123710025162959) (lf 123710025162959)) (lf 3211591)) (node (node (lf 33537051025421) (lf 1117009263874179112) (lf 33537051025421) (lf 33537051025421)) (node (lf 4765294659) (lf 963875879414054976) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 7453277316283856453644) (lf 1908841) (lf 1908841)) (lf 3408249)) (node (node (lf 810742502000967812) (lf 7896125292435443646508) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8707854109071898132620) (lf 16643981412) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792259289136) (lf 7453250307880231714852) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 105559156588555))) (node (node (node (lf 9195012228) (lf 8855256896282189807644) (lf 9195012228) (lf 9195012228)) (node (lf 91880723694654925561987088) (lf 8265096207105371308084) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076798002144061571270) (lf 1117019159478976602) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260675)) (node (node (lf 14161240211) (lf 954862082686615592) (lf 14161240211) (lf 14161240211)) (node (lf 4362510377) (lf 963870381855916086) (lf 4362510377) (lf 4362510377)) (node (lf 123709890961569) (lf 8560054936911655288840) (lf 123709890961569) (lf 123709890961569)) (lf 3424597)) (node (node (lf 990879889489084556) (lf 1117024657037197352) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042021381) (lf 8855446067257749012544) (lf 55531042021381) (lf 55531042021381)) (node (lf 16644907238) (lf 8191237155624174780436) (lf 16644907238) (lf 16644907238)) (lf 3408255)) (node (node (lf 57727112241189) (lf 8634040091381441675308) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040714443) (lf 1008918473160212556) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 8560226090190170095654) (lf 974947) (lf 974947)) (lf 1138788))) (node (node (node (lf 86321394720901) (lf 136349911810076) (lf 86321394720901) (lf 86321394720901)) (node (lf 3557187603) (lf 1053941275965472820) (lf 3557187603) (lf 3557187603)) (node (lf 8120967257) (lf 1117021358502264932) (lf 8120967257) (lf 8120967257)) (lf 3277083)) (node (node (lf 954848892909928580) (lf 1116992771199516712) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12752076954) (lf 1053942375477182518) (lf 12752076954) (lf 12752076954)) (node (lf 15772442819) (lf 6272559594774731063308) (lf 15772442819) (lf 15772442819)) (lf 3490145)) (node (node (lf 123708011454621) (lf 7527091331768779194412) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035941177349128326) (lf 126457528238156) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726093) (lf 7674728322658879438870) (lf 15906726093) (lf 15906726093)) (lf 1138728)) (node (node (lf 11611234467) (lf 1116987273641754668) (lf 11611234467) (lf 11611234467)) (node (lf 123709085556881) (lf 8265105231896812109908) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 8191327254005001420868) (lf 1728691) (lf 1728691)) (lf 1053958868151468043))))) (node (node (node (node (node (lf 286725) (lf 128649974726667) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 7084369478396991160372) (lf 1417261) (lf 1417261)) (node (lf 1080978823360118928) (lf 9150548947436481200212) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 958549) (lf 8560262142076933308496) (lf 958549) (lf 958549))) (node (node (lf 112711552966797) (lf 954848888949997596) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 8634085131775761973300) (lf 12148170899) (lf 12148170899)) (node (lf 1117015867454570708) (lf 1103466580496564236) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3440925)) (node (node (lf 1237015) (lf 105559156588584) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 9150639002936354357302) (lf 4094074925) (lf 4094074925)) (node (lf 13134604255219359170628) (lf 7453160222693544607756) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3457381)) (node (node (lf 1008911880453062800) (lf 819749696892747820) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99739700883462732043010058) (lf 14227816532) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080994218401956012) (lf 8560262110191096102934) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 11543830572))) (node (node (node (lf 1335443) (lf 1008892084880736284) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 8265006135112823734324) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308436063486623812) (lf 9150639019429028773972) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16712130743)) (node (node (lf 1695879) (lf 8855446047466539712540) (lf 1695879) (lf 1695879)) (node (lf 99517816152213) (lf 864791190053584950) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832804045) (lf 5903633718300100444168) (lf 14832804045) (lf 14832804045)) (lf 3424565)) (node (node (lf 270345) (lf 16643981352) (lf 270345) (lf 270345)) (node (lf 4362592305) (lf 918839883811356736) (lf 4362592305) (lf 4362592305)) (node (lf 135805324288199) (lf 7010501415318493364236) (lf 135805324288199) (lf 135805324288199)) (lf 3408241)) (node (node (lf 29140078370853) (lf 112161729380396) (lf 29140078370853) (lf 29140078370853)) (node (lf 1495237412451287052) (lf 15435874394) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1080995317913600174) (lf 8560181050895361425440) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 98965375451188))) (node (node (node (lf 73735) (lf 98966515908636) (lf 73735) (lf 73735)) (node (lf 11745452199) (lf 7822338320538517733428) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 8855491115348650704982) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2007261)) (node (node (lf 7674638256168252833928) (lf 954857684640038952) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107989974220062870) (lf 918834386253217846) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332690018385) (lf 6272640657369000624136) (lf 53332690018385) (lf 53332690018385)) (lf 3375437)) (node (node (lf 10478020867438799962124) (lf 6711623720) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14161584323) (lf 8855401031261475225664) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243881) (lf 7674566191972782178324) (lf 62129454243881) (lf 62129454243881)) (lf 3187075)) (node (node (lf 88859811084653856798556166) (lf 8633995055385167888428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 136355146301546) (lf 6376005711) (lf 6376005711)) (node (lf 132507057856721) (lf 8191237164420267802660) (lf 132507057856721) (lf 132507057856721)) (lf 1116998268757737479))) (node (node (node (lf 614411) (lf 8265006121918684200988) (lf 614411) (lf 614411)) (node (lf 132504104607917) (lf 9150539922645040398388) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798001593970114710) (lf 1053965465221365856) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3383707)) (node (node (lf 5704687637) (lf 1035926877187244072) (lf 5704687637) (lf 5704687637)) (node (lf 991285) (lf 9150548930943806783542) (lf 991285) (lf 991285)) (node (lf 1013431976714698912) (lf 7453367386077380771848) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3424599)) (node (node (lf 4228112411) (lf 7822230229749414133804) (lf 4228112411) (lf 4228112411)) (node (lf 954875284410613892) (lf 1116998268758032448) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1630363545429098570) (lf 6272613643467817746454) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 774704900767711243)) (node (node (lf 57727112241161) (lf 1053936877918961708) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 1008918473428697164) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 8191264189316566958122) (lf 679987) (lf 679987)) (lf 16107044875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053965467167572064) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 7896026217641687826484) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 1080980466318393428) (lf 5839167571) (lf 5839167571)) (node (lf 2007221) (lf 8781650096957661364312) (lf 2007221) (lf 2007221))) (node (node (lf 7527046286980976582794) (lf 8634031075386093895708) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466531) (lf 1053941275965554740) (lf 1466531) (lf 1466531)) (node (lf 136354476007638) (lf 999910175803162698) (lf 136354476007638) (lf 136354476007638)) (lf 3227941)) (node (node (lf 117657878806662) (lf 1053947873035026472) (lf 117657878806662) (lf 117657878806662)) (node (lf 1564735) (lf 117660629778496) (lf 1564735) (lf 1564735)) (node (lf 61029942616135) (lf 6272586616372495335436) (lf 61029942616135) (lf 61029942616135)) (lf 3424615)) (node (node (lf 3422904355) (lf 9150404810258172526636) (lf 3422904355) (lf 3422904355)) (node (lf 927853687049044106) (lf 128657088397396) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584211047) (lf 7453232287984164061210) (lf 7584211047) (lf 7584211047)) (lf 94564040146955))) (node (node (node (lf 4630585349) (lf 6641602571436743295004) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693907596) (lf 8855301945472603127860) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544308436063486509076) (lf 1053959967663145046) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2039929)) (node (node (lf 5435957261) (lf 1080949679992897564) (lf 5435957261) (lf 5435957261)) (node (lf 134152566636692) (lf 8855301946572114755638) (lf 134152566636692) (lf 134152566636692)) (node (lf 1826911) (lf 7969669054559328321544) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 10404098780955983101962) (lf 1053954470104891432) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691323553) (lf 954868680159297600) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805189808295) (lf 7969732107153134878732) (lf 135805189808295) (lf 135805189808295)) (lf 3359091)) (node (node (lf 55528894275589) (lf 123156845821996) (lf 55528894275589) (lf 55528894275589)) (node (lf 121509793849541) (lf 15033204832) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856913489) (lf 8560262115688654241824) (lf 62129856913489) (lf 62129856913489)) (lf 1080962874132037643))) (node (node (node (lf 1122439) (lf 810733700873879580) (lf 1122439) (lf 1122439)) (node (lf 16040452263) (lf 918833286741590068) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881991) (lf 1053965465221333082) (lf 122610110881991) (lf 122610110881991)) (lf 7449862207)) (node (node (lf 10134659219) (lf 1035922479140667432) (lf 10134659219) (lf 10134659219)) (node (lf 450613) (lf 954863182601158710) (lf 450613) (lf 450613)) (node (lf 1585320401457315920) (lf 7453232278088559411208) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490125)) (node (node (lf 88521223397517) (lf 1080987063388209192) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235342531) (lf 1035933474257322048) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738601) (lf 7305649324896429572116) (lf 66527500738601) (lf 66527500738601)) (lf 3416479)) (node (node (lf 1035923583015338118) (lf 8265096202707324796972) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731143) (lf 9150539935839179931724) (lf 7449731143) (lf 7449731143)) (node (lf 1085498367919587536) (lf 7969930278730879074340) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 14227767307))) (node (node (node (lf 1663115) (lf 9150449837458353291292) (lf 1663115) (lf 1663115)) (node (lf 1080969475564880044) (lf 8486466143189543338036) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5973401685) (lf 9150621011627589025888) (lf 5973401685) (lf 5973401685)) (lf 3178765)) (node (node (lf 117108525670547) (lf 864791188308672552) (lf 117108525670547) (lf 117108525670547)) (node (lf 991273) (lf 1080963973643976758) (lf 991273) (lf 991273)) (node (lf 6913040483) (lf 7674755336560062316552) (lf 6913040483) (lf 6913040483)) (lf 3440987)) (node (node (lf 4362346525) (lf 810742497637990444) (lf 4362346525) (lf 4362346525)) (node (lf 116561924366468) (lf 9150639008433912496192) (lf 116561924366468) (lf 116561924366468)) (node (lf 130307900137643) (lf 8191075027137100775446) (lf 130307900137643) (lf 130307900137643)) (lf 85768618082315)) (node (node (lf 3288670217) (lf 8486511174787770613804) (lf 3288670217) (lf 3288670217)) (node (lf 12396716465226540220432) (lf 1035940071327170636) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007251) (lf 8781650074967428808752) (lf 2007251) (lf 2007251)) (lf 16644137080)))) (node (node (node (node (lf 1335429) (lf 131948912345099) (lf 1335429) (lf 1335429)) (node (lf 11068316686594672508964) (lf 8633895980591412068404) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14295916739) (lf 9150593983432754987092) (lf 14295916739) (lf 14295916739)) (lf 8121147479)) (node (node (lf 647179) (lf 1008892084881145884) (lf 647179) (lf 647179)) (node (lf 3557187605) (lf 8855473082258443518004) (lf 3557187605) (lf 3557187605)) (node (lf 1558297154224275530) (lf 6124949611188743929864) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309867)) (node (node (lf 2214780937) (lf 14227767336) (lf 2214780937) (lf 2214780937)) (node (lf 12953575607) (lf 126456722931776) (lf 12953575607) (lf 12953575607)) (node (lf 108203214782563847118798918) (lf 7674539165976971395084) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391851)) (node (node (lf 15235063971) (lf 7896071249239915102252) (lf 15235063971) (lf 15235063971)) (node (lf 1053955576127045770) (lf 123159664394326) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449960495) (lf 7453232291282698944544) (lf 7449960495) (lf 7449960495)) (lf 864790093830291508))) (node (node (node (lf 11074084997) (lf 774704903854850076) (lf 11074084997) (lf 11074084997)) (node (lf 4228259887) (lf 117659824472116) (lf 4228259887) (lf 4228259887)) (node (lf 121510330671253) (lf 8634085150467459645526) (lf 121510330671253) (lf 121510330671253)) (lf 1121531563521933528)) (node (node (lf 10805715085) (lf 8855491083462813499420) (lf 10805715085) (lf 10805715085)) (node (lf 3691307031) (lf 12214632502) (lf 3691307031) (lf 3691307031)) (node (lf 6376087639) (lf 6125039683181291503624) (lf 6376087639) (lf 6376087639)) (lf 3178821)) (node (node (lf 18143888236557) (lf 1008922871206674472) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624206496) (lf 8634031095177303195712) (lf 106115624206496) (lf 106115624206496)) (node (lf 9076843046387410583718) (lf 7453250294686092181516) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506547)) (node (node (lf 98967590576290) (lf 131952938975276) (lf 98967590576290) (lf 98967590576290)) (node (lf 8707854109071898132676) (lf 15435874404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657386792662138960) (lf 7231871364596804927524) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 12886007872))) (node (node (node (lf 9740061023700435124228) (lf 8633886960198017777692) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62125695672361) (lf 9150503893848021368884) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415255) (lf 128649974808666) (lf 135804250415255) (lf 135804250415255)) (lf 210014103650366)) (node (node (lf 10403111059) (lf 864790088797028392) (lf 10403111059) (lf 10403111059)) (node (lf 450601) (lf 8634031089679745056822) (lf 450601) (lf 450601)) (node (lf 123710025212121) (lf 8781397851398063046664) (lf 123710025212121) (lf 123710025212121)) (lf 3342673)) (node (node (lf 121506840682645) (lf 136347495727144) (lf 121506840682645) (lf 121506840682645)) (node (lf 1613893) (lf 1008911876358930496) (lf 1613893) (lf 1613893)) (node (lf 136355549880550) (lf 7453232284685629177876) (lf 136355549880550) (lf 136355549880550)) (lf 3539325)) (node (node (lf 26940786663461) (lf 963864884297777196) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040730831) (lf 8486466156383682871372) (lf 16040730831) (lf 16040730831)) (node (lf 1085497268139327664) (lf 8560081975002093977638) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 15033171979))) (node (node (node (lf 80999653353768227677749252) (lf 10469802012) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 1008905279020679220) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 1053968763756265572) (lf 66526963769429) (lf 66526963769429)) (lf 3211535)) (node (node (lf 117110136348821) (lf 100061598367784) (lf 117110136348821) (lf 117110136348821)) (node (lf 12013887643) (lf 8855446061760190873654) (lf 12013887643) (lf 12013887643)) (node (lf 15772475619) (lf 8781650052977196253192) (lf 15772475619) (lf 15772475619)) (lf 3375457)) (node (node (lf 6510092321) (lf 9150395803058917769260) (lf 6510092321) (lf 6510092321)) (node (lf 127008023044291) (lf 13690945612) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071986469458493610) (lf 8191093041535610290198) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 98965106622504)) (node (node (lf 58827026571307) (lf 1035922479141126188) (lf 58827026571307) (lf 58827026571307)) (node (lf 132505178595533) (lf 9150621000632472748108) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023603) (lf 8781650082664010203198) (lf 2023603) (lf 2023603)) (lf 116554944118795)))) (node (node (node (node (lf 1597575) (lf 774704900767809564) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 7527136372163099492404) (lf 97318390292621) (lf 97318390292621)) (node (lf 963886882651390098) (lf 1117009263874310228) (lf 963886882651390098) (lf 963886882651390098)) (lf 974903)) (node (node (lf 1433745) (lf 1116978477548650524) (lf 1433745) (lf 1433745)) (node (lf 4094074901) (lf 9150666023434607001652) (lf 4094074901) (lf 4094074901)) (node (lf 12765570287405265141786) (lf 7674476113383164837896) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3506477)) (node (node (lf 2214764553) (lf 819240) (lf 2214764553) (lf 2214764553)) (node (lf 105565935550638) (lf 7822338327135587500096) (lf 105565935550638) (lf 105565935550638)) (node (lf 128108608643239) (lf 8191075021639542636556) (lf 128108608643239) (lf 128108608643239)) (lf 3539307)) (node (node (lf 12013887651) (lf 8486367059599694495788) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 131955757547606) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192058031) (lf 7674728328156437577760) (lf 132507192058031) (lf 132507192058031)) (lf 954862086109429812))) (node (node (node (lf 11074183301) (lf 8633850931400998748188) (lf 11074183301) (lf 11074183301)) (node (lf 11879702699) (lf 126455917625396) (lf 11879702699) (lf 11879702699)) (node (lf 9003002017000365523092) (lf 1053959967663226966) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905574121688)) (node (node (lf 11879456905) (lf 819749693805658152) (lf 11879456905) (lf 11879456905)) (node (lf 855784546461073558) (lf 7822338321638029361206) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15034212566) (lf 6125057697579801018376) (lf 15034212566) (lf 15034212566)) (lf 3227975)) (node (node (lf 33537319477269) (lf 117653784674344) (lf 33537319477269) (lf 33537319477269)) (node (lf 5033730115) (lf 8265105220901695832128) (lf 5033730115) (lf 5033730115)) (node (lf 62129454243941) (lf 8560199054298754662412) (lf 62129454243941) (lf 62129454243941)) (lf 3424633)) (node (node (lf 98967590576260) (lf 918828888023990316) (lf 98967590576260) (lf 98967590576260)) (node (lf 8707854107422429315212) (lf 128658296356966) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192107241) (lf 7453277329477995986980) (lf 132507192107241) (lf 132507192107241)) (lf 105559827677191))) (node (node (node (lf 9664798854) (lf 105563585773596) (lf 9664798854) (lf 9664798854)) (node (lf 106114751783085) (lf 954862083760619572) (lf 106114751783085) (lf 106114751783085)) (node (lf 8191327264458147414166) (lf 1080992560946430042) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3318163)) (node (node (lf 1220629) (lf 963869282075574312) (lf 1220629) (lf 1220629)) (node (lf 532533) (lf 8265105215404137693238) (lf 532533) (lf 532533)) (node (lf 123709890896033) (lf 7453277314084833198088) (lf 123709890896033) (lf 123709890896033)) (lf 3473749)) (node (node (lf 990878240020267148) (lf 6715425585324827770924) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953868503918561476612) (lf 9150593972437638709312) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 136355549880550) (lf 8781532965983954173972) (lf 136355549880550) (lf 136355549880550)) (lf 3441023)) (node (node (lf 3288670247) (lf 8855401020266358947884) (lf 3288670247) (lf 3288670247)) (node (lf 14966972615) (lf 112156897656908) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 8191327237512327004198) (lf 974931) (lf 974931)) (lf 15435874315))) (node (node (node (lf 112710479126669) (lf 918820091930968092) (lf 112710479126669) (lf 112710479126669)) (node (lf 11289650596080848748562) (lf 1080962874132348980) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 123709622509781) (lf 1117024657037197412) (lf 123709622509781) (lf 123709622509781)) (lf 3293467)) (node (node (lf 954862087519248530) (lf 12885426216) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11946770586) (lf 1080963973644058678) (lf 11946770586) (lf 11946770586)) (node (lf 15772442787) (lf 7231790286609372577804) (lf 15772442787) (lf 15772442787)) (lf 3514795)) (node (node (lf 123708011454609) (lf 7822239236948668891180) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035945575395639430) (lf 128656551526476) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726061) (lf 8781532967083465801750) (lf 15906726061) (lf 15906726061)) (lf 112159514787880)) (node (node (lf 15772000427) (lf 8855473077860397006892) (lf 15772000427) (lf 15772000427)) (node (lf 132505178579089) (lf 963886875201421396) (lf 132505178579089) (lf 132505178579089)) (node (lf 1108019663920054450) (lf 8560262135479863541828) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1117009263874179083))))) (node (node (node (node (node (lf 548869) (lf 136348502523994) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 100067638165556) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898670224) (lf 1008922871206723668) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 958517) (lf 8781623070961850581072) (lf 958517) (lf 958517))) (node (node (lf 6346382602072256233604) (lf 8265096193911231774748) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499315) (lf 8855446060660679245876) (lf 1499315) (lf 1499315)) (node (lf 123159866687700) (lf 1103469879568367636) (lf 123159866687700) (lf 123159866687700)) (lf 3473693)) (node (node (lf 5838921751) (lf 1008911876090232872) (lf 5838921751) (lf 5838921751)) (node (lf 4094074909) (lf 9150666024534118629430) (lf 4094074909) (lf 4094074909)) (node (lf 13134604255219359170596) (lf 7674521151578461880332) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3506533)) (node (node (lf 123158188531856) (lf 8486322023603420708908) (lf 123158188531856) (lf 123158188531856)) (node (lf 99740291179273090748661770) (lf 123159530176596) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 8781695096670051434518) (lf 1957999) (lf 1957999)) (lf 11543085067))) (node (node (node (lf 1597587) (lf 85768618180636) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 864790091213045812) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308436063486623764) (lf 9150666041026793046100) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16577781975)) (node (node (lf 1695919) (lf 9150593952646429409308) (lf 1695919) (lf 1695919)) (node (lf 134152566751396) (lf 8265006136212335362102) (lf 134152566751396) (lf 134152566751396)) (node (lf 14832803997) (lf 6124994647185017716744) (lf 14832803997) (lf 14832803997)) (lf 3522869)) (node (node (lf 729121) (lf 963882476215304232) (lf 729121) (lf 729121)) (node (lf 4362592289) (lf 8633995066380284166208) (lf 4362592289) (lf 4362592289)) (node (lf 131407143526599) (lf 7231862344203410636812) (lf 131407143526599) (lf 131407143526599)) (lf 3441009)) (node (node (lf 55528357437477) (lf 116559775957036) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912724082885) (lf 15704342618) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080995317645164718) (lf 8560199065293870940192) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1053941277911760948))) (node (node (node (lf 188423) (lf 7527082315773431414812) (lf 188423) (lf 188423)) (node (lf 12819226795) (lf 7896125296833490157620) (lf 12819226795) (lf 12819226795)) (node (lf 122610110882003) (lf 9150639020528540401750) (lf 122610110882003) (lf 122610110882003)) (lf 1941725)) (node (node (lf 1812111379) (lf 963864884028997672) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 8633995060882726027318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690018337) (lf 6494001586253917896712) (lf 53332690018337) (lf 53332690018337)) (lf 3391821)) (node (node (lf 10478020865789331144716) (lf 128649974726696) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15235326147) (lf 9150548936441364922432) (lf 15235326147) (lf 15235326147)) (node (lf 66527500754985) (lf 8191075026037589147668) (lf 66527500754985) (lf 66527500754985)) (lf 3219847)) (node (node (lf 127005875298467) (lf 9150503889449974857772) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 136355548954736) (lf 7449747535) (lf 7449747535)) (node (lf 132507057856689) (lf 8781532974780047196196) (lf 132507057856689) (lf 132507057856689)) (lf 1116998268757737483))) (node (node (node (lf 1155211) (lf 864776897073512476) (lf 1155211) (lf 1155211)) (node (lf 132503030833297) (lf 963869282344288308) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 1080987063388242016) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 46732801187861) (lf 1053941275965161512) (lf 46732801187861) (lf 46732801187861)) (node (lf 532521) (lf 1008906378532306998) (lf 532521) (lf 532521)) (node (lf 1013431976446263456) (lf 7674728314962298044424) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3490135)) (node (node (lf 6375596059) (lf 7896017206044386557996) (lf 6375596059) (lf 6375596059)) (node (lf 112163408068740) (lf 8634112159970596012096) (lf 112163408068740) (lf 112163408068740)) (node (lf 1630363545429098538) (lf 7305631311597431685142) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 810733698323546119)) (node (node (lf 3288670245) (lf 1080958476085837868) (lf 3288670245) (lf 3288670245)) (node (lf 62128917192783) (lf 8486511192379956658252) (lf 62128917192783) (lf 62128917192783)) (node (lf 13651122103079349665842) (lf 7969930285327948841008) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 16107266160)))) (node (node (node (node (lf 1106053) (lf 1053965465221333003) (lf 1106053) (lf 1106053)) (node (lf 33538124898317) (lf 819754094268170292) (lf 33538124898317) (lf 33538124898317)) (node (lf 6107603027) (lf 1117009263874228308) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 8781695132953935151192) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980775231620) (lf 8855392004271011168284) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466515) (lf 1080962874132430900) (lf 1466515) (lf 1466515)) (node (lf 136354476007636) (lf 1103503968992739416) (lf 136354476007636) (lf 136354476007636)) (lf 3162407)) (node (node (lf 963870385950048390) (lf 1080969471201902632) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592311) (lf 12885639232) (lf 4362592311) (lf 4362592311)) (node (lf 61029942616103) (lf 6493947545257412608012) (lf 61029942616103) (lf 61029942616103)) (lf 3457383)) (node (node (lf 11208532131) (lf 105564659515436) (lf 11208532131) (lf 11208532131)) (node (lf 8634004080183119200394) (lf 131955623329876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584210991) (lf 7453250302382673575962) (lf 7584210991) (lf 7584210991)) (lf 1008900880973791243))) (node (node (node (lf 4630618117) (lf 6715389547731715719196) (lf 4630618117) (lf 4630618117)) (node (lf 1062944631225090188) (lf 9150449850652492824628) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530389) (lf 1080981565830021206) (lf 119311307530389) (lf 119311307530389)) (lf 8121032793)) (node (node (lf 5436088337) (lf 1116978477548732444) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 9150449851752004452406) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 8191029983444245594120) (lf 53332690034775) (lf 53332690034775)) (lf 3408193)) (node (node (lf 10537361555) (lf 1117004865827602472) (lf 10537361555) (lf 10537361555)) (node (lf 106115624206496) (lf 8265096213702441074752) (lf 106115624206496) (lf 106115624206496)) (node (lf 9076870068535266394310) (lf 8191093036038052151308) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391859)) (node (node (lf 88253503491431971867082756) (lf 11543543852) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121509793849485) (lf 126458870415456) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856913457) (lf 8781650066171335786528) (lf 62129856913457) (lf 62129856913457)) (lf 1116991671687872523))) (node (node (node (lf 1237127) (lf 8264952078723155656732) (lf 1237127) (lf 1237127)) (node (lf 16040583343) (lf 8486421107193269551156) (lf 16040583343) (lf 16040583343)) (node (lf 135804653084887) (lf 1080987063388209242) (lf 135804653084887) (lf 135804653084887)) (lf 210014640652382)) (node (node (lf 10403094675) (lf 1053936877918584872) (lf 10403094675) (lf 10403094675)) (node (lf 8120623157) (lf 8265096208204882935862) (lf 8120623157) (lf 8120623157)) (node (lf 1585320401457315872) (lf 7674593206973476683784) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3539277)) (node (node (lf 86322065875085) (lf 1117015860944044072) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 1053947873035239488) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642281) (lf 7453223277486374420500) (lf 66528037642281) (lf 66528037642281)) (lf 3441021)) (node (node (lf 1035927981061849222) (lf 8634031084182186917932) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448523) (lf 963882476483821644) (lf 14027448523) (lf 14027448523)) (node (lf 1085498367919587504) (lf 8191291207615796346916) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 14228217940))) (node (node (node (lf 1155085) (lf 117658213859356) (lf 1155085) (lf 1155085)) (node (lf 1080961229026328720) (lf 8634040095779488186420) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526963769431) (lf 8855491120846208843872) (lf 66526963769431) (lf 66526963769431)) (lf 3244301)) (node (node (lf 117110136283283) (lf 12214255656) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819259563) (lf 1116992771199811638) (lf 12819259563) (lf 12819259563)) (node (lf 7181475939) (lf 8560199052099731406856) (lf 7181475939) (lf 7181475939)) (lf 3473755)) (node (node (lf 6509830173) (lf 8486313016404165951532) (lf 6509830173) (lf 6509830173)) (node (lf 12027664488512300269574) (lf 9150666030031676768320) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407411962027) (lf 8560009908611962896406) (lf 131407411962027) (lf 131407411962027)) (lf 1053928081825431563)) (node (node (lf 7046832169) (lf 8634085127377715462188) (lf 7046832169) (lf 7046832169)) (node (lf 101553901350691461298487312) (lf 1053954470105088076) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007219) (lf 8781695110963702595632) (lf 2007219) (lf 2007219)) (lf 112156897542155)))) (node (node (node (node (lf 1597573) (lf 136348770959460) (lf 1597573) (lf 1597573)) (node (lf 11068316684945203691532) (lf 8855256909476329340980) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14295916691) (lf 1035944469373681748) (lf 14295916691) (lf 14295916691)) (lf 8121147447)) (node (node (lf 81605370723245044590002182) (lf 85768618590236) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 33538661834789) (lf 9150620987438333214772) (lf 33538661834789) (lf 33538661834789)) (node (lf 1558297154224275482) (lf 6272523563778688778248) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375405)) (node (node (lf 270359) (lf 14362001448) (lf 270359) (lf 270359)) (node (lf 12953575599) (lf 128655746220096) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563847118798886) (lf 8191048000041778364428) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3441003)) (node (node (lf 11476983971) (lf 864785692495446060) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 14362116182) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 7453250305681208459296) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 12080701492))) (node (node (node (lf 13221568645) (lf 8264916049926136627228) (lf 13221568645) (lf 13221568645)) (node (lf 7449468971) (lf 12080332852) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406084) (lf 8855446079352376918102) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905708437736)) (node (node (lf 11879456909) (lf 9150638988642703196188) (lf 11879456909) (lf 11879456909)) (node (lf 7986405415) (lf 128655075131446) (lf 7986405415) (lf 7986405415)) (node (lf 6376087631) (lf 7969714090555602108424) (lf 6376087631) (lf 6376087631)) (lf 3227973)) (node (node (lf 15944730714125) (lf 1053958868151468072) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953452704) (lf 8855392024062220468288) (lf 12953452704) (lf 12953452704)) (node (lf 9076870068535266164902) (lf 7674611223571009454092) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3252619)) (node (node (lf 94569074278532) (lf 136350985551916) (lf 94569074278532) (lf 94569074278532)) (node (lf 8117504253868195217548) (lf 15704342628) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657386792662138928) (lf 8560036937906308562980) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 12885426187))) (node (node (node (lf 79174032212100) (lf 8855247889082935050268) (lf 79174032212100) (lf 79174032212100)) (node (lf 62126769446957) (lf 7896161325630509187124) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976631447) (lf 131948912345178) (lf 122609976631447) (lf 122609976631447)) (lf 3187075)) (node (node (lf 12013723795) (lf 12080021544) (lf 12013723795) (lf 12013723795)) (node (lf 8120623145) (lf 8855392018564662329398) (lf 8120623145) (lf 8120623145)) (node (lf 123710025179297) (lf 6494019600652427411464) (lf 123710025179297) (lf 123710025179297)) (lf 3375445)) (node (node (lf 720662262378037388) (lf 1117019159478976552) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042021443) (lf 8486511185782886891584) (lf 55531042021443) (lf 55531042021443)) (node (lf 136355549880550) (lf 7453250299084138692628) (lf 136355549880550) (lf 136355549880550)) (lf 3359103)) (node (node (lf 2751782949) (lf 8265105209906579554348) (lf 2751782949) (lf 2751782949)) (node (lf 13893198023) (lf 8634040108973627719756) (lf 13893198023) (lf 13893198023)) (node (lf 974965) (lf 8191210143922015158310) (lf 974965) (lf 974965)) (lf 15033524320))) (node (node (node (lf 81000833945388945089052676) (lf 128653330300956) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 98962758123572) (lf 3691421747) (lf 3691421747)) (node (lf 6510288981) (lf 1080990361923141732) (lf 6510288981) (lf 6510288981)) (lf 3244303)) (node (node (lf 117110136283269) (lf 1008906378532012072) (lf 117110136283269) (lf 117110136283269)) (node (lf 12752142506) (lf 9150593966940080570422) (lf 12752142506) (lf 12752142506)) (node (lf 15504007363) (lf 8781695088973470040072) (lf 15504007363) (lf 15504007363)) (lf 3408225)) (node (node (lf 106113677893777) (lf 7084369473998944649260) (lf 106113677893777) (lf 106113677893777)) (node (lf 127008023109831) (lf 123158993305676) (lf 127008023109831) (lf 127008023109831)) (node (lf 1062978719843958954) (lf 6494001593950499291158) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 98965375057960)) (node (node (lf 10994466657705893576714) (lf 1053936877919043628) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 132506252353743) (lf 9150639015030982262860) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859795) (lf 7969930296323065118788) (lf 1859795) (lf 1859795)) (lf 1053958868151468039)))) (node (node (node (node (lf 1204363) (lf 810733698323644444) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 7822284277342989189172) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 8634112170965712289876) (lf 1744981) (lf 1744981)) (lf 7986667575)) (node (node (lf 1695889) (lf 1008892085149630492) (lf 1695889) (lf 1695889)) (node (lf 3557072917) (lf 105565330604086) (lf 3557072917) (lf 3557072917)) (node (lf 15101305045) (lf 5534689829625983565832) (lf 15101305045) (lf 15101305045)) (lf 3522861)) (node (node (lf 270357) (lf 15435874344) (lf 270357) (lf 270357)) (node (lf 1581121) (lf 7896125303430559924288) (lf 1581121) (lf 1581121)) (node (lf 135805726957799) (lf 6125057699778824273932) (lf 135805726957799) (lf 135805726957799)) (lf 3285391)) (node (node (lf 15235113123) (lf 8633941012189639344172) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 136353804124246) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994831) (lf 7969876233336327274528) (lf 131407411994831) (lf 131407411994831)) (lf 1008905281637974068))) (node (node (node (lf 13221666949) (lf 9150359765465805717532) (lf 13221666949) (lf 13221666949)) (node (lf 11879702695) (lf 128654940913716) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834291348) (lf 1080981565830103126) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 958525)) (node (node (lf 11879587985) (lf 864785690750451752) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974220161190) (lf 7896125297933001785398) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15034212558) (lf 7453223270889304653832) (lf 15034212558) (lf 15034212558)) (lf 3293511)) (node (node (lf 33537050976269) (lf 1008923970718318632) (lf 33537050976269) (lf 33537050976269)) (node (lf 5033746499) (lf 963875880085143616) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 8781559983183671934988) (lf 66527500755045) (lf 66527500755045)) (lf 3449251)) (node (node (lf 1368103) (lf 8265060173910305767468) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898083468) (lf 131956831289446) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192107217) (lf 8560081973902582349860) (lf 132507192107217) (lf 132507192107217)) (lf 105562176782400))) (node (node (node (lf 106507) (lf 7822284264148849655836) (lf 106507) (lf 106507)) (node (lf 132503030849709) (lf 8486457135990288580660) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061571222) (lf 1117021358502264922) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3416479)) (node (node (lf 46732801122323) (lf 98962086723624) (lf 46732801122323) (lf 46732801122323)) (node (lf 8120705077) (lf 963870382527004726) (lf 8120705077) (lf 8120705077)) (node (lf 123709622460577) (lf 7969786148149640167432) (lf 123709622460577) (lf 123709622460577)) (lf 3490133)) (node (node (lf 990879889489035404) (lf 7084360466799689891884) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111747289283) (lf 1035933474257403968) (lf 117111747289283) (lf 117111747289283)) (node (lf 16644964585) (lf 8191291198819703324692) (lf 16644964585) (lf 16644964585)) (lf 3473791)) (node (node (lf 26940786663433) (lf 9150548925446248644652) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714439) (lf 1035940071327088716) (lf 16040714439) (lf 16040714439)) (node (lf 974899) (lf 8560262118987189125158) (lf 974899) (lf 974899)) (lf 15704342539))) (node (node (node (lf 112711552868493) (lf 8486421093999130017820) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282405043) (lf 1116991671688183860) (lf 12282405043) (lf 12282405043)) (node (lf 136903762043093) (lf 9150639029324633423974) (lf 136903762043093) (lf 136903762043093)) (lf 3326235)) (node (node (lf 954862087049461892) (lf 918839882200645672) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575925) (lf 1116992771199893558) (lf 4362575925) (lf 4362575925)) (node (lf 1053968771877191842) (lf 7453151215494289850380) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3375461)) (node (node (lf 105563922071696) (lf 7896026213243641315372) (lf 105563922071696) (lf 105563922071696)) (node (lf 1035945575865442438) (lf 131955086458956) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175177933) (lf 7674755344256643710998) (lf 16175177933) (lf 16175177933)) (lf 6711214091)) (node (node (lf 11745452195) (lf 9150620983040286703660) (lf 11745452195) (lf 11745452195)) (node (lf 132506252353681) (lf 8486466160781729382484) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007157) (lf 8781695121958818873412) (lf 2007157) (lf 2007157)) (lf 1053959969609433174))))) (node (node (node (node (node (lf 548875) (lf 136347495645195) (lf 548875) (lf 548875)) (node (lf 33538393350187) (lf 7527091336166825705524) (lf 33538393350187) (lf 33538393350187)) (node (lf 1080987069898653840) (lf 116554944168020) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2040053) (lf 8781695128555888640080) (lf 2040053) (lf 2040053))) (node (node (lf 7526974222789667537028) (lf 954848889621086236) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388643) (lf 9150593965840568942644) (lf 12282388643) (lf 12282388643)) (node (lf 1117015867454570708) (lf 1103496267847827476) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3490077)) (node (node (lf 118209782145171) (lf 105559827677224) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094009373) (lf 112163071557696) (lf 4094009373) (lf 4094009373)) (node (lf 13134604253569890156580) (lf 5903651734897633214476) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3539301)) (node (node (lf 2617548835) (lf 8633895976193365557292) (lf 2617548835) (lf 2617548835)) (node (lf 113813212455107) (lf 14227898452) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856929895) (lf 7453223280784909303834) (lf 62129856929895) (lf 62129856929895)) (lf 954857684640038923))) (node (node (node (lf 1597603) (lf 1053928081825529884) (lf 1597603) (lf 1597603)) (node (lf 130303739076749) (lf 8486367063997741006900) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974708232082422267924) (lf 1008923970718351446) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16577781943)) (node (node (lf 927837190414745734) (lf 1035913683048103964) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 134152566751380) (lf 864791190724673590) (lf 134152566751380) (lf 134152566751380)) (node (lf 14832738461) (lf 6272568599774962565128) (lf 14832738461) (lf 14832738461)) (lf 3309885)) (node (node (lf 729097) (lf 112156226453544) (lf 729097) (lf 729097)) (node (lf 4362575921) (lf 9150503900445091135552) (lf 4362575921) (lf 4362575921)) (node (lf 127008828350631) (lf 7305649320498383061004) (lf 127008828350631) (lf 127008828350631)) (lf 3457393)) (node (node (lf 55528894308389) (lf 117659287601196) (lf 55528894308389) (lf 55528894308389)) (node (lf 121510062301387) (lf 16107044954) (lf 121510062301387) (lf 121510062301387)) (node (lf 1076488969238724782) (lf 8191291205416773091360) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1053941275965161483))) (node (node (node (lf 319495) (lf 7822230220953321111580) (lf 319495) (lf 319495)) (node (lf 16040452267) (lf 918833286070501428) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748167) (lf 9150666042126304673878) (lf 119311441748167) (lf 119311441748167)) (lf 16376496348)) (node (node (lf 3422724115) (lf 94564040146984) (lf 3422724115) (lf 3422724115)) (node (lf 4362526773) (lf 9150503894947532996662) (lf 4362526773) (lf 4362526773)) (node (lf 53332689952801) (lf 7231871349203642138632) (lf 53332689952801) (lf 53332689952801)) (lf 3440973)) (node (node (lf 10478020867438799912972) (lf 131948912263208) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13624729795) (lf 1008911876090445888) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642341) (lf 6493992585651732906004) (lf 66528037642341) (lf 66528037642341)) (lf 3375485)) (node (node (lf 127005875364007) (lf 7896161321232462676012) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 954875277229064268) (lf 5302214727) (lf 5302214727)) (node (lf 132507057660081) (lf 7969903257133114802212) (lf 132507057660081) (lf 132507057660081)) (lf 13690830859))) (node (node (node (lf 1269899) (lf 8633941003393546321948) (lf 1269899) (lf 1269899)) (node (lf 132504104607889) (lf 8265105214304626065460) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287348821) (lf 1117015860944076896) (lf 53332287348821) (lf 53332287348821)) (lf 3227913)) (node (node (lf 46732801122309) (lf 1080962874132037672) (lf 46732801122309) (lf 46732801122309)) (node (lf 8120705065) (lf 100062269751350) (lf 8120705065) (lf 8120705065)) (node (lf 1013430876934635680) (lf 7969876220142187741192) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3359067)) (node (node (lf 1318945) (lf 810742496966901804) (lf 1318945) (lf 1318945)) (node (lf 116561454579844) (lf 9150620994035402981440) (lf 116561454579844) (lf 116561454579844)) (node (lf 1630363545428901930) (lf 7453205264187376533526) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 819740897712504843)) (node (node (lf 2751766537) (lf 1116987273641672748) (lf 2751766537) (lf 2751766537)) (node (lf 62128917192781) (lf 8634085144969901506636) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023669) (lf 8560262124484747264048) (lf 2023669) (lf 2023669)) (lf 16644104312)))) (node (node (node (node (lf 1138821) (lf 1117015860944044043) (lf 1138821) (lf 1138821)) (node (lf 33538393350181) (lf 8264961099116549947444) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107619411) (lf 1008922871475208276) (lf 6107619411) (lf 6107619411)) (lf 991351)) (node (node (lf 139275) (lf 9150539909450900865052) (lf 139275) (lf 139275)) (node (lf 1482805) (lf 1116991671688265780) (lf 1482805) (lf 1482805)) (node (lf 52232909905995) (lf 1103512765488545886) (lf 52232909905995) (lf 52232909905995)) (lf 3309863)) (node (node (lf 117659959222406) (lf 1116998268757737512) (lf 117659959222406) (lf 117659959222406)) (node (lf 4362592287) (lf 123158187999296) (lf 4362592287) (lf 4362592287)) (node (lf 57731273252903) (lf 7231817308207136849932) (lf 57731273252903) (lf 57731273252903)) (lf 3228009)) (node (node (lf 11476967587) (lf 7527136367765052981292) (lf 11476967587) (lf 11476967587)) (node (lf 1053955576194228362) (lf 136353669906516) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7449960551) (lf 8191327230915257237530) (lf 7449960551) (lf 7449960551)) (lf 94564711235595))) (node (node (node (lf 9463472261) (lf 94568469331996) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693858444) (lf 112162266251316) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510599237781) (lf 1117010363385856086) (lf 121510599237781) (lf 121510599237781)) (lf 13872496543863466164312)) (node (node (lf 5436219409) (lf 8634112140179386712092) (lf 5436219409) (lf 5436219409)) (node (lf 4228309031) (lf 112162400469046) (lf 4228309031) (lf 4228309031)) (node (lf 6510338139) (lf 8559964864919107715080) (lf 6510338139) (lf 6510338139)) (lf 3522881)) (node (node (lf 85772310036618) (lf 963886874261880872) (lf 85772310036618) (lf 85772310036618)) (node (lf 12953567408) (lf 954868680830386240) (lf 12953567408) (lf 12953567408)) (node (lf 9076870068535266394278) (lf 8781388846397831544844) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424627)) (node (node (lf 99517413499043) (lf 126455380754476) (lf 99517413499043) (lf 99517413499043)) (node (lf 130306155323589) (lf 128657893703776) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856716849) (lf 8781695102167609573408) (lf 62129856716849) (lf 62129856716849)) (lf 12214919222))) (node (node (node (lf 1368199) (lf 810733701544968220) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 8633995059783214399540) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 1117015860944044122) (lf 122610110881943) (lf 122610110881943)) (lf 210014640652350)) (node (node (lf 12013707411) (lf 1116987273641295912) (lf 12013707411) (lf 12013707411)) (node (lf 532535) (lf 954863183272247350) (lf 532535) (lf 532535)) (node (lf 1585320401457250336) (lf 7969741112153366380552) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178833)) (node (node (lf 121506572230805) (lf 126450683117608) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235375299) (lf 1080969471202115648) (lf 15235375299) (lf 15235375299)) (node (lf 13282196226605860044840) (lf 7674584206371291693076) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3473789)) (node (node (lf 1035927981531652230) (lf 8855392013067104190508) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448519) (lf 8265105227498765598796) (lf 14027448519) (lf 14027448519)) (node (lf 1085498367919390896) (lf 8560054953404329705510) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 14362001419))) (node (node (node (lf 42333143932933) (lf 10469720092) (lf 42333143932933) (lf 42333143932933)) (node (lf 1080969475564880016) (lf 8855401024664405458996) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 6510288983) (lf 9150639026026098540640) (lf 6510288983) (lf 6510288983)) (lf 3293453)) (node (node (lf 99516339626117) (lf 918834384642424872) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819259547) (lf 1008906378800791606) (lf 12819259547) (lf 12819259547)) (node (lf 7181492323) (lf 8191327221019652587528) (lf 7181492323) (lf 7181492323)) (lf 3490139)) (node (node (lf 53330676293661) (lf 8633886968994110799916) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736546106338197510) (lf 116561923440716) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1071986469458690250) (lf 8781370837496880168982) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 1116978477548142603)) (node (node (lf 7046766601) (lf 8855446056262632734764) (lf 7046766601) (lf 7046766601)) (node (lf 12396716473473078771728) (lf 1117004865827799116) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023651) (lf 8191246185913173721150) (lf 2023651) (lf 2023651)) (lf 116554273030155)))) (node (node (node (node (lf 1204359) (lf 1117021359509012586) (lf 1204359) (lf 1204359)) (node (lf 11068316686594672459788) (lf 9150404814656219037748) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14430134467) (lf 1053958868151599188) (lf 14430134467) (lf 14430134467)) (lf 974951)) (node (node (lf 1187979) (lf 1053928081825939484) (lf 1187979) (lf 1187979)) (node (lf 33538661834773) (lf 8855491096656953032756) (lf 33538661834773) (lf 33538661834773)) (node (lf 1558297154224209946) (lf 7231754255613330292744) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3391789)) (node (node (lf 188425) (lf 737320) (lf 188425) (lf 188425)) (node (lf 106115691372719) (lf 131954281152576) (lf 106115691372719) (lf 106115691372719)) (node (lf 131407277777123) (lf 8781343810401557757964) (lf 131407277777123) (lf 131407277777123)) (lf 3457387)) (node (node (lf 12013854883) (lf 8265006130714777223212) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 126458199326806) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090855) (lf 8560081971703559094304) (lf 132507192090855) (lf 132507192090855)) (lf 12080021515))) (node (node (node (lf 10000375941) (lf 774704904525938716) (lf 10000375941) (lf 10000375941)) (node (lf 4228243495) (lf 123157382692916) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406036) (lf 9150593984532266614870) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 136905708437720)) (node (node (lf 14026940557) (lf 9150666010240467468316) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841239) (lf 131953610063926) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376087583) (lf 8191075019440519381000) (lf 6376087583) (lf 6376087583)) (lf 3162439)) (node (node (lf 33537051025429) (lf 1080980466318344232) (lf 33537051025429) (lf 33537051025429)) (node (lf 1597507) (lf 9150539929242110165056) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 8191120057635816423436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375481)) (node (node (lf 98967120789636) (lf 7822338316140471222316) (lf 98967120789636) (lf 98967120789636)) (node (lf 8707800064226900869260) (lf 16107044964) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792661942320) (lf 7231889378995314442276) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 105559156588551))) (node (node (node (lf 79174032212100) (lf 9150395794262824747036) (lf 79174032212100) (lf 79174032212100)) (node (lf 62126769446953) (lf 954862083089530932) (lf 62126769446953) (lf 62126769446953)) (node (lf 118211661586583) (lf 136347495727194) (lf 118211661586583) (lf 118211661586583)) (lf 3195139)) (node (node (lf 14161207443) (lf 918833285130780712) (lf 14161207443) (lf 14161207443)) (node (lf 991287) (lf 9150539923744552026166) (lf 991287) (lf 991287)) (node (lf 123709890961617) (lf 7453250292487068925960) (lf 123709890961617) (lf 123709890961617)) (lf 3391829)) (node (node (lf 990879889489084564) (lf 1117021358502264872) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042086981) (lf 8634085138372831739968) (lf 55531042086981) (lf 55531042086981)) (node (lf 16108036326) (lf 7231979442191768993812) (lf 16108036326) (lf 16108036326)) (lf 3383707)) (node (node (lf 22542605918217) (lf 8486466138791496826924) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972619) (lf 9150548943038434689100) (lf 14966972619) (lf 14966972619)) (node (lf 958547) (lf 8560199068592405823526) (lf 958547) (lf 958547)) (lf 819211))) (node (node (node (lf 81000834017446539126980612) (lf 131951865233436) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557187619) (lf 1035926877187555380) (lf 3557187619) (lf 3557187619)) (node (lf 8120901717) (lf 1117019159478976612) (lf 8120901717) (lf 8120901717)) (lf 3260687)) (node (node (lf 810733704834072708) (lf 1053942375476805672) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12752142490) (lf 1035927976699265078) (lf 12752142490) (lf 12752142490)) (node (lf 15504007331) (lf 5682263784414951669772) (lf 15504007331) (lf 15504007331)) (lf 3440993)) (node (node (lf 123705863938193) (lf 100067101294636) (lf 123705863938193) (lf 123705863938193)) (node (lf 963883583311200390) (lf 13691027532) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177963) (lf 7453367393773962166294) (lf 16175177963) (lf 16175177963)) (lf 1105960)) (node (node (lf 11745468587) (lf 1080958476085919788) (lf 11745468587) (lf 11745468587)) (node (lf 132506252353741) (lf 963886874530332756) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859763) (lf 8191291225207982391364) (lf 1859763) (lf 1859763)) (lf 1053958870097805396)))) (node (node (node (node (lf 1335435) (lf 864776894657396764) (lf 1335435) (lf 1335435)) (node (lf 130303739125925) (lf 7896071253637961613364) (lf 130303739125925) (lf 130303739125925)) (node (lf 46734814781461) (lf 9150621005030519259220) (lf 46734814781461) (lf 46734814781461)) (lf 16712130791)) (node (node (lf 1695883) (lf 8486511165991677591580) (lf 1695883) (lf 1695883)) (node (lf 33538661720085) (lf 7527136373262611120182) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101305037) (lf 5903624711100845686792) (lf 15101305037) (lf 15101305037)) (lf 3178801)) (node (node (lf 172041) (lf 15704342568) (lf 172041) (lf 172041)) (node (lf 4362592317) (lf 918839883140268096) (lf 4362592317) (lf 4362592317)) (node (lf 131407277777095) (lf 6272631652368769122316) (lf 131407277777095) (lf 131407277777095)) (lf 3309935)) (node (node (lf 8338730055520019054755) (lf 8855301941074556616748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495239061920104516) (lf 15033172058) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1080995317913796814) (lf 8191237162221244547104) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1008905279020367883))) (node (node (node (lf 13221798021) (lf 6715425576528734748700) (lf 13221798021) (lf 13221798021)) (node (lf 12819243183) (lf 131953475846196) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 1117010363385938006) (lf 1761367) (lf 1761367)) (lf 25502318652)) (node (node (lf 14027071633) (lf 11543085096) (lf 14027071633) (lf 14027071633)) (node (lf 1107989974220161174) (lf 918834385582129206) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14967029966) (lf 8191093033839028895752) (lf 14967029966) (lf 14967029966)) (lf 3195211)) (node (node (lf 10477894764999764770828) (lf 1053959967663112232) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13356277955) (lf 8486466149786613104704) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498665) (lf 5903633724897170210836) (lf 57731273498665) (lf 57731273498665)) (lf 3473785)) (node (node (lf 56628540153895) (lf 918828888695078956) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465227) (lf 136354877866086) (lf 5436465227) (lf 5436465227)) (node (lf 132507192107185) (lf 7305793448880598712356) (lf 132507192107185) (lf 132507192107185)) (lf 105559827677195))) (node (node (node (lf 221195) (lf 7896071240443822080028) (lf 221195) (lf 221195)) (node (lf 132504104607919) (lf 8634031088580233429044) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076770979996205891734) (lf 1117024657037197402) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3482023)) (node (node (lf 3557007381) (lf 1008905279020367912) (lf 3557007381) (lf 3557007381)) (node (lf 434217) (lf 8634040096878999814198) (lf 434217) (lf 434217)) (node (lf 1013431976714764496) (lf 8560081958509419560968) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3359063)) (node (node (lf 2214846487) (lf 98967589650476) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289221) (lf 1053947873035321408) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076801099) (lf 8781650059574266019860) (lf 61030076801099) (lf 61030076801099)) (lf 3506559)) (node (node (lf 2751782921) (lf 1008900880974168108) (lf 2751782921) (lf 2751782921)) (node (lf 16040845519) (lf 1053954470105006156) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 8781695105466144456742) (lf 811091) (lf 811091)) (lf 15704612970))) (node (node (node (lf 112710479093893) (lf 8633995046589074866204) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482931) (lf 1008905279289163828) (lf 1482931) (lf 1482931)) (node (lf 136904298930391) (lf 9150666050922397696102) (lf 136904298930391) (lf 136904298930391)) (lf 3375389)) (node (node (lf 7822230220957683957892) (lf 954868679756480552) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575917) (lf 8634112154473037873206) (lf 4362575917) (lf 4362575917)) (node (lf 57731139264581) (lf 8191020978444014092300) (lf 57731139264581) (lf 57731139264581)) (lf 3391845)) (node (node (lf 123156108116112) (lf 819749696221659180) (lf 123156108116112) (lf 123156108116112)) (node (lf 1663051) (lf 136353133035596) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 8191264178321450680342) (lf 16175177901) (lf 16175177901)) (lf 810742499986800684)) (node (node (lf 15771984035) (lf 9150638997438796218412) (lf 15771984035) (lf 15771984035)) (node (lf 1080987069898670284) (lf 8634040113371674230868) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 991349) (lf 8191327257303536304202) (lf 991349) (lf 991349)) (lf 123151745499147))))))
set_option maxRecDepth 524288 in
private def p29757 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x109a215c603085510a63018428884b180c21244238c06108a385c2ff1c1d142630085088a07180428145058c021412373c73d0dcd1c0639e870a8dc71cf437146fb8e7a1c02362c74b0d891a5e3a586968d031d2c34046b18e6a1c3a345c7350d151abe35886ae8d4b1ac4352469d8d621a72344c6b10d111be637d86f88ddf1bec37746e58df61b9236ec6fb0db91b2e37d86ca8d0f1bec343470d8e521c5a384c7290e191b2639486c88e071ca438146598eae1962378c7570e211b4e3ab87088d571aac36943098de20c2238ec6f10e3d09ee38e827a8caf1d1432b463f8ea618fa395c7510c7d1a9e3a7863e8bcb1ccc2f246a18e62179232cc72b0bc90c26353830884f71a8413d400b8cb2002a32bc65700153a260278ec89c7f129474441998c420662203c069080d10de3038e3e871701ac1c5408d80ca0232044c06501110aa630582a88393013c0e4438d80d60e321c8c06b0721074602781d0839b013c0e641cb809e072a0e7c04f039d0806034820086f3182421b410f80a20de202dc04d021d012e025805a810f0194043408580ca0212045c06501150436026810c82170134085443d8c1210f221cc609087110d630484348877182421d42a78c160a9a155c60b055518d630386348c73181c31c4e1580ce3852097c067025d0dee028837a86fb01441be437780a20dda319c61f0c65396e3058e5a9c9f0d1c7274ee7849a0f4a772c4f900511a6639486988213013408440b9806602e226ac4d502fd3b8e0ed81df19b53b8625889d280af00cc02b4edf92ce279c16e89949dbb06340da4edb8c36389a33bc2470b4d12462488e26812b19dc04a4ed981820f3c0534ed7881e38aa32dc0c107a2029a03bc65b00ed199635b86648d7f1d1435f4ed580d208ec053438f80d60e3a132c265014d3b4e05e817e872701ac1c94743809e08f405346cf8abe389a338c0950ce21d0c36783ea9da30fec053472d8e961cb42f246b5898e0fba227c5c904d90c46026844f0215058e0b1805f06211aa639a86b486230c4409586a90de219ea32dc65b012919ce33980949d9f09042e54ea5881e12b424a4693809e3a920fac06103e91a361728b148cdf1a4c378866e8443019405a82210d193b3606f80e311153b2e0b383309d9308f40e44e4d809a3932330c6610db93a9611e8ea49d8f1d64374c74b0dd11cee39e873a9d8b1b9437d875e8daf1d2c36b4ec38c3212c43284ec184760cba75fc02f01620152754c0b31d511d563ab87551d390166019805887a70f4c0534ebd87be12f275dc03100b1199e39a86669d730d041de4eb78596261a713c5e50c7e389c3954eb593f61942759c5ff1d633a744fdc63f1c4e1d52331c6fd0cc61d54328474d9c2e1bf235dce550a091a3e3a6863e8d1b00e4042466b82f20cd232dc6710e8619aa32ac58913f50016346868f0caa196c33286bd000a014a33ac09506de19d439a86ba9d5f1a3c37886bc9d5b00c405c4eab879a029a002c00506dd3aa603281511d5119e638e86788d6f1d0c35b4e4d81960422389c06b1c991a7e3ac81bb8e961c4a0d9c1b3002606ea12cc259012a1a7c3a186709d5300dc0424ea7809e0924752c18d0391016602580589d47013c124818d03951c9e3ae85b50cbf197c3934e198c1e193c31bce190c5d0666304847d0c6d065e0cb81990bf5198633087409d4318243234e9f82da133274ec60f0ca1394e31785ff0cba1ce23a4c60b0e911d1e3a3863e8e9309f415344cf8c7e133c72987489d37188c3974e9982e63a5e2668e958dea197632e87490c7d3a4e74284cc8c67181c3194e919ca200a2747c17308de1332746c03903693a26303841108fa3a22745c61b0ca13a2607984369d0f132c742c6d71ca71d2c37a46a38c7e394c351472f8c0e18da373c72f0bc91a0e34186d98e7a1b6233fc6e70eae19fa741c6070aa2187c31a4e818daa39fe3ab86e69cfb1b9c3ab87368c6715443194e7b82f2139a73cc5e50dd61cf43974e778daa1b7e3ab86de9ceb0bdc17c828b040139ce39e86a29ce3099c12f80a69cdf008c01284fc9cdb18742378e6b820a110a734c5e91c59101e121820087ff0ffc04e840686c700440128362832306440c782fa9ccf0bdc17d8069031e09141004e65893a05fa731c49f02fd11861a384609cc301ac1ea834707250a9630582a49cbf03dc01181b69cbb02740bf4e5b84fe0a9272cc09f014600a272bc6010a12395631f87011ca71cf43a64e518322064c2fd4e4f80a20f541bb4e4d87ae0e4a725c621097539262e585d30482391e1ef80a69c8b034420d4e43893e0ee2720c5ef0bea117271fc61f0c710fb61df83ec9c7b12bc26740b98172015602580549c77032c07c4e39893e0ef271bc5810c8d18ee303863a9c6b0f442024e338aba155c30f863680af012c05d805688c301ac1ea838a88b711842f8845a89b7136c3234e3188ba116c3128e309c5f01ac1a08e2e9c630f3c028833f06f138be1d283cd071538b625386469c570e042498e298c7e1b9c713c7570e8d389639c86ff8e961bfa711c2131c4318fc34c87290e9d387e2f585811c3b127c3234e1b8702126270cc7371c2f1d5c3aa4e1581b204ba6f9cb3505fe273a6f7c413082a00a26eacdf31bde14446ea4e13895a103c2494e11961611b45874e0f84aa084a317c5ff0c5d) (q (ReplayFast.packedGroup 6 0x1674279852c8b2b065c0e44385870a165438e86c0a08b02147168088a08702cc0a58084a083105c81fc34f0bf540f60678013050203da474c2e505b623a281dc60b1c6d40e60bd83f909c540de7848e38a06b0fe40bb9020a0671a9c3868562a0631c34376502fa05e037c0718886a05f213c0708a5aa05b0134085801d014d40ae24a867f028540a6308862ea04f1044812c6290bf5408e2768502a04312842714f99895e3e642ef85db0ac61a7c3264f99895e3e6480b501f8c1e18ba20fc5df083e070280ec64502b2055c01b8088a0371b2c38250198c5211627b9c58909da3dcc2b15017895e124a80ac581010608aa731c06b00d2398a809c32f049e16d2808c6fb0e49403e36a86df088535e6256900a9a0b036c21246a1837e1a82680cd791a0a0e5c6804d7987320e6c6bc500d8c3e18d2805c1051ad6048c656500984da0cd2803cf6b1fd9401623f8f68a0070d5c281500186ae3ffe2f28ffd8dba108a7fdc6dd0bc93fe625383b89fef16143274fe580ca01a41318fe49fdf01940338fee9feb036c0ad4ff3893a11ec7a841458c7e1a240a24ff189da14127f7c4a102f205627f6c4751fd710342124ef7881611ac212415580ca007400780671dee05527f4c4ab09293f9e28b85fa9fcb15fc1154fe3834a3e327f0c9fb0c9d3f7e353865f0b6d3f762068fdb895e38aa7ecc40507713f5e25784949fab007408446618cc210927e9c6e70eb53f462068fcf9e761a3a7e6cf6b08453f2e121819503953f2611e8fbe9f8f163c32e87591f75066e0cd819d0bf53f162fd819d05f53f0e709846d095a3f0637486f509993efe0c681ca9b3b367426184c91b3d36766fc84c71b393ef605a821b01113eee30b864e9f7315dc2b74fb7804a3e946f780f899bf3edc66f81df1ba53ede0f681db03d633423aac7550e6d3ed627681c09f673ea4053806705f53ec62da865f0e7d3ebe36c87149f5b3b1c24a4fab807603f2064c161019204aa7d4c069048a029a658c5790ae132a6658856119513e9e01f802883eb062410581f49f4b13d431385fa9f4701f4115436f8796142c1b74fa181a60432225c44b1f3f0f6c1be4f9d8aca3e6e18581f105e93e66377875f0dda1c342c4856304e317643264225844a02d4044426b84e2026c1354f978662054c3234f9586260a1417a44b5896a16443264f93894e020c0ae4f8f9f1e0cd27c8ce170c993b2e1858eca9f1f196c2734f139f0e119c2588f8b06161b5c7894f8d89d614127c5c40b08ce1092369c4eb0b16141428a86d30df93e1e2058f869d27102c23384b11d2610927c4c46709623b0c26686f90ebd3e1e2338ec3084a1b643ad4f858a9618ba7c1c49d0c8d040624e843481f7040400880fa9f0316243274f7f86163b0a7bec0cd025d3dee3868f469ef3091418d4f778aee191a7bac5f10e5d3dce2818f718df61c521b5c1a105490d861b0801506d516e6353865f0b713dbe38d869d0e153db605b80889ed71b743954f698c421cba7b3c6c907413d9613f82fa9ec71b5c37f85030bbe108a24dc4b309353cc60418f309ec309fc1534f5f8b0a19322b3c7470de2159a7aec62908c53d6e31482be9eb3104421c4f579c4208527aac6a71ea71c342b44f5188220de27a7c6f10d293d3630586469e9707ec17d4f4988ca137a7a3c5890acd3d160bc83309e8712bc24b4f419e163cfe2068f3d8dd63cee36c84249e730d4c2814f3781e210ea79ac6f10e8d3cce23984250846036c1a98f3182ba0ef40b383e309a1099612e826482ef05dc0534f2f81e60aa2796c0e502893cae34e82149e53098c19a4f2783f615c2792c1fb05e93c8e13f82f49e43098c2e74f1f831e080278bc06300ba3c5a78ec06300c23c3a78dc0f305553c6639d87149e2f0f9c1d04f1582de050a789c6f51d961332788c3d107fa029a787c4ed0ad13c362bd86469e17103424c468580be018c02e813f07421b243424f0980ca02cc05346a18a2a1c243504e39871e0e4c1a08e388ccb0dbc33280429e0f13cc2b74f0589420572781c58107750da601f81b50366009c07983688cdf027404d866f09e6168a780c5ab0a16165277fc1b3036a0a041534ee584da0294201452989f63b92292c5250a5217ea750c4a31d413bf6252864686970d2c1a485fa9df70ba458a4ef9893e0eca77bc0fd094a056277ac41108693bce37584929de309f415246a38d460a82777c5790ae9090612082689ddb09042e0826c9dd701340534ee98b8e191a76cc4a30c8d3b2618d828505f5196e11f865a9ccb16942d18e6389e615d272fc33906d9391e1a183669c230f7c3374e0f849a391a3abc4f30a651d4e2bb85748ea30f3c200474f8b86191a3a5c02706c91d1672881b48e7b181c323466f849a1692039c66f00e51cd6357863e8e67093418d47319cfe124a348c33f06cd1a2e2bd822a868b02fc0bf4343868a0d0c2fd4227844e191a0d6c1ad0d161a42394c0bf08011c7e365872a8587042c31482bc85770aec2f982c28ccf199c021407780ba01da002c04900091ad61e186b48e2f129c7314711894a3992387c03b1cbd141e7088b1880a7014476c40438086014a0e0c6010a0d04ae02f812a808f011c0e0436f80920dba039c05d00e50e16031838486db01241b641c3808e070a1c1c063070501d602e80748543181415044278c06) (ReplayFast.packedGroup 6 0x7640d0863f1e5615aa0ecc06100c636e402e8d330c0a1f1c36683950a62023401b81d88a63018c030805f1b1a0174699814d03b30a746aa41d78ece1e5c09f871f0c0a1b0c366806300ba101c298809b0402004c0c781d30b8a02d469d8c9b1a5207643b741d380c601740e987c7072a017c03180b1011a075c0a6876a8a631e5c302813f0d861b3420387670e3e1dc429881b30ef914c602e8063080e326c2e285bf047634ec69e82010a1a00640ce87db1daa0f6c298477d80ba018c0e9cd29193634e40e9876e8ee3101c3e3839500be018c0458089002600bc01c8037040208ec3b581d79b16361c0eb876e8ed7018c02e806102961dac0eb877d0ee23d5c3b7c77d03521dc20ebc1d7197a07746dd41d783a6075c66d476b9aa6364c08d8cca8ecf1e5c3e3839507ae0e3a3b1c4ef1ea91c7e30287c70d861b341ca85828d9b15fc4098f351e391b0e181856b8f0a125e2bf87e2827f1e5c3b1813f0f2e125c2bd84ab00be018c181856b0d9a1b0a2b5c7670ede15ec3e3806300ba0e8c2b583570f0d125e3cb813f0956181402f80630e3e38a424b471f8f2e181438f87970f8e018c02e83a30ad61f3c3f7456b80c601743e383a107c60e8c1a98f170fa615ec322805f00c21efc273843d02023aa48358d110ad6342a366ce7f092e1e2a09fc797027e1b323b1c7670fb91b363e3860500c6017436687630af61e043538f670f0218143b586a68f030bf418187808ed71f4c32283e309be1efc3e3806300ba1b241d187cb0f9e1dac3da47cf86ae1f5a3b5c2dd0ff51d8e3b386cd0fa61f1c302864500be018c02e88030f820bf4353872b0d921bbc1d08f0b07c61fe43df84de8d9b1d9c3e38f170d861b2473f87630af61b323b1c6050f820bf4353413f8f2e04fc3e987670f8e3c5c36486c31cfe017c03186cd0af63d0c40146cd8ec60c0c366476380be018c7a1878a8d9b1814353469b8be60bd2342c24f0665050e18283030ec504fe3cb87670f8e191402f806300ba1f3c26f84e107c6059c05f817907421b3434486850d3604fc3b68305028504fe031805d0f8e0f8c1d086cd0d3a1a241ca864500be01842bd808b0fd2036c09f876b0ec60c0c3f8c1a904291fa602f806300ba0de421e8e151c5e3442342c3950f2e107407d86850af6022c071806300ba018467c856b19f91a163b68ecd0d091f3e3b387bf0d361f3c3eb476f8ede1e3a3e7c4650f8e1814031805d06ae0e8c36386c90df61b642158423083e0a7c353469b8f8e191402f806300ba01843fc857b0f0e1fcc18181a9042a1a6c34386cb07420f8c271816702f2050c3b447bf88ca1d9c240847b0f7e1f5c2bd87f10fd21f3c3c286130606394a3f8c5470fd11efe17188188edf15ec40847678f8e191402f806300ba426418282fd212a1c5438c873b0d961bbc78b83a307420d4c1f187670f7e0d5c3da876f0fe2201c21a840909321ffa403c465212e201c407476f8c8a138c26f817908ca1f2c3b788078a8e407a3b3d09905fa425438c86ef00be018c2558767092e1ee23b3c4ab0f8e4264182805f00c6017438c870d0d961bbc3ae8f1707460e8424b83e30b121f4c25586450c9a1e5430d8807212e3a6c27381790ecd1efe3b587bf1012426e0bc9020a133018c0308f470c0a3cd284bc7d30f9712043eb83570f951fb67b386a68f8f1f1c30287ed0b0215f42bc878f102620441818f35212b018c0308f468e373c740d483031e561c6a7abc2151e9e3c723e3cf570f0a16043e34f578c0a017403081a906063d5a849c2850579424614c8504a11f1864326508d8a7218d27f1c53f1fc5422e0118011036d42260c681cc800b09fc17b400380060012843c3571f694216182830712e5328669f8cab02223282841c49d06f1420669f8119193b048464e454d8b1616245dd45438a8615042a6891c8a87248c2a18bbea0ff0bec10c8e66a0fb0ba41718a18a0f703947c350799772153448d507786ae244283acc1f06ae2fca808c53b0a8e2efa11bc509030f40442da4047830e08dc023507393d20d5c4e55071831e06d2837c5fb068641b627b80288c6f183c31b864c870711cc729433b86760e5c1c1417782ee12e40854407832a101a835c1491c2912f61eb84bc904b2094835882b034e20da835c1a3034a213a412c81b104a06a440e50698942005a2d0c5a1165a11a45ad45a188ce11b459b459f8b3e02942d050678bde17a42fa8197047a072a6a0cca1022e3502832c46b08de418e2388c12a0c309d4713505f894e057274ac4a30875028605180a10b76168a698c40d084533ae74a84d089af135c3234c9b80ba018c69840178afe191a006c017001a182c30480fc873733ac1cd8c9aa0bb196439b50598bea17bc22f500f8c1638b229ac5350bde14c273bc4a31ea11e56307864c8eef160404183bc8ccb4164213c7771cee1e52004c61d0816403c21340038012000c332505b89d6140a82cc04f009a1ddc82bc3130575415630c8eb48eef1ebc1698776a0a7188431a50518816108a73bc6231ced413e028804d0822117a651c1191945413608a8c9c993f328c0888c9e9a7f048c08f81171a7d3e467c886f2a097188c31a4e77809e013413e82c08f2b1ecc16d87948387102c0e18e771cd9070e0718f8a800b00140e15049850a0bda333c6670da1411e72c810e8d83))) (q (q (ReplayFast.packedGroup 6 0x4cc264830510b504ce4328b49194203942578d45026633fa350c60311c229d45448a11081a13bc30b858f0d4108be1178393002a07e40db4dd5861a37526aac5f305ed08be1c9801b03ee01ac6aa822e9e2f39f480b4f01895e3b560b78e969d531e344314d538c8e3ea46a94e2f909a366c51143ef87de28926fbc2d905ba255a403c8071099378e42b82e7103937865128a23077e0fba030c061072536ee65087d69b730b745994c899cfa3e1241fc857103a0b5441f486396661324597478196a61e04431456b8f0e180c644856b0efa1322650c605060a03942648f411691141e2458507194136661808d9b099218a453a8a7f142212bc0b7830d1b31366e18084c914ea29fc5478d9b14d136764238a5914c629546cdc16f1f85365617388de8f0f1e343c3456b8ad629fa6c6cd8d1439364e1fb8e389b23362c7a1467f8cfe3cb26c6ca21144a3c2c6c5c4ed1ea61bb26aecd8b0f0e132453a8a25109e357453f4d8b94be29e4429877114522a0c6aec40d02de12bc8154807900e29fa33bc1f700d6098c6a6839300360d341a783411aba361c32183a70b9e174c36682ed0bf6147433b4d879da20ef26aec2631a9a01ac6aac07d014d354e2f682f69a9b0fcc6a1c3d90b9d34f612290351f5134ee16c8950889f28a42278a989a733b541974d3785fa1cd639a83289a6b3dc42b44d099a12306a699c5890a8e18da64ac4c9192a159a697c54d178134a61bb85369a4f11943974d23952e2a2c32e85470f6934862c48e189a3f13241e58c7a9a3b151c3f44d1989920f2c60c4d1189920f2c61e4d0b90ce41ec5a04d0985ba2cba261c2dd098533f65b58cf9858e2c0a66dc8ad20f630fa66bc2dd168132f645a907b1889326e42a8301145532562c48a8c99233b0c5364c898ad62a0a643ca231082287c7c3813b1f1132161688a108fdb1fb45994c65858e2b7a474c5ff0c06298a43cc58b1f7521de409881989921a9c7bd8c648fff1ffc409c30505fa218a408c2dd18cd203e63782dd16ad202653f884d1506288c300880789da0c047aa47ff8ffe319c400c2dd16a51ffe30284c88ff70b3457747f388ca18e23f7c2dd18351fb616e8c228fd3197439c901e8fc73c6481447dd9ee214123edc4ed0ad21c5437d850510f2151c43b47d790d60b8440f47d3920e0b845b147cf85fa13223e5cb6b05c2242a3e3c2fd10b51efe18282fd10cd1ed639c862e8f2f1b5c0dd84230bbe15a23c7ca250602213a3c6c78d060a0bf442e478d908e0c0450e478794b6297c3c2c60109911e0618284c88efb28643bbc30110851dc6429830114511dbe072876f0d0610aa3b7c16f02811dae0d38e568ecf4204650471f82de36b238dc2cd154d1b4e2338b0a8d9b098c19746c3859a2b4a35ac0cd01fd19a62398467173915ae23a8ca08a63322464384c7190913262768f54898b0b7445a41458c060c14072814489870b34554449b85ba2d7a210cf4710a90efe23283bf098613246ce84211a890efe1df8df7098a366a24bc47308ce29c2227c2e711c90fbe51683c90a96234a1e5cf351e8d0f265168a29144a407c2768f190ad10efe2108d5d098a350a1c2c3c907090cee29d86d283bb0f2c78041d98b123e620ebc2e911d1074e304902682870304227413f881e126a08dc3bf067502de2538776816314ec7c64091861a3a2a021c51b20cd00be2bf85770afa00bc04e8530805f15dc2be838e8007000c2bb813f0fc5000e09f87e3005e000c02140638402008c0974061804a04ba021c05d00c615fc3cb8043036634a2021c57f0e3d00ce1a0843a80071e5c09f8497005e1f1c1ca805d00c2000c04e81d9071a009c00a811a80071e5c09f81d7092e00bc3e383950c8a017403080030066010c1e680b100ba018469a805f1a1634dc14e8cf90292346427184c70f1a06a440440438f2e1f1c1ca838e80670e3c0528201004e0e42001c797027e125c0a187970f8e1814031805d000600cc1f187ec80671e5c017813f03ae125c05b805d00c234dc3e383951a6a024400a838d0086325401980311a3e0a7467c4091805e01740308797027e125c02f8d0b0366347c14e8cf9019a03da021c08f00020244021411b83721c7c68f40b780ba01842b580b18366347a048c08f0126017403086690d560fbc35a84c11cba3462001c797027e125c3e383950006004c00a8201014a0e32001c05501621e5c09f8497080e00bc3e38395011e024c048805d040206e4052824704760e341a3871f1a4e34bc6488d1d1a4214440ee800281631e5c09f81d7092e00bc3e3839500be0174013818f071a0f640588d2f1a5a3424178864b1a4502c638f879680f313bc2b4402f8f2e04fc0eb86cd005e02dc32280b309c602c405a809b0fba125c3e3839500c60174030811b00f2074c6f18de11b2a131c3c6871b1011074e04d87dd080e08040c786c303a5199e02f806300c239fc3788f1d0ad220042ef84988237023c000806300c2023400980390402378c6dc8cd71bc236542b586670d6900be24b87c7072a022401b8039005e022c08d871f8ad61dba08dc05f00c6361c65e8d4d0296046c6c846cd8f2e04fc3e383950d9a02741c746cd8f8e0e5424b85318a6202222b5c1a703461e3a298c0150721076604d809d0402009c1c641d78fba1e5c09f86c30c0a0174030876703ae) (ReplayFast.packedGroup 6 0x12d432785b30b6a12dc05741659c3e080c3e9880910961d9442b884f0842103427685470b12183c38a87190e1a06ec37d86ef0eba1c8c2828f0b092612d432785b30b6a0c7c0b280af815e079411982589013387c40488191e8e162430787190e1a1bbc3ae8f0b07d2193a40cca751a161194234845914c9202653e840d1e8e1c5438c86d90dde3c2c24981370966109427e8a708fa729ec42a8a8d081a13b42b487150e321b643778f0b092604dc259842514de13f6232845885232a645458a9714f2214c52f860f0a8e10341488d230c5e1ce436b86e919410a46232846908b229b203bc8090c0a13f43e9860500ee206418288a5113a228c4498f470c1e13b4206871505221b9a03bc07710de222c23981d91841366638a8d8b8db2347614d84249843342c44a488b83b2226a437c605060a039468f8f550d1e11cc38fc5df1e7501de03b871f115501de302830501ca347c264847300ee315227ec60509fa30846088c231812222c60b83050a8e1d1c3f48e7f08ca11b480b8bff059a102480c8ad289fb181427e8c6f18c622846368547060a11dc3f444fd90de347444b88b509fa22a268ec605060a039443b84731fa2346e68e8c5290ef363462e486f98b621cc64088698b4210342398f3c90132024434886f14ad21a64348a7f150e2a1423b8d0a90d321a443b84731a16076453a4d0b89da151c2b487150e76407a650cf0b026e109243bc1d914f921a653d8a8d1023362c2d0480995322a2c54b8a791506297c27ec60f08e6151c27e47f58c0a22ac3e78868898b131443347879f5e10922c6d04107250fa6185830f82520bda03bcf3f0b4100b60f8802d1022181403b878d1a3101de40880770c0a254c1e58d0a80ef181443b402d830607c410187870c0a20246108c111812222c59987f5095e05bc6d38dad1b3e346c1f4858d0b5e00b403b830f1a6d20260f88787175e1efc3028ca08f0f20243b8878714f2180c6c6ce290b41357e02587ec9a8b09cc17b4d35a062168267fca83152e297c53c8a91095e16847638cdb8c2e162c32647ed8c0e191c24f81f106fe1fb466d486f94c2076452c47ed99fe18143e986050fda181468581d907960c144374d0b8e3e2eda442c3051a311f4e68c83050fa6221238fc60509da13242b483050e321c7c44c4cff946e28fc0ec8a3499b70dfc3038647093e28f45d78b8b0c0a21d41828ca18e561bbc64dc5a1174932260d3891e98cb119474d4c0f82fe0cd2474c30114411dbe0e4853711d220243c386030d4232543b78c9b03b22882341c0e502de31947c58683028d2e5630f852c91d318144a988e91031254e18287c691d318142648d190796315463a88ab095e163c0728d5e902320243c38603143220441808c9491670bf468c48838c0e17ec17b8623063521ce45980e5184120fe2c4858f1779204642581d910a9201e302902f053e13223f7c6350c76188424247ed90320c1443847d391060764446444f895e12c45fb422f869a0094303862108c641041428108809707c41bf8677045e0fcc1c383d9006a190c24f83ad0756173c2e585390096113c3c0c7810fa6181417e84c905ba1f5e16c89528fa71f4c3e5c60509920c143eb47819bee2d5c5b58b3302662d3227ec62f081a3c5a227c539089e13f44748787100e1dbc53a8133151d1dbe27684c90ad20c0438c884b0e3f1bbc2d0c40d202d13f65108a1d144628b4099c40d202e11cc73e901e8097086404e818307b2028c0fc81f100d60dfc2a884fd009616843b7813303e2181417e84c90e3d1df62598dd48e3f2eac5ca8bb310e612c42c7871e82671814754878102660a143118e450bf51dbe58a82d9123d16863c386030efa28f2025c62101f6012c02083ef80520a3410dc4190bf500d61ec838707e602740518677006a05f60be84e2806b173c10d83bd0e7a19dc0fb8e6103e20dfc0c1803507de1f2c30283530b420bf426487ef10220a343b782f706160c6c6f08cda8edf04a4069876f08ca119c239845b187d1dbe17e876f112a0ae620682b91e1516863028ea90ffe0a3441f82f701a61fb423285a108e6116c5a2483f86160c6c6f08cfe8fdb04a46dd47cb8e7a37dc3e543ef8306086c1de873d03ee07c41f7453191be0b5450743ef91d20d4c3c384830a620c6c6f08e2f092e32841f7453186a61e1c24188e9051a0bdc0948e1501a636343f68e2f092e14c23f6cde108c6366441f45319b36212c42b8507909e20746448f0a890729e45418a99081a11cc80b82b99d02108a01ac21b077a19dc0fc81f71cc207c4035837f005204bc01e80350906181439e86470b9617ac2f685e70bd2156417b853706160c6c15c84630a0e1fb417e84c9205e14c46a28c0e890707dc0f884828efb1df42648a388ad713b469a850289071cf432385cb0bd617b42f385e90ab20bdc29b831b05723d74241856a997b032c16047ed8fda342c40782dd1979378620c81071eb9357616e8c5c99ff18143ff87d7060a33fc4314d0b9a162d5a6a2c81119b70b7466d4cff8c0a0c1407284c91f0e2cf2650cd9b1bc50efe47487871bc23574180884b109a215c427881d1e160efc644c60f1911217e01f8366845f01ac1c9801b04ca08ba3c0c6050f02181465084ed099215a4182871910c2217c3778e129943241c1648aa6826718143c08605077e)) (q (ReplayFast.packedGroup 6 0x541a6834f045e191c07f8883000209cc2f982850b5607243b78537101a33fc3b8876d0ff21a0c3e0408f800e07dc03b82910c0e00b43f6804b00be017432383ad0002344c68b85af04de3432003c02d0fda012c2d48001006a3c741c9807d1d71000604780070002024c02f805d072a0eb41d58d131a2a343c1f586d10d520d6c07d818119ee341c26380e30f3d00b63f681f70096024c1bf83951bc6060c14883bf075a0eac01640779cc207c41bf8076877f39840f8837f0c8e181c03b41839b761ad43f6818305e6012c02f805d03e20dfc78e8643075604bc01280d901a60e4c1ec85cb0a721d9c3c083be8ecf154473780550bf618c43b34f1d803607dc0358035014d1fb61bf81f10cee39843f680769e33189429b4f1780d637bc21a8379068203ac0144eab985a2bac258900a9d530b3417088f69d0312cc2494e458a8e28fa717c6191c3f12cc75a4e1587260f341de4df785ae2c02019c06b005203dc01947bf88f22eba3b8c7bf0ee1060e0c18de3825e027401283929bab12c46144dbb802204ba6d3c5471785367e251835f1e6d366e43b8c6e9b330b7417089029b0f310c5114d5f85ba310c5ab47a5802a06da025c04b0f4a1fda38dc2dd0e3534461668aa2992b3c3c459c2dd16911fde3fb82e30f2d1fde3fb87970c0a07dc253801b03e20dfc64a8d1111661cf459b4d11894e0dfc39e8d11184a30340ec8c129943102c37347cf8c0a315c3e78b50992b1fdc0f884a70e7a0dfc6508c950ad213b47a38c7a9943129c39e8ba898eb0b2c57647f78f2e0b8c3fb401b803631d23fbc797094e1fdc650873d184532860fb84a719421cf468dc2db16d5328620684a706fe1cf440b8d111a35218e20b80288fef129c39e8c5c853b10ac211829d083d1e96025879703ee07c43d281d78fee0b8c1d284a70e7a18141bf81d718361f3c59b41d7874a0dfc64a8f0f094e1cf40eb8b628fef07dc65081f105c61fda1d2cca104c60e946a6801b07251fde253873d0c0a0dfc62b880509920e9417e8b508f4b012c0fb8ca1094e1cf43cb81f106fe1e944058c230fee0e9443182fd1665218e30282dd10c5202e6508083094e0dfc206880b1b260fdc1c380b709be0d4c232842306ce1b5401e8e7f02b6348e0948f0a9017129c39e808306fe347c621880b074a203a68fc40d094e1cf41bf8d1b98de21ce25790170dd61ba436c86f508ea1334212816701b63e4a3d2c4a70e7a21cc3cbc1f703e20dfc3cb87a51a3e348c6af81bb192a1c8c52d8a6114c6151c68d4d5f8ad213b47a38a8c9a4729d453e8a7b0a8e3d1c68d86f10e41347e253873c992b103404184a706fe1c5438c86d90dde3c2c094815b01b610a41a980b7079a325268dc5891ee616cc1a983e3016d346630d830d0c9d1e96253837f0f4a1cf454c88e918423446253806b02f240e47559020990b3214512479d85a228323cdc0fd02b51e5e0fb84a703e20dfc39e8a3d19421e5c52d8a570f36298c27683a50ad2287438a87190e1a1bec377875d0f3a29641fb80b70b960d4c29c90228f3b12bc7a18e9d012204a4185904914111e5e253873d06fe1e741fb80b70b96137c1a9853908ca1e5c39c901f14811e76253873d01060dfc688881118861e741d282e9144520465478811150d3446253873d06fe29d453e8a7309da11cc30785690e2a1cec7c288dc994301ac1ec839300360d0476880b6992b0e4c0ad8c8f804a005407e4c7581460e4a474ca7911d2297a62dc2e91449310e20684a70b421bac37486d90dea3cca610c2e9145123a654c84a71506120c23985a110d20d4c37480db0dea3cc21d2c083094e01ac1318f211a9a0e946c348b7893e1cf2455c62508b1228e16e8860913311fc448c62108b1222e1668ae8910f075428a48758dba1c12439c2e318b921be7148f0a90db103423985a11b161baa42cc8510602289a40cc8e91095202616e8b4c900f17d42f784588ffb162c2a08e188feb0c3450947db859a2aaa3e9c0bf08091e6620687150e321b643778ca0815f0b4450a404b9abe012c0fb8e6106fe0a44057471f860a0bf443544218a8e16d21e5c857060228b2057c1f100ee127c70f86470bfa17b42f385e9015e059411982591a320c1444788871e8e13b42a387150df6424212cc5e70bfa108412c83cb0e3e30842068d991e8d1c7e232846908b221b212cc30501ca09647aa871f0d1d10862f385fd1a3e0c1444d88ad081a3d1c2c48715191e1b64259889108b2119421288070fb508ce0f8823308423464182888c884307c421087f51156226430784ed081a15a438a87190dce1bbc13a8f0b10b21d9609484b586264122210c30501ca132412c8c55081a109436d86dd0e1a1d0403c901f18ea14e4296429187b2168a12cc46508d211646884233916e0c1468f416582ca0b8c61141659c3e059411988751c3e127c18280e504b2103434787470db239fc2128f0b08ca11a409484df08b21ff417b83f907e23ea212ccd1b08ca11a422c8c2a8467317445a840d060a039434787470db239fc212849308ca12cc22c8c4482cb316c4398c81081a059421286d51cfe3c2c09482dd059a0bdc5b4831316010596232846908b2310a057c0771c3e080c1488c9502ca295c423879914c2298c52d83011e8e162430784ed0a8e1c5438681bb0df61d7439185050f2a) (ReplayFast.packedGroup 6 0x13b47da850506a614e41de85cb0ba601b42c2824f0ac63d3c10b479b80f61e6a780c73d13693ae657e88491d062bda4a7c551129d3ac673883349cfb1a3c73986d911ca0b744c647f58fea28a2737c73d1bc5387e1fb84de9bc7163c54a413d8c4e04f2675c40721251d9e180860308e605bc3f4876719d51e8603887a09bc30b1c562476989da1c0c364870d20460e7c3b485629b770f8c2c285ca9b3b256c168895c9aa70c1c6434d438df642342824d1788ca18ca43ec84910f9345613a8eda9a270b744324d0f8be618d2362c845109e2fb4362854b10391b16422884f06ae13b412e8503041a1b125f6c3570c061cac34784c90d961bec1d1820b210d1a8e07283050c0607e41bf8d0b0d4601c45da87a18c060d5c3d046a397da2fd435186071f2a0a1431187ad071a34361a6903e9a17180c4e189f513fe0d5c39586dd085610a42328409081622444ec43bf97da1a8c7ca83be9a0f03941828603138627d41ab872b059a1b744c3842b0852119423484092032276267fc84913f933de5f98c878d4e1c3442447ad813a1eb2641c6350aa22eca618d08d00c1131e30186a70e1a0dfc263880d13f2212474189f2901b180c40644c78d4e1c340fc837f137e271401a88490b0a27042a883ad0b960d3c2634b9588d211cc61848e58c0606a403082a10bc62216316842490df0b744cb480d86ae2032424c4ef0b1e158a363c603109213b45178357101a0c1c842895b0c361b1c2c2858f075a25b2424ca8f12d628441838fc70c36197454487591fee0eb2406c4ed0e561a3c01a86cb0df616141cf87670a0506b639e9084827b154431a406f901a13b4517835700de0c1c4b4860f035a11cc1cf813d0e6a0f8c3ac882d8a72204e7fb85ca80df180c03784c8901b180c4b58a7f0c1e0c1c239865d1f8e1fa43ac8a890a72193c2c2852c8d8f193c34f8562835b1b1c37d85030a9622e20c4c30706022572037c35709da180c395868f006a1b2c37d82350746421c281807100de06240fa854b0359202e17e83031321200e232863a8ff31bec84347f7859a20b2351c9c3158a06a413a86a28797159c7aa84c90b0a13a41e583ad151d1fb6189862721251f060d490868f4f25bc18387a68f5b0294134856a8f4f180c3d347ab8a721fa23d3c96f1516293c1ab80710f431cac36583a28f3f14e42e841d794c6075c59b4797834e243a3c0c53d2051116680c84588edf1fa417385390a5a238a22cc4590d370c6c34d476d8b1e289a344c6890d5e05bc18082fb05ea04a41858f15065201b4127822a8ed316143b3c3e30a72172a39ac5031c4a407a368c6dd08551b1680d83a28d6b189c24684588d53292c52686838b1e00d2340c1f7050a220a33fc2c7158d190e1668a9e8bfb286c1688a068bd70bf43b1456b879a350a283c313065d131e1e6838c827b1b1436b813c87d73a0c52643cb95161d8c54442f38f0a0f2c1ab82f301ca1312179c60505e50f2e5fa83bf85ba2c921d6c55117290eae630846718710d1e2348b9885e73dac215426f908a2124132c35720a10976422884f06ae15aa09ec42b027a0e8a12cc2851f4908ce545854b11c9089e2588e9683f30d1c1ea838c83af0b1c56b418385b22532025c2c715d9001e000808f000e0eb4115822d04ba422c0258077825e3b22025c2f505f20a2c6dd81b6800f0004047801b00d60dfc39e807707ee138c26f864702ce11942fe85ed05f60bd4094830b000e0f642e785cb049e14e40c1878d009634dc3f48b368307060c4a98d3710de2c320c1c04b0796206480f81659cfa3c2a025c735009503662c28034812739e42d04077800201dc17d85ed0c8d01de39e8001011e39841bf81291b7604bc012828d07260bd4052830b0636378403b878d012603646028c1317f212cc75940d98c0a036416e8c0d180612bc82a40d996562cdc2578eb08127295c6ce8a1c80ef008c000837f0c06036403b8813012606dc116806d05ba05144524093968e38bc59d407786fe000406c802302ca0bf4049824f036e08b4036807705ba0b64414416582ca0c14435886d10c1059630181b7045a01b439581450dde3c2c43040d98c060364511884d150e29cc53383010c1e387a06cc6030046125c049824f036e08b403680d902ca0f2c40c83010a0d05960b2860f00ee212c2578eb480ef05bc78a80770651059642b8f0114f903663018a21143e12bc30c8c871d69024e8458228811f098c114822b1a9a0eb411383930bda009403ec12f05f501de34086ac80c313b435d400784ca001c12685ce80971fa4516403589da40ca003c2651f46029a000c0070fee0002003c001009607c40fb879703ae200c40587f8800301ac0fb80010036001c1e683f9014d00b602f805d10061e9c3b687f90ee219fc7854007800239840fb804b06fe001c01682911c3a17ac2f68060805b000400d849f006a354c03e8e38800f000473081f903ee012c1bf82f31b76001c016829100c3127c39e81f11c3a17f42f385e909be1194030807704660964442876880ef1eb43d58d0b0f4101860b287a6805b000400d849f03ee138c01a9036800f0d3406c8e5907250006025805f00ba00041d383a9000e320c323400780020f3403040019cc207e40fb804b00be01740f8837f0fda00b400380770c0e0a44047809d00fa0e4c6898d17004a)))) (q (q (q (ReplayFast.packedGroup 6 0x29e44b787a7060e018c3a38a83078739fc2d042f387ee0e3a016c13100de1dc41bf802d026a180c51e87ad07260e3c0138025002a06e407f82f307ee1d1c73f8c9b175d0bce3d6839306820cdc0728e6105e626c413bc60303521a3c6a78d4b1a92354473986d9078601241ac82a10bc609e413b84250cae110435c8e5e89371eb445b838e87970b7458a414793c621a44f641358262001c1c88025071e02941e683d91e4201dc0378771002a03fc0978341069e0d341bf813501ca051c68d88830d020bb417983cb06ae356c6ac864b1aad0f2e56282c716490bce69d8b5e828f0dfc0378131000e0e3c1e683d91e421dc409a8391004a029403b81f10c56126c23b82f2828b314c4348c62826b180c53c8a4f151610341ab868f0e8e1a9c36c8e7f0d9210a47858135074504e60f887aa80fb01c40a3406f80de04c409c800700fa018c1e583050c06006c035837f0f1e0514105c035035216143b78060828b0dfc3c78603060a1d1c37888490cba1d643478e7301ca1c6439e86cb074e3ae413a861b05420b243cc85850ace193c0f8820b061605143ebc12905f11e664a785ca8f1f0c14301837f135a00d42c78585060a180c78083a7098f172c29c8061034e233c2a888ca879704c403183ca826f0b84464406380d6127c1fb81370c8e138c0528d4d0bda0cac73a806305e90f2e18280e50c060dfc1e5868f0e8e39cc36c86f1059a239426385850ace158c0f885df1f2a10942398aee898f006c03584c70edf14e42e585cd079a39c21e5c30501ca180c1e584c903e23e541d5c2cd12ed01f603e81310272001c037830501ca180c1bf83ab093e0fdc26f8465116e1d9c34786fb1e7e26d23b3c6031fa2315a1d5c30501ca180c1bf83ab006a1a3c3a385850b1e39cc36c8e7f0ece06a403082a10a72178c21284650c762ec42d08ba88ecf39844da87ad07260d3c1d689ae8757180c730837f0e321eb41c9834f0d1e1d1c36c86f110921d9c2c285630bbe10942328f690c660eaa3b3c3ad17651d8e4f385a113e11c663018c671b1a315a254c1a900c101f60988139000e01bc18280e506fe1b1c254858507b20e4c01283050262180c38d807d0acd12a603780e5060a04e4098800709521b1e3018e7c895304c41bf86c7079a0fdc38d8393004a12a403ec1f1050a01f2363c3050c06172c29c84c7093e137c350c4650fd1131e30187e908e62eaa254c603060a1d1c378862b01ca04c43ff886919290f2e4f0886913d104e6037830501ca04c4301806b071e0e4405283cd07b2009c012812f027208043478e730e761b641e585cf0b9639d417d8539065609cc2f682a10c8e12a42728465084a176c206862f098e06a40d1894287970294098807682730e441a78025071e0f641e680a500de0c1409886031cc20dfc790807703e21e1409c81ad075a1d8c5d941ad8f0a1f5c5b1413986fe0c14098838f079a0f647908391004a029403b81f10f0a0b8416e8906826f0e4c00a849f1b2640e4042406f826239841bf806f026e001c1e584ed02720c1c0d69085074e1c6442485631e6625b209cc60306fe00d42c281390b960e9c3238e6f0bce17a429641398b1e04e21e5c06f026e04c4003876f00de1a8409b413994761544520413782623984035837f071e0e4405283cd07b2009400a834f025e03fc09b8f21096a39d418586c6826f04c41c7809d072200540438341004a0294301837f026e1e3c1c88025071e0294730837f00ee07c41e5406f82620dfc09c806f000e1d9c685830712bd1c6618389670e321e64377846519f6127c70f4d0b89da180c264868f0e8e07c473f860f1a1628d4691cd2305f53d4e71387ab825209cc17d4767826204e403780070ece1dbe183896a8ecf04e403786a18c060dfc3b7406f826239841bf838f072202941e683d90ad6009c012834f0b963c84100812f0a723e5417d82f9039209cc2f9830b065614dc03784e50d4211942768a2f03130d5c39a41398262180c1bf8a390272001c0c480350b0a28643018767146e127c1fb84df0b9611943d54d0b8c0609cc373840d146933ee4b385a112d104e6098837f071e0e44052809d004a00541a0808701fe04de09b81f100ed04de0988f0f0f0a1c6440c83010dde3c2c50d813702720d5c67d4077825e01da3b7c68f0e8e1b6473f876e9a0f212453b85a115011dbe0988a75081a168453f849f07ee137c232902f084913f630187470de229d4512840d1c5621242598a8914d2189427e876e80ef01dc17c43a18d321b2438682170742158c12783e30b0a1742455c2dd12e921160f88f0e8f430c143d046d1860a03946838d0a873f07c47ca41f58da21c120d5c465115501ce1ab8603006a1a9c26485930e061b2484383a3073e06ac0fa80ab00e51b2e1428f950626188c20382bc84230d5c38a87190df61b2c843821107451aa6301857d108a0c1c3544d538c062a246a9884e9e9f0bfc5f64f418afe257a0fcc6230579071e2be81f90afe14d40e384071f29071e313857d03f215fc2968535069e071c1c6809d079a09a42e84975859a25d279fc1a91e293cee80685a69d9f3b3c2e94f378c4e0b02158c2b108853cd6424856310a23cce2c285510b953cc63018fcc9e5b2a1c7618a70913f13b429c85510a0a227c37e86f110913cae1858eb49e3b3e541898cea9e2b) (ReplayFast.packedGroup 6 0x2a3c52990211e9e05e4516412b8256128426f80fd08ca056c80f812902c904ae362882a81cf212c84d84fc818b01bc01680c50eda0dfc1c78391014a0f341ec8025066e172c29c8f210406039c095840d028a0bf45b18b2710d61da42508f48828b180c39583a9035904ae3258c5681cf180c0a280dd08ca137c250807703e2039c17e87cb10c9039e2648d1281bb1034307860305ba1fa480f8d8b0e721cdc37586d70cce124c7858425096e039c06e829702561cb433c84f109da1eec0054145828a119426f84a111450316037802d0eda0dfc1c78391014a0f341ec80251e42172c29c825d0942137c23280c5151e29f4529840d0ed103161018603088203143f4425d80ee07c412e40c5881a407c39c86d70dd210942498f0b018a12dc095867b05d20c22220ca75109613b42508f4908811db61fb80018002001c05b80830682217c11643a983e21bbc78581291d920be209cc37f0eda180c09c83a910de2d6c3fd8c6a90df180c2d084af0dde1d7c3248b6705fa1caa1d4cb510ff6316209cc37f0eda180c1d4886f06061a9c386884905ba2d5203cc4ef081a180c37481bb0e5a3c2c09c80788ff70bf464343a98c060e8c76f83030d4e0b7438683a88edb180c43987fb0b4212bc3b686ef152a220e3af86488ff7288c4b487fb15011db623985a1095e1bbc374875f0dea1e5474e84cd064a1db2439ca2112ce29dc3fdc2ff190d1b1e3958e270dba0a4c21246498b1e185c32643a990922d2a09bc40d1e6101be01686031cc20dfc03786c7075204dc38c84ed0ff6103441a85a109263c2c3b18129060612d401a874715ea192413a8658906b13b437686ef0e1a1cac787830303e23e544c582750c3617923fdc60313ce226c18181a917da00d40308be10b0a163c29c8e69094e316432385e70a591c664fc83030e3104de301837f0c1e14c427687fb081a1eac09b8835060612a43c28e270a9607c413a8f9511e920d641a84a70c8e179c78e886d859a260209bc38f079a0f642e58539095204da3fdc37f0ff6277c449830317da2f6425386470bce3c741668ae48ff7180c3fd886d0952152c48b486d9066129c32385e71e3a21a6166897e8ff711cc301838f079a0f642e58539203e12a439c89bb0caf0d5c7b145318c0614c41d189e906061d1c73f8f0b025212d43fd453185c2250a1d4c60306fe0ea45478a7d150e2044276840d0b4212bc0f886eb0dde3e543af8a171d16186c18586570dcd0ea61bf8531075228d451b87ab881a13b430786030b4212bc37586ed0dde1b9c386875f04e63c3c7cd8e9c8f2f13b480f87390dfe06ec28282091e1d0ea6307837f109e29d453f85a1095e04cc62186ef0a720ea43af8f5f0b9514c61bf838f072202941e683d9004e172c10085391f2a1e3c2768189026614c20c4ca73148e11cc0c4478f91c20b5450844a9860612a23b4c3570ed21b6c21146c780de180c1bf878f0f2e1eac36389a116b61ffe1818d8c8d8f1034301860f0ffe13b41d1899706061b1c1498e268747180c1d147ff8c060e8c5a947ab881a180c17e82dd0e3213b401a87850e8e07c473f84931e1619247a947978c061e5c4ca8b5116920c0c0d4860f09da1b1c34786fb05261e8620f8e268f2f0b742b3478f8f1e1e5c5168a230b4212bc23988690dd21bd43ccc11d09991e5e301879712e62a1c17f8d8c8f2f1034301860f01ca29fc4b484ed05fe3d543a38e2703e239fc1398d228f1f180c53a8a7314fa28844b3847305fe0efc3f446b98d72265458f8b490edf0c0c5f646b985fa0b744f387191e9e2f82351c4fd1432103430186a30d72168407286ef12e61b2617f872a8d7325a47a78a4881cb180c2d084af0dde1d7c072872a8d4725ac5258a7f05fe3f6a27eca751442291c7a78966874b3b2473a406f80de098c2b58459071d07de80a81f7074911660038001202901be016806f08b213f4351818383062d6a351c60306fe159c2d086ef0e560bf458c456796a20b644a444fd8ace13f2340c30b0caf09cc17a456786fe001c0418c431b311166101837f08b2159c5ad8c67092e2fa22b3c2030c06159c32585a10dd61bbc37d872b05fa2c9c3cb90868c972f8424b8b508acf180c5b18c5717de0bf47ee445988b213f616e8b0e892f0bf403944598c0611cc0a283a390da36320a2c8b309da0b7458f83570e6a152c481406f86fe01bc003814514fa2a1c2068872828b0dfc0038083026a310c6ca8d86826b288417388dc80df39841bf838f072202941ec834d069e04d45478a5314fa2a1c206881100de07c42328459092d04d609a8a7f149229cc206847700dd04d6239814509da0e8c220840d0b4212bc03786ef026a286a220ca4706ae1cd41dfc54b11b90e8e23986030e8e1fa473f854b0b4223720a2ca25149629d427e85a1095e1bbc09ac75f01cb0c7c74e406f86ae108c36d87030d921c3484383a31e1e068403681f1045900b609a806f005a04c4301837f0882039418281450c561b2c1df8063176a26c40d4868f0e8e39cc73f82a104ea2bc42d08ae8877f0e3c1c886a3014a009c100414588820c1407281310c0639841bf814500c60e3c1c886d1014a009c10086a3077e3e5416687a115f1051630181451b36051e301814703521a3c73986fb0db20a842f085e3110a14120a2c14518f11106098860306fe)) (q (ReplayFast.packedGroup 6 0x4a478588b318ad051617189f880e70dfc730802d0afe15f41c78391014a009c10083cd0c8a01bc26f802f0c820d3401280730127426c7ca812f02120bec2f98463091101ce03984ed002a0094301807709fa0314098840d04b2051407e831b0c1e056c17a812904e639e47854073951e29d403c8a8904b21e3a037c02d0afe15f41c780a50722009c100801503720d0419b83d9079a39841bf806f147a01cc0498357136204d618181a91b8a36fc6e08db71cae08d41b781dd0e3a1af2049c60313862f9c3ff8bde80e7180c62989f50ffe318a037c02d0afa0e441a7838f07b2398403783ad0afe02940138201004a0dfc09a8603040613b403986cb035a1dbc4d4840d00f226144f582750c36024a0d6c26f16e501ce03b8131035a01e4137876f00e60bf44cd426f80f2180c12e87ff17c906b630181ad02731dbc24b8994826b28d403c8a3a81cb259c03c896c818b180c4398079144e25b45448f4f149901be016857d0afe0dfc0378135018a03945d740c59516120c1ab8a4e80df0dfc016857f005e15f41c783d907220d0400a802703720294100806f0c82180c06281391f2a09bc14e840d106a1d8c2d0830317da2fa214ecbe10ede279a137c4ed0c06183c137840d0f5621b41818bed052f389c13a8ac084df21a41818bed059a2afa09cc02704020d3c1a68e610272083612c831b05ea17cc0c4c1c90a6d031638c85310e321ae41d1880080df1a8c7ca806f018a2a1c529897314fa2044257835717da08246e140c589da03140c487ab14920d5c5f682111e1e08241068d2483130efc0c440c592d21eac4b3406f8f1e2a3a016c29701ba0314037802d1cc209bc24d80630d96426c1c7839110a620ec454887f07b215ac0138015069e0d040d483571d1206e41d68dbf1b8a36cc28888ae84df0a5c06e80c50c0e01bc016864701ce12841c7885307b23c842e5853904dd0a5e03780c50c0e00b41bf829d05e638b414b42f38c06228444b88530ffe20ea14bce610722009c00a834103720a5a14ec06f018a181c730864701ce0e440138015068206dc14bcba5147a2ed41498297096612bc1178c32852f32246e1429386ae2dea062c02d00de031406e8293153222d484d8d1a85270374171814684df1dc4454887f104e0d5c3b5414790a6426c610413394f2317444b909b1011031603780c506fe04d451e813301ca31ba099cbaf0c1e1684257847302661bbc37485390ebe1bd43268dbb099504d630189e314f2314c62e8c4b060606a43078473028e1cac35381350dba1c0c149829d083e13fc713413593c629e462e8c4b0606183c1c140e58c060e8c4ff830310ed031603780e508b2098c06240e5871e0f341ec8f2101c903161bf806f005a03144748083026a357c68f40e586fe039409a880f01ca180c2d086ef07461cac17e8b6a826b35745a640e594f228a454c80e5150503162628852810b0d5c798406f80de00b4730837f018a021406e849b00c6426c1c78391014a0f640138025069a0d3c2e583ad040204bc44c8539104a0bec2f9872f08ca04ac27685050dfa1c1437886dd10fa09bc3b4840d026904ae44a8079114d021630380851c5a04ac1d3873c82570dfc14b84ed05e604ac2e58ecf07b23cea095c4ed0c0614e4412889f0a0a1bf41e1812a85e721344258d351e690a5e301884f113a22543ff8836810b180c730837f071e0e4405283cd07b2009c1a783ad0b96080429c8085040613b4254825d06ae140c37e86f1109226ba12ec9bb00f22702101cba1176601e6206860309de163c30b884900f21c543ac86e70d02193a062c06f0c0e00b43018e6106fe191c073838f072202941e683d9004a0d3c79083ad0b96031429c84a104ba01dc0f882030f8e1322101c8650bd6229a073c4a7000d0316730837f071e0e441e683d9069e3c841d685cb0a72021406284ed01ce20341ab82fd0a061bf437888491625039e30181ad040616845f280e71641080e30186ef0e560bf458341ad963e2f74073c2fd0d05031630180c51742039c63087fb16a5039e20686030b4212bc3768e2b0e1a0bf44248b5c818b2f6c5f18beb095e185c03c87590c91021651c80850dfa408c1ab8a2e810b39fc3788d0680c7037484d806280df01bc06e802d018a021407340dd879a0bca042c0dd093e138c26f808508ca0f642e585390c060b8c4da83030952038c3b3416585fa3cc2095c8330952225206ec37f071e0e4405283d90ad6009c01283370402093c2e5853901ba04ac84d8881107a1dbc456412b8c0604ac25090210c8e059c2f682f5061634dc5b184a9134104ae440883d115a3d3c43540dd8a72180c09580dd21363e5409782f906561fdc27283030d41037606e846509be128403b412b8256426c09ac87b10661dbc44a412b8a72180c09584a109be11943f483031dbd04ae43d883310c23d3c44a40e7818a01bc0168e6106fe039c24f83f709c6137c2328085014a02741ec856b0256215c0bc8268825704d40954085803601ac1c98e39002a02cc8229043010a17b417d8d3d05ed04d630786030b9e172c29c87e9203e1ce432386e9037601e42f685e70bd23c2c09482fb05ee07c4203832b07923c3c29b82ff13e504ae42581790269039e062806f005a0dfc1c78391013a0f341ec8025002a172c044853901ce04ac0a2c85712e6) (ReplayFast.packedGroup 6 0xe3c1ec80a500363984000860906fe12dc04784a51e2e1194072849b04b20efe0c486250915023e2768391069e0d340128027071e0f6405285ff1cc20dfc09783091032023c1df8858811f023c03e84af144512de1718c5a89370ba45134497880e0bd21b7c5f50be20dba241c0cd05f511662ff8a7512d6289453f8a11095e183c17f830d1d69110651382ff12d9107e4b482ff14450fa612285f30a6e0624203824905f1091617d82f7048a08021e4c2d114090f0e24e909b006504ce24e84e302660e9621d81490c8e15fc10083a4877f096418d8d5503110ea6712862e874f06a446343a38bc6039a1d0c28503a50dbe0e28536861301dc0f88f5485e704a414ec30b05f104ce24e813284ef177c715426f8722009c1c780a50402009403b425d800208be304857d1db1070634780e79ce61bec15080e7038108461658afc84170c1435384ed095201c40d485390741080e6438c6a83ef321c5b341dd86a63ed20d6c6250bf505f616b8a02826702741e6817c81cf0d4c06d843a81b30a1418c82f4811f0c7c09c40639b72297a003c4af0dd61d6c7a1800387d23a72000c0031716001c031800100063a0c0d64063826615f4000860701ce191a003c1330afa00043038e2d00060dfc52d88470c02001c4b1830701b21cf403183a7011e3ccc01a40d9800604cc2be80010c0e38b4423800712c60c1c52d86011cc20dfc3d68393069e077406c83ac83bb000c00081330afa181c7168847000e258c1838a5b14ba18041bf8682826700040018133146239841c7839107b20d3c1d683cd01fe06b61bf8b890c0a212438686a70606269209cc58f10921a7c7dd4133871e02940008391069a0d3c049831b07b239841d68025004e000c035837f0266080473a82f5025217cc11781ad1016181439586ef03ba4234163813883bb2cac09f8b28835b295c52e8a55096601f2099c09307b20eb4052860706fe15fc3238a310c0a04cc250878d00ee07c40d6413382660b1c58441ad89923d542778c148127181c14286230bf5023e52b8a5902562972000c0010006006c035837f035a15f40498605011e077460d89d10606082a0eec57d011e000c00d806b03ba0f641c98027004a080c76881f684070c5412382f505f217b4716812e83ef15f41008f9503ee174c13380a683ef14e40fb41dd803601ac0ee83cd07f6029c18a825f065d07762be808f0006173c2e5825f0a7207740fbc2cd027107761428f95096a0c4c1008407004604bc71685e70579023e2be81dd0cee023a0eec2630afa07da0e3c7970fd106b600080031cc20dfc1c78391014a0f341ec8027004a00541a7834101fe08047ca8a31035a306c07f89d10606181401a84a90b1e14e460f81c90a6906b61e683d901fe02947ca8a31035a426c09782fb0be606241668605159e25ec568853d095106b61e683d91f2a28c404e80ff011206e41668acf15762b2c566897b035212bc6e68dc3028f0e7469641398c0a2b3c254897a82672b445658acd025712bc03e40ff8afe3c82000c003012600041718b36800304ac09980dd0006024c17e813901fe127c2be860500060dfc35380010e063cfc4e840ff8c0a39841bf838f072202941ec834f099200d40f8858f183e03fc2e5852d038e1a6a09cc2dd012500062be80008267000c0498133166e000c17088fe82671814730837f05fa0b746068c13095e01f43958747183e1bbc70b8e13202e024460184090d6a2b5a095c0031a12024a07fc6050a7201840d3891281cb212429e87e28127000c518407d90921a7c324407998de31147098c5c80e7408c037cffd0e0900be2058c2e805b06a40d388bc80073984016857f0afa0e440138025002a0d341a081b900de01cc44c80fd000628f45da8293005e06a44f189d901c612cc6ac402f81c63522001c02d00de01cc049857d07220054012838f079a0d3c1ec8e61075a191426f846509c6059c2bf80a5004e08040dc8341066e00bc001860300d60dfc03c830301ca426c097872b0e8e39d434386f1065621242e88539095204ac817807d17d5039618180fd00ee056c09481390c061cac3a386ef0de23c2c4248c5080f30dfc730802d0c8a15fc001802f0afa0e3c05283cd0722009419b8341002a009c0dc806f069e0f6403983ad0126137c23284e30402180c035825d00f204e41ab909b025e39d419585d10a72408c37e87030de21a9c42480c5860a20e203cc9e100f227ca049c57d071e0e441e68e61069e0f641d6857f014a009c100837f0afa15fc06280e521361aa46a98bed04220c1c424885080e700b42be838f079a1914037857f0722009c00a81b906820cdc012802f000639841bf80730126051409980ff1d9a051c1818276828f1b4441d413389be11940a28603026204cc07e815b02520ae478583570dde270c181872a828b0b8c63c409395321e9c0a3407380e600b4322857f005e15f4037838f079a137c23280a50722009c100801503720d041a68337004a000c730837f028a024c09cc077026203f40ad812902720c0c07182768273180c09c8f0b05721bbc1ab872b05fa263a09cc13913750516039802d0c8a15fc017857d00de0e3c1e684e309be11940528391004e080400a802507b2180c035837f028a0c0c39586ef035a426c097902f1cea1d9c195879f0fd106b603b80fd02b6))) (q (q (ReplayFast.packedGroup 6 0x56c059808890773e5420384b5025a0c4c84982bb0c52042a41cc40d1c3520de2068fd6906b013402782c0906712dc51682ff12e520ae23a8bb0904f0dd478c48259c9a38c240cc0fd0d51204623c8475171d203e83e8a4105b62c62406cec31d162b8a404c06500d6025c04f8fd89003102c79847ff98163a94600419f8032067c0fe80a68cd31ffc334847920ca300a3ffc8010ffe2ec2400d06317f11ffe2348b928ff7019c00f82448fef0c4c3f9c10b05751f8e2578a788faf0b5c50647a794da284c3d387cf881e39b23e5c96105fe286a3e3c96705fe28823ddc96505fe287a277c4ef0b0e15923d6c6150c26282a3d5ca17059e28b23d3ca79095a29b23cfca6f14f635e450a479784fe1e3e07982a68f1b11bc5194785896212bc532477d92de0bfc514476b94a229ec54b876b0ee30e0414e476d88f211c4533476b92e20bfc5154155812e06140aa4769825a09123b3c47117251c7e4f38ea513b91c76145828d00511c66033806502b51b4616582df11d51ae616d86b88d8b041435ec3811afd1ae617182cb15591ad63a38e7f1d4a126458e838116811aa60ab815b01660612351ce150775125e24b82c484df0bf413746a195ca2b0434dc7471cfe386a341c2cb15e91a061c081d88cf70f9c5d3467789de163c7ce8fba8ccf176c1858565092a192e0f887d68bd70e044d145a182ea0cca2a0c4b1167114c61638ae48a230c4c84944ff8966423a27ec23b065913c6208847d086913262c585410b650f76299852f07ba0dda1f4c30b066d0a763a38e7f0d4e1c342578f43202e04a42ef85db0ad23ad40f8829c827f3d1c1f481f106161f5c09f44c7881e3a02262c2850991126e2c486190c9d04fe1868ae5027e2b6a1f4c5890ac6176432743cd86263e543148cea878714e43f943bf8c0a1a3c3538e730d320a8410a806d1fe90e9631083a18a7218e219bc2850c461322184c029051641ba13bc16d044d09763138f1c83a312c474f41b986260cc20a3c2cb15d104d637586e31cd904ae37186ea80f32f042a38bb4806708047ca401b80d60004304801b006601dc51e825d07220d3c1a68027071e0f641e68e6100ee00041bf8605026a15fc07f82e3028e01e4095873d094a1dc45d28b991c52384a03cc38f07b20f3407f860507220d3c1bf8b6b05fa1d1c73f8079074233e20a3c0a518962d5c637812b075a024c6198c6906362bc40e8877c826b181412e839106820d3419b8015004e0e3c1ec83cd013a0294730807700020dfc04481b904020b8c5d7813502562e945cc8e130dde1cac18189b0826b31744ff8c7917ea06a409a84af028e3732101c2fd06062672089ce171efd03161658af0811f15f439e4077800201dc047849d0902037426f408f80ee0004730822f071e0e4404e83d9004e00541a6834f075a04ac0478645094a021c0db837f022609dc1e683d906fe080c06280ff045a07c44a98784818b0f341ec85cb0a721804254862b06fe0c2406284c6840721c41018305045a07c43c2411394722eac105807d0c0a31445f588a718720c1476b408f800201dc117838f013a0e4400a834d0682015401383d90c12191c2bf81b9069e39841d68093004a04ac086837f011e044c13bca37146a12bc03e8a3a822710d4232827706122e8c25789af0c020c0c0d48e971ae6044c65f43098c02163c03e8035095e12c418189d284ef2eb4300858f006a0c0c4d5408f811e18145d5820b00fa31445f589f318720c0c76b426f8606265a106c30303520702105c4af1ba9080e3008b7510e20c1410580350b1e27aa047ca7f1512023c534412b88fa2242047c4b100f901de000860900d6006c03b8033893a0374271822f071e0e440528027004a00541a6834107860e94019407784ba0e441a7834d004e0e3c1ec80a5011e3984000860906fe01dc53e8a87095e01f454a825903122a3c50b85f30c4a29c470986ed0dde1c343af8f0f1f363a2a03bc001025601dc0fbc57f0273182477e407784ba0e3c1ec83cd025603fc3028391004a0294047837f00ee07c438f87850f9e2fbc6338309095e09da095c25d011e00041378391069a0d04252843b004e006c00a8f17071e0294100834f07b23984304806b06fe04ac0fb8f9507d20c2c1df849b04060c0c09c89fc840713b4302868f0d4e1d1c101870d1cfe131467f81a901cd07de0138609041a181425b82db03ed04ae302802717de27e462b8c6702560c0c2578259031238ac312840f187d0fa673a8149066109be12e808f09fa0e44012838f025e009c0528201069e0f64730806b06fe09bc7ca8e7507d20c2c09584f1093513f61828303107913c6302865d0d4e33dc10187590e1a33fc10588b1095e1922272caed061a2d42264cceb05e913162f19016896f0bf418189a0893704e462c412b98ae319c0958c76838f189c27b85fa82670c6c73a40e5896612bc61b404b80962d42047c25d07220d3c1a68015004a009c1c783d9079a0294171801b1cc20004304837f011e03fc1e182011f2a04cc2528f170c8e11943c780e5077e17fc7a081c70a96238a099c38f014a0e4401383d9079a03fc1008f95069e0094730806b06fe04bc73a83e9061604e44b68851150229dc18384af1d65023e12e839106820d34013838f079a0294000860900d604cc171825d07220d3c1a68015004e) (ReplayFast.packedGroup 6 0x1a7410b806d0e161a9c3818fb50ac20d4c6348946848f180417f865d0c7e1ab434e82468bab19741f2c63f0d5a1a7411d4045808a04a4253808f07ca082c2ea8b6118aa30f430c8ea50dde1d7c048865107d22bea2eac3e5008a04a41058c4319d6282c35f85d50bae1254377875f01221934328858919e70c2c19b8af899d7082c4f08c5318520bfc0b985890c3219343ac87610d2e1abc11d8c8985b629d2621c20b167a0efc5a44b43968630ac56c8589066e0c2c3294b438c323b0c326830b0b120cdc5744aab80da0d4c1bf8c688da30c0c11843e5808a04a4253808f07ca04cc3688a0b13b62794752817308de3f02505c1330f72269c3fac6191d4a1bbc3af80911d8619341858589066e261a3dcc13313a6278c0b9846f0c3216243dbcf9109991b460998993133e0efc4ca43e58c02011409484a7011e1b441f2479f82260cda368c2ff0cba1d1c3ac8e7f0d7e1b44048879f1d4a125457085db1e560cda3cfcc2d0f1b05cc2378e968da312bc2588c2c8d7f0bfc3a38e7f0cba1d6435686a70d32150404886731d4a12542ed8eb50c9a0c2c2c4833715bd19ce17f865d0d5a1a9c34c81731d2e08ec2378aac8a830bfc0b9823b05b61e121f2c4a7011e150402f860107ca19743a387591cfe19e41df84951682176c339467996722d3430c86738b1219321f2c4a7011e150402f830302360f941df87ba8a83017c5a18b4f081e3a9437586ef0dc61d7c7368ec307d22aaa1f2c27f00be046c1df8c43054e03cc59443bf8c32103c75286eb0dde1b8c3af8ec30c9a0c2c2c481f3866e39b4554411b80be1edc59c8b4d0f72186423784ed0b1219343ac875f0dfe06ec37c8cfb0ac61334265820903e605a40b883e51f6a19cc35f811a848f05cc11dc2550652254c577870a846338a475241858c32186c56e41618c023252099c4af1dc102b630c861b141502560d483be808b011467f828504fe1b446444045808a33fc14286d080bf12bc2a0404599fe09fc0aa82850976129c0478785008a0c2c17c8e750476091c3fa8a19061a256c6838a14808b33fc13f87850c02129c0aa828d050a043425d808f026233ac3cf878d1b0237c46c78133008a03240b0824d00be026c05282310cf2382c0c284050b2236a470080ad01291e7e67f827f0c0233ac3c2828d050a04340aa85f90976129c04784851b3e04cc04d818500aa1e7c2c486530eb206ec67d81f105f2093467981231b59341e2c482551bd533fe12282fb033a33fc04988648da30b6c3684cff848a008c2f882fb080e33e44324cfb89da159267cc10b058133de17e8303133132266448a2499d732443be89fa8cab163c32a4cbf835208543838ff099373f141224c959caa408a383c69d0e0d32261678a10990f23541698a0498d30f8c1da41bf837e376209ac1351655318e50e82cf1411206640c824498c304ac2214c5b96920bfc4f04c519e1640c42b14c43881a310a4a7c94f0929310e24a88eb91d61baa61cc42910ea408a4dbc601136e0c0c0d48c219a861a3a5d7cbaf162930562328e9897d711f43194073881601ca5d7cab5058e28f23b7cbaf14321dbc5834be585b6292a551cbdd15452f8e16d8a788ff31fe43474bdd85b628d2551ca2105962a8a5edc2fd05fe257a5d7ca2908ea0a4c10181368edf0e043b7898c975b0b3c5744b538c02249c1ab90230e061a9c17f89a896970b9448f4aef8342396a523c1a51419211613f8a47159a0ae61c083571a620ae436d81290e1a211417d4ad186860d92566cb1105ca246a523cb0705ca24423e3ca7514ca291c3e38abb86ae2002556c2db14c92a5e30e8e2694ff2cbc50e89910c0212a2528c357026d1f2e17e87ca826b2a84594840f026929364ca81a51205066e12282fb0046066a513ca9f163a04d625681351d4927ae206860304fe036c074842513d604a412282fb0337009c20d819a943f18040304a0d86ae34c443a850893e7180c1ab90870e0a1c0c36e86a70846102c44a486f967a21bc55349eb8daa1b7473f8ea5163a1b244dc49e981b6119421249c1941e299c08284b31afd220e0098023110516560ab8159006e03f2125c24b0b2926be2378b80933711ac5c9499796d20f9c5924985829a0a9a4a9c30b03e23c8a4a7c8ad0dd5227e36e889e928f095417f8fde924f249c1728b1e9287251c1728b4e91d71b64449c8931fd923a617f84751d3123961728b1a91c3105c2fd48c9825220da45bc8af106d22ce257840d04fe11cc45686eb0eb620dc74e88af82520c2c00248ad8db2227a454c3530765001e39d8006913304a444c48a78c1e0bfc74b88a3864a3ad244fc893084922765d482e9161919ee5b989a9161a2e9c33d889785fe225a44dc27f1133399c72d48978b1209547ef489596720bfc4e9489381b60a9a448ca37146a22165188a3d1432257c17f83810c060a72441c0fd02b522067438d3090ff2b64164893a90fb2b2c164893090f712c466d4877957e0b24493487392fe0b24463487195a62ffc207886f895a39b2436c5891a31219617d8f7905ed218637788828a9b09542a685b490bf0b6449848198026008c40c46a1959a1a842068ae490b31c8c39081bb1c2e193432985d91f39215e17f8a2c90a7162430d864c909f036c0ab40af815e28aa426c6810f95212e0718fec9093103424a415b82ae)) (q (ReplayFast.packedGroup 6 0x2c3409a813313a6259c30c82fd1d6a0c2c186833712fd04d630082ff0269133e29c8c94826b19743ac85410a9a04d419b830b1d862ab2081c11b008a040c26785d51c7e12bc35f827f0c021b4c17f89b102aa2692369c173095e1dc474b847517151afe30081730cf63a5c17f89a28cf711d45b7467387022fb22eac6010baa12bc0b9867905fe04f44ec840f048e11bc73684cd0ce6261a09ec173095e0e0403e867b01221afc4ed897d027a275a35fc46f1f82384a33dc7590ebe1ba437c8e13099a276c68b89d68cf305cc257865d1d2e1d64232846f01221dc474d8ade8bab12bc0b985d51372103c123846f1cda13344bc86738f3e1bca2eac17305fe0b9474b846f1249133e08184cf05ca2512267c0450c02133c71f8927020609fc2ea82ff0d4e2e0c2f5c70306d6421a2eac4cf008a040c71f8621139218d429c8b528b73036c0d082a8899f040c13f86010a821534267813595b204d44bf454d861a186c0488eb50ebe225437c8e8e8a8312c4172893a826b0bfc3c64103808a2c340818e3f162a09fc09a8155161104d658d84751089040e586827f095e04d45a08619081e11bc1238e6d08862aa4081862305820a94153830980763b72123c619095e1b8437286e90ebe3a944578650826b2c34022827f09da091c1c08309026a2a74267c623077f0a94153803b01d20e960858edd058104d6257807d04fe0ab430d8135094a03cc35481291e861bb4377870d0ebe15a44a9865086131b4c15c41358c0e04d459881290c3e066a123c27f0c0e2c742378247153e188c15388fd01e627ac4724247963a103c25782ad1cda289c37281290ebe3dfc002411b8c02011408d8247061212bc1df83a5138625bc1f3820302e6133a1d2c60105b60e9221bc4af05ea0bec18581291d6a0fa62ed8494874b12bc17f865d0eb2336c37a8255149e0f9c26585b908ca14e41d243bf9a120bf442642f39d4a0bcc76143a5886e2a421d0cbd5158a0fa47614309808a2e9430085a90cf5091e58683a5162a3424181884c82371804022811b022638fc4648247134a0c244e183e706ae05cc23a83a11c790c262f581d88227011418484af077e15044e189d907ce044c3fa4541895e16240ec8381137205cc23786190f6d0efe13f88990d7d0c263dc82ff0ce6197431f86ad0d3a150208dc11b1c7e0c2458643a5931e1a044ce4309895e16a45848309164a265c1ab847511010e867428d30861307641c08b0682ab11d415c411b80be046c0aa85a91682265c1df811388de132c09486f3022600120aac27f03b20e0458e8899077d046e02f8601132a19e408d89fa808b129c0478045074a05545b08c5513ee12bc17f830905b62a32184ce3f183205cc301879082ab17541d284a7008a05543c38c8906122a2c3028cf715f50c2625383a50baa01140aa8787135a129c6448589095e1994310860705fe192c3de841108fa13c47a880eb01e20d7438e830910b20e842a647bd85b6296a3c3c6210c0e2d7c5a487bd144a12bc2c4860519ee19743258759165e214c66d841108fa13c47a880eb01e22a9c5ae8259061117561d284a7008a38fc58885d50f0e2e1a40cc4af11d11e1e2578c688c9712bc301865d0c961d6413845d593c2301c17f81730c0617521d2c4a7011e0e945e084a7011e01141d289430f0e33ac0aa84af0cca1804549881912e205cc23a82fd1d2d206620e84ed095e180417f86c90cba0a7432586ef0eb2158441b8091025220641398285012a2852549c4a7011e26cc25786010c42129c047860705fe197435387590e06192467f841108fa13c47a880eb01e20d4c1ae8fb5061206a45494cff85b62982675c60114562da44cf830303521a9c34787030db23ed41a984f110962cd23c3c4a7011e01141d28943095e38fc3c3899f18d2273a3c8c4751d2d1e1e253808f008a38fc13f83a5128618043c386c90dde1e445f1c899106d1e4617289368f0f129c0478b17074b18042538045074a33ac5f184af0cca33fc685879112de080c32e87470eb239fc0488cdb130e0a1468387871399342e5f18ceb074a2f6c684c6010cba1d1c3ac8e7f0de2199a67fcbe319d60e9430082ff0cba1d1c3ac8e7f0de2199c57dc4af094e19743ac8cdb0d1e1b643a38e7f0cca01140aa8d0715f633fa683c621094e181c208847d09e23d4407580f106ba0c245dd4cff85b6297a333c4af09da162432986670c992f8e67583a517c60b6c4b34be3874a33ac2538be305fe18042c48035128e06a451a4ceb874a129c0228e3f119212bc12389a518d305cc23a84cd0dea310e36b86e915f73fb441b894f81b604a435448c9848e26a21d2c3a513191e1e4648818874b0e940aa8601008a2c343328787129e28a41818a0b81c6401a4a7c045074a055458686650f0e180427685890c961f761818a188c9712bc32e87470eb239fc3788653106e1594185864a8f0f2c543008621094e181c584841108fa13c47a880eb01e20d741848a19162614ec25443a5931a2c540228e3f161a12bc58486010b120e9432e87470eb239fc45b8652874b2c34257827f0b1221643c383a5041f13b42da8207041e1f7467d43a5874a01123c3c589094e011471f8b0d095e2c24206827f0c42181c23287870252253a3c3c6a905f6326c06d81f108121e1c67d494786fe095417f86010c7e) (ReplayFast.packedGroup 6 0x13c41bc803d06ca03ac19f810908bd110651a8475081a13b45178a0502aa0d5c30d82731ffd0fae022810304e228f413884a7011e0fac3658a3f12be2814310858910a61d7432f908d041d0fae2578a3484e31884303827f1c7e226c15282a70c6a05340778149029e0cd41988647047e050c2e281b50b0609b4013809d06ce16341da4103808a040c0e1820b04e21b2c1d683030596260a1d6ca69151628442078e6d0dc21b94374875f202e214c1c08a8d03e6292a138ca75060627820e1c0450d9609fc44d854d054a0a9c09480f3029212ec19a833100ae0c2c0e1820b030a19443ac86e910923a945fd41c395ce30a4105900a8207011425d810303b20fac23084ed0d96153413883030386006c1d681a7052a2314257863d0c32103c39688bb0dc239b21d6c4af075a26e41c081b31b910eb625781b31ae637241c0810512f1070e365854d0c0e160c77e81c284e31b2c2a684af075a110400d8271034a25944b086c512b509c646b82710d790eb6365854d095e0eb400d81b31b9217541c08a448bab35cc6e48381020a281a2a6cfa1021a008c146824487d7040c0ec804507d61186365846106063ada230c4af14da1e9c37286e308de1d7c37b84cd1d9632421f5c10303b212ec02284a7011e1b2c02d846107d515067e9885287d7129c04784af0d960eb418181b307d635cc4ed81051311070e36581c308c30a64220c4410b1225c40d288e6888302b4257864d0eb21d6c0dd86e319f608244b287cf12b5070e25786cb075a0c0c0e183eb83660fac6b941c393b626240e189ce87d70fac462897d0c360e821f5c6190742041445d43ad895e1b2c05681b31ae609c41d08a6f020a28521d0c5890a921934190c74d1fe109c6468810511b5076602286cb0c0e09fc44d82a5054e04a40d0814f01e605240a6864706620cd4185827103b2160c2e287ee84e312bc0ee87590eb61ba4371884910e107767618e8b15bd07660478335049e0cc418584af027a07643ac86e910921ffa0eccec31d162b8209ec4af03b216241bf865310b216dc3ac83e30dfe07741da4103820604f2123cec31d162b620f9c4a7011d068e53c830313c504f651a83031351044e4298b42820712ec02286cb0c0e09fc44d82a5054e05347d081a101b6053c07981490c8e0cc419a830b049e015c08981030b06171431a860d023619443ac86ff027a421c56582d3126104f65e68f13178d046e2588ad905a624ea081c08f02063aaa089cc2b1e263022081c4ed0b12044c32988590eb216dc37f81bb07c6040a089c4b11721040e7da856306a6024e1bf83b480fb33ec34f8652808b0114081809302262c445d0811b095e2f9403e8a8b13ea181432e87470eb239fc0488af9050a10dc0f8895103460944711407d895e0e04340877100fa180c3028a8914b62fac546413384e2159208dc11316222e8471f811b0da6180c5c3411b979219ec25781730c063a5a089cb1105fe26b2049c045020612ec089811b0266024c105813d03e6181454583810d02322c03b8a8c83e719743b88759187602446798ec2827b2f4452586190c0a3ad4185830d066e2b0a049c0450206044c25d811b026609fc105813d03e6180c049878f182d024e2eb8607070201f480b8c8b0dde0e441a6834f0ebe17ec04980910c3e2bda0f9c0450206044c25d811b0266082c33c813d84fe2f440b9846f1d2e180c3c78bc8826730a41058619026629d43028eb506160c3419b8ae6826709fc0b9846f1d2e180c3c78c0682372d7c5918b490702082c3b88c8b03b201f41c7846107220f641a78b61075a2d72089c10319ee044c51282ff12d5044e0818c5b0c7a0114089811b05fe26fc09e89f482372d7c59e8b6116460e04105840f048e01f443786231905044e081804502262d7c59186811691040e02286010236040c09981f306420e841f5877116950fae30087471cfe18fc34e8441149e270c6f08285086e24ac0f883ea8883110416d8960888318042578621145e12a429c8c150c710e863e582fd05fe1dac3be84af0702221403e847d0c6625b2190c0450236040c09981f30c020c841d0877116290e8659284cf0ede2c6a190c0450236040c09981f30c020c84181898c86430c84257876b14520e04442807d08fa18cc2204321931e0c0c50d41f38c0207cc1d084af06421dc432e863f0e8e1d6434e8e7f012215045368adf050a10dc0f8893f13b20fae0d483ea8a8318043a38e7f0cba1d6425786191d860bcc7098ea50c9a0c2c20381350252161419b84e909d60bdc5808aff0be615442974321895e0bf417f877d0f761dac1c0807d1c2625b437786e90c661d7c37a84651d860c8426643eb84a2084a1d0c1f30c021f2c32e8759095e02441d084ed053a04d455e89b90c4618043e5865d0eb202441d0864907d6124684684a8826b1d1c73f865d0eb218647618ea5026a12421f5c3eb0ed507ce2a0898d095e18042a687710cba2d043708759081e3b0c18581f28a9b1804181877d0f7613b41c08619081e384c37586ed0dde1b9c386875f04e615a47cd8ec28a8312bc3008b25131e2c7450d84ed0c32103c1818eb50d6a389c09ac30b02523512099c9a9174a01140818133161a0bfc5b98135099f188430084a508fa13c431c8353099d04d630082ff0d4e1c0c5c1908703522242099c1030c02))))) (q (q (q (ReplayFast.packedGroup 6 0x12cc0818a49070215344e04103881e0c0c4de89810702091c77940ad8d960c74056810281d713b43008a7313be309c57281dd0352186413a8185094a03ac7134163828e04fc36580450c0e09fc44d854d054a0a9c09480f3029e052432383350662160c2e285bf06163a0c31d836908ca058c0e18bcf05722fe20b1cc2715ca2f646028c49020a0d5c2c78d7a828f011409f86cb094e023c0a380ad05e604c418e810389da18043a38e1702062b6c5338c350c3609d42c488531c4e123c01a41038e8e39fc70b8619081e12cc7178e270206193424a827904ea164c0b142f389da29cc4ef8c2715ca06a430c818584ea18043478e27051e03ae2058c04815b13b430081dd030a25a45338a85015a12cc2c4820901d6040a0c2c30313aa26040c289ee815b299c54280ad09660e8446f41dd94e60c0c4ef4147894e023c09f86cb008a09fc44d82a5054e04a40d080db01e60524198830b028e070c56d8c3517f2186c2c4840d0c9e1d6437f86d71fe2109429c88028387186420784b31f5a19420a3cc2703ba30143ac86d71ded04fe022814704de04fc19b830b0c022e7c7178b92827f0114300814704de04fc27682f305f2070c3a382c71cfe2b0456d8381098d0be65398a0f14ce0c34717413f808a051c253813f066e0c2c17c43a580461da217cc4a7011e09bc30082f90e8e385c16d8a6709362a12137c26f083d0be65a38b3b14461864259826f1d6904fe047813e852b13b43ac875d0dfe1a5c0dd865f1f6a085c2b18aab0b6d061630c840f0966110209fc4ed0c020bcc09f896913be275414a8980827f180417f81850d921d1c3778e170de204fc2c489471a3206a450742f3968e2cec5118aa5052b1864207826f20c10776613849b1899070e2988a72828f09fc3c781dd04fe1804022814703860bfc14a8623054a0684030853905f1070e4ef89bd0386272a14ac04504fe07740a386010d920bfc37782f3052a04a443242958e8e385c3508295107202442598bce852b0a545fc42f3984e30145ec840b08d602120a3c1471659077613f878f094e023c02281dd074a226c179812913be272c4c089d513de162468c840d09663eb21d2c27f0c0e188c0cd82a5054e04b401d83a485f3121431c42f3808a129c04781dd094e0bfc13f86010d921a9c3a386ef0e1a385c17982a50342251c09f42f395e6313461a8295896602420eecb4716762cb45ac840d0c3212cc2c4864d0eb21b5c3748ef7129e12520e1c9d508d60ae20a3cb3b08d6051a0c2caf3058e2a120a3cb4705722c82089c4a501e61aa2081ca0f10a62a12075c69f19f500260828008808b0114365810304e2044c0758a8b05962be2075c113008a040c13880eb0d96066451c86050d1e1b6432e8759056212bc3b8884b159e2f2442984a7011e3062089c10301d601143658113030a1804365868f0db2051c425819905962b4a0c2c6010c42133c34786d9030a34243b8884b09da26dc253808f05962b520c2c185035221ca0c2c4ed1a85044e3008045020609c407586cb022629e43f187a91426186c75a830b030a066452f41858e8e39fc41b847502523a5c17c8e7502ce13f2089c4ed0c020114081827101d61b2c26787471cfe28d42578d090ee2044c20688370252281432e87590c363a2c713830b1a89044e53081f31485040e07580450d96040c0e181130c0a061462981dd1875061602286cb01d6040c0e181130c0a0614105829505630b2c5734295853a19743b887590c9a16242af813517a207cc61e411384160eb453a410381d6011408184bb02250a3e13a8601048e076620480e682271b2c0ec84a50226051c14782cb15bd0a3e25786010e8e39fc32e87590dc2103c7528e1305e604a409a81f10bc2025473689868227180436584ed022634243b8829d026a0a3c0f982cb15790a3e1658ae082271b2c43f86010d4e1c0c32e87590dea0a3c36584b102260a540f9801b10ee06cc0d38fb51b920e5c23784ca834f069c1d3429585962baa0ecc1d90c021b2c32e868f0dc21d6436c829503ba212c5ff41dd8d9619743ac84af03ba0c2c3a38e7f1d4a0bcc09480691d8239d214acc2b15d2302430c84b11d86119c20582b083b3180436584ed0cba1a3c3ac81d903e60a542578771053a192409a8bd31372187c0d48d42852b18043538703052a274c5fb87c117990a5643b887d06ae119c40041d98c0219743ac868f09da1b2c0ec8d09053a04d46008ae1081a34520ecc4ed0c021b2c43f84b10226302c0ec8aea848f09d430e86e683b309d430e8ca08207180407580450d96040c3c281d903e6197437082470c0219743ac82950c923a0c53b42958c0213b43b8829d026a29120ecc6cb015a180432e87470dc21d6473f864d03b2091e3d38a7883b31804276858914f629bc08dc40f026a405a081c60101d60114365827f11360a9c0a483310616076432e87590236091a075c045020609c40758a39060626b2075c04502061b2c1f5846101d60c0c2a089b106062694276830301c60a547f686db0e06421c4d14541860621ca230c3eb0606011408186cb094e023c0cc89a9136212bc181863d09da269420689b312ee186c220c2750a810a5607183030c7a069c14a88c7117610347f6861b1ff50fae022810304e218f436583eb01d628f42208a3081d71884252841108fa) (q (ReplayFast.packedGroup 6 0x25cc4ff84ed015217b4142898b13ce103410986eb0e2a1d6c3b18667070228040ee89c48153006c4ff89e7081a12bc0548129106e1bac37686ef0e1a1d7c33b89fd042609744c5421384ea186c37340a9896a0bdc4c5830b04ea186c7e98e8a80eb04f40b48075050a17b4139860101520c0c0d4863f0d4a038c15040a98036180454c8a1709da186c53e840d095e1b9c37587150eb6124c3338381153607745294075885604f40b4801b0c0201d454c8c5d060612bc32e87470eb239fc41b8129096a0bdc581830b1d1501d600d8601026213b40548f9503e2101c10983030cba1d1c2eb87590de219dc03a4213896a04a47ca81f114fa20dc376870d0aca1fb46f140a989da006c300813108820c0c0d4865d0c7e1d1c35385d70eb21a9473f86f10e0619dc03a81f1086e2bb413a861b0f420a8203ac1a90c020c0c35387031f6a0d643a386f10c7e1a7425484ed0aca1fc41098589015201d433686b103da153a220c01b148110ae09e816900361804215897308ce279a215c01b027a05a42ea8273050a118421586010b221d1c73f88370252103427684411c4e129c14e864b0c36158404a8a168bab006c300813d02d2164434786d90baa2a644258c5c8bab180400d813d02d216443a386f11cfe19743ac86770bae17542208be114a62fcc3258837086e12a431385850252101c29c852f033a09122eac01b027a05a42c886010e8e39fc2ea8129106e2ea22eac01b02d20e943fd82fb1cce091420385d48baf18043b882f3035229f2220c591085619cc2208b268bab13b430085910e8e1bc417d81f10aca161432e875905ee0c2c761819d002619dc253879b033e175c2578eb50c1a177404a8f2d0baa378a2ebcc59104e30ba2eac3750a6d164625b885682d305a400d8bb082d309fc00d813d02d216e42c8898b13ce164c36a88928b7309fc1d2858c8b2304f400d859118ba2c0c25784750b261b5437987991fd9164e2578e171cfe22dc7454591827a09fc2c88e5b1cce04a447588368b23006c09e827f054e11d472d81a10c16036c2988be103ba317c26589488a630d5c0fa9086899716242a4806082d304f413f801b02d227fc4d0847502e6279c2578155099a271437a84a7188505a600d860102d22dac40c8c5c82d309fc00d860102d21b243778be305ca25220b8c4171f4905a613f801b0f8a1f0c5a884af08ea05540b880051e4604a40f888370dda1ba438686f502d233ea0b8c27f00362d440aa8475095e1f0c3e2830b113604a441b86ef0dd21d7c37a865302d3133426585890b2616440b481710ce108c625788371d8e3a2a09ec6010036304c4e88531027a298c18185b915ae12d411883cd180516e61648938827b14c400d8c1304fe0e94606813d15ae16367ca8313080e131431487f6827b12bc3058c2309da274444d8129027a0c2c79181f10a8230940ee8bcb070236422a0c58910a6082634f8564827b04a430d84af04fe182c3008e8b1d6a1d643748f4307022f2c25381dd184a162403e8209040e261409e45318036304c4e88b3705fe180460684af02e6204474b42b1856229d227ec3cd0d05133e4558d9c898f151c03043c985ba0f2224dc47d05ba1e7223ecd111441119e25b8a0a88c333f454c44418cfe294a215c04b14f9107e15c898e87d71034456420f86ae0bcc2dc842a840b2bbc13c40618c02083c32e874700c21c8c37885b5040a33ea1e1c2cf16d50eb64bd82cd12c5083e10787230dfe06ec7f8820919f50e9e4b182dd13210e862a5827886ff0ecc1bf8f1486d318041b484ed13fe1b4462e436986d20c0c38f831d13150da6347872b048e1bbc7528aec863b091c37542f983520c0c32184c305e718043fc4297a0ba18ba118c1290462303213cc62f1c4a3fc2137c5470c5e1ce437f86d71fe216e421241dd8afa38b20b1c61d020a058a0c2c875210d058e6308494822721d47da40c58e621bf2056cb1f167229341ab840b008b01bc843401b803601145d5401b82261b2c022801b015a03145414113808a006c0568a8305b62d5a056c01b008a09fc0568271113630cc15381290292312c19880eb8616070a056c01b008a27b43008b5705fe02b45f38c4b0e8e39fc0758c111c7e044c6198129028f103c259849481d7180417f868f0db210341ab8137024210a2056c27f0f1e006c02284a7011e312c63689ed16ae0bfc13f86011822103432e86a70d1e1ab434c86d904760a9c06d81250849006e300804509da006c07580ad02c61b2c0cc814712d2277c4de90731396260420680e30c3609d47fd842882c702b4075801b008a09bc267826f0c4218040b189df137a41cc4e58137078632520b1c60104de1a9c3818b8502c619cc5ba416394e61f045ec40ad8036011413889ab04fe188430080ad054a068461840eb8036011407589ab028f051c51b81a90c4213b43008c20828f0c0c51b413f88fa18e2081c601128e00d2075c01b008a09c407589ab094e023c0818b5905ca252a081c4a715de180458789470b1200d2075c0ad1355039e2a48257030e3fc2056c2ff161d006e2768601008a04c409f86cb0976051c0b180eb015a006c081818513aa2b6c5338bcf0352186c13a83810d1e389c5f6840917f21294073418589da180430c840f096638ac14b8a488207040c4ea830314cd040e36584ed0c02) (ReplayFast.packedGroup 6 0x60e5348105142104ce000807505ae067202fc075000204cc03a800100be11e423682e31449017e3c7805f00ea00040c184410c52116421b846d8bfe0b744b58a75095e229a22cc5ff133228945a483030c1e12bc0548eb488831c6c22c443788e62e1a02fc0750bfe0004220805f086e11b453444418f1e01d400082110bfe060c21b805f99ee0b7459e8b4900be0c3a0c1c2e9030510de2ff896b144a29a425888a684232e542368bfa833b2b3c4598ae683072cbc4598b4882670a1413f871b190901d6000801b03062a3c03a82850002006c10840758002006c4fc8183151e0c0c302807518ae12bc3b8865d0d4e1d1c5f787590e1a39fc117843718f607c42c48132830709fc0ce400188820b8c220818300020a1400d84c785962c0a220c183000209fc51e420d8d86297a104c60f0606394c166854b11ed060e106818300020a1413f8208858b0b8445d420d85c6060e1068075000209cc2fc801b136a12940c1420d800209fc220418389da1804106400180360004162818305c631ba215c4b3061d060e215818288cf3e5420383a50fed060e000801b03060b1427e82c50002006c4f88303189e30dc207846715ea187426344678002006c2338183189e30dc20782c513e20c0c0d486011f2a12d420381290d3614440728be90c4e08bc6358c710a763e343a68648898f13b43009060830710ac16280010036060a25bc6250bf612b627a906c892f162412a82950c990c3e207872b1c5e1bbc185830f0929119e03a842b85c60b162158001058a119a230c1c700510b163c782c50002118454184970b720b5c57844978002118416282e916ad119e16283a505ae1634507446188c2000451b446188c20b1400082eb08ee24ca230c2c50c1e000421585b9054a068413c854b05ae23d2215c2c500020ba458743a3913e1b221d0c35d08750b16000801b033a2a1a0ecc03f06ca009c0da41c19d8a110a0cec78f00e904d630081c0812b0b5c4bd4001833a0002003c2dd1325000604a8479000100162c484c68003076409a8095000a0004162800686eb103400142c585ae0f3450940038e721cdc3748e1700061252003c0070466407a003ca6d0e721cdc37486df1d4a1d943d34001858a076404a800500020b5c1e6895a80030b140ec8135012a00144b284ad0c260004699897106ea08bc7c2800712c10b160ec8095000a183c14782c506e9001e1c0800686eb0e940aa82d711a10da60f881bb19f50b161e68208851f06941d0420985ae2812000c1d9074a00040aacf95080e1fda000c135097602542578d33000a006c243854d1b0232340008a09142a05540ee8a068003323410481dd000237fc1c08105148908260828a6e83b3025423c8095000a0764174895c83b304d404a80050c0212bc4538a1882fb0ba40be41c18c5a12a20cec2e3012904d604a800505c628d204ac005003601d409a80950c1210442528601095e29040e08129136a06a4181868f0e561bbc0ce84948383180417b82fb19360c2c0f8860d0c4a194475a8759060606ec4ff89fd0b1e33ea08dc6b90f55025609a8075094a006c0028601012a046c7ca84b5080e04a428885f10c4e12bc0ec82090dde1c7c24a81a90606177c2f181c084131d7c395830313fe19244fe41d9895e2a645388a9510c23a9208dc13500ea129400d80050c020a3c094811b0412311457189dd09da09d430d81a906061a3c0ec8e26823712bc53881c31d4a0c2c37682f50e1a07c408d428f895e180417b82fb061607c440687590eb606ec32e811b060627fc4c589dd09da103c109411b9532285c27685690a820e0408d8a9a8413103c1b4411b845e294a04ac13500ea129400d80050c02046c25b868f0e8e39fc257843703e20254094871f092a06a4204819d8bbe0e8a04ac6010cba1d6417b830b1c5e19444ee85dd0129046e3008a9912e628b453884ed0b221b24377811a826b006c0028135033a29f416583cd15d9067609a8075003600144f38c5d185e13b453e81a9060612c40ce8aed1f2a07c420385110c4e31642c782090c91067627684a50c020a3c3474135803600142b38a7c800b006c3c78075000a04d445985b9033a0a8616b8ae8853b042c5a281c30616125a12ec407058908165a282ff13b9067e5a882ff13cd067623988b30c1e08142dc854b05ae23ca09ac8b31139001603a80050b7204d409ec2d715a504d60028075027a11e43078134827b16e42a582d711e1001603a860f0bfe04f46048b33139a12bc17f8eb50e8e0c2c1868e7f000a2b4c0948ea517fe05a631484c4827b01d423c860f040a152c17488fe826b0dac13c40a98616131203ac01b00ea319c4fc8c1b18f2180c054827304fe0a145478afd0606186c62b840d053a1b3c32540a9803601d460d860318f227e463380a916c6315c2068135151e0c0c3a3868f053a192c73f855f106e084c09484b515f904d62578c790b722bf423a85930daa1bcc7f684cd01b6059c1548e67025220dc11886ef06161d7c7918853031e31ec100825f066502a660d860318f227e440a82ff0d9219743a386ef0eb21bc433b8c7718ae12bc3b8829d0c9610dc41b809117de157c09a85850b12101c0948afd094e30fc63d8e67048a189c2be8013004e067429b83750d22067c03d86a280eb006c5d88169003604f4300842b00ea))) (q (q (ReplayFast.packedGroup 6 0x2e22004cb8304160244615800915d102463318fb480ff00040bc84a10e7a1fec122901d0032027475840338c0200cc094809100fe028c0cd80ad168227645ea82ff14a102b620686010966125437586d91a620d5c0758b2481472f7c6158c0903462aea03fc091006604a400084a10e7a160c1d2810b00fe028c04782931a621b5473f814703862762051cb4d1856278c604820b0289024605180ad012206745948a5505b224ba048c0330252180404882b9160e03ae3e5842a812302440758336812312cc207860102661254377875f01221b244bd413385622872056c0ad17ee274c5e68a65035227ca056c1830816082c05681650265060e595885f14ad011620581a90089028e01981290002128439e8583074a042c03f80a3030606240cec2b916e1062659482cf1591060e30084b3081e060c15c82108307103c25984950dde1d7c0c48091030625ea0c4c40f02c62a82051c60101462fdc4e98b39112a2f3436486dd041d028e051840b033a06244dd419d833a0bfc1058f30833b2c7c0c4c36b13e5028e0ce8b2a80ff188c19b83190c6a0a9416085511f7d01b620584230bd61b6a019c0010942399c12282a51105002e3fd80010942002c036817903820fdc2be84e3097e028c05283d707be0f6c1d983b900020fdc2be84a102f2138c0ee85e71cd201fc03d8e4906ce1564013803303110706036800102f2180425081c1184627fc6228c5d085612cc1818a990b72081458141c180da2ea403a81c1173909d612382750dd6179424a86dd0252213c21241c18c3218040e0842b058e162450083031535085630c84ed0c02309453185890c9a1d643ad81bb048e33ec1cf8ad6838312cc30c800102f212842dc81c1058e16241028b048383309456b8589020a18640e0864c840b102c30e810502c6110c09486e102ae1b5c682406d8c0201b44ff8c4516d60bfc2158c5c80db1fec00082050afa403c18e857d201e20cc1fb807b00da01d4250821514e2300c4ee837f83520dfa10ac83300da1804215406d80da12840cf89e7100a30bc53e8619035208540a584e3097e0f7c72485cf0a72093c7f88707042d08560d482f705f60c2c0f88215197e1a5429c8e1710250dfe2be86011e621a9c1a9870306fd08163008001094210dc22c8075040a2db4500827b188d08162c482050c320b1a102c9dd168a08140304459800212845a8819f13ce30bc62f82550c32162422c8a7d03520a54327830b05ea07c47b78cfa88b330bc30c89e7033e2d441d280010942040c18584e505ea101c3f941038b120954327836b052901860818f310a020182220c6190c362b8a21bc0010942300c4e88b37184a186417f8c0d0966125c0d081a9054a298a18ec57d07ee390c03b83d71c7104de30d84b3081e04140e0885280bf12ac84d400b874a002c09b86cb031604a402f808f081a0ab65cc831d1569023e5ff82ad15a5017e000800b026e1284047805e86b312fc1f884e6831700040bc84a111361652049c01b0125017e0c5860d0c3e017c5cd883f058d0c762598162855b12cc2078162826f002c09b89b10387180458a827b1731066e59989cd04f62ffa09bc0010942023c00581370336183430f82ad13b61954163419b80021284047800b026e181c0cd8129055a276c4cf81c306160c3419b8988855b180458b8b9b04f70bfc2154137826e183430f805f8b120b1c4d3805f172d04de15684ed0c0e0004250819b02521624628827b1616269c17f894700c2140409b42ad800212840478601055a37cc2158c00855b0ab4306861f0b120b1c4e3805f17f90b1e259827b0c9a04a43ac836905f50ab6303819b025216245c0827b8c3212cc2078fad0c99002e00084a1011e002c0c5861f174a2e9c4d4805f1745062e000817906620cd431a8315028609b484d80c7813a12fa005c0010942023c18e82c7055a188c19b830b161a2e9430084ed086e1e243c589d313ca162430c840b0c9e1d6436b81bb0cba1cb4211842519f60bf41ac8355018e062c13d800a886f2e9c31a85390b120182163cb0d175a0004250808f161a0c7421b82c705fa25fc57581a90b12040a21bc0010942023c21b897f15d6132c4794437800212840478b0d0c0210dc2ed840b185a225418685891fc110de00084a1011e26a430082ff0d92197436e8759084a036c153886d14f50c7600084a1011e302c60489c9099624c2187c4ed0c02091c55842b18c022c6c5998aa11652386c276831c8423058c557420b86ae2dca0cec2cf159502166118b6b17ea0bfc0424183892a1bbc3648aa102c62ca20b4cc2f15762f820a2c2ff100104ce3e38a5680eb10342078c0280bf14ec2c3806080370fe41f880a6800300045d5800100be01d4545801b028901d63cb801b0002017c63c8c17026601d457c862918a622cc54582dd098a0c4c5af40758036000402f8c7900ea305a099c01b0002017c63c8c170bfe27d461d84b102660a1462988b3033a2a2a099c01b0002017c63c8c1715f201d662988b3059a2a2a02fc00100be01d4142827f0305017e02f8133062605a402f8467026704cc03a8001030504ce3c7813282ab063c746413380be05541e68075000204cc0c1c2d705c628420aac3a500be05540008075042204cc10584bb003617fc243854d1b020ac40c182cd13062b740cec303061d) (ReplayFast.packedGroup 6 0x3ffa099c2ff0ce6126a057c0af05f225d2057c6011442280c50d840d0c2a4002054c085050a09fc00480a905ba02bc0a38970815f0b7400280ae8153062c042828504fe09cc00481330c0211f420680a90952151c3ed40a989da18045158a030a8e185414b408580123bec04280090316066c0ce80a903460ae40c482dd12c10626000819b034612840ee857d07ee0c742f3807b05ba1dfc03b82d10f02407c4ad818912d901de2be840d0e72000c36b84ab1a6201dc45441a38c563b7a054c009033a02140c5819b0c020bfc0d182b907920b74517800103ba15f41fb85e70151068e0ce8009010a062c0cd82dd146902a632e80a9034506764c68009010a062c0ce819b161a0ae40d382e31435069e000860103ba15f41fb85e7098a0c2c0d187dd0cb9068e30787390eb220b4317419d833604cc0cd800108fa067415c82f90bf9067620684a107ee2864181837e83370ba430581dd03362c3415c860f051e23f20cdc41f1329062e58482e90011062629c85cb1d9e13142cc8fb282cb059416882dd1425060e4458a7882cb130c514416390d2259a099c97512b903ae16e8a56810b002404280eb0266059417f82dd0c1e391472941338c0228ac59a813316d2267c181840d0c1e13b436340eb80120214075814702c6151c30082ff0fd105a67cd8cfa828f151c6908323011d03ae2a38601026603ac20681470a8e1804002895d0c1e1fa480f8279053e19820b2c2dd12e1058e16e896e828f28a410187e8828b0b7453040eb966a2ccc2a38a7e810b0024075808482672d345a785890a8e386480f830b0e720da417a40eb85d203aa089c3eb15d502b6056897e81d703ac5b4899f0c1e0a3c48640eb962a00144ca80ad8c1e10341374085810a02461748b32811f16247d8901e810b180402589cf1322151c3f4831f1a41012e1748005166900d62078e6a8013002413985ed04fe0a14042803503ba2e3c02584c70c0213b463a840d00c201fc7ff81a90c36262a030c35716fd012e3008a531532285c53e835709da103430d8ffe806b002404285ed00021284075828504fe09cc047804b006a02445e140358c0227446118a6315ae3094606830309da3b6c2c486010cba00d43ac848f10a5012e000828504fe128441981d7015a012c20689b5178a2ebc0308b188207128432383b1204102b64198a2d15322a6c4b98a7d081a0182047c2850bda09cc00084a1011e191c0568bc3000205e430084a109da11045d480750cb2179436a86ef084a036c82f8157076204a47f4909a815b09fc6018c23181a01d42598214811f0a1413f827310661ae43008a7d153229c450b807509da2a5a042c001200a0004146808f010a0a1413f8bae810b00041468085011f05e40c582ef06610216142827f04e60214551808f020602b44c641038be61804248408f811e257a056c2fd081a13b4300868f134e091c4bb408f881a13b43008a33140a286430e82ff1c4d0216142827f0017318c16d8b08801300240198bc3010a002400580330206021400580090066000405681790ff61284402808f02260fd41fe8e71014e0c5419941138b063d34089408f8012002c0198001010a2014056817909da1fec250909b011e12e47a68eb10b05044e4f38be114fa0c0c0d482f2815b02b4081c2b916fd03ae2c18646815b18040cf89e717c21a3c17986d90352083c53e4085801200cc5c7400b801200cc5e180850016028e5c78091975210342768601136a2904181868f04260f3455c408f800205e41d284a12136139c255844d062216540478129012231d453e40918c02103424a86eb1572084c520408f9f2a0c4c12e40859786002c5c789b5000216e430581dd175210342508f4d02f2180404283e30762417c06d84250db61b74386865f0e562f142c485b7040e33ea042c40d000205e4250909b09ce12ac222844d193604a424a86ef0ebe2f14036c8531571002e5e189b5171e002c00083f70afa403c5d48833094201b203fc1131a6101b6206837f1481002e4da8b8f001620cc00084a116322ea42068bc500c31624030400b936a180458c800b081a0e8a005cc5f0b12002c4a4404585fe186c186810280674014000400b834a039a004c00b001200cc0428045188a2fd462e840b06ae12cc21186d51cfe1254094807e808b00040bc8601094213b4036808f05720d5c4f38c2f008a29f2047cbe117ae294c03a84b30c3209d40dc8ac680db00040bc84a10b72023c15c835700da30ba047cbe117ae2b1c2598204810b002c00480331806308c5e5807f0252303403a84b30702386c376870d1e1e07c47ca816315ad01fe00081790942091417d815900263ef419a4033806601fc03a8601011e0ae404289fe811f27145eb827b164d01fe0cf81688067180460189d1166e0bfc2158c0c80130004250873d0b0600cc365807f025200240478091081a0ab415c8b71081a12cc1084091812224d452f82c915a50246048892f14aa0b245644091881e12cc24a86eb061e28c2047c08f0122251457482c914f10246048887f14c90246105840b08461b6c3818fb5034e28d2047c87d14ad002601986cb0002128439e858300fe04a40bc8607066a0a9c15283311dd2171406d81a10616426c741863509561834004808f081a3cf424a408f811e02443ad865081231bec7f889130a7e)) (q (ReplayFast.packedGroup 6 0x2408d400b8c0210ac5ce40098006119400084a10e7a002469384a10be217cc1bc84350336062a004c009006a000c4d88001200a13b4300813712c6271c4bd89c91016103c68a40098002128439e800308ca002c80280850002128439e9005001102162fc828b051a367c21a835d075e3964042400990ca00240cd81628017000480280350006002c0898465015211943008131095214e431d404585ee09140ce82fa806b000c01a8033136a000c01a8033012a09fc0018035006600042508bc51632011455c40938c4a14ba01ac4650126000401a83f1094212fc270413788d6269a089c46b173103c65848b8d008a2ac204ac3c31605024e13f819b054d00d600084a109ce09fc00084a103360aa401a80a5010b12fc26f403586363c7c7914003800212840018609012602140bc8647012a00d42c181b905c600040bc86090942055c23d87ad066a0cc4774830b213612ac328875b0e763e1446a4035800202140bc81b90002000c0428609026611ec04a809305c6077400081791c8a1eb431787371c2e1b7c01a83350662093c185808f02263a7201ac7ad1426060c01a8a6c812b000404281790372021400084a100061824323809501e2160c0bc81470002120416582df11f103c60008179037200040998481098e120423d860903ba31d45ce8ab9026e2f1204ac0010942000c30480850c8e024c0788583012a055e00081790942051e2738ee9066904ae30e840f070212cc01a812b092503c6078813380021284304864702f2139c1d783b1086a0564208800881e3000404ac4811481021604a808501260b8c142817c812b02540018189010a024c099817d01e2180409840f18c1200040ee84a11fe6104431480f115a210d2099c601000211ec098ca19146a28cc5ed842a822729ec2598a6e8207151c58b40c985c605f204ac2e3010b024c0ab80850be60a14081408580061824000818903ba055c25080851fe610440788435012a18a456840958126000c3048189000207740428ff301e212840ab8411086a046c3108ad0810b000c3048001031207741d28157012618040e0810b038620cc09e81470266046c04a9083022604a40424095800216a4260813102a2052473382f7048a36246958d710632006401380c9012a0e4433e8dcb1b8e1aac055839907d9070e00081570312000c0e1816283af29e42158a6c8387070474d819a8383000425084e109ce0fd425f41a78036139a0d1c4a10c8d00262508359001106260498189101d067600c8fa883370524432418982ae02a40ab8e9b0002128439e858302ae000c43281891fe613c40a4818b875e139a0c4c0010006128439e81570b06219400484bf07e2139c0a481639eea420a0adc2030ef9021614285f105b602120abc0930002000c240880e828f29c453e84b314e229f476b8a52826720cc099413d98ba10ac62241338c0206a44ee842b13cd044e00084a1048a004c0ad41038e5e046a004c4a1001202be0a484e0815317cc397409587ea0ff47d940938f2e000a042c29d16a101ee2a58547124101de80885891fe21d343294009887a0ebc26f4003810a20ec042807b012616a403b80010012183c1068183012a426c255800304e602a420686010c5e18dc39c87370dd23d8c3968e1709260d5c1aa84eb1d3a08e41c240a98a9608cc10488cc812b0fdc1498d310dba1d047c2891e8007060c2068003203e3aa41194093810a01ec03b80090c1616e40ee809305420b5c4c38ac511ee152c52340938b7204f203dc085107601dc004807b00ff2ad41668a3c80f701dc000808500121284305827f1e9a160c307813d0542103445686eb00f6036c21286dd0e8218bc2a38df680f705e4250815702ba04a47f48102806b12cc01a407789da0024300807704e617b413f828500fe0774049807b0c1e058c2068fff06ae25e4166896080f707742768601012a103403d840d09da1804307828f1ffe0d5c46b40958fae0c0c0d482cd05e62afa049c27f050a051c4b182e1118501fe000808500ee0a1413f827309da05e40048601012a01fc089860f081a1964713895f0daa347203fc4ed02f21804049840d015201ee181860f1c4d01de042800900fe02bc41d807b075a058c03b82c512b501de16682d500ed01ee2768601028e04cc206860f051e01dc18186c680ef0ae446b860f00023fbc250857d07ee0c7484d807700f618bc29c87731c91051e307828f11e20b3446c40af810a01fc004883b015e0eac4af40af907602bc0028ab6815f0b34054c005147d024e05782cd012629ea04ac3ad01522b5404a8a0881530b340028a60812b06a42a3860f04f101fe27680850012182c2dc807f03ba02540548147057225e416a88c0828f26ec46383570a961cd2054c60b03ba04cc15c82d7015223ba099c2d7015223ca056c40b127502562dc80950b720b5c47880a98c1e0a3a03fc0850b7200042508f4d0012160c054807f05ae02b44c441138126279203fc0a90b7200047f7817909420b5c057840d000a1ec408986eb00fd02be57580938a8e3484047830b0d0901fe15281a11cce0cc4153807f02520c540a6835301261262054c5b9012a16e416b800515a90216004808504fe0a140b2818b09da0214142827f0bda09cc00480a903ba02bc16e84ed015e18042fe83570266259c4ad840d0c2a) (ReplayFast.packedGroup 6 0xc6e16b8ab68163389405843198a6e156218ac17909c10c460fd8f94861f1adc359420b8b36082a049c55d01250c361908f8083ff07ec0ff81b485f3128c147426f849e09ba17ac34d07250b7630482c1027a074c08542d580261d2a09ac1350051031620684ed06ae140c1c080c4859b3fcc24e847b059300f421a408389e6020a163c4a508750b161fb8ef88587165c78342b9879e0df20f6c2b903da07a40f08db085730ae40ea81e51ba50ae66de81db1b690ac62578e171cfe0fa432642af8b461d5c2d242ad822a048c0928caa854318247c1424380420d920e4c0110391047608e81671a7e41320e4c02506c902ee05d8334809715ec0254195832a090c0e440d381a6042a14fc03101f90a760d98edd052f09f401d82a6852b032c0864009801234e479142938c02394c2ec86ba8383182c0e0428f8af21cf2146c58b1f1a0a0c37f830b0e46404a145c25d1f0106f618581bd05790976185825c850721e43a680b084df13b4381870d04de141213dc3c7067a0db213ac4f3048d09ce257837484e31bfc0dd8f8d04df33ec0d081f1045109a62bf82630b990976127832e848f15ec79342118c2e0cea0d3c6210421020e2bb81a6806b020c01a42458196042a120c0271f6d08e61db86450769011e15780468467180432e421b84c2096c053421581c23f3a109c03d06c603e2108c47f0c71083e0608334841b0a0c153420b817e0f4a104c755203d081e17182eb11b10816032806b0775080e083845f021e117209ac0cf026907f60bc8f0483af189c29940e5807a03f2051c0e50146313a0e1c62911c1070613e8fa4834f165c2b8419d8c4a086a0b4c06b02d1066e2058b90831314d40498e4e82ef02940bb418385ae2a720bec0eb048105de04e8268823f350408f8111195505a61a0802882cb10ec0b1c5f9054d056e1fb8f6c82af09240e5414b849a169a087c3db021d051e13e902480eb0b0c15d402f80ea00bc60641458c4e033c2fd414388f21d9a09ec2c101af035c2fd41358c52086a099c0e9005104c614082830051033e14380ce8237114c081c4490bf503ae04d809d0b4d033e144802881930f4420040a988ee11e45c240a3896230ba036c44f00d902564158b8e800f001400340858c52106414485fa80ff020c7fc4077961211cc587406d97f212cc602406388ea26ba029ccdf03de07b40f08cc48097128439e4045819e03442fd4035894e3c0a019c54312422ef42a28bc4803310141de4009862a029a003c0c9166d001623b8b088007001c41d8003000e002400c807f00021284232817909ce3fbc19883f7062a006c3f080050f05006600084a108ca05e427084e7026602a413f862b095600041f883f907ee3fbc0bc8335054a0cc43a181a106160c5432d85a300a6050c3f0853500ed00260018007001200640198bc28033000c2328007001204cc00c80330145006600084a100061194003817909c2002427383f709560fc41fc813304fe09c40228b8f02522ea45e2840d092a1bbc3af806c80130004250846502f20d6427040078006119400084a100120a143fd83a5000e15f41fb81dd09ce137c2f3809502960bec122840703fa00640bb82c0800f002400380350096002c1e58a3c8097000c2328009006a3a6c5e140358012001c01a800b01d6263416e895e806b000c2328009000e018c1428601006a012c74d808480c7182414287fb0002128403140eb850a03ac00282dd147d03ae081860f143206a47f886fd1c2e1bc458b858902d23e02025c00100061194003860900120a143fd84a10096018e7f984110c52326c8278149034e0c64262404b8012018c0258bc480c7018c17f80350002002414284a104aa012c22c8a41035216245ce829509fd018e0048b19009731940014035800e0024005c2850f1d001e0018009000e18a40058035139a11dc232872f13fd00d6001800b0152000c23280090016001c31480350e5e320201ac0010006119400480070c52002c08d815b006a0a143fd8601094209540258817153206a435386990e1607c417a830b063234dc0b381a68097349c001403588ca1cbc5b5400b8006002c01a847705d2264201ac4770095002e00480070006002c4da86291a4d002e00180090236001c31484651a4e20cc58c8bc50c0218fc35786290002128412a800b098a0c2c194816709cd002e1f18896800f000c00482850c0200d4003815b026204f4031846919ae075a003c003001200d400580eb074e11a4003896481d703ac2348135000a29ba075c0eb028e00140a2414789da287459a8b290352183c2a385890966141409bc74d0c9903ae0758b2a8017000c0048035050a18040058c65010b20cc22c842b13b9002e00480030262002a01ac11b010a04dc01a400b828e0a14419800b08b1051e08d813788ee00142388c008263000c2328e9b0011044e0898b8a823711940008e9b050a1fec25087e701e218a415282a7098a399c18c8149034d03c65c7846b173903262358b448013000c2328001094200242be83f703ba139c26f85ed10ca052c04ac3b91c720e1c3894009801202543cb80c8812b002404a84cf012a00240018165000a04d451f4095812a0024001847713220b3c4bd40958002002400184a1012a02a623b8b8a812b11dc13f80f0810b269423489a6806b0d1c5c54009806a)))) (q (q (q (ReplayFast.packedGroup 6 0xb8c51c452982a60cd2030cb8f00c22ee2288c5fb08cf0134294446188ce118227ec35d02b104ce02680ef0265035e06b810a87330e6464b428d8a760a32026c6650099109e65781231ad9013e1718a3c809b13f4213804f009a415a280c117022a32e227ec4fd0fcd0d6e19c835a89ff15e424f8f4c89fb0b5c3d744f1863a1ce2261c4c3055113960798f2f0bf20b1a26fc0f31e5e17e41bc44cf8afa3d32263c619061913160a98f28898717e421d443d81e610f2260c0f302c60b1a213c4270f660ba43f344bd8492155a254c57f1e99126e24e84de8933248c5df853f1771125e01f8efe86c7373c0ef8cd8849717dc2f985f90a66092c1b1443d894a10f2236c46d0b65125604e8088892716ac2d88de880f301e463c8da7190111f63c2847d14e501ee249807b20f22eda249cbc520f21524491434d80ae02e419a42578c52117c82c85f9026909461288257140104d60e1813483830d340e044239a02108c681839d1af912464ac88cf04aa243a247cf4b20fd11fe0fd868a88fb12cc533446d872e158a234ce050b5a3792233c43f028611bc5d841f586ae07d4801446182862e7222cc617095e1942040c0810e71114e72881b68487003c12144518a962c421afc4110201020636b8fea803302041af8018889f385c7dd441f98e211d461243f187e2243416f8a2a87e30b9416d88e687db2cc42c78b328783107c5ab816b1141035606a810c874302fc77342cd81420fc20d6c60903590b1624f83ec85870f0472f4155843a05520eac4a3074105462be82c4808f0754023403782a200da144c57705850a1e20882cc84830084120423b85fe08ea09ec2890279065e30f8d28828f182c0a340f1832e03c20e3c287038d0d2619f83490875111e5c884b1173d110601d8e90886f03340a7812e883f05b40b9886687e30da400043bd8c063f3a1dcc4a11f1e3d1218ac4a11cf50bbe1ef85a2842b180c10a42af89420c5209dc13b02010a7e2ff87e88493187c3974217860e1a3a0f4c4711ca5079e0f38c7f0b1e32020f3c5890b1631f20d3c62508bd01c618380711c42085a0c3c253030d065e23884771701018e031899b1709056625184348277209426f4043850a0c4c02184b482730afc1608249032d03f6240863a818704ec26640a18af238b204cc4e90bb23fdc2b8404183ce0fc2006c3df088205640338041001a3ac404c8641001a10dc126844102b201040ae80670142030c25e820f0771030e30486410c16006c20f83bc81430264220815d02b21824320860b049a0f7c1788e65191e0e2a04cc00d086e11040ac804102ba033403383df05de12fc75e80e50c8e189406185fb088a083c27340518e4e194a006cebd0882057400680410882057402881390a72026418583df0b0a191c07e80a10af2100c27384651c321f9a09cc09908821cf4050857b1dda0cd2028c051009e110412683df001a039419a842b055e189425f404187be1ccc14284bf0c5220d402040fd8b76068a072c3df1c223ddc0a54041849a11040ac8ebd07be0574178812d00ce069c708814b1e223ddc2bb81390c1617a407e8fab01ca0a7c2ba8c8f00820e2a0d3c4370e660f7c2208159097e18a40ae812d050a019c0f486410186069c2fd40c3895a19bc01885bd0b7e030a0d3c44102b2019c399812d02ba0f7c25f8ebd03d20a1432081710c521154223802901de0b0429081a7101d111e0e282c083d33af40f481a28883128475e4437849a0f7c7078fa900ce3b247f78ebc885716fc32340df81be038c42e439999ca0e6467144239a0235da20fc03d191e0d9a011c2e505a62a72009c013004603e2202c4051235106607780e90959103e01e8e46880b41dc48943fd86ae30e21fcc0d110c50fde2bd873c810f09f40e08460806f02cc01b808683cf07840f343f183ce077c0ea8cc087db179c71b4011804600440da41878a92162c0c38fe287d70d3c1c843e98afa38721edc57f04c6174a1e9c35f1d290a5e14b8ef0879f09f41528f5b0362041c014430984fa3bc43a4830905790f36012801501ed07e60fc80e101c621520fcc88d01be2982081c1031ad6045c65b41038246045465640438c0e188c8258e9b03f20afc19780430206034a1e5ced3065d0e960608e34855b0ab41d243c98af607ec2ba43c7836203d4154407f8b0201fa08fc11f0232049c64e43c3849a029a1dbc59f0b4a0f642ba4197832e072a1dac403093e10121d8c5270a5617ea100c28706de071a0c7c18f0432080206bc0d501ad0ebe1a18fa685eb0f5c17a43ad8a3a3f9a04ac0a901290eae1528749075300ec07c43a788a2111c2fd43a5874a32d408b8d68874b049c6514041877a010425380fa874718a422e41e98c0e182c40741e783ce36d40f78cba83cf079c0f48cd0873f17dc2b682fa87270e4c0b9816d103d0e4e482816b10450e1e469802d120d0e1617f8301105d047669f811d193d06b620881ac86ff03cc252871886fb102c234842486b30cf41ac837d0a960b8c3d1437d85c61dd21bac2e905c61e4a1b6c10b057d0dae2bd8e6286d3160471643638be617dc29643598fd614e403480671a1e0bea1aac50f19d10d1e6548ca68157330c2b08cd2809301240558674867b01a40338f64867715fc39e43378752408a199c0b5010d0c8672d8f61007607fa18ec3070cb9) (ReplayFast.packedGroup 6 0xd4205dc27d0c4e16c2018c2ab00623ab405d8054847b1574022c5af008a4034825863b0c6a11942f982a521121fbc11e8053058a04aa11ec6350be60a94153803b053902ae11e862d03c202aa11ec1ef03be0d8c6ef85611bad065e30e84dd066901160228e5a825723b448a891702562442022c60b0aae187c06a81b1008a043628b85bd1ec1035613f85d8808b155c06a8f610c3e1cbc242833509b206c407c82a3065e131c12282c10616068429c860b1e9a011424f821f07d60c3415a81df03d6045c6ba40d58aae187c3978485032e035419880bd09b23bb41118f4c81ab155c0cb861f0656035400885b70bb20434151811c81ab0cac28b861f036208f415180d4847b182c2de82a6832f088430f872f090a065c19880bd09ba13647a6822304da17642c1823d0bee0a8c24b855f0471065e30f832b047e131c0cb863903620a8c14ec0f9019a41fa0cbc26d0bb202742fb8281053a065a31cc2a701ab035408e44c78c163a9c28d8749008a0eaa186c921122a131c48d42b5815618e4476892112360ad4186463983b63b8c670856119a90d1e26c8646815702ac66542b3868e04541598cb2807b00f401f82aa8c5b33b466c856119e918760608ee4820b25644a088f9020a16246c2413188620d7409845af9d760164155446988d238346f385af1c05185605286148c37187c10b4615813a397480446138d263a24152903d0555085e305833d04fe3d8427b82168c1b3bc413e8623062e3efc2d844f78bee13d427b460589b23d32301c2a5054e00ec71d45278a4e0b022fecf611cb609fc7be8423043e0bea2fcce5d0fa514ce14b81b51de1085e21685fa842b180c18381a5042e14cc10a42c58aae18d42f982c50bb107d627581f48bdb3e9425681448b5b18443098b3e86470c8c2da44d19f1a2d92239c47309a108b603480650459137e208815882d33df417d413182620a9a05bc677162501fe05b807f035e05a224ccea7032a3c8a1c3c0b702d201fa016c02d070e06944ae40e381c2038c42141318bf204c215bc5ef0b59028625380a08417082c24c41d5894a137a06ac2b701a9017620981d48093017402445eb8c16021a1d5c27d0755002619e8008852b0a54106810c8bd317dc2f985f906a20a4429b4037806e0cd22f3c60b078e2b422e5c60b08223fcc14380ed096d13de27b85ca8bcb0cf413f8f61092703b41cd41318502168c1e98130851716243918759051616d2234c49308d1001e17f80068bc70a9c125c5ed049517462c7894481cb03942e845bf8b7e207c17f881a8bc3178418283031035178640e83071171108e72d827f0845177615282ab01de04c22edc13102660a9a2ecc2a5054e0ea600883a88baf3fcc1e6835e8bab160475040c7818e138a1cdc6090735173609885cb8b460a9a2dfc307060222f22dec04501f100e601c803b02b910d62b48434822304447f5457d866213842be84e68b730b8c473454b85c614be17588d6899b0e5c48842038c52080a228c2eb103d0f6e13483db07421b321fdcfc9065d0fce1fd83f3014d05061838140882b0c9426642bb804e0a7600a81b481a7034c15d425785c6238a083c1070417095c20a891a820f041c228852f04160a74083862708a214bc2dc820b86b214e4134820b1e5114be29c810708a20f6c2de829d8a96189c1ac85390c1609f4778829700220a7425682c10a5e075c2d585248b7b041c22885390c4e0f6c2dcc54b0b6f09f4778829d0b6111f6171847c8a9714ac2a582e311a916ce3048569028901b603687948483005412040d781ae0afa2d8c2c1021709f408580cb054d168e07a85a28acb0a142b282f688a30ba422845ad8bea149c231435f850e0d7a164c2c906f1114622888fa86bf0d941af45ab8bea115c0eb45a786023b52083c62b00f501361d58013020e01322d1c0ed00510b462058214827b04f467c418383060b4417388ec8acf159c42d83051431167620b84b68b37033407c45958ad213f204cc30b013104ee208849d0275164e23d835e82773fcc23d813a888f111c25784b3172509be2c4826e877305e47f783b9055d127e24f903a87ab167436083d51e0d151621782a689870b6c46a443b807e15a2211c12f1ccd10562a28bb285af0b5c17588ec873b248c1698ab88737104425b43998876130c20a8413036206bc01442dd8a42145c16e42cb859623b21cbc423022e0e641cd8397073a32620d4c1a911a914f667881171b0506a60d488be84af152c29e891c825f04bc7be80110555022e05a808a809b013412b4135809a04d2220c04d08810e8602683a0877301341dc43cf809a0f3a1fcc04d07f112b602684ac896f013425b4419809a1062043c04d010d0ebe02683ae878701341e14145809a05121f7c04d07dd082e026820a8437013410d4009809a00220b4c04d02d104c602681308037013400d40cf809a033a2c8c04d1d61090602682408b1b01347844587809a383a2bec04d0cb515b60268e70814f01340534029809a00a22b4c04d1bdd159e17e87768acb034c15f454f978a2dfc030854f17610e161c2885b060e2632050ce370142000a2b1c4851d35157e72785368a8f182c7bb406f8a8e0d5c2a685d90bb601bc281454f87ce37d22a6c6570f69150e5ee8b0c8a773a6c4f487488a671bec2ef850484df197c13785b48a57)) (q (ReplayFast.packedGroup 6 0x399c17885c5029a0b12044c60b006e1224245837f01e61394163817903fa0e642f885f5082600e40ad822f1e9a3b742718089044a0acc1ee80e50b41021e30580631eee00dc1dc84a90001018e01b84a50942121407e80dd0c76023401b84a50942129c30581c900220aec20d818900c60d6414b808680c712ec0318189088e37e46778499080a078c6ed40fd81fa1d2414a811e81fb023401b84a1094e1294322860b01d203bc0a98f97066a3ca411f82670b82172415d9071036a106c08e801f1ca20e4407e852306f503f625d83e1088e3bac081408d9de200dc155829502a60ab2041c413007e08bc1b240378b5e00da022c53d024e046465740379cb600dc022860b011a3ddc04184331ec103760f08f288107023402280370aee0a843058f7701fa0374245823502c6165c04180f504d241c206ec63501ba18ea07ec08d008a00dc2bb82a10296122c0b180f501fa1564838808281fb182c07e8f768297182c0228037011a08bc2bb82a11eee0c3414a80fd057605640b1872f01ea392c22390710206052c72e838a82b3182c7bb842f1ec103f61318f290e2202cc23f408d806e011410b808d02b203f4148833882b3011410b808d01fa00dc305857b1f06056418d40fd8c6a18ec2f98431054d023610b804506320a5401b808d00f603f419e82bb032a12740b285a3025e06420cac48b031103f6305857b1f0605640ca408d842e00dc0228319052a068407e86350c76403417c83ff0be60a9c07a842f07ee0aec30a808d03fe0e2c1cb4217808a157410b8556867301ec0ec84ff03110c6e03d81888633011401b830d0aba0a5c18c90711f2908d62458234863309f414b8749006e0114305857b035e3e0c0ac823509e60dac12085b2861b1d243058e9b0c4610bc2168e5107ee14ca159c5bb0631045e15981170246359c6b185611add0bbe16b839c85db0c4c18442d39d460fea0f5c5c30b920b4c19a40498092247403c815582aa07aa024c04900f10b1615a80ab09990ad61cb8b7a806f00dc2114291807e10c477f40379cb601141488037053b15fc1504037808a0a4401b81a10c16155c07e820b1f06088c197830b1d460b12148c037034201140758557046a122c0ac904b04464224146c05312362474146892081d7098c2bf8f2902fe02fc07585ce84b7383441f8d2e846b18ec0e4c20b0313118422384bb1c11056624586350e7a03762f98544806f011401b806b1c9e05640c482630afe3ca4366856b01ba05ec1e185ce831306c40d7806b0b9a009430583410ad2040424084f70aba3e0c2f58223065e125c0c4824d0539056601b8045035e06c403585cd0682056413181c882b301140d781b100d617341a08569067205641c78e5d0669072612d81af036201ac2b48e4f03921d241538e951d1217a41c841c984b6088c03584f71c9e182c14881c91c6614b429a86270d250726245842f0e7900de0d881af008a182c15a80371fca15fc79486cd0ad20784150857f047a39740bf858d017e08ac2e782ed075900de15a81b1035e011401b82350b020cbc19a824303920d942b485eb067e125c186831b0492157429a83a1049a0bbc24d431b890210c42ae85e2861b0ad401b8235008a06c42c081c9035e090c2b485eb092e0cbc18581a1067209242ae807b058b014c186891e846b01143058f83008a0ce4124855d00f63d8412481af054604142f38627052a0656230853c820b10cc1ae88090b4500de2fe80450c163e0c15a81b1035e011411a833902c60414032856902b200da082c2490aba01ec0b182a301da06c40d7860b058a08ac03485a309ee15a42f68351032a0a542928053098e04140a1846906350ce6022861b09150ad60d881af008a182c10c822304b6098415a8f83201a122c19c8295055a0cac791416382c610e219cc0450c161d2413e824101da3964816817f05590b1625183ba856b0114131855d042f187c10b872e846b17e419a41ff96fa2de41468b7683d707ac664850b19a5055603c8123022e35942878d6082971d4c27d81b4808b396c022827f1ec200ec07c80cd03fe0bea095c3b70ae104762b8857300d6119a086cead0555011672d805901aa043408e81e100890436162810d056a1764151811e821b0474022860b036215fc09585591e9a052c07f851d0219052e26d80bf1cba1c5c200412b808a15fc0d882c5046a047430585511d361cbc15a832f1d4617cc7a682a701f20094066836705a603fc0a580eb05f60f6438b812b02aa0e5c5b7846b16e104ae05d812b123d0b4e26d8344858b0474022848509b212a406a4235823a011413185c5056a08d41d4811e846b122424284d90e79047611a82b5023908d602282a31e5217620f0cfe507b5057e2e384d6809307bc0f08cb31992331c6698c93194a330c6668339078a142c11a815f009107ae2868354822700ec3a240bb8176076c0ef8cdc8177333c0f58dd0808b0114018834d008901e62808426808b011408980bb05a618ec03c82c485a7157405d84bd0c7502ee72d81a1008a12245e0891f176a0b4c55a828d0c46412c05d8bba898f0e5c49540bb856a09f405d84c7057d125e3498ea7065d0fae6d581151b050d8e012801501f10b1615a853c847b026c0bf40459cb60d3402282b501e2122411e807b0a790ad614a827d0c050a7627a85350522) (ReplayFast.packedGroup 6 0x396c00181d90b26035200dc0390012000c131833d0ada12e409d80d4801300e400190051cb6125c2ae801b0072396c00481b10c1608641118f831ec20a8c24180f8801300e40048e5b0006125c802855d003500267b08e5b067a00e400182a300120cac2ec847b093a15f2004c0a5066202f4004404188f612740864039808200e402484cf1d0601341318f290e2e02cc23f80ea809b013400140498082000c02486210aae18d2024c0030082188431a81991ed200e4305804d0b0209fc15382a5081e004c0d88097007a01fc04484f50e26012419a85f900d21352026c19901a9010601c800305de1d2414b80cd00823f9406e822f009a1562020c2ef1de203340d780390b02000c314827d052e1d2430580411c8e025c1fc804d0c0604e204bc065012e2022026c62900fa013203fce6300fd01061778ef1019a06bc01c8581000618a413e87490c16104425181d301da041410284f7008217e405c409780d6025c04f83b50471033617780030c520bb2064c27d0bb101a60598238809308841d282388083394408983af0bf611042c0834f076500e6001860b00723bc43a4829704fa18a40208199209616f430182c10a360b4a020c003007218a413e82970e923bc4024860b00820d2c03480c9021e12342de86031c810326001804900723bc43a48297008201a4314807d84fa182c2de86030a4d01a613e86290c160d2c20880ed1ca21104823806900d6157401b83b10a4a1de405587de808300e414b87490006010402480391de2000c03e86290c161044728855b1de20684064823d02fe072c05e828c81933bc4001862904fa02e618982bd1f920cb203ec00300720a5c3a48049008209f40e9803709ee1f443ef87e50f921a043ea404181f2007402640398092000c01c86210c6a01042ab80031ed2188431a860b04fe02e2020c0390006188431a819900920ffc3058e5b00820cd41978e5d047a0c2c0bf81090b1a025c13f8f610076084c00985bd01f20fe4274866f004a033400884630aae09d417d84ab071a07c415a807d072e15045be407d956e2acc2c4807c8083000c0cc827f1ec200ec07c80cd091e004201cc0fd009201040648613007101067b080c90006012407a80ed00820a8c1cd809706b23f542ae817f00f1010607a83330c260ffc00182a50502157407280410b460d943bd806b1faa0e5a064c0c901fb0124246809500c503260648f6081cb0dcc12540c98192039414080490006168c07e81cd007103f61b9855d0495039607680f50092000c152855d01920e6c844801b80a6006a064c097181d01260248003033203247b080491d06000c3108335047a39742c686350c1607ac0cc827f065e182c15285d9007603ac2bf80ff045616f4178839e8093000c08e826300923bc43a4827d01ca1762026c27d0c16123402640e58c52182c20881128093012408e80c984c60352045c625095a14da024c0c9023a000c131833d0c16104430980e51cba396c13f8f61007639342f281130bde01241b885cd1efa0642024c08b009203f41f0845b085e10aa07ec3df1efa3ee483f404980760f5c1ec845b01fa41c42ac804881cb047412f8267067a029a064c11d04ce182c07280031ec23934064842f091903263a880c908b50426726820d0211047619a8e5d0e52045c2bf85770845045e72d8f610076000c30585d30b9e156428b86250bca16f2063c4a11dd2031c84d410d89ce13840608ee907a2100a081c14f0a8d03f62188212814b029404e826c81cb3ba41ff40c7897215b205cc519074d022631280f907f216f4065851908c501fe279803c80c70d84044403d833a16740144039841615641ff82d700362ae404181bf177d00de27981ac80370b5c491400d81720432001c00d00060d34155400d9d76000e7b0803700c600f401c80c7090a03bc72d80e91e8a19ac11f8fef0006188c00d807f0b6d000e01b8063007a00e406384851cb60a8c33584a7051e000c0a6907e800700dc031803d0072031c24280ef1cb619ac3498295094e0a3c7a2823f031e0a8c7f781790c16006c24f84e3001a0394806844b000612fc1eb807902aa31cc08b8af681cb18c4723811305ea08e2063c37f0262130201cc03700c603947a2866b047e12840bc80390c16396c3238223032e031c13640e5806e018c3cb8484807b018c01b860b091605e47f784a10cd6122407984c102ba00f40d181310449018e03182490c7600e42ab4087848a14f2031c60b006e018c1dc82cc80c7021c01b806306c2090c16a80f303aa10ec1bc408d99e2048c6d5408985ae0222043c037077200dc043860b0599021e01b8039010e05e4157831507a2083c2014087806e10f40788039010e022416b8107031102261ff854e810f00e42ae4083978a2dfc1f38bb0807300e401b8083010e02240f983608113018c1bf8f1b02620cec0ec4087806e1224245808706fe04c2043c60b1e3641a40ec4083807200dc043808901e607540418378811300e42678360810f00e401b8063894a129c1b04039806e018c043808900723a0c2608f9f0572426c24240399c9e00dc244848b06fe03cc272834902f205441cc81fd007212541bb4089810e182c0318f77006e022474184c1090a05e47f7866b1e8a3ca4133825f0c1a0a540e7815f09c6161c2c883d71e9a0fa413f8e5b1ec2))) (q (q (ReplayFast.packedGroup 6 0x1ce436b86ff040e183c2a6815d1ca60a64297416585d616e20b1c27d0c16189c30183ab1e6e034428d85fa82bf0c4c2b2415d840e04641c185050bbe109414d852e82b7007c00781b680bb03dc02e410f848a3cda012c4a3004a0d741c4821d0775030e30781070c5619a431787410df21cdc70b873903761b5c14f815b02be030c0d0822903e2043c0ae81f91dee29ba0aec4ef02b9056e14c815a81872a045358a5d10a212c40618f8a82bf041c13c815d862228f20adc6d70dfe3e3428282330bbe0c1414d84251111011e80f873f0cbe1c2439c86ff0c1e13ac7c6905b09921ff42c585150a26011c75782c282b3009c3d240b1816240a20aac1db0421054e80f87371c2e183c7c0825d011d02662bd827f1e4a07ec04c41519ec20c8413f816882773e3422786fc803709f4314860b003504e617482eb11f90206040901e82570ba4228406f80de3bc4095413186ae10a2037c06f20f904ae0c1806f85ae01bc18983cb0371046652482e11251045627586fb0e02221c7c6406f85c60b5c7788115026214ac083812b0c1e0bac0a5806f11ce235c80f81170e721cfc51e81bb0cbe13b408c833682570b5c778852b022a04ac037413185c614ac083806f025617fc175814b11722074278901e80df081c175847711ce01bc46b411585ae04ec0838ef10a5604e40988609093a3ddc08a414b85d611c446d41498dfe3ce2098c60f0262081a09cc107025604e209dc3130d9904e6103860f0a5604c609881090a9a152a098c207025f11dc14f412b88f6175a012c4f90049049e20984fc8247189c16e410b88d60b4202dc10b00b5045e3048116823f18242528f0c823b3f2c2aa81ec8233162423641178af63e0a069c76d05c2034a08ac28506263e5420380a4822710447a882c9079a080c07b410f94c2295443d8a58821b11dc103410988ee04241828303106104264b18307108d0416307828a820711bc0e8403581d209f430581af02660ebc0e0803481cb039424840fd81a62504237894c81cb09445b6825101c903ce13f812f05f503ae5938b6b07022d42039cc1318ce31bc61b80cd00e5039612989a0815b103405640d5878e0a940d785cc81a711e4238893c819b304c1ab8be881932cdc180888e818f03d41cd40bd83f605a205cc38b0ae900a601483f901961172010c00f004102d607a85950b4502ce31787390dae1bfc13c8f8d18822fc41328c1c814b034c17b408781e21224043402180420d9c102406b81da03d43058029068601aa04fc05900f1027614181bd0421026e28287030e7e18bc17485ac8083010404681731149025e324858f04e21d6202bc67716cd012602489a10092015a046c04110d5022e5b58301116902262328ef508c101ae07a843480d30fac08c81251ad901966d781151b09018e04d809d0b49015e180883c80a30ef4026cfeb0335012618382ff10d501060b6816b16b500f627580318c021aea012c3891ddd00762b485bc802b307c23a8c6a801b0adc01e40099bba076c6f340038012000c02b800d0669002601880038006002400a80250cd63bc430581a304460072012c009002a1d240128041098a12a2020c0150e92000c314827d052e3bc430580411ed23b7408984490581010600a80030c52009414b827d0012002c3058e470e923bc404a848d00823b7408982c10b56082c0468ddd19e237ec0a981df099e1012020c003002a18a401280090e9209f414b8ef10c1606d476e81130ab2064c160845705660dbc7a685c10a51009600a874901b63bc40d080030c520024005827d052e182c0208e47004a01ac01a80491ed2412c232855706d61f243ec87cd0a621f7a012c015052e09f400180090016182c7788041035e00e409a817109f2155c8258024809302543f587e50f921f6403787cc8083005414b827d000618a4004800b0c16391c3a48ef10612044c76e9071062e17d4160811b08ae3a6c04a855d00f637740eb8cf11bf600940ef84050af204aa012c59f012a12342ae803304b500560048003002a19ac30581a3003a088c72d401d8c163fbc33580c71e8a08fc1dc826d018202d484d81fd088a11340898e5a802b002400e801509523ca40a98f60802b007400480030c16010471f836907fe0d8400a8fd500d601941cb87c8802b00240018041003a182c8298039004a005420b855704fe12da020c0090f2e3d842ae848d00f6393402240398bba06bc0d885da803b002400e8039066a3d8400081530a8d00e600e833d0012000c305827f054e0a9407480f301de00042338039012a12341668062807303bc3058621066a17ec0a4819107f1007619e80091cb6007415d827f054e04cc0c881030001007619e8e5b003a1a4c0d0824f0012000c305827f054e03a407781b520e2064c1778f6920a611941d385390aae022c2c28eed02ea0cc418582fb059a04a401c804100a216d4257872317062e8432b8b7280832adc5c68231174d00e65cf8b85175628345ba401d8f2e002200dc47b0b260d0c1af40098012141c00180090c5209f401c801b065600741848593093e179a00dc0090072000c305801b003b18a413e82970e923bc430583ab0b7a180c00e82c11f920adc06484b90435006e23d849d0b2601040c58646801300e400190050c16002400d8335009215fc26d8116809300e4305800907d2) (ReplayFast.packedGroup 6 0x9cc103402b808e00ac002810705d6013e2f0829e808f0b8c23c8a3680570064002802a807f0bac46f403785d62372015c609050a0c4c7ca84b5000204b403a8fcb0c4e00dc27980d68043030405383f504d90066002810700420ba417585bf003204bc47f4019800a41f401082eb0b7e0ba400c827d0c16041c015862908220a1c7f9859301da0d4c2888161121500ae00282e905d600842df860f020e07a44804021a0fa041c005874901b60ba417588ff120611dc0404019800a041c00c812b05d2008439c901f05d611e448240218c020bac18e88bc803341f4083800b0e92036c1748077203e1ce436b82eb11fe3fac481400580320cf400c80030056006477881af03421d2401d827d0c16008408385af007e04d427485050e061cfc80f82e9000900fe3158086805700647788749007606bc2b4827d0c1603b4083802b0bda000c005812b0b9a068401f804708ca04041a985091cae1bf41808e170de202dc58a403f80160542015c0190006006419e8019005616042bd86451de206bc0d08749007609f4305804f001617342b4812b008e11940a1862900d500ae015833d003100ae00c803f0056002c807804f8032183c77881a1020e017409c402b807e0064307862b1de206bc0d08749007609f40108107009e00ac07c860306c6034403683cf06160254246820909560e8a036c1810c5619a42438279078236aa015c395030218ac77881af03421d2401d827d0c16041c20e85cd016a0d742328279078236842d7848b197210fc314802b069634346d18da504f60c3c1ad404f807e00643078ef10342041c09c804f00bb02a4048404f803204ac01f8ef1035e06843a4803b04fa182c08385cd0ad2011c23281430c5209040e9806b069613a44038031095610dc3df830120fe025c58940478c1e041c80f827905261ce418086ff04b2134201fc0191de206bc3a4803b007e002c07485db201e0064083862b04fa182c77887490076119c0e18669203e1cdc70b860f034204e404c854d023216140364025835e00942e6403f80323bc43a4803b04fa00fc2cd8f4a807f00640958ef1035e06843a4803b04fa182c08385cd0ad2090427c81470286026c149901f09d60c043a08b3f16aa00a637c810280330084083907d01ba00640b280290cd60ee47f78f4508ca0c2c10d81530ffa013c0ba857b0c4e0f52014c029040e008483e80dd02ca041c01f804f08ee054a01fc31120f900a6010907d01ba059400c8107022e013c150858100de06847f886ff020900660838019005216040ae402981fe41f40b58019021a008406e8165049e011c3138107011e013c1ea821a803341f40b58019094a008406e8165049e041c315811f009e13b42c4808f084202240a48722803341f40b580290032043401080dd02ca093c083808f010900a62c0822300dd006607f8609004241f406e816b02ca09840238627020e183c0588411007e01bc25181c70032013c0a9826f0b1211943ae864d1cee049c16484ab00510066251862709e60f5400c805c807f1044304824f0c4e041c0ac870f043200fc23281c7011e06dc02783d3017102c6010907d01ba05ac0b2824f008e189c08380d3203e023c39f804f0cbe13cc21085851e0e393c29640858622013a02ec4110c12021402e8144808f008483e80dd020e05ac127816502ea1844023810d0c5e1cfc32f858b0841011e83e816b02ea13ac01080dd02ca093c02381070c5612942c584210e461c9437f873b0a06407c1a98088808f02c483e802101ba041c0378047049e05940ba84eb0b16108439187250dfe1cec281901f06a6119406984df0219011e83e80b100de160401080dd020e05940ba80bf021a030c21f8046817f008483e80dd02ca18ac058806f0b0208a408e8175020e128c05f843f02ce011a05fc58b01a6011c31b84b1123102c683e802101ba05e40d0810702ca05640ad817501621194069810d0c52104425282c9017d05e6010907d01ba05e2061c02120fa037406141798342041c0b2870f02ea02c423280d30c52043401fc6091eb2104401f845282eb0bac12b416b8a0e41f20b3c465022502e627983d5017102fe067809c804302fc305802102d615fc0d18175017e1d240b1816b053a008208cc57b03823c1a07fc15b045902fe315880f004205d40b581791e521b340bd8317014e0fd42cc80fe80ff07041444021817e000c08c8629017e09f415281af03421d2401d862b0c1605ac2bf81070c1e059c0ba807f012a02440b18139094e008401a409184f21534048417f8c5209f415281af0e920d8c30183cf1d460b020b3c62b04fa03b42ac833d018d046605f80030c5605ac05f833d02ce19a413e82a5035e06843a4803b01b615fc083860f203e09e439c86d702ea189c0b180e90bb6106467c81c10a4215bc08c8b8a816703a41c340998c5619a480f87371c2e183c05980990135059e05f827d054a1d2401d81af0b9a002c305824102e904667f5837d12760b9c59c40bf82d6041c3158179101e3ca4366831702ce0c2c3078183017e081c086854d203e38643a085850df203fc1f183f3023102fe18581070c5610442ac818901fe02fc0fb817e8313161428f8ebd035638620c1c62b101e1b3418580d308fa082208cc473023105e67f2837482eb18ac2ac416b8c5615720aec10d203e)) (q (ReplayFast.packedGroup 6 0x134013827d0042001402a800b1de21d24243866901b6016c02e80390096189c08784bb014600fc2908035038204647058dff0b1203ac172895680bb0394135802d1bce189c2aa405580aa009c02e8749009a09f4305824101aa00a60b1802880ab01740268054809f167c027405f80be2d9a02dcb6d18e230940388c4680ab00842aa80271de21d2413e800503020154020821902d101560108555004e3bc40d88005049e016c03c8ebf00aa11fc03181e700c901060c080411b2d01ae1728b6a80bb014402e86270022009c13e8cf91dba00ec033c749004d017602881a1009a00140108049004e180431f80310d5e1a742758b67116231ac63f89fd02de08ea028cef1004d013e0f38dec809b000c013404b801619a42438555007d010e2bd81fb1e4a1a2418587611d8500de142815f1f2a0c4c3138fcb0149009e0108005004e0b7c520402780420014491402180420cf403640218c46008431a872f0902401430380270aa2004c03380370086013c2bf83471e51010e80286230e5e120431a855100261194037804305be28d2021c2df12be28ec5198fe30c2e12cc37e87050dbe1b740888442806f188c01090050e5e120431a80270aa2004c03382df1461004e13e80130e92011c0d78ef0804f188c01086350a721cbc2408465200a155c042805d004e000c3a480db010e3bc402581a1006e013436d870300850136026853a80873fc43464037800601d2013c021200a021402e80270c461cbc31a853908ca181c021854300a2012c050806b0d1a00dc25980c480a3159c028406f881a102c16f8a64804f0084311872f0902010c013405d8c461cbc240900500ba09f403b405d8c4618d429c872f09021194303805d008601bc2a181a5004e28340508036804f0b7c013405d8366188c397848101f6010c03783f104d601740d282531a8e0224070802681130b6406f40518c021cac36e80e300a1021601086230e5e18d42ab8539090240140338003010a1d2477881a1010e012c0478089126d023e056853b0db61c0c7f8891e811323fc49a8ff1143e1bfc19387230b1216d2043c6230e5e12040b18634810b188c397827d0902401403bc02d0bb1019e021806680e33e1c1928e9280d728cc16c8b0a80533bc413e81810c06027a010c06d000601ac03b806b0052008403687491de206bc00181b10342036c13e86230c0e158c1fc80712096154429c817f01d2144404182e50d1a2c347f888751fd9020e1728b3116662cac1f686171fe212bc09b4081863e04ea038c02900da0084038856280eb0b94584406b923201b401487491de206bc00181b1034209f401086230c0e01d404083f900d6412c29c855102fe03a428888fb123a13ac7c680310dfa0c7c70b813b08b21742035c02900da008403540818e923bc40d7827d0c4612140238633124101d6014802100da16a4035c00311f601ac038c6230c6a1d2477881b1035e0fe42ab81630832051a035c74901b605cc4898e931229017e2a486170b16045439285b503ca0552013c2e514390086014802104fa1d2406a802700be09f4311904b03321544023405f8042002c014860704fa03543a480270482188c2ab813f008d0086038805f009e188c69381990c02008446a82fd11f50086395874700d61be470b88d30042236a038c6230332057a00cc0191f19004e13e802d00260aa40088cf91d460db2016c27d077d00a6016804300da01c4014807700da01d4311872f090a09f42ec827d0c46181c7788749057603bc0998edd0326046c1604075808600b403680710052188c39784650c02002c0cc82e516160e1413b885a80532464311872f08ca412c2a88539005223ec03a803d123901d682585510a72181c2df82ff0e92077446188cb01b607d446040298c461cbc232904b0aa214e4300800b033200a441089150962169a014c1991212207c4808f8d00521c12038c06d008601c403a807705ca09ac58b827d0c46181c2a48b09131a11d40c384cb042a2c4c58a885b09e63bc43a485fb00b203bc76e813d0582112405d407580da010c48c860111f605cc49088bf05fe08cc1f24071808600b4036807500e201de1728b0e80e301d4005818104d60b94005827d0c020e1458b885b131a1524129816d030e01c47118d97099600c45898b0703e2048c58a84e9196101d6300800b0b7e23ec1c98921117e208418e82550d5a388c4a9832880df0b9416f895c80db010c027806680d70b6c47d4067898623ea02fc05f05ca0b7c511405f91be0b6c482405d85ca0b7c420404f85ca0b7c50c402d83423bc4021802d05ca06a2009c013008f011c0ab8cbd19f1011e12282be807f12ec0518e08806f28bc16d8b068057061409840198dfa1bfc70b87230031008625884151d8500662c58018803f186425888a3044d00661918878801f167c1ff80330aa6079c0418e06800b001400c800f003e06d4778801900ce18ac25a880e803300640018021000a00dc015801908ca0ee4084860105c60494090847712c6211c39586870eca050201bc01900560014304849d004211941dc81b300de049c01b862908220a1c7f98113019e03dc065845f07620b0201bc2e3029500860158019000a041c175804f020e19ac7a2830b062e008402f820880570064001802b01520b8c01f802b05c6041c80f8285006e) (ReplayFast.packedGroup 6 0x1800105be0b2a001c0050006000464340058002001401188ec800b0b3c000802311f50006002800100062b32002c0010a5601b45dc8001804e0cf4000802704fa182c00380050012002c0b8803880171d2420c80ef01d23bc4313827d0c160aec83881b51dba3cdc15e80030942189c220811b08ae1154100824d015e3b22004c005000e0004013800b00123bc40d88749035e0fe413e86031e6e166c313860b00fa00340d382fb09a6087c323400b800a001c000802704fa1764004c27d0b9500160038627004e0084002800f0012002c7788749005a068406d802f006e248c0358035002600ea004c00f000e00040108005009a004400b800900d60014010803b004e09f431386030e923bc40d881a1021e016406d860b0b7a146c00a805101e214c200ac60b07d2160400a8549003d00260218008802f009c008827d000e1d24305824101a90046013827d00221762009c02b00a1002600488288023001c013827d0e923bc408780f51db9003e0038627004e09f430584f3027a07140078749005a04cc0e083c8801f009c13e80070c4e182c279813d038a182c13e85fb052e00743a440078002009c13e80210c16001400386290006003c0058ef10e92128407781a101b600640088013008241a401f401392aa027400b8958802318a4013827d0042182c00286010022004c76e82bd0616006c020806b00761d141f4840907fa014200dc90f12aa255c17f8fc68033009c0078ef103421d2407780e90002128400380030c5209f4010860b000a3ddc28880150066155420b83f9003200e40c6826b1d76014a007c027000e09f4007817f0bb1004e0198030801f003c0138001000600840028013053a3bc401981a1007d004e0078423004d003e00386290002009c13e800f0bb2182c7f980ed08220a1c288400f84fa15ec0bf8ef1078e009400d400780020084013860b000a0134014800b1de21d240d080db001e001c019804120d20fa40098010800f00fc83483e90022004c035805100760bcc003853080770b9459b4013921e255c49c892d05fe0bca007c0270052002c00985ef1de206843a4800109420134010860b000a3ddc00a80330032003c2bd8247064203641db400f8942182c7bb855501de3b74135800e80530134000802100ce00a41058021000a009c06d860b0c0200ec77881a1007e15fc1f482a1005e00f403580511fe20ff438180c90d4d00f6021803c807f00540f3801900d6039c02f403b80420014013860b009200c477881a100760aec75d8edd20e20fa401e806b0ab2014c0bb817d071a02aa018c55501ca09ac027402982a2009a00fc0450c0a01e200cc90f00322552007c5af00a500264a0810b12710006013827d0012000477881b10c1606bc007874907f2007c07484b6803f007c013827d0012000477881b10c1606bc00787490c520084301836307de01f42469058803f009c13e8009001e016c3a4400f804e000477881af03621d2400483f90c520684026827d0042182c002800f02fe03a4288820b003e243c4aa895709d6163c0408030801f009c0008ef1035e06c43a4800907f218a40d08021009a09f43058005001603b4288820b001e007e0358ff10dfa385c37882e500ad003e0218a1f12ad00260048627004e000477881af0e92036c026827d0042182c0028059003e121c334804b001e07bc01480e9006a0ebc0308ce68053060430182ac801f0084002802700021d2477881af0012007c2438669009a036c02581b10342003c01f813300ba01fc02880290a622e3a01fc27d0302180c0b18068803f002c02a4009809a0024013874901b600840028041003e002c025401f8082250407e890f129a1804021801e8053308c6228b6b00e231ba004c02700023bc40d781b103421d2406d800f009a09f40108005008e17bc01484870cd2012c004805d00a200fc0318073010628342988c5c80c7091c7a583210b820534345405d8c16129c059874f007d00260028021004e1d2406d804b0cd2121c778827d0362166c7a582fb20fe3f2c2ac80088053009c0008ef104fa1d240d0804d004200140058029008602f40458ff10e0a1be41728b5b168a040c4354043921e0c044144029834200a44a6890f1052250450f804312ad01461728b268053180401440418a7e0102008c011119d0006000800e80830b945b3403d807a2552000c0270c1601047788749007606d400081910aee053c323404b929a243c49c8071128101060138e5b1ec200ec83880f280530b945ad8b45011a11bc113401185ca2682007c04d004e09f4010860b000a012c007800b1de21d2401d8015002200e40148171006500a613e860b0e9203a4778803b0c5200e420b85110342002c0b885550b3e079c1b483431bfa027483a401183423b740da9071032601ec31482c1057a09ac07286010022024c2c2824d0b6a08dc76487230e4204a4166865d019a0ac40cf401596da0b944ac40118c52155408d8de7083e027400a400f804201ec0258021004e013400280110e92003c0148ef1007609f4249400f9de206bc3a4803b07f218a413e860b02fe03b428885d5001d0046025804d004e09f4010800500ce0104028801100760e6c1d5405b81da031a020c26b01ca1554020404b804201ec025405584fa182c12085a28097))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29757 : (runProg 6 (evenMask 217) (s29757,get4 s29757 0) p29757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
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
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h79 h84 h93 h94 h100 h109 h114 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29757 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4627 u109 109) u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1072,Z5310,Z1072,Z1072⟩,⟨(R Z2078 u100 100),Z5758,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7843,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z292,Z5010,Z292,Z292⟩,⟨(R u121 Z1270 121),Z5398,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2280,Z5869,Z2280,Z2280⟩,Z3452⟩,⟨⟨(R Z492 u76 76),(R Z5118 u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u62 Z1516 62),Z5503,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2576,Z6909,Z2576,Z2576⟩,Z3778⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z5215,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1879,(R (R Z5663 u36 36) u100 100),Z1879,Z1879⟩,⟨(R u126 Z2818 126),Z7287,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4909 u36 36) u84 84) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R Z5344 u109 109),Z1114,Z1114⟩,⟨Z2151,Z5783,Z2151,Z2151⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z328 71),Z5038,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1313,Z5433,Z1313,Z1313⟩,⟨(R u126 Z2390 126),Z6744,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3559⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R (R (R Z5135 u36 36) u84 84) u100 100),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨Z1609,Z5601,Z1609,Z1609⟩,⟨Z2646,Z6948,Z2646,Z2646⟩,Z3826⟩,⟨⟨Z864,Z5245,Z864,Z864⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R (R Z5681 u36 36) u100 100) u109 109) u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2873 u127 127),Z7466,(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R Z4291 u114 114)⟩⟩,⟨⟨⟨Z87,Z4939,Z87,Z87⟩,⟨(R u71 Z1165 71),(R (R Z5361 u36 36) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2194,Z5807,Z2194,Z2194⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z370 71),(R Z5062 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1391 u92 92),Z5457,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2454,Z6804,Z2454,Z2454⟩,Z3668⟩,⟨⟨(R Z675 u46 46),(R Z5163 u84 84),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1692 65),Z5621,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,Z7049,Z2671,Z2671⟩,Z3863⟩,⟨⟨Z938,Z5263,Z938,Z938⟩,⟨(R u7 Z1984 7),(R (R Z5702 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2911,Z7541,Z2911,Z2911⟩,Z4455⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4983 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,Z5379,Z1222,Z1222⟩,⟨Z2240,(R Z5838 u114 114),Z2240,Z2240⟩,Z3337⟩,⟨⟨(R u12 Z453 12),(R (R Z5082 u84 84) u114 114),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u28 Z1409 28),Z5478,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2503 u128 128),Z6838,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3718⟩,⟨⟨(R u7 Z716 7),Z5197,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5640 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2735,Z7189,Z2735,Z2735⟩,Z3886⟩,⟨⟨(R u28 Z979 28),(R (R Z5286 u109 109) u114 114),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2024,(R Z5730 u109 109),Z2024,Z2024⟩,⟨(R u57 Z2946 57),Z7673,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4502 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4651 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1081,Z5317,Z1081,Z1081⟩,⟨Z2083,(R Z5764 u109 109),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7849,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z296,Z5016,Z296,Z296⟩,⟨(R u121 Z1277 121),(R Z5403 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6158,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3458⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5122 u84 84),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1521 u29 29),(R (R Z5588 u36 36) u100 100),(R Z1521 u29 29),(R Z1521 u29 29)⟩,⟨(R Z2586 u54 54),Z6918,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3784⟩,⟨⟨(R u1 Z817 1),Z5219,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1903,(R (R Z5667 u36 36) u100 100),Z1903,Z1903⟩,⟨(R u63 Z2827 63),Z7316,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4221 u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4919 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1124 u94 94),Z5348,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2161 u46 46),(R (R Z5790 u109 109) u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z337 7),(R Z5043 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1339 u94 94),Z5439,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2396 u109 109),Z6758,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3611⟩,⟨⟨Z599,(R Z5141 u84 84),Z599,Z599⟩,⟨(R Z1630 u64 64),Z5608,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2656,Z6953,Z2656,Z2656⟩,Z3830⟩,⟨⟨Z882,(R (R (R Z5250 u36 36) u100 100) u109 109),Z882,Z882⟩,⟨Z1954,(R (R (R Z5685 u36 36) u100 100) u109 109),Z1954,Z1954⟩,⟨Z2878,Z7483,Z2878,Z2878⟩,Z4300⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4943,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),Z5366,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2219,(R Z5818 u109 109),Z2219,Z2219⟩,(R u63 Z3228 63)⟩,⟨⟨(R u1 Z398 1),(R Z5066 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1396 28),Z5464,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2472,Z6811,Z2472,Z2472⟩,Z3675⟩,⟨⟨Z679,(R (R Z5170 u84 84) u109 109),Z679,Z679⟩,⟨(R u65 Z1700 65),(R (R Z5626 u109 109) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2679,Z7087,Z2679,Z2679⟩,Z3874⟩,⟨⟨(R Z964 u84 84),(R Z5269 u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5711 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2923,Z7554,Z2923,Z2923⟩,(R (R Z4472 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4988,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5384 u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2245,Z5843,Z2245,Z2245⟩,Z3359⟩,⟨⟨Z472,(R Z5086 u84 84),Z472,Z472⟩,⟨(R u28 (R u12 Z1413 12) 28),(R Z5484 u109 109),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2507,Z6868,Z2507,Z2507⟩,Z3735⟩,⟨⟨(R u12 Z765 12),Z5201,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R Z1763 u114 114),Z5647,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7198,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4083⟩,⟨⟨(R u28 Z985 28),(R Z5292 u114 114),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2050,Z5736,Z2050,Z2050⟩,⟨(R u121 Z2951 121),Z7729,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4507 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4679 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1093,(R Z5321 u114 114),Z1093,Z1093⟩,⟨(R u121 Z2112 121),Z5770,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z309 7),Z5027,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u28 Z1289 28),Z5408,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2313,Z6717,Z2313,Z2313⟩,Z3521⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R (R (R Z5127 u36 36) u84 84) u100 100),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R Z1574 u29 29),(R (R (R Z5592 u36 36) u100 100) u114 114),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2632,Z6926,Z2632,Z2632⟩,Z3801⟩,⟨⟨(R u65 Z845 65),Z5237,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1922 u109 109),(R (R (R Z5672 u36 36) u100 100) u109 109),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u63 Z2839 63),Z7405,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4927,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,(R (R Z5353 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2177,(R Z5796 u114 114),Z2177,Z2177⟩,Z3105⟩,⟨⟨(R u71 Z361 71),Z5049,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1347 28),(R (R Z5444 u36 36) u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u63 Z2407 63),Z6763,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3620⟩,⟨⟨Z652,(R (R Z5149 u84 84) u109 109),Z652,Z652⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5612,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2662,Z6965,Z2662,Z2662⟩,Z3839⟩,⟨⟨Z907,(R (R Z5254 u36 36) u100 100),Z907,Z907⟩,⟨Z1966,(R (R Z5691 u36 36) u100 100),Z1966,Z1966⟩,⟨Z2897,Z7490,Z2897,Z2897⟩,Z4358⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4947,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1193,Z5370,Z1193,Z1193⟩,⟨Z2223,(R (R Z5823 u109 109) u114 114),Z2223,Z2223⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z5073 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1401 28),Z5468,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6816,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3691⟩,⟨⟨Z689,(R (R Z5179 u84 84) u114 114),Z689,Z689⟩,⟨Z1706,(R Z5630 u109 109),Z1706,Z1706⟩,⟨Z2697,Z7092,Z2697,Z2697⟩,Z3878⟩,⟨⟨Z969,Z5275,Z969,Z969⟩,⟨(R u71 Z2012 71),(R Z5719 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2929 u128 128),Z7584,(R Z2929 u128 128),(R Z2929 u128 128)⟩,(R (R (R Z4484 u36 36) u100 100) u109 109)⟩⟩,⟨⟨⟨Z267,(R (R Z4995 u36 36) u100 100),Z267,Z267⟩,⟨(R Z1234 u84 84),Z5388,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u12 Z2252 12),Z5850,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3382⟩,⟨⟨Z484,(R Z5092 u84 84),Z484,Z484⟩,⟨(R u93 Z1487 93),Z5490,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u57 Z2525 57),Z6879,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3756⟩,⟨⟨(R u12 Z776 12),Z5205,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1802,(R (R Z5654 u36 36) u100 100),Z1802,Z1802⟩,⟨(R Z2767 u125 125),Z7211,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4123 u84 84)⟩,⟨⟨Z1023,Z5296,Z1023,Z1023⟩,⟨Z2058,Z5743,Z2058,Z2058⟩,⟨(R u121 Z2956 121),Z7791,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4715,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1103,(R (R Z5340 u36 36) u100 100),Z1103,Z1103⟩,⟨(R u121 Z2125 121),(R Z5776 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 Z319 71),(R Z5033 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z1299 28),Z5413,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6725,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3531⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R (R (R Z5131 u36 36) u84 84) u100 100),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u93 Z1590 93),(R (R Z5596 u36 36) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2642,Z6934,Z2642,Z2642⟩,Z3808⟩,⟨⟨(R u65 Z853 65),(R Z5241 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,(R (R Z5676 u36 36) u100 100),Z1928,Z1928⟩,⟨Z2857,Z7458,Z2857,Z2857⟩,Z4273⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4932,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5357 u36 36) u100 100) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2186,(R Z5802 u114 114),Z2186,Z2186⟩,(R Z3121 u92 92)⟩,⟨⟨(R u71 Z365 71),(R Z5057 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1384,(R (R Z5452 u36 36) u100 100),Z1384,Z1384⟩,⟨Z2432,Z6791,Z2432,Z2432⟩,Z3644⟩,⟨⟨Z660,(R Z5155 u84 84),Z660,Z660⟩,⟨(R u1 Z1663 1),(R Z5617 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,Z6986,Z2666,Z2666⟩,Z3859⟩,⟨⟨(R Z915 u114 114),Z5259,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1974,(R (R (R Z5696 u36 36) u100 100) u114 114),Z1974,Z1974⟩,⟨(R (R Z2904 u54 54) u64 64),Z7506,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4439 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4963,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1203,Z5375,Z1203,Z1203⟩,⟨Z2236,(R Z5830 u109 109),Z2236,Z2236⟩,Z3323⟩,⟨⟨(R u65 Z431 65),(R Z5078 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1405 28),(R Z5473 u109 109),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2493,Z6827,Z2493,Z2493⟩,Z3710⟩,⟨⟨(R Z702 u94 94),(R Z5190 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1732,Z5635,Z1732,Z1732⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),Z7149,(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,Z3882⟩,⟨⟨Z974,Z5281,Z974,Z974⟩,⟨(R u71 Z2019 71),(R Z5725 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),Z7625,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4492 u36 36) u100 100) u114 114)⟩⟩,⟨⟨⟨Z284,(R (R Z5000 u36 36) u100 100),Z284,Z284⟩,⟨(R u57 Z1245 57),(R Z5393 u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u12 Z2261 12),(R Z5858 u114 114),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3446⟩,⟨⟨(R Z488 u76 76),(R Z5100 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5495 u114 114),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u121 Z2550 121),Z6889,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3762⟩,⟨⟨Z800,Z5211,Z800,Z800⟩,⟨(R Z1814 u100 100),(R (R Z5658 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2806 126),Z7267,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R (R Z4144 u36 36) u84 84) u100 100)⟩,⟨⟨(R u93 Z1054 93),(R Z5301 u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2071,Z5754,Z2071,Z2071⟩,⟨(R u121 Z2963 121),Z7812,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4635 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,Z5314,Z1076,Z1076⟩,⟨(R Z2079 u100 100),Z5759,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7844,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z293,(R Z5013 u109 109),Z293,Z293⟩,⟨(R u121 Z1271 121),Z5399,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2289 u100 100),Z6038,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3454⟩,⟨⟨Z493,(R (R Z5119 u84 84) u109 109),Z493,Z493⟩,⟨(R u62 Z1518 62),Z5504,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2581 u54 54),Z6911,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3780⟩,⟨⟨(R Z808 u79 79),(R Z5216 u114 114),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1893,(R (R (R Z5664 u36 36) u100 100) u109 109),Z1893,Z1893⟩,⟨(R Z2821 u114 114),Z7288,(R Z2821 u114 114),(R Z2821 u114 114)⟩,(R (R Z4206 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4914 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,Z5345,Z1115,Z1115⟩,⟨(R Z2157 u46 46),Z5784,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z329 71),Z5039,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1322,(R Z5435 u109 109),Z1322,Z1322⟩,⟨(R u126 Z2391 126),Z6749,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3566⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R (R (R Z5136 u36 36) u84 84) u100 100),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 Z1611 28),(R Z5602 u114 114),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2647,Z6950,Z2647,Z2647⟩,Z3827⟩,⟨⟨Z875,(R (R Z5247 u36 36) u100 100),Z875,Z875⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5682 u36 36) u100 100) u109 109),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2875 u127 127),Z7472,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4292 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4940 u36 36) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1167 71),Z5363,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,Z5811,Z2212,Z2212⟩,(R u126 Z3205 126)⟩,⟨⟨Z386,(R Z5063 u84 84),Z386,Z386⟩,⟨(R Z1392 u92 92),(R Z5458 u114 114),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2459,Z6806,Z2459,Z2459⟩,Z3671⟩,⟨⟨(R Z676 u46 46),(R (R (R Z5166 u84 84) u109 109) u114 114),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1694 65),Z5622,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2673,Z7077,Z2673,Z2673⟩,Z3866⟩,⟨⟨Z940,Z5264,Z940,Z940⟩,⟨(R u7 Z1986 7),(R (R Z5703 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2916,Z7543,Z2916,Z2916⟩,Z4461⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4984,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1223,Z5380,Z1223,Z1223⟩,⟨Z2241,(R Z5839 u114 114),Z2241,Z2241⟩,Z3341⟩,⟨⟨(R u12 Z456 12),(R Z5083 u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5479,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R Z2504 u128 128),Z6857,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3719⟩,⟨⟨(R u7 Z719 7),Z5198,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1760 u100 100),(R Z5641 u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7190,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4055⟩,⟨⟨Z980,(R Z5288 u109 109),Z980,Z980⟩,⟨Z2030,(R Z5732 u114 114),Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z7675,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4503 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4658,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,Z5318,Z1082,Z1082⟩,⟨(R u57 Z2086 57),(R Z5765 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7850,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z297,Z5017,Z297,Z297⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5404 u114 114),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6661,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3491⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5123 u84 84),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1553,(R (R Z5589 u36 36) u100 100),Z1553,Z1553⟩,⟨Z2619,Z6920,Z2619,Z2619⟩,Z3787⟩,⟨⟨(R u1 Z828 1),Z5220,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1919 u109 109),(R (R Z5668 u36 36) u100 100),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u63 Z2830 63),Z7326,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4223 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4921,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1126 u94 94),Z5349,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2162 u46 46),(R Z5792 u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3071⟩,⟨⟨(R u7 Z338 7),(R Z5044 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5440,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2401,Z6760,Z2401,Z2401⟩,Z3613⟩,⟨⟨(R Z620 u29 29),(R Z5144 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1640,(R Z5609 u109 109),Z1640,Z1640⟩,⟨Z2659,Z6955,Z2659,Z2659⟩,Z3833⟩,⟨⟨Z884,(R (R Z5251 u36 36) u100 100),Z884,Z884⟩,⟨Z1955,(R (R (R Z5687 u36 36) u100 100) u114 114),Z1955,Z1955⟩,⟨Z2884,Z7484,Z2884,Z2884⟩,Z4303⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4944 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5367 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2220,(R Z5819 u109 109),Z2220,Z2220⟩,(R u63 Z3231 63)⟩,⟨⟨(R u65 Z415 65),(R Z5068 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z5465 u109 109),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6812,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3677⟩,⟨⟨Z680,(R Z5175 u84 84),Z680,Z680⟩,⟨(R u65 Z1701 65),(R Z5627 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2681,Z7088,Z2681,Z2681⟩,Z3875⟩,⟨⟨(R Z966 u84 84),Z5270,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1996 7),Z5715,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2925 u128 128),Z7557,(R Z2925 u128 128),(R Z2925 u128 128)⟩,(R (R Z4475 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4989,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1230 u84 84),Z5385,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u12 Z2246 12),Z5845,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3372⟩,⟨⟨Z473,(R Z5089 u84 84),Z473,Z473⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5485 u109 109),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R u57 Z2509 57),Z6869,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3737⟩,⟨⟨(R u12 Z770 12),(R Z5202 u114 114),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5648,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2755,Z7199,Z2755,Z2755⟩,(R Z4099 u114 114)⟩,⟨⟨(R u28 Z987 28),Z5293,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2053 u36 36),(R Z5738 u114 114),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2952 121),Z7731,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4508 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4683 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1098 u54 54),Z5323,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u121 Z2117 121),Z5772,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z310 7),(R Z5029 u109 109),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u28 Z1291 28),Z5409,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6718,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3524⟩,⟨⟨(R u12 Z551 12),(R (R (R Z5128 u36 36) u84 84) u100 100),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u93 Z1580 93),(R (R Z5593 u36 36) u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2634,Z6927,Z2634,Z2634⟩,Z3803⟩,⟨⟨(R u65 Z847 65),Z5238,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1923 u109 109),(R (R Z5673 u36 36) u100 100),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u63 Z2840 63),Z7417,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4264⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4929 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),(R (R Z5354 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2180,Z5798,Z2180,Z2180⟩,(R Z3118 u128 128)⟩,⟨⟨(R u71 Z362 71),Z5051,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1349 28),(R (R (R Z5448 u36 36) u100 100) u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u63 Z2413 63),Z6780,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3632⟩,⟨⟨Z654,(R Z5150 u84 84),Z654,Z654⟩,⟨(R (R Z1656 u94 94) u128 128),Z5613,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2663,Z6976,Z2663,Z2663⟩,Z3840⟩,⟨⟨(R (R Z912 u84 84) u114 114),(R (R Z5255 u36 36) u100 100),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1971,(R (R (R Z5693 u36 36) u100 100) u114 114),Z1971,Z1971⟩,⟨(R (R Z2899 u54 54) u64 64),Z7493,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4422 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4948,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1195,Z5371,Z1195,Z1195⟩,⟨Z2225,(R (R Z5824 u109 109) u114 114),Z2225,Z2225⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z5075 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 (R u12 Z1402 12) 28),Z5469,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨Z2481,Z6817,Z2481,Z2481⟩,Z3696⟩,⟨⟨Z691,(R (R Z5181 u84 84) u114 114),Z691,Z691⟩,⟨Z1712,(R Z5632 u114 114),Z1712,Z1712⟩,⟨(R (R Z2713 u100 100) u114 114),Z7101,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3879⟩,⟨⟨Z971,(R Z5277 u109 109),Z971,Z971⟩,⟨(R u71 Z2013 71),Z5720,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2930 u128 128),Z7586,(R Z2930 u128 128),(R Z2930 u128 128)⟩,(R (R Z4487 u36 36) u100 100)⟩⟩,⟨⟨⟨Z268,(R (R (R Z4996 u36 36) u100 100) u114 114),Z268,Z268⟩,⟨Z1235,(R Z5390 u109 109),Z1235,Z1235⟩,⟨Z2254,(R Z5853 u114 114),Z2254,Z2254⟩,Z3384⟩,⟨⟨Z485,(R (R Z5094 u84 84) u109 109),Z485,Z485⟩,⟨(R u93 Z1490 93),Z5491,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 Z2544 121),Z6882,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3758⟩,⟨⟨(R u12 Z777 12),Z5206,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1805,(R (R (R Z5655 u36 36) u100 100) u109 109),Z1805,Z1805⟩,⟨(R Z2769 u125 125),Z7212,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4126 u84 84)⟩,⟨⟨Z1027,(R Z5298 u114 114),Z1027,Z1027⟩,⟨Z2059,Z5745,Z2059,Z2059⟩,⟨(R u121 Z2957 121),Z7795,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4567 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4904 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,Z5341,Z1105,Z1105⟩,⟨(R Z2131 u109 109),(R Z5777 u114 114),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z321 71),(R Z5034 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z1300 28),Z5415,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2321 u61 61),Z6726,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3533⟩,⟨⟨(R u12 Z557 12),(R (R (R (R Z5132 u36 36) u84 84) u100 100) u114 114),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5598,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2643,Z6943,Z2643,Z2643⟩,Z3809⟩,⟨⟨(R u65 Z854 65),Z5242,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,(R (R Z5677 u36 36) u100 100),Z1931,Z1931⟩,⟨Z2858,Z7463,Z2858,Z2858⟩,Z4274⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4933,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1158 71),(R (R Z5358 u36 36) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2187,(R Z5803 u114 114),Z2187,Z2187⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u71 Z366 71),(R Z5058 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1388 u92 92),Z5454,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6793,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3645⟩,⟨⟨Z664,(R (R Z5157 u84 84) u109 109),Z664,Z664⟩,⟨(R u1 Z1666 1),Z5618,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2667,Z7025,Z2667,Z2667⟩,Z3860⟩,⟨⟨(R (R Z916 u84 84) u114 114),(R Z5260 u109 109),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨Z1975,(R (R Z5698 u36 36) u100 100),Z1975,Z1975⟩,⟨Z2905,Z7516,Z2905,Z2905⟩,(R Z4445 u114 114)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4979 u36 36) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1210,(R Z5376 u114 114),Z1210,Z1210⟩,⟨Z2237,(R Z5832 u109 109),Z2237,Z2237⟩,Z3326⟩,⟨⟨Z440,(R Z5079 u84 84),Z440,Z440⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5474,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2495,Z6833,Z2495,Z2495⟩,Z3712⟩,⟨⟨(R Z703 u94 94),Z5193,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1734 u36 36),Z5636,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7151,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3883⟩,⟨⟨(R u28 Z975 28),Z5282,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2021 71),(R (R Z5726 u109 109) u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),Z7627,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4495 u36 36) u100 100)⟩⟩,⟨⟨⟨Z288,(R Z5004 u109 109),Z288,Z288⟩,⟨(R Z1256 u29 29),(R Z5394 u109 109),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2269,(R Z5860 u114 114),Z2269,Z2269⟩,Z3447⟩,⟨⟨(R Z489 u76 76),(R (R (R Z5115 u36 36) u84 84) u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5496 u114 114),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u121 Z2551 121),Z6893,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3763⟩,⟨⟨Z804,Z5212,Z804,Z804⟩,⟨(R Z1815 u100 100),(R (R Z5659 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u126 Z2807 126),Z7271,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4148 u84 84)⟩,⟨⟨(R u93 Z1058 93),Z5304,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2072,(R Z5755 u114 114),Z2072,Z2072⟩,⟨(R (R u121 Z2964 121) u125 125),Z7813,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4642 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,(R (R Z5315 u36 36) u100 100),Z1077,Z1077⟩,⟨(R Z2081 u100 100),(R Z5761 u109 109),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7845,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z294,Z5014,Z294,Z294⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5400,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6110,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3455⟩,⟨⟨(R u12 Z503 12),(R Z5120 u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u62 Z1519 62),Z5506,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2582 u54 54),Z6912,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3782⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z5217,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1894,(R (R Z5665 u36 36) u100 100),Z1894,Z1894⟩,⟨Z2825,Z7292,Z2825,Z2825⟩,(R (R Z4207 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4915 u84 84) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1118,(R Z5346 u114 114),Z1118,Z1118⟩,⟨(R Z2159 u46 46),Z5786,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z332 71),Z5040,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5436,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u126 Z2393 126),Z6751,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3570⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R Z5139 u84 84),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 Z1612 28),Z5604,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2651,Z6951,Z2651,Z2651⟩,Z3828⟩,⟨⟨Z877,(R (R Z5248 u36 36) u100 100),Z877,Z877⟩,⟨Z1951,(R (R (R Z5683 u36 36) u100 100) u109 109),Z1951,Z1951⟩,⟨(R Z2876 u127 127),Z7477,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4298⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4941,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),Z5364,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2216,Z5812,Z2216,Z2216⟩,(R u126 Z3207 126)⟩,⟨⟨(R u1 Z392 1),(R Z5064 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,Z5460,Z1393,Z1393⟩,⟨Z2461,Z6807,Z2461,Z2461⟩,Z3672⟩,⟨⟨(R Z677 u46 46),(R (R Z5168 u84 84) u109 109),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1695 65),Z5623,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2675,Z7079,Z2675,Z2675⟩,Z3868⟩,⟨⟨Z958,Z5266,Z958,Z958⟩,⟨(R u7 Z1987 7),(R (R Z5705 u36 36) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2917,Z7545,Z2917,Z2917⟩,Z4463⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4985 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1224,(R Z5382 u109 109),Z1224,Z1224⟩,⟨Z2242,(R Z5840 u114 114),Z2242,Z2242⟩,Z3351⟩,⟨⟨Z459,(R Z5084 u84 84),Z459,Z459⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z5481 u109 109),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R Z2505 u128 128),Z6858,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3722⟩,⟨⟨(R u7 Z720 7),Z5199,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5643,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7195,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4057⟩,⟨⟨(R u28 Z981 28),(R Z5289 u109 109),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2038,Z5733,Z2038,Z2038⟩,⟨(R (R u57 Z2948 57) u61 61),Z7723,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4504 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4659,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1084,(R Z5319 u109 109),Z1084,Z1084⟩,⟨(R u57 Z2089 57),(R Z5766 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z7851,Z3018,Z3018⟩⟩,⟨⟨Z298,Z5018,Z298,Z298⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5405 u114 114),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6690,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3498⟩,⟨⟨(R Z543 u76 76),(R Z5124 u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u63 Z1560 63),(R (R (R Z5590 u36 36) u100 100) u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2620,Z6921,Z2620,Z2620⟩,Z3789⟩,⟨⟨(R u65 Z840 65),(R (R Z5235 u36 36) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1920,(R (R Z5669 u36 36) u100 100),Z1920,Z1920⟩,⟨(R u63 Z2834 63),Z7337,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z4227⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4922,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1127 u94 94),Z5350,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2166,(R Z5793 u109 109),Z2166,Z2166⟩,(R u28 Z3091 28)⟩,⟨⟨(R u7 Z343 7),(R Z5045 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,Z5441,Z1341,Z1341⟩,⟨Z2402,Z6761,Z2402,Z2402⟩,Z3615⟩,⟨⟨(R u93 Z631 93),(R Z5146 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5610,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2660,Z6956,Z2660,Z2660⟩,Z3835⟩,⟨⟨Z885,(R (R (R Z5252 u36 36) u100 100) u114 114),Z885,Z885⟩,⟨Z1959,(R (R Z5688 u36 36) u100 100),Z1959,Z1959⟩,⟨Z2885,Z7487,Z2885,Z2885⟩,Z4307⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4945,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1175 71),Z5368,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2221,(R Z5820 u109 109),Z2221,Z2221⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z5069 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1398 28),Z5466,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6813,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3679⟩,⟨⟨Z683,(R Z5176 u84 84),Z683,Z683⟩,⟨(R u65 Z1703 65),(R Z5628 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2684,Z7089,Z2684,Z2684⟩,Z3876⟩,⟨⟨(R Z967 u84 84),Z5273,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2007 71),(R Z5717 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2926 u128 128),Z7558,(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R (R Z4476 u36 36) u100 100)⟩⟩,⟨⟨⟨Z247,(R (R Z4993 u36 36) u100 100),Z247,Z247⟩,⟨(R Z1231 u84 84),Z5386,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2248,Z5847,Z2248,Z2248⟩,Z3375⟩,⟨⟨Z476,(R (R (R Z5090 u36 36) u84 84) u100 100),Z476,Z476⟩,⟨(R u93 Z1484 93),(R Z5486 u109 109),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u57 Z2512 57),Z6872,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3738⟩,⟨⟨(R u12 Z771 12),Z5203,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1787 u36 36),Z5650,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2758,Z7200,Z2758,Z2758⟩,Z4107⟩,⟨⟨(R u28 Z988 28),Z5294,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2054,(R Z5739 u114 114),Z2054,Z2054⟩,⟨(R u121 Z2953 121),Z7732,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4531 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4688 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1101 u54 54),Z5324,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 Z2119 121),(R Z5774 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z317 7),(R (R Z5030 u109 109) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1293,Z5410,Z1293,Z1293⟩,⟨(R (R Z2318 u46 46) u61 61),Z6719,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3527⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R (R (R Z5129 u36 36) u84 84) u100 100),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u93 Z1581 93),(R (R Z5594 u36 36) u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2635,Z6929,Z2635,Z2635⟩,Z3805⟩,⟨⟨(R u65 Z849 65),(R Z5239 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,(R (R (R Z5674 u36 36) u100 100) u114 114),Z1924,Z1924⟩,⟨Z2848,Z7428,Z2848,Z2848⟩,(R (R Z4266 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4930,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1145 7),(R (R (R Z5355 u36 36) u100 100) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2183,Z5799,Z2183,Z2183⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R u71 Z363 71),Z5052,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1350 28),(R (R Z5450 u36 36) u100 100),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u63 Z2415 63),Z6789,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3635⟩,⟨⟨Z657,(R Z5153 u84 84),Z657,Z657⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5614,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2664,Z6977,Z2664,Z2664⟩,Z3854⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z5256 u36 36) u100 100),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1972,(R (R (R Z5694 u36 36) u100 100) u114 114),Z1972,Z1972⟩,⟨(R (R Z2900 u54 54) u64 64),Z7499,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4423 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4949,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1197,Z5373,Z1197,Z1197⟩,⟨Z2228,(R (R Z5825 u109 109) u114 114),Z2228,Z2228⟩,Z3318⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5076 u36 36) u84 84) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1403 28),Z5470,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2487,Z6818,Z2487,Z2487⟩,Z3707⟩,⟨⟨(R Z699 u94 94),(R Z5185 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1720,Z5633,Z1720,Z1720⟩,⟨(R (R Z2714 u84 84) u114 114),Z7112,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,Z3880⟩,⟨⟨(R u28 Z972 28),Z5278,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2016 71),Z5721,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2933 57),Z7602,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4488 u36 36) u100 100)⟩⟩,⟨⟨⟨Z269,(R (R Z4998 u36 36) u100 100),Z269,Z269⟩,⟨(R u57 Z1239 57),(R (R Z5391 u109 109) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u12 Z2255 12),(R Z5854 u114 114),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3385⟩,⟨⟨Z486,(R Z5095 u84 84),Z486,Z486⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5492,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u121 Z2547 121),Z6883,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3759⟩,⟨⟨Z798,Z5209,Z798,Z798⟩,⟨Z1808,(R (R Z5656 u36 36) u100 100),Z1808,Z1808⟩,⟨(R Z2770 u125 125),Z7216,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4128 u84 84)⟩,⟨⟨(R Z1044 u29 29),(R Z5299 u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2064,Z5748,Z2064,Z2064⟩,⟨(R u121 Z2961 121),Z7808,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4573⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4905 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,Z5342,Z1108,Z1108⟩,⟨Z2136,Z5779,Z2136,Z2136⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z322 71),(R Z5036 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1302 28),(R (R Z5431 u36 36) u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 Z2386 126),Z6731,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3534⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R (R (R Z5133 u36 36) u84 84) u100 100),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨Z1606,Z5599,Z1606,Z1606⟩,⟨Z2644,Z6946,Z2644,Z2644⟩,Z3823⟩,⟨⟨(R u65 Z856 65),Z5243,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,(R (R Z5678 u36 36) u100 100),Z1937,Z1937⟩,⟨Z2863,Z7464,Z2863,Z2863⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4935,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1161 71),(R (R Z5359 u36 36) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2188,(R Z5804 u114 114),Z2188,Z2188⟩,(R u62 Z3190 62)⟩,⟨⟨(R u71 Z368 71),(R Z5060 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1389 u92 92),Z5455,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6800,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3649⟩,⟨⟨Z669,(R Z5158 u84 84),Z669,Z669⟩,⟨(R u1 Z1672 1),(R Z5619 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,Z7026,Z2668,Z2668⟩,Z3861⟩,⟨⟨Z917,Z5261,Z917,Z917⟩,⟨Z1976,(R (R Z5699 u36 36) u100 100),Z1976,Z1976⟩,⟨Z2907,Z7520,Z2907,Z2907⟩,(R Z4446 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4981,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1212,Z5377,Z1212,Z1212⟩,⟨Z2238,(R Z5833 u109 109),Z2238,Z2238⟩,Z3331⟩,⟨⟨Z450,(R (R Z5080 u84 84) u109 109),Z450,Z450⟩,⟨(R u28 Z1407 28),(R Z5475 u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2498,Z6835,Z2498,Z2498⟩,Z3713⟩,⟨⟨(R Z704 u94 94),Z5195,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1743,(R Z5638 u114 114),Z1743,Z1743⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),Z7164,(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩,Z3884⟩,⟨⟨Z976,Z5283,Z976,Z976⟩,⟨(R u71 Z2022 71),(R Z5727 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2941 57),Z7628,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4499 u36 36) u100 100)⟩⟩,⟨⟨⟨Z289,Z5007,Z289,Z289⟩,⟨(R u121 Z1265 121),(R Z5395 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2271,Z5864,Z2271,Z2271⟩,Z3449⟩,⟨⟨(R Z490 u76 76),(R Z5116 u84 84),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u62 Z1513 62),(R Z5497 u114 114),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2556 u114 114),Z6895,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3775⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z5213,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R Z1816 u100 100),(R (R Z5660 u36 36) u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u126 Z2812 126),Z7278,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4167 u84 84) u114 114)⟩,⟨⟨(R u93 Z1060 93),Z5305,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2076,Z5756,Z2076,Z2076⟩,⟨Z2965,Z7817,Z2965,Z2965⟩,Z4606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4643 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1078,Z5316,Z1078,Z1078⟩,⟨(R Z2082 u100 100),(R (R Z5762 u109 109) u114 114),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7848,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z295,(R Z5015 u114 114),Z295,Z295⟩,⟨(R u121 Z1276 121),Z5401,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2291 u76 76),Z6150,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3456⟩,⟨⟨Z535,(R (R Z5121 u84 84) u114 114),Z535,Z535⟩,⟨(R u62 Z1520 62),(R (R Z5587 u36 36) u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2585 u54 54),Z6917,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3783⟩,⟨⟨(R u1 Z814 1),Z5218,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1898,(R (R (R Z5666 u36 36) u100 100) u114 114),Z1898,Z1898⟩,⟨Z2826,Z7314,Z2826,Z2826⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4917 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1121,Z5347,Z1121,Z1121⟩,⟨Z2160,(R Z5789 u109 109),Z2160,Z2160⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5042 u114 114),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5437 u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u126 Z2394 126),Z6752,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3603⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R (R Z5140 u84 84) u109 109),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 Z1617 28),Z5606,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2655,Z6952,Z2655,Z2655⟩,Z3829⟩,⟨⟨Z879,(R (R Z5249 u36 36) u100 100),Z879,Z879⟩,⟨Z1952,(R (R (R Z5684 u36 36) u100 100) u109 109),Z1952,Z1952⟩,⟨(R Z2877 u127 127),Z7480,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4299⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4942,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5365 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2217,Z5814,Z2217,Z2217⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z395 1),(R (R Z5065 u84 84) u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u28 Z1395 28),Z5462,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2463,Z6810,Z2463,Z2463⟩,Z3674⟩,⟨⟨(R Z678 u46 46),(R (R Z5169 u84 84) u109 109),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1698 65),(R Z5625 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2677,Z7084,Z2677,Z2677⟩,Z3873⟩,⟨⟨Z961,Z5268,Z961,Z961⟩,⟨(R u7 Z1990 7),(R Z5709 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2920,Z7553,Z2920,Z2920⟩,(R (R Z4471 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4987,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1228,Z5383,Z1228,Z1228⟩,⟨Z2243,(R Z5841 u114 114),Z2243,Z2243⟩,Z3353⟩,⟨⟨Z460,(R Z5085 u84 84),Z460,Z460⟩,⟨(R u28 Z1412 28),(R (R Z5482 u109 109) u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2506 u128 128),Z6859,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3733⟩,⟨⟨Z758,(R Z5200 u109 109),Z758,Z758⟩,⟨(R (R Z1762 u100 100) u114 114),Z5645,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7196,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4063⟩,⟨⟨(R u28 Z984 28),(R Z5290 u109 109),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2044,Z5734,Z2044,Z2044⟩,⟨(R u121 Z2949 121),Z7728,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4506 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4667,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1087,Z5320,Z1087,Z1087⟩,⟨(R u57 Z2095 57),(R Z5768 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z302 7),Z5019,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1288,(R Z5406 u114 114),Z1288,Z1288⟩,⟨Z2306,Z6706,Z2306,Z2306⟩,Z3505⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z5125 u84 84),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u63 Z1563 63),(R (R Z5591 u36 36) u100 100),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2623,Z6924,Z2623,Z2623⟩,Z3795⟩,⟨⟨(R u65 Z843 65),Z5236,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1921 u109 109),(R (R Z5670 u36 36) u100 100),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u63 Z2836 63),Z7392,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4231 u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4925 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1128 u94 94),(R (R Z5352 u36 36) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2175,(R Z5794 u109 109),Z2175,Z2175⟩,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z344 7),Z5047,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1346 28),(R (R Z5443 u36 36) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u63 Z2404 63),Z6762,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3619⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5148 u84 84),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5611 u114 114),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2661,Z6958,Z2661,Z2661⟩,Z3837⟩,⟨⟨Z895,(R (R Z5253 u36 36) u100 100),Z895,Z895⟩,⟨Z1962,(R (R Z5689 u36 36) u100 100),Z1962,Z1962⟩,⟨Z2888,Z7488,Z2888,Z2888⟩,(R (R Z4322 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4946 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1182,Z5369,Z1182,Z1182⟩,⟨Z2222,(R Z5821 u109 109),Z2222,Z2222⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z5071 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5467 u114 114),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6814,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3689⟩,⟨⟨Z685,(R (R Z5178 u84 84) u114 114),Z685,Z685⟩,⟨(R u65 Z1704 65),(R Z5629 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2691 u36 36),Z7090,(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z3877⟩,⟨⟨(R Z968 u84 84),Z5274,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2010 71),Z5718,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2928 u128 128),Z7576,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R (R Z4479 u36 36) u100 100)⟩⟩,⟨⟨⟨Z265,(R (R (R Z4994 u36 36) u100 100) u109 109),Z265,Z265⟩,⟨(R Z1233 u84 84),Z5387,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u12 Z2249 12),Z5848,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3378⟩,⟨⟨Z483,(R Z5091 u84 84),Z483,Z483⟩,⟨(R u93 Z1485 93),(R Z5488 u114 114),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u57 Z2518 57),Z6878,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3739⟩,⟨⟨Z774,Z5204,Z774,Z774⟩,⟨(R Z1788 u36 36),(R (R Z5653 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2766 u125 125),Z7201,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4115⟩,⟨⟨(R u28 Z990 28),Z5295,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z2055 u36 36),(R Z5741 u114 114),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2955 121),Z7779,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4559 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4714,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1102 u54 54),Z5325,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u121 Z2123 121),(R Z5775 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z318 71),(R Z5032 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1294,Z5412,Z1294,Z1294⟩,⟨(R (R Z2319 u46 46) u61 61),Z6723,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3528⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R (R (R (R Z5130 u36 36) u84 84) u100 100) u109 109),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨Z1584,(R (R Z5595 u36 36) u100 100),Z1584,Z1584⟩,⟨Z2640,Z6931,Z2640,Z2640⟩,Z3806⟩,⟨⟨(R u65 Z851 65),Z5240,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,(R (R Z5675 u36 36) u100 100),Z1925,Z1925⟩,⟨Z2852,Z7442,Z2852,Z2852⟩,(R (R Z4267 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4931 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),(R (R Z5356 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2185,Z5800,Z2185,Z2185⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u71 Z364 71),Z5054,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1379,(R (R Z5451 u36 36) u100 100),Z1379,Z1379⟩,⟨(R u63 Z2417 63),Z6790,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3642⟩,⟨⟨Z658,(R Z5154 u84 84),Z658,Z658⟩,⟨Z1659,Z5615,Z1659,Z1659⟩,⟨Z2665,Z6979,Z2665,Z2665⟩,Z3858⟩,⟨⟨(R (R Z914 u84 84) u114 114),Z5258,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1973,(R (R (R Z5695 u36 36) u100 100) u114 114),Z1973,Z1973⟩,⟨(R (R Z2902 u54 54) u64 64),Z7504,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4437 u109 109)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4950,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1200,(R Z5374 u109 109),Z1200,Z1200⟩,⟨Z2230,(R (R Z5826 u109 109) u114 114),Z2230,Z2230⟩,Z3319⟩,⟨⟨(R u65 Z428 65),(R Z5077 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5471,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2491,Z6823,Z2491,Z2491⟩,Z3708⟩,⟨⟨(R Z701 u94 94),(R Z5188 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1729,Z5634,Z1729,Z1729⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),Z7137,(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,Z3881⟩,⟨⟨Z973,Z5280,Z973,Z973⟩,⟨(R u71 Z2018 71),Z5723,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2936 57),Z7621,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R (R Z4491 u36 36) u100 100) u114 114)⟩⟩,⟨⟨⟨Z270,(R (R Z4999 u36 36) u100 100),Z270,Z270⟩,⟨(R u57 Z1244 57),(R Z5392 u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u12 Z2258 12),(R Z5855 u114 114),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3386⟩,⟨⟨(R Z487 u76 76),(R Z5098 u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5494 u114 114),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u121 Z2548 121),Z6885,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3760⟩,⟨⟨Z799,(R (R Z5210 u36 36) u100 100),Z799,Z799⟩,⟨(R Z1813 u100 100),(R (R (R Z5657 u36 36) u100 100) u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u126 Z2800 126),Z7266,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R (R Z4142 u36 36) u84 84) u100 100)⟩,⟨⟨(R u93 Z1051 93),(R Z5300 u114 114),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2070,(R Z5753 u109 109),Z2070,Z2070⟩,⟨(R u121 Z2962 121),Z7809,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4908 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1109,Z5343,Z1109,Z1109⟩,⟨Z2145,Z5781,Z2145,Z2145⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z326 71),Z5037,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1305,Z5432,Z1305,Z1305⟩,⟨(R u126 Z2388 126),Z6733,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3545⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R (R (R Z5134 u36 36) u84 84) u100 100),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 Z1607 28),(R Z5600 u109 109),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2645,Z6947,Z2645,Z2645⟩,Z3824⟩,⟨⟨Z859,Z5244,Z859,Z859⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z5680 u36 36) u100 100) u109 109),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2872 u127 127),Z7465,(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z4287⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4937,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1163 71),(R (R Z5360 u36 36) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2189,(R Z5805 u114 114),Z2189,Z2189⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5061 u36 36) u84 84) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1390 u92 92),(R Z5456 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6803,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3663⟩,⟨⟨(R Z674 u46 46),(R Z5161 u84 84),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u65 Z1689 65),Z5620,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2670,Z7038,Z2670,Z2670⟩,Z3862⟩,⟨⟨Z926,(R Z5262 u114 114),Z926,Z926⟩,⟨(R u7 Z1981 7),(R (R Z5700 u36 36) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2908,Z7539,Z2908,Z2908⟩,(R Z4447 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4982,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1217,Z5378,Z1217,Z1217⟩,⟨Z2239,(R Z5835 u109 109),Z2239,Z2239⟩,Z3335⟩,⟨⟨(R u12 Z452 12),(R Z5081 u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5477,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R Z2501 u128 128),Z6837,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3716⟩,⟨⟨(R u7 Z710 7),(R (R Z5196 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1756,(R Z5639 u114 114),Z1756,Z1756⟩,⟨Z2731,Z7171,Z2731,Z2731⟩,Z3885⟩,⟨⟨(R u28 Z978 28),(R Z5285 u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2023 71),(R Z5728 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),Z7632,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4500 u36 36) u100 100)⟩⟩,⟨⟨⟨Z291,Z5008,Z291,Z291⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5397 u114 114),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2274,Z5866,Z2274,Z2274⟩,Z3451⟩,⟨⟨Z491,(R Z5117 u84 84),Z491,Z491⟩,⟨(R u62 Z1515 62),Z5499,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2563,Z6898,Z2563,Z2563⟩,Z3776⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z5214 u109 109),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1871,(R (R Z5661 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u126 Z2813 126),Z7280,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4190⟩,⟨⟨(R u93 Z1067 93),Z5308,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2077 u100 100),Z5757,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7837,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4623 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29757 ok29757)
