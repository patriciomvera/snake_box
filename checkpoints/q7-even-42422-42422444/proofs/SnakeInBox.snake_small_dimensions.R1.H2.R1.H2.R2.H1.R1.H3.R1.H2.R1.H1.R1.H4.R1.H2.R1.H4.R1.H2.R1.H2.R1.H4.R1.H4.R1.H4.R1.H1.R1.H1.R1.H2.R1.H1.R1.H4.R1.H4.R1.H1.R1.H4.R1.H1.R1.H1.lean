import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s32658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 57349) (lf 57349)) (node (lf 8338730055520019054755) (lf 8043744272225569259548) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15772377291) (lf 8265105231896812109908) (lf 15772377291) (lf 15772377291)) (node (lf 136905372803301) (lf 7231916385199915925512) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 900799099506311300) (lf 900805696441352220) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238059478307651596) (lf 7379517379178834346028) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974726248130400632900) (lf 74774642999304) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856689) (lf 81368558338068) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013707411) (lf 16107044875) (lf 12013707411) (lf 12013707411)) (node (lf 12013838485) (lf 7822320307239519846454) (lf 12013838485) (lf 12013838485)) (node (lf 1794139) (lf 138002265882656) (lf 1794139) (lf 1794139)) (node (lf 909407) (lf 828759098794573850) (lf 909407) (lf 909407))) (node (node (lf 8043492070650799079562) (lf 1080992560946429963) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11953868501719538221060) (lf 136354743648356) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 123709958095064) (lf 5682227753418909384712) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195173) (lf 882796791127900198) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335429) (lf 3391851) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 9150666010240467468316) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 9150611997831264501844) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234498218) (lf 8781532959386884407304) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10537279629) (lf 128649974317067) (lf 10537279629) (lf 10537279629)) (node (lf 7449485359) (lf 131952938975276) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 137998105100300) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056419) (lf 1044916484390305812) (lf 2056419) (lf 2056419))) (node (node (lf 14295474325) (lf 1080969472745799744) (lf 14295474325) (lf 14295474325)) (node (lf 1107986675685277862) (lf 8855401025763917086774) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6241869909) (lf 138001058676774) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 8781650062872800903194) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663780156267462668) (lf 7895981168451274506268) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15369543813) (lf 8855392024062220468288) (lf 15369543813) (lf 15369543813)) (node (lf 15772442819) (lf 7231790284410349322248) (lf 15772442819) (lf 15772442819)) (node (lf 3457325) (lf 909828291610361904) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 15704342568) (lf 57727112241161) (lf 57727112241161)) (node (lf 7584096329) (lf 8855491115348650704982) (lf 7584096329) (lf 7584096329)) (node (lf 16175177901) (lf 693631310576697356) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433745) (lf 12214951990) (lf 1433745) (lf 1433745)) (node (lf 62126769446959) (lf 8855392013067104190508) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108004270019068054) (lf 137998775877654) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16712130775) (lf 7453250300183650320406) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429708439) (lf 1026937269984591883) (lf 14429708439) (lf 14429708439)) (node (lf 4094009373) (lf 116561655005256) (lf 4094009373) (lf 4094009373)) (node (lf 53332690034775) (lf 101166881873968) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326221) (lf 130854232637472) (lf 3326221) (lf 3326221))) (node (node (lf 6375596059) (lf 105563585773596) (lf 6375596059) (lf 6375596059)) (node (lf 7047028807) (lf 8634103152771341254720) (lf 7047028807) (lf 7047028807)) (node (lf 1044961022799544484) (lf 693629111553441800) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3227973) (lf 122058139484230) (lf 3227973) (lf 3227973)))) (node (node (node (lf 73735) (lf 3408255) (lf 73735) (lf 73735)) (node (lf 783720904639398026) (lf 1026937269984591912) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839151123) (lf 8855491123045232099428) (lf 5839151123) (lf 5839151123)) (node (lf 16175194319) (lf 828759097855049740) (lf 16175194319) (lf 16175194319))) (node (node (lf 139277) (lf 14227767307) (lf 139277) (lf 139277)) (node (lf 132504104607889) (lf 9150666019036560490540) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709622509781) (lf 1130500273828397082) (lf 123709622509781) (lf 123709622509781)) (node (lf 1153058410315055288) (lf 8560199059796312801302) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 118757323341960) (lf 1080983766396960858) (lf 118757323341960) (lf 118757323341960)) (node (lf 140750441873584) (lf 123159664394326) (lf 140750441873584) (lf 140750441873584)) (node (lf 8265145767599913156766) (lf 1130525565414785092) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3162395) (lf 1044936279626416164) (lf 3162395) (lf 3162395))) (node (node (lf 10625756967207516209168) (lf 8633941003393546321948) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 118760746287240) (lf 8855401035659521736776) (lf 118760746287240) (lf 118760746287240)) (node (lf 66528037642341) (lf 828752500516749320) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211601) (lf 1044953867785797702) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 10773096719422698307588) (lf 8855401011470265925660) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15906463941) (lf 9150548947436481200212) (lf 15906463941) (lf 15906463941)) (node (lf 1925227) (lf 8191147077034557440008) (lf 1925227) (lf 1925227))) (node (node (lf 352267) (lf 1008892087498440732) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 8264961094718503436332) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400518164) (lf 1130522262853320712) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1085498367919587504) (lf 747678906701889556) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013756563) (lf 16644137080) (lf 12013756563) (lf 12013756563)) (node (lf 101167016476820) (lf 8412616117599299239990) (lf 101167016476820) (lf 101167016476820)) (node (lf 12765570287955624935450) (lf 138004682096672) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 17249018049) (lf 909828290133966874) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 819740897712603164) (lf 1286173) (lf 1286173)) (node (lf 125907571876035) (lf 7822320312737077985344) (lf 125907571876035) (lf 125907571876035)) (node (lf 140752589652184) (lf 6493884492663606050824) (lf 140752589652184) (lf 140752589652184)) (node (lf 3227943) (lf 8560262118987189125158) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 10846892702916925472774) (lf 864791188308672552) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 909391) (lf 8265123247394833252438) (lf 909391) (lf 909391)) (node (lf 7584194667) (lf 1044909887320539144) (lf 7584194667) (lf 7584194667))) (node (node (lf 11610988677) (lf 11543085067) (lf 11610988677) (lf 11610988677)) (node (lf 385063) (lf 7896071249239915102252) (lf 385063) (lf 385063)) (node (lf 65427317907479) (lf 1130485979774369812) (lf 65427317907479) (lf 65427317907479)) (node (lf 1859763) (lf 8781343815899115896854) (lf 1859763) (lf 1859763))) (node (node (lf 10537312389) (lf 963880280480464968) (lf 10537312389) (lf 10537312389)) (node (lf 1107986125593821334) (lf 8412724203990356328502) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241820701) (lf 1130522264866586662) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 792726996127137824) (lf 3514795) (lf 3514795))) (node (node (lf 86321998758028) (lf 8855211860285916020764) (lf 86321998758028) (lf 86321998758028)) (node (lf 47834058006599) (lf 8412679173491640680512) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076773038304280644) (lf 8191020976244990836744) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309873) (lf 882802288686039088) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 4630814725) (lf 4630814725)) (node (lf 10920940892388331929636) (lf 954868679756480552) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1513271053890732104) (lf 8634085152666482901082) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 1957999) (lf 7453178237092054122508) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 1008906381149601846) (lf 1695883) (lf 1695883)) (node (lf 62126769446957) (lf 8855401020266358947884) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287348821) (lf 1130500273559961622) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 8560081966206000955414) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551422750854) (lf 1008923973335646294) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 532511) (lf 125357748158536) (lf 532511) (lf 532511)) (node (lf 6510338079) (lf 1130522265537675312) (lf 6510338079) (lf 6510338079)) (node (lf 3260687) (lf 127550328717344) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 119857237147676) (lf 10671579287) (lf 10671579287)) (node (lf 7047028805) (lf 9150666030031676768320) (lf 7047028805) (lf 7047028805)) (node (lf 16577847529) (lf 8191047997842755108872) (lf 16577847529) (lf 16577847529)) (node (lf 3211591) (lf 1044946176573243466) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122439) (lf 85770966892555) (lf 1122439) (lf 1122439)) (node (lf 1053937981793255562) (lf 1026938369496236072) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295916691) (lf 137999045009434) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317913600174) (lf 882782497476739084) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 3288604689) (lf 14630871130) (lf 3288604689) (lf 3288604689)) (node (lf 8855301943827497320592) (lf 117659958689846) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136904298930391) (lf 1130514567479771162) (lf 136904298930391) (lf 136904298930391)) (node (lf 958525) (lf 8781650060673777647638) (lf 958525) (lf 958525))) (node (node (lf 118759605043336) (lf 1026943867054456843) (lf 118759605043336) (lf 118759605043336)) (node (lf 5033746499) (lf 136353804124246) (lf 5033746499) (lf 5033746499)) (node (lf 1004422578034032798) (lf 138003608223814) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3293467) (lf 999889283538534436) (lf 3293467) (lf 3293467))) (node (node (lf 2886000675) (lf 7896107269240841109532) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 8634058121173113978952) (lf 1663051) (lf 1663051)) (node (lf 66527500738601) (lf 6494001586253917896712) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342673) (lf 1071984262045827142) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548875) (lf 3490145) (lf 548875) (lf 548875)) (node (lf 11611185315) (lf 8855419025868775440412) (lf 11611185315) (lf 11611185315)) (node (lf 14832672909) (lf 8855419056655101018196) (lf 14832672909) (lf 14832672909)) (node (lf 13355938164705535475754) (lf 972878683709308936) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1400971) (lf 327687) (lf 1400971) (lf 1400971)) (node (lf 1062946280693907620) (lf 105564659515436) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510330671253) (lf 1130484879725854732) (lf 121510330671253) (lf 121510330671253)) (node (lf 974947) (lf 101165002440724) (lf 974947) (lf 974947))) (node (node (lf 1243008891726479364) (lf 954868679756480519) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 3691405351) (lf 8043735279319965663286) (lf 3691405351) (lf 3691405351)) (node (lf 122610245001371) (lf 138001058660388) (lf 122610245001371) (lf 122610245001371)) (node (lf 1157561459784024256) (lf 882790194058133530) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 15944730714125) (lf 981870486713860124) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295834821) (lf 8633977051981774651456) (lf 14295834821) (lf 14295834821)) (node (lf 6778806307) (lf 8190984947447971807240) (lf 6778806307) (lf 6778806307)) (node (lf 3408169) (lf 1044936280029069354) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (node (lf 12282290339) (lf 981884780365135912) (lf 12282290339) (lf 12282290339)) (node (lf 6375989319) (lf 9150566962934502342742) (lf 6375989319) (lf 6375989319)) (node (lf 7584194605) (lf 8191327221019652587528) (lf 7584194605) (lf 7584194605))) (node (node (lf 647185) (lf 963864884028997643) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 8633941012189639344172) (lf 11879702695) (lf 11879702695)) (node (lf 103367511405016791359471638) (lf 1130496974890811412) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958565) (lf 909809593067241494) (lf 958565) (lf 958565))) (node (node (lf 47832446984211) (lf 1117002667811340360) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953526455) (lf 116561118134336) (lf 12953526455) (lf 12953526455)) (node (lf 14832853149) (lf 1130500274902138922) (lf 14832853149) (lf 14832853149)) (node (lf 3260681) (lf 909823886718533664) (lf 3260681) (lf 3260681))) (node (node (lf 120956816359564) (lf 7379517370382741323804) (lf 120956816359564) (lf 120956816359564)) (node (lf 12027664488512367419398) (lf 8265123235300205346880) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 107598678076773038304034852) (lf 6124994647185017716744) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3350935) (lf 1071953475719970864) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 954873077803057192) (lf 1400875) (lf 1400875)) (node (lf 12396716473472877395984) (lf 8855464095949909688410) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 7584211023) (lf 101164465258508) (lf 7584211023) (lf 7584211023))) (node (node (lf 1433759) (lf 1116992771199516683) (lf 1433759) (lf 1433759)) (node (lf 62125695639569) (lf 8855419034664868462636) (lf 62125695639569) (lf 62125695639569)) (node (lf 66526963769431) (lf 1130522263792844822) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988264583256) (lf 1044936278686892054) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12416376969) (lf 1026938372113596502) (lf 12416376969) (lf 12416376969)) (node (lf 1581121) (lf 117661971955796) (lf 1581121) (lf 1581121)) (node (lf 123710025195735) (lf 16845832262) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227925) (lf 1044953867785797664) (lf 3227925) (lf 3227925))) (node (node (lf 35736342749213) (lf 131951865233436) (lf 35736342749213) (lf 35736342749213)) (node (lf 5973286921) (lf 8412670170690432434248) (lf 5973286921) (lf 5973286921)) (node (lf 16577847463) (lf 792708304429383688) (lf 16577847463) (lf 16577847463)) (node (lf 3342663) (lf 1044957171689521246) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740061023700435124228) (lf 105562176487435) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055131661) (lf 1026943867054456872) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 1130485978969063432) (lf 14698569923) (lf 14698569923)) (node (lf 7584210993) (lf 8560262104693537964044) (lf 7584210993) (lf 7584210993))) (node (node (lf 11879456909) (lf 15033524320) (lf 11879456909) (lf 11879456909)) (node (lf 3691405331) (lf 128655075131446) (lf 3691405331) (lf 3691405331)) (node (lf 123709622493385) (lf 1130534358689366042) (lf 123709622493385) (lf 123709622493385)) (node (lf 1711431637323710524) (lf 84667093221402) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10404098780955983101962) (lf 1117015861950873696) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 14161633475) (lf 131956025983066) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018337) (lf 1130525565817438282) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490077) (lf 792724798580326438) (lf 3490077) (lf 3490077))) (node (node (lf 11476967587) (lf 9150485866255372320796) (lf 11476967587) (lf 11476967587)) (node (lf 12175328513094792527882) (lf 9150593976835685220424) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129453998121) (lf 7453232278088559411208) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473749) (lf 8560289168072744091736) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 8855446047466539712540) (lf 15369347237) (lf 15369347237)) (node (lf 129755929673868) (lf 8855446078252865290324) (lf 129755929673868) (lf 129755929673868)) (node (lf 130307900137643) (lf 7453367386077380771848) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 9887580933094851559428) (lf 109960223064104) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1433647) (lf 119858310889516) (lf 1433647) (lf 1433647)) (node (lf 990909030104334484) (lf 1130493675819008012) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056439) (lf 882786895523250196) (lf 2056439) (lf 2056439))) (node (node (lf 14295408787) (lf 1008911878707740736) (lf 14295408787) (lf 14295408787)) (node (lf 65424633159703) (lf 9150539923744552026166) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029609626) (lf 1130531060825522212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 1044919782925189146) (lf 3227907) (lf 3227907))) (node (node (lf 51129505521685) (lf 94568469331996) (lf 51129505521685) (lf 51129505521685)) (node (lf 117111478853765) (lf 8043735284817523802176) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789603) (lf 666607513789169672) (lf 15369789603) (lf 15369789603)) (node (lf 3260715) (lf 7969903260431649685546) (lf 3260715) (lf 3260715)))) (node (node (node (lf 872488965) (lf 3391859) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 14227767336) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714443) (lf 9150593984532266614870) (lf 16040714443) (lf 16040714443)) (node (lf 1941739) (lf 8781650052977196253192) (lf 1941739) (lf 1941739))) (node (node (lf 81605370723245044590002182) (lf 1026915279751708683) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 7896161321232462676012) (lf 16040452263) (lf 16040452263)) (node (lf 122609976631447) (lf 1130522263658627092) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147447) (lf 1071939182068498454) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777044239291965446) (lf 963886877818667092) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16711688377) (lf 125357211287616) (lf 16711688377) (lf 16711688377)) (node (lf 1810645) (lf 1130522265135022122) (lf 1810645) (lf 1810645)) (node (lf 3195149) (lf 1071953475719790624) (lf 3195149) (lf 3195149))) (node (node (lf 270367) (lf 8264961085922410414108) (lf 270367) (lf 270367)) (node (lf 48933166964805) (lf 8412724209487914467392) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307766132901) (lf 675614715594063880) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522881) (lf 107764488126532) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 3506557) (lf 11074183301) (lf 11074183301)) (node (lf 10994736874783114616842) (lf 1080973869248479272) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5704933443) (lf 9150612004428334268512) (lf 5704933443) (lf 5704933443)) (node (lf 13503521126143666798638) (lf 738667309400621068) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1187857) (lf 12886040640) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491159056) (lf 8634103141776224976940) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526426865737) (lf 137999044313114) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956185305) (lf 999881586957139990) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14563844233) (lf 1008926172358901850) (lf 14563844233) (lf 14563844233)) (node (lf 141300197695665) (lf 128657088397396) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025162911) (lf 138004280049768) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227927) (lf 747687702794911780) (lf 3227927) (lf 3227927))) (node (node (lf 10625612834976808796176) (lf 7896071240443822080028) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 119310502109321) (lf 8043744296414825070664) (lf 119310502109321) (lf 119310502109321)) (node (lf 135255501324454) (lf 909801896485847048) (lf 135255501324454) (lf 135255501324454)) (node (lf 3244363) (lf 1044942872669372484) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740205152083120300038) (lf 131950455947275) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 26941055082509) (lf 1117018059967332392) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995625029) (lf 1130494775062216712) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577312605488510992432) (lf 7969669061156398088212) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812111379) (lf 15704342535) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 7822284278442500816950) (lf 12282388643) (lf 12282388643)) (node (lf 15101272265) (lf 138000520839200) (lf 15101272265) (lf 15101272265)) (node (lf 2105581) (lf 828753601236353050) (lf 2105581) (lf 2105581))) (node (node (lf 87421711769747) (lf 1080989262411497483) (lf 87421711769747) (lf 87421711769747)) (node (lf 46734143692867) (lf 131956428636256) (lf 46734143692867) (lf 46734143692867)) (node (lf 12986944728738600517664) (lf 1130531064717836382) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244321) (lf 972878685722574886) (lf 3244321) (lf 3244321))) (node (node (lf 12013854883) (lf 8412670146501176623132) (lf 12013854883) (lf 12013854883)) (node (lf 14698537163) (lf 8855491107652069310536) (lf 14698537163) (lf 14698537163)) (node (lf 15638241481) (lf 8781397851398063046664) (lf 15638241481) (lf 15638241481)) (lf 3490135))))) (node (node (node (node (node (lf 90117) (lf 3473755) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 8265105201110486532124) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 8412679184486756958292) (lf 129207314768067) (lf 129207314768067)) (node (lf 132506789388489) (lf 792708305905909768) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1138699) (lf 954848891969896476) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307602444) (lf 7822239236948668891180) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726248130400632852) (lf 137997836664840) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419314353) (lf 972858889278324756) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14161191059) (lf 16107266160) (lf 14161191059) (lf 14161191059)) (node (lf 12416491669) (lf 7896107283534492270646) (lf 12416491669) (lf 12416491669)) (node (lf 52232909840411) (lf 138003205521440) (lf 52232909840411) (lf 52232909840411)) (node (lf 210014640652382) (lf 792718201510559770) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 981871590655615114) (lf 1080992562758418538) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 11953940559313576148996) (lf 131957099724906) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1153045214564942040) (lf 630578716770140168) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227941) (lf 972868784883286054) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597573) (lf 3441003) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 11543085096) (lf 30239724216359) (lf 30239724216359)) (node (lf 647243) (lf 8855491114249139077204) (lf 647243) (lf 647243)) (node (lf 9224444023324234301610) (lf 909801896486158344) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11611021453) (lf 131950455947304) (lf 11611021453) (lf 11611021453)) (node (lf 3154468903) (lf 136350985551916) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 1130514566540247052) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056403) (lf 693636808134836246) (lf 2056403) (lf 2056403))) (node (node (lf 1220741) (lf 1116998269764829248) (lf 1220741) (lf 1220741)) (node (lf 1107986675685277846) (lf 8265123229802647207990) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6241869853) (lf 1130511269750145062) (lf 6241869853) (lf 6241869853)) (node (lf 3326211) (lf 90164651393056) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736230924) (lf 8043555121041219354652) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125908377182341) (lf 9150539929242110165056) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442787) (lf 666607516339306504) (lf 15772442787) (lf 15772442787)) (node (lf 3506477) (lf 972878686393663536) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 16107044904) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510157841) (lf 9150639020528540401750) (lf 6510157841) (lf 6510157841)) (node (lf 1941733) (lf 6272586616372495335436) (lf 1941733) (lf 1941733))) (node (node (lf 1695889) (lf 864791188308672523) (lf 1695889) (lf 1695889)) (node (lf 35737416605737) (lf 9150539918246993887276) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568621101206) (lf 1130493676490096662) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16712130743) (lf 8560054944608236683286) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429905047) (lf 1080980467862077524) (lf 14429905047) (lf 14429905047)) (node (lf 4362526767) (lf 117661166649416) (lf 4362526767) (lf 4362526767)) (node (lf 6510338139) (lf 138001058758704) (lf 6510338139) (lf 6510338139)) (node (lf 3162383) (lf 107756837699616) (lf 3162383) (lf 3162383))) (node (node (lf 253975) (lf 109961632350236) (lf 253975) (lf 253975)) (node (lf 4899528713) (lf 8855464081656258527296) (lf 4899528713) (lf 4899528713)) (node (lf 1062975421309026468) (lf 7231817306008113594376) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260741) (lf 127555697705030) (lf 3260741) (lf 3260741)))) (node (node (node (lf 188423) (lf 3441023) (lf 188423) (lf 188423)) (node (lf 8633859947400709554314) (lf 1080980466318344232) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430150867) (lf 9150639028225121796196) (lf 14430150867) (lf 14430150867)) (node (lf 16175194287) (lf 8191147079233580695564) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214731785) (lf 14362402902) (lf 2214731785) (lf 2214731785)) (node (lf 864788446912544912) (lf 105565330604086) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311441764553) (lf 138001058578458) (lf 119311441764553) (lf 119311441764553)) (node (lf 1121531562716496056) (lf 8191327228716233981974) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 118759605059732) (lf 1080983764853276683) (lf 118759605059732) (lf 118759605059732)) (node (lf 1597507) (lf 125358687682646) (lf 1597507) (lf 1597507)) (node (lf 1008928926708973726) (lf 1130534361507938372) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3195163) (lf 882795691616272420) (lf 3195163) (lf 3195163))) (node (node (lf 1335331) (lf 8855301932278463594524) (lf 1335331) (lf 1335331)) (node (lf 127556839309448) (lf 9150548940839411433544) (lf 127556839309448) (lf 127556839309448)) (node (lf 62129454227529) (lf 738665110377365512) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244369) (lf 1071975465952673862) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 155655) (lf 3342687) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 8265123215508996046876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624713357) (lf 8265123246295321624660) (lf 13624713357) (lf 13624713357)) (node (lf 61030211084331) (lf 882806691161735176) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 614411) (lf 1080949679992307723) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 8412535047308448284716) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530437) (lf 1130525561388253192) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153054011731837104) (lf 8560054943508725055508) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14161240211) (lf 900825487650652224) (lf 14161240211) (lf 14161240211)) (node (lf 11946721428) (lf 8855337975369133785142) (lf 11946721428) (lf 11946721428)) (node (lf 12765561280206010400794) (lf 1130494776941264932) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17248952545) (lf 972878684917268506) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143888236565) (lf 10469310492) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295802051) (lf 7896107289032050409536) (lf 14295802051) (lf 14295802051)) (node (lf 1859683) (lf 828739306377019400) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 828759099868315690) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3309935) (lf 1204363) (lf 1204363)) (node (lf 10846928731713944436742) (lf 900819985864507432) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5302214727) (lf 8412697199984778100822) (lf 5302214727) (lf 5302214727)) (node (lf 7315742821) (lf 7969903241739952013320) (lf 7315742821) (lf 7315742821))) (node (node (lf 11611119757) (lf 864785695783780396) (lf 11611119757) (lf 11611119757)) (node (lf 7449468967) (lf 8043645201829859950636) (lf 7449468967) (lf 7449468967)) (node (lf 65426780905495) (lf 1130488178797658132) (lf 65426780905495) (lf 65426780905495)) (node (lf 1728691) (lf 765694402843901974) (lf 1728691) (lf 1728691))) (node (node (lf 14295474325) (lf 1008916276754251848) (lf 14295474325) (lf 14295474325)) (node (lf 12953526455) (lf 9150593966940080570422) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 1130525563401519142) (lf 15101305051) (lf 15101305051)) (node (lf 3178761) (lf 909820588183601184) (lf 3178761) (lf 3178761))) (node (node (lf 120956816408724) (lf 9150359765465805717532) (lf 120956816408724) (lf 120956816408724)) (node (lf 98530627489893313900199942) (lf 8634040102376557953088) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280612) (lf 8559955857719852957704) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244351) (lf 972874282441424944) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 10920940888539839889416) (lf 963875879145439272) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1513262256589701136) (lf 8855446081551400173658) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 7584211051) (lf 7969687071156861091852) (lf 7584211051) (lf 7584211051))) (node (node (lf 1302663) (lf 1008906381418037302) (lf 1302663) (lf 1302663)) (node (lf 62125695672337) (lf 8265123224305089069100) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106603593) (lf 138001058545686) (lf 48934106603593) (lf 48934106603593)) (node (lf 2039929) (lf 8781442895090918227990) (lf 2039929) (lf 2039929))) (node (node (lf 10134659209) (lf 1008923970718318603) (lf 10134659209) (lf 10134659209)) (node (lf 450607) (lf 128656283091016) (lf 450607) (lf 450607)) (node (lf 6376087639) (lf 1130525564072607792) (lf 6376087639) (lf 6376087639)) (node (lf 3293455) (lf 130849266253856) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 123155772080156) (lf 14966579355) (lf 14966579355)) (node (lf 4899512329) (lf 7896161336625625464904) (lf 4899512329) (lf 4899512329)) (node (lf 16040927399) (lf 8559982879317617229832) (lf 16040927399) (lf 16040927399)) (node (lf 3227975) (lf 999917876880851032) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 9060024331) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 1117010363385823272) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 1130480481410842632) (lf 14698602707) (lf 14698602707)) (node (lf 1974385) (lf 999876089399001100) (lf 1974385) (lf 1974385))) (node (node (lf 270353) (lf 15033171975) (lf 270353) (lf 270353)) (node (lf 1080969475564880016) (lf 119858981978166) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101272279) (lf 1130522264061280282) (lf 15101272279) (lf 15101272279)) (node (lf 893021) (lf 8781695096670051434518) (lf 893021) (lf 893021))) (node (node (lf 1269787) (lf 1026943869671735392) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 123159932829786) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 138004279394374) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 1044925280483328036) (lf 3375389) (lf 3375389))) (node (node (lf 6644097059) (lf 8043681221830785957916) (lf 6644097059) (lf 6644097059)) (node (lf 58829979639883) (lf 9150566955237920948296) (lf 58829979639883) (lf 58829979639883)) (node (lf 57731139051561) (lf 828753600028393480) (lf 57731139051561) (lf 57731139051561)) (node (lf 3375445) (lf 8191327257303536304202) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 9150566931048665137180) (lf 125905692565667) (lf 125905692565667)) (node (lf 15906414733) (lf 9150566961834990714964) (lf 15906414733) (lf 15906414733)) (node (lf 13355938164705535279146) (lf 999900281473581064) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1663115) (lf 327691) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907596) (lf 109962706092076) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 990910679573217476) (lf 1130485979237498892) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 974931) (lf 999900282278887444) (lf 974931) (lf 974931))) (node (node (lf 10182981046450943836164) (lf 954868679756480523) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 8265096208204882935862) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 137999715713060) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 909811792090808346) (lf 3162371) (lf 3162371))) (node (node (lf 33537051025429) (lf 1008892084880736284) (lf 33537051025429) (lf 33537051025429)) (node (lf 15369576645) (lf 8855337980866691924032) (lf 15369576645) (lf 15369576645)) (node (lf 1876195) (lf 8559919828922833928200) (lf 1876195) (lf 1876195)) (node (lf 3457321) (lf 909820588183830570) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597603) (lf 3457393) (lf 1597603) (lf 1597603)) (node (lf 12282355879) (lf 1008906378532012072) (lf 12282355879) (lf 12282355879)) (node (lf 7449731143) (lf 8412724221582542372950) (lf 7449731143) (lf 7449731143)) (node (lf 7315693613) (lf 8560262102494514708488) (lf 7315693613) (lf 7315693613))) (node (node (lf 385035) (lf 981879282806915083) (lf 385035) (lf 385035)) (node (lf 16040468655) (lf 8855301941074556616748) (lf 16040468655) (lf 16040468655)) (node (lf 122610110882003) (lf 1130500273425743892) (lf 122610110882003) (lf 122610110882003)) (node (lf 958549) (lf 972859988789952534) (lf 958549) (lf 958549))) (node (node (lf 10256632915856606773254) (lf 963886874261880839) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136902151184567) (lf 117660629778496) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305045) (lf 1130511270018580522) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 972874282441244704) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 7822239228152575868956) (lf 1302559) (lf 1302559)) (node (lf 12027664488512300269574) (lf 8412697187890150195264) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108474425509) (lf 6493929528659879837704) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408193) (lf 8191327243009885143088) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 58827026571307) (lf 963880277192015912) (lf 58827026571307) (lf 58827026571307)) (node (lf 1728595) (lf 8855491117547673960538) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 76970511826956) (lf 7584210991) (lf 7584210991))) (node (node (lf 1695903) (lf 12885426183) (lf 1695903) (lf 1695903)) (node (lf 91880723694654925561987088) (lf 8412724198492798189612) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426882121) (lf 1130525562327777302) (lf 66526426882121) (lf 66526426882121)) (node (lf 1693419988130267224) (lf 882787995034877974) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14563860617) (lf 1080981567373705302) (lf 14563860617) (lf 14563860617)) (node (lf 4362477601) (lf 119860995244116) (lf 4362477601) (lf 4362477601)) (node (lf 123710025195727) (lf 138002266783818) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277077) (lf 1071975465952673824) (lf 3277077) (lf 3277077))) (node (node (lf 53328528793629) (lf 136349911810076) (lf 53328528793629) (lf 53328528793629)) (node (lf 7047028745) (lf 8634031099575349706824) (lf 7047028745) (lf 7047028745)) (node (lf 135255904026850) (lf 101164196823048) (lf 135255904026850) (lf 135255904026850)) (node (lf 3490121) (lf 1071978769453793374) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9740205138888510980100) (lf 109960223064075) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538124898341) (lf 1080987063388209192) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698569875) (lf 1130488177992351752) (lf 14698569875) (lf 14698569875)) (node (lf 7584194665) (lf 8781623033578455236620) (lf 7584194665) (lf 7584194665))) (node (node (lf 11879456905) (lf 15301640199) (lf 11879456905) (lf 11879456905)) (node (lf 1499315) (lf 131953610063926) (lf 1499315) (lf 1499315)) (node (lf 15101272277) (lf 137999715434528) (lf 15101272277) (lf 15101272277)) (node (lf 2105595) (lf 972862187813208090) (lf 2105595) (lf 2105595))) (node (node (lf 85232590831888008332066826) (lf 1053967664244621323) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 136354072559706) (lf 15235375299) (lf 15235375299)) (node (lf 6510338081) (lf 1130531063375659082) (lf 6510338081) (lf 6510338081)) (node (lf 3522845) (lf 882806693175001126) (lf 3522845) (lf 3522845))) (node (node (lf 12013838499) (lf 7896161312436369653788) (lf 12013838499) (lf 12013838499)) (node (lf 12175328519692063694858) (lf 8634103157169387765832) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 66527500509225) (lf 7969741112153366380552) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490133) (lf 8781650096957661364312) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 9150593952646429409308) (lf 125905692565637) (lf 125905692565637)) (node (lf 129757137682572) (lf 9150593983432754987092) (lf 129757137682572) (lf 129757137682572)) (node (lf 131407411765419) (lf 7969876220142187741192) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9887652990688889487364) (lf 116553870016523) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288719403) (lf 123156845821996) (lf 3288719403) (lf 3288719403)) (node (lf 990910679573102740) (lf 1130494775330652172) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2023651) (lf 909808493555925012) (lf 2023651) (lf 2023651))) (node (node (lf 10537312403) (lf 1026926274868150279) (lf 10537312403) (lf 10537312403)) (node (lf 101717107859607) (lf 8043744286519220420662) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224362949183415074970) (lf 1130534359360454692) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3252619) (lf 8191327230915257237530) (lf 3252619) (lf 3252619))) (node (node (lf 51129505521677) (lf 7084324429206577840156) (lf 51129505521677) (lf 51129505521677)) (node (lf 125907571875973) (lf 8265096213702441074752) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925347) (lf 6051198663690790535176) (lf 1925347) (lf 1925347)) (node (lf 3309867) (lf 8560262121186212380714) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 14630469672) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040845519) (lf 8634103164865969160278) (lf 16040845519) (lf 16040845519)) (node (lf 15906726061) (lf 828743704692031500) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187979) (lf 1053936877918584843) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 8043735273822407524396) (lf 1450033) (lf 1450033)) (node (lf 1108007568621101266) (lf 1130525562193559572) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 974935) (lf 738672806958759958) (lf 974935) (lf 974935))) (node (node (lf 84023517546408279781031942) (lf 1008922873824018516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2039993) (lf 128655746220096) (lf 2039993) (lf 2039993)) (node (lf 14832803997) (lf 1130525563669954602) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 12348604448) (lf 3244301) (lf 3244301))) (node (node (lf 6375612447) (lf 8412535038512355262492) (lf 6375612447) (lf 6375612447)) (node (lf 57729259987013) (lf 8634085138372831739968) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474179749) (lf 7969669054559328321544) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 972885284000301124) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3539325) (lf 13221666949) (lf 13221666949)) (node (lf 10994736874783047434250) (lf 1117002666804314152) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5704933395) (lf 8855491120846208843872) (lf 5704933395) (lf 5704933395)) (node (lf 16175194347) (lf 828753600296828940) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140957193) (lf 13422878792) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607919) (lf 8855464070661142249516) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769417) (lf 1130493676758532122) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956185273) (lf 1044917583901933590) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14564139157) (lf 1008926172627337306) (lf 14564139157) (lf 14564139157)) (node (lf 12953518256) (lf 131955623329876) (lf 12953518256) (lf 12953518256)) (node (lf 122610245099727) (lf 138004682702958) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277079) (lf 828759099465662500) (lf 3277079) (lf 3277079))) (node (node (lf 10625756950164884652048) (lf 8043645193033766928412) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 128106595131529) (lf 8265105225299742343240) (lf 128106595131529) (lf 128106595131529)) (node (lf 135255904026790) (lf 972852292208558088) (lf 135255904026790) (lf 135255904026790)) (node (lf 3293515) (lf 972888576092618822) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9731907717) (lf 136348502523915) (lf 9731907717) (lf 9731907717)) (node (lf 90671650296583557193433100) (lf 1117024657037197352) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51133264076869) (lf 1130496974085505032) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303419363561) (lf 828747003763834900) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1812127763) (lf 15704342539) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 7896071254737473241142) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 16845832224) (lf 16711950553) (lf 16711950553)) (node (lf 2105565) (lf 747682205236772890) (lf 2105565) (lf 2105565))) (node (node (lf 120407060603027) (lf 1080989264223535204) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042021443) (lf 136354475212896) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025212121) (lf 1130534363252768862) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277089) (lf 999900283486847014) (lf 3277089) (lf 3277089))) (node (node (lf 15235080355) (lf 8634031075386093895708) (lf 15235080355) (lf 15235080355)) (node (lf 15772278987) (lf 9150639012831959007304) (lf 15772278987) (lf 15772278987)) (node (lf 16712081641) (lf 765686708141637640) (lf 16712081641) (lf 16712081641)) (lf 3178841))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 155653) (lf 155653)) (node (lf 55528088969251) (lf 8412679153700431380508) (lf 55528088969251) (lf 55528088969251)) (node (lf 8634058124478159274122) (lf 8634040113371674230868) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835899593) (lf 7453277314084833198088) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 106507) (lf 963856091224653852) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 7896026213243641315372) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974708232082422267924) (lf 909801899371872264) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1153054011731837160) (lf 738671707447132180) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10403111059) (lf 16643981319) (lf 10403111059) (lf 10403111059)) (node (lf 12349489316) (lf 8043681236124437119030) (lf 12349489316) (lf 12349489316)) (node (lf 12765570287955625001034) (lf 138003608223776) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17249018097) (lf 8191147086930162090010) (lf 17249018097) (lf 17249018097))) (node (node (lf 981870491076804746) (lf 1117021359777448042) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 13490495683) (lf 136355146301546) (lf 13490495683) (lf 13490495683)) (node (lf 140752589668572) (lf 6051162634893771505672) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162407) (lf 999890383050162214) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204359) (lf 3457387) (lf 1204359) (lf 1204359)) (node (lf 30239724199971) (lf 981879282806915112) (lf 30239724199971) (lf 30239724199971)) (node (lf 647239) (lf 9150639019429028773972) (lf 647239) (lf 647239)) (node (lf 9224435015574619766954) (lf 972852292208869384) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 95118293049477) (lf 136348502523944) (lf 95118293049477) (lf 95118293049477)) (node (lf 385067) (lf 7379562415175108132908) (lf 385067) (lf 385067)) (node (lf 47834326425623) (lf 1130525561656688652) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056371) (lf 693636810684973078) (lf 2056371) (lf 2056371))) (node (node (lf 14295408773) (lf 1116998268757737483) (lf 14295408773) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 8412697182392592056374) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321749) (lf 137999849930790) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 101166210138144) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 8264916049926136627228) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670170696942895236) (lf 8043744292016778559552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 7453151213295266594824) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 999900284157935664) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3473785) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 16643981352) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583899665) (lf 9150666042126304673878) (lf 7583899665) (lf 7583899665)) (node (lf 15906676909) (lf 828747003226963980) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302667) (lf 900819990092513334) (lf 1302667) (lf 1302667)) (node (lf 26941055115281) (lf 8265105209906579554348) (lf 26941055115281) (lf 26941055115281)) (node (lf 1108007568553951382) (lf 1130494776001740822) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023639) (lf 792716002487304214) (lf 2023639) (lf 2023639))) (node (node (lf 118209782145171) (lf 1080980466318344203) (lf 118209782145171) (lf 118209782145171)) (node (lf 532535) (lf 119860189937736) (lf 532535) (lf 532535)) (node (lf 6510338135) (lf 138000521019440) (lf 6510338135) (lf 6510338135)) (node (lf 3211535) (lf 118753161953312) (lf 3211535) (lf 3211535))) (node (node (lf 6375596055) (lf 116558702215196) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964745) (lf 8855491103254022799424) (lf 48933166964745) (lf 48933166964745)) (node (lf 1062977070777794724) (lf 693629114103578632) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3342661) (lf 130854232637510) (lf 3342661) (lf 3342661)))) (node (node (node (lf 319495) (lf 3473791) (lf 319495) (lf 319495)) (node (lf 1053937981860438154) (lf 1117009263874179112) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14698586323) (lf 9150666049822886068324) (lf 14698586323) (lf 14698586323)) (node (lf 16040943823) (lf 909828289194442764) (lf 16040943823) (lf 16040943823))) (node (node (lf 3288473609) (lf 14630469639) (lf 3288473609) (lf 3288473609)) (node (lf 1080969475564880044) (lf 109963377180726) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14564384981) (lf 1130511268944838682) (lf 14564384981) (lf 14564384981)) (node (lf 2056427) (lf 8560262110191096102934) (lf 2056427) (lf 2056427))) (node (node (lf 972878684649324680) (lf 1026943867054456839) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4765294659) (lf 128657222615126) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926708908190) (lf 138002265882694) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244315) (lf 909817289648947236) (lf 3244315) (lf 3244315))) (node (node (lf 2617548835) (lf 9150449837458353291292) (lf 2617548835) (lf 2617548835)) (node (lf 127557845983368) (lf 8265123239698251857992) (lf 127557845983368) (lf 127557845983368)) (node (lf 62129454227497) (lf 7969732104954111623176) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260753) (lf 1044957166320730182) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286727) (lf 3408225) (lf 286727) (lf 286727)) (node (lf 10773348921001831055364) (lf 8412697168098940895260) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14832722061) (lf 8412697198885266473044) (lf 14832722061) (lf 14832722061)) (node (lf 61030076604459) (lf 101164197134344) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155211) (lf 1116978478555529244) (lf 1155211) (lf 1155211)) (node (lf 130304007577741) (lf 8633895976193365557292) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510599237829) (lf 1130531058946473992) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153054011731804336) (lf 828759098391920660) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 7748434236364146507923) (lf 900825483422728203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12349374612) (lf 9150485880549023481910) (lf 12349374612) (lf 12349374612)) (node (lf 12765570287405265141786) (lf 1130496975964553252) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17248952513) (lf 1044936278955327514) (lf 17248952513) (lf 17248952513))) (node (node (lf 18143888236557) (lf 864776894657396764) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369543875) (lf 8265042170506912530496) (lf 15369543875) (lf 15369543875)) (node (lf 7181475939) (lf 7231754255613330292744) (lf 7181475939) (lf 7181475939)) (node (lf 3309863) (lf 101166478835754) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3342703) (lf 1335435) (lf 1335435)) (node (lf 10846928735012546469894) (lf 954863182198259752) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 6375989323) (lf 8634058128869695373398) (lf 6375989323) (lf 6375989323)) (node (lf 7315742765) (lf 8191264170624869285896) (lf 7315742765) (lf 7315742765))) (node (node (lf 6346382602072256233604) (lf 900814492534374444) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 909359) (lf 8265006130714777223212) (lf 909359) (lf 909359)) (node (lf 103367511432038939215151174) (lf 137998641659924) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1126035161941164210) (lf 792716001010778134) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14295408773) (lf 1008916274136809483) (lf 14295408773) (lf 14295408773)) (node (lf 1515703) (lf 8634103147273783115830) (lf 1515703) (lf 1515703)) (node (lf 14832853205) (lf 1130531060959739942) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 101166881308704) (lf 3211529) (lf 3211529))) (node (node (lf 120956816408716) (lf 100066027552796) (lf 120956816408716) (lf 120956816408716)) (node (lf 12027628456416746422278) (lf 8855401031261475225664) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 107598678058756990325784612) (lf 675614713043927048) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3277119) (lf 999895880608301104) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 10920940892388331929608) (lf 981890277923356712) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1513271052682723344) (lf 9150593986731289870426) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 62129856929871) (lf 8191048000041778364428) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1433735) (lf 1080963973643681803) (lf 1433735) (lf 1433735)) (node (lf 35737416572945) (lf 8412697176895033917484) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526426882133) (lf 137998776188950) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543863466164312) (lf 101165136658454) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416376981) (lf 1008923973604081750) (lf 12416376981) (lf 12416376981)) (node (lf 450591) (lf 131954818023496) (lf 450591) (lf 450591)) (node (lf 6376087631) (lf 1130531061630828592) (lf 6376087631) (lf 6376087631)) (node (lf 3326223) (lf 972888576092618784) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 125354795368476) (lf 14966579351) (lf 14966579351)) (node (lf 48933166948361) (lf 8043735289215570313288) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798311) (lf 738665108095631368) (lf 16577798311) (lf 16577798311)) (node (lf 3260743) (lf 1044953873154637912) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 100064618266635) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 1008926169741606952) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134467) (lf 1130484879457419272) (lf 14430134467) (lf 14430134467)) (node (lf 7584211053) (lf 8781559983183671934988) (lf 7584211053) (lf 7584211053))) (node (node (lf 401425) (lf 15033491552) (lf 401425) (lf 401425)) (node (lf 1080969475564863632) (lf 123157516910646) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14564384969) (lf 1130525562596212762) (lf 14564384969) (lf 14564384969)) (node (lf 892989) (lf 765696601867157530) (lf 892989) (lf 892989))) (node (node (lf 50029859676187) (lf 1080987064931844192) (lf 50029859676187) (lf 50029859676187)) (node (lf 14161584323) (lf 125358956118106) (lf 14161584323) (lf 14161584323)) (node (lf 53332690051161) (lf 138004682096710) (lf 53332690051161) (lf 53332690051161)) (node (lf 3391773) (lf 828755801064947750) (lf 3391773) (lf 3391773))) (node (node (lf 6644129827) (lf 8265042150715703230492) (lf 6644129827) (lf 6644129827)) (node (lf 58829979607107) (lf 8412724213885960978504) (lf 58829979607107) (lf 58829979607107)) (node (lf 66528037642313) (lf 7231871349203642138632) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391829) (lf 8560262138778398425162) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548883) (lf 3375461) (lf 548883) (lf 548883)) (node (lf 15369281699) (lf 8412724189696705167388) (lf 15369281699) (lf 15369281699)) (node (lf 129757137682628) (lf 8412724220483030745172) (lf 129757137682628) (lf 129757137682628)) (node (lf 13355929156955920744490) (lf 1044936277747367944) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1155085) (lf 1138728) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 116559775957036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990910679573217428) (lf 1130488178260787212) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 811091) (lf 1044936278552674324) (lf 811091) (lf 811091))) (node (node (lf 1243039678052057092) (lf 981890277923356683) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 3691307031) (lf 8412670160794827784246) (lf 3691307031) (lf 3691307031)) (node (lf 9224371956933029675210) (lf 1130514568150859812) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3187075) (lf 972862187813519386) (lf 3187075) (lf 3187075))) (node (node (lf 18143888187405) (lf 1116978477548240924) (lf 18143888187405) (lf 18143888187405)) (node (lf 13490495621) (lf 9150485886046581620800) (lf 13490495621) (lf 13490495621)) (node (lf 15772459235) (lf 8781280757807751200776) (lf 15772459235) (lf 15772459235)) (node (lf 3195179) (lf 972870983906541610) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 12885426216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449862223) (lf 8634085150467459645526) (lf 7449862223) (lf 7449862223)) (node (lf 16175177963) (lf 8781623031379431981064) (lf 16175177963) (lf 16175177963))) (node (node (lf 647199) (lf 1008900883591462956) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 8412616112101741101100) (lf 11745452199) (lf 11745452199)) (node (lf 135804653084887) (lf 137998641971220) (lf 135804653084887) (lf 135804653084887)) (node (lf 991351) (lf 999881586956828694) (lf 991351) (lf 991351))) (node (node (lf 10256777031044682629126) (lf 963886877550231636) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711622839) (lf 119859653066816) (lf 16711622839) (lf 16711622839)) (node (lf 1843421) (lf 138000118366250) (lf 1843421) (lf 1843421)) (node (lf 3326217) (lf 999895880608120864) (lf 3326217) (lf 3326217))) (node (node (lf 2214846491) (lf 7896026204447548293148) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 8634058116775067467840) (lf 1646665) (lf 1646665)) (node (lf 125909316706469) (lf 828744803935240200) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473729) (lf 8560262124484747264048) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074117765) (lf 3441021) (lf 11074117765) (lf 11074117765)) (node (lf 10994466657705893576714) (lf 1008916274136809512) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5839167571) (lf 8634103170363527299168) (lf 5839167571) (lf 5839167571)) (node (lf 7449960527) (lf 972854491231813644) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695919) (lf 12886007872) (lf 1695919) (lf 1695919)) (node (lf 91882494582086001678942224) (lf 8855446056262632734764) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287332425) (lf 1130531059885998102) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303956299961) (lf 8781532967083465801750) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14564139159) (lf 1080981565829988363) (lf 14564139159) (lf 14564139159)) (node (lf 35738221944865) (lf 123159530176596) (lf 35738221944865) (lf 35738221944865)) (node (lf 123710025195679) (lf 118759604789336) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162391) (lf 1071984262045827104) (lf 3162391) (lf 3162391))) (node (node (lf 53328528777233) (lf 7379562406379015110684) (lf 53328528777233) (lf 53328528777233)) (node (lf 99135754527523827993837576) (lf 8855392028460266979400) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1108016365787955366) (lf 882780298318970888) (lf 1108016365787955366) (lf 1108016365787955366)) (node (lf 3162443) (lf 972885277557702724) (lf 3162443) (lf 3162443)))) (node (node (node (lf 79791760605864921497911300) (lf 117656804573195) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 1117015860944044072) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043744303020015894674) (lf 137997836353544) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584194609) (lf 8781650055176219508748) (lf 7584194609) (lf 7584194609))) (node (node (lf 1204243) (lf 15301640203) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 136351656640566) (lf 1466531) (lf 1466531)) (node (lf 14564368585) (lf 137999849668640) (lf 14564368585) (lf 14564368585)) (node (lf 2056429) (lf 999883785980084250) (lf 2056429) (lf 2056429))) (node (node (lf 10404368998033204142090) (lf 1053967666459263076) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1017928978064244931) (lf 125359358771296) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 6510321697) (lf 1130534361910591562) (lf 6510321697) (lf 6510321697)) (node (lf 3178785) (lf 101166210400294) (lf 3178785) (lf 3178785))) (node (node (lf 15235063971) (lf 8043735265026314502172) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 8855464086054305038408) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175145189) (lf 8191102041038283653128) (lf 16175145189) (lf 16175145189)) (node (lf 3359063) (lf 8781695132953935151192) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 1138821) (lf 1138821)) (node (lf 15369281669) (lf 8634103132980131954716) (lf 15369281669) (lf 15369281669)) (node (lf 1062970471896088716) (lf 8634103163766457532500) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 129207851638955) (lf 8191237149027105013768) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 9731940485) (lf 123154362794024) (lf 9731940485) (lf 9731940485)) (node (lf 3288719399) (lf 125355869110316) (lf 3288719399) (lf 3288719399)) (node (lf 1761367) (lf 1130496974353940492) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 972858889278636052) (lf 2023635) (lf 2023635))) (node (node (lf 14295408787) (lf 1026926274868150283) (lf 14295408787) (lf 14295408787)) (node (lf 100617327796375) (lf 8265105215404137693238) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 1130496976098770982) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 8560262112390119358490) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280084) (lf 7379472334386467536924) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15369674949) (lf 8412670166292385923136) (lf 15369674949) (lf 15369674949)) (node (lf 1859779) (lf 6124985639985762959368) (lf 1859779) (lf 1859779)) (node (lf 3326251) (lf 8781623050071129653290) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 15033172008) (lf 26940786663433) (lf 26940786663433)) (node (lf 6510207049) (lf 8855464093750886432854) (lf 6510207049) (lf 6510207049)) (node (lf 16175177957) (lf 666609715362562060) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187975) (lf 12214919222) (lf 1187975) (lf 1187975)) (node (lf 35737416622121) (lf 8265096202707324796972) (lf 35737416622121) (lf 35737416622121)) (node (lf 999917878962176150) (lf 1130534358286712852) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 974903) (lf 828753600967917590) (lf 974903) (lf 974903))) (node (node (lf 12282159251) (lf 1008922874092453972) (lf 12282159251) (lf 12282159251)) (node (lf 4362575917) (lf 131954281152576) (lf 4362575917) (lf 4362575917)) (node (lf 1810589) (lf 1130531061228175402) (lf 1810589) (lf 1810589)) (node (lf 3260685) (lf 118759604551712) (lf 3260685) (lf 3260685))) (node (node (lf 2080595991) (lf 8855256896282189807644) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 8855446067257749012544) (lf 40136939708425) (lf 40136939708425)) (node (lf 1062977070778040516) (lf 8191029983444245594120) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3178821) (lf 1044942878038360132) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 129204361732267) (lf 963886874261880872) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107619411) (lf 9150639026026098540640) (lf 6107619411) (lf 6107619411)) (node (lf 132507192090831) (lf 828755799320117260) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2214731789) (lf 13422911560) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607917) (lf 8855491092258906521644) (lf 132504104607917) (lf 132504104607917)) (node (lf 12691792317210438565960) (lf 1130494776270176282) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136904835801273) (lf 1071939182068809750) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14564139145) (lf 1026940568519524359) (lf 14564139145) (lf 14564139145)) (node (lf 17181450424) (lf 136353669906516) (lf 17181450424) (lf 17181450424)) (node (lf 122610245099679) (lf 138001863196740) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293463) (lf 792723699068698660) (lf 3293463) (lf 3293463))) (node (node (lf 10625756967207516225564) (lf 8265006121918684200988) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 128107668906121) (lf 8412679177889687191624) (lf 128107668906121) (lf 128107668906121)) (node (lf 135255903977638) (lf 999873890375434248) (lf 135255903977638) (lf 135255903977638)) (node (lf 3342667) (lf 1071967769371164742) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13490004101) (lf 819740903416971292) (lf 13490004101) (lf 13490004101)) (node (lf 90673421238059478307651620) (lf 100067101294636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933972254741) (lf 1130500272620437512) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192074417) (lf 7969687075554907602964) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10134659219) (lf 15704612970) (lf 10134659219) (lf 10134659219)) (node (lf 12416606373) (lf 8043645207327418089526) (lf 12416606373) (lf 12416606373)) (node (lf 16711885001) (lf 138001863180320) (lf 16711885001) (lf 16711885001)) (node (lf 1941725) (lf 828755800259641370) (lf 1941725) (lf 1941725))) (node (node (lf 120407194820755) (lf 1117018061242564708) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042054213) (lf 128658162139236) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345490649) (lf 5460866824533992112136) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326241) (lf 1044936279760633894) (lf 3326241) (lf 3326241))) (node (node (lf 12013887651) (lf 8855392004271011168284) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 9150666034429723279432) (lf 14698504387) (lf 14698504387)) (node (lf 16175145161) (lf 8191120055436793167880) (lf 16175145161) (lf 16175145161)) (lf 3277145))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 8634040082585348653084) (lf 55528357437477) (lf 55528357437477)) (node (lf 14832722117) (lf 8855401042256591503444) (lf 14832722117) (lf 14832722117)) (node (lf 1117024664621449416) (lf 7969786148149640167432) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 221195) (lf 981870489734168604) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 8043600165833586163756) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726246480931749908) (lf 1130514566271811592) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9445818464107210014896) (lf 828753600833699860) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14161207443) (lf 16643981323) (lf 14161207443) (lf 14161207443)) (node (lf 12349489300) (lf 8265042165009354391606) (lf 12349489300) (lf 12349489300)) (node (lf 12765570287955625000986) (lf 138004279394336) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 17249018081) (lf 101165405093914) (lf 17249018081) (lf 17249018081))) (node (node (lf 981871590588432522) (lf 1117024658043895920) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111478853827) (lf 136355548954736) (lf 117111478853827) (lf 117111478853827)) (node (lf 140752589668568) (lf 6124949611188743929864) (lf 140752589668568) (lf 140752589668568)) (node (lf 3211559) (lf 1044926379994955814) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 12214255656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 778319) (lf 9150666041026793046100) (lf 778319) (lf 778319)) (node (lf 1941613) (lf 999873890375745544) (lf 1941613) (lf 1941613))) (node (node (lf 10537246853) (lf 11543085063) (lf 10537246853) (lf 10537246853)) (node (lf 7449468971) (lf 7822284272944942678060) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 1130534357749841932) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 7969687076654419230742) (lf 1859795) (lf 1859795))) (node (node (lf 1745045) (lf 954873081225707592) (lf 1745045) (lf 1745045)) (node (lf 1107986675685179542) (lf 8855419040162426601526) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6510321693) (lf 1130514568285077542) (lf 6510321693) (lf 6510321693)) (node (lf 3482023) (lf 91264163037216) (lf 3482023) (lf 3482023))) (node (node (lf 121506572230797) (lf 8412490002516081475612) (lf 121506572230797) (lf 121506572230797)) (node (lf 47833655337027) (lf 8265105220901695832128) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731139018789) (lf 7969660047360073564168) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244337) (lf 1044936280431722544) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 3506553) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128457) (lf 900825483422728232) (lf 57727649128457) (lf 57727649128457)) (node (lf 7584096273) (lf 8412724223781565628506) (lf 7584096273) (lf 7584096273)) (node (lf 1941677) (lf 693631313126834188) (lf 1941677) (lf 1941677))) (node (node (lf 1433739) (lf 981884780365135883) (lf 1433739) (lf 1433739)) (node (lf 62125695672361) (lf 8412679162496524402732) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777753) (lf 1130496975025029142) (lf 1777753) (lf 1777753)) (node (lf 2023607) (lf 8191147084731138834454) (lf 2023607) (lf 2023607))) (node (node (lf 118209782210711) (lf 1117009264881107028) (lf 118209782210711) (lf 118209782210711)) (node (lf 532527) (lf 123158724870216) (lf 532527) (lf 532527)) (node (lf 6510338127) (lf 1130514568956166192) (lf 6510338127) (lf 6510338127)) (node (lf 3244303) (lf 122052099489824) (lf 3244303) (lf 3244303))) (node (node (lf 778271) (lf 117658213859356) (lf 778271) (lf 778271)) (node (lf 57729259986953) (lf 9150639008433912496192) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638225063) (lf 7969687068957837836296) (lf 15638225063) (lf 15638225063)) (node (lf 3162439) (lf 999910180299456586) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 3506559) (lf 581639) (lf 581639)) (node (lf 1053936882281627786) (lf 1008923970718318632) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14295916739) (lf 9150666053121420951658) (lf 14295916739) (lf 14295916739)) (node (lf 16040943791) (lf 1044936278015803404) (lf 16040943791) (lf 16040943791))) (node (node (lf 139273) (lf 14630469643) (lf 139273) (lf 139273)) (node (lf 1080961229026328720) (lf 116560447045686) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123709622509769) (lf 137999044624410) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056411) (lf 8781623039076013375510) (lf 2056411) (lf 2056411))) (node (node (lf 118759605059720) (lf 1026943869403299936) (lf 118759605059720) (lf 118759605059720)) (node (lf 5033730115) (lf 131955757547606) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926440472734) (lf 138003205521478) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277083) (lf 972867685371658276) (lf 3277083) (lf 3277083))) (node (node (lf 2885984291) (lf 7822320292945868685340) (lf 2885984291) (lf 2885984291)) (node (lf 1044953874296242312) (lf 8412697192288196706376) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 66527500738633) (lf 8191093033839028895752) (lf 66527500738633) (lf 66527500738633)) (node (lf 3293521) (lf 1071978764487606342) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 155659) (lf 3440993) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 8634058096983858167836) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906463885) (lf 8634058127770183745620) (lf 15906463885) (lf 15906463885)) (node (lf 13355938164705535475786) (lf 909828288926007304) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1269899) (lf 100059182333963) (lf 1269899) (lf 1269899)) (node (lf 130303739076749) (lf 8855256905078282829868) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307415701) (lf 1130534357481406472) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153054011597586608) (lf 8560081965106489327636) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1220629) (lf 900825487919087680) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 7896161326730020814902) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 1130500274499485732) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248821441) (lf 1071957876719599642) (lf 17248821441) (lf 17248821441))) (node (node (lf 33537319477275) (lf 963856087935942684) (lf 33537319477275) (lf 33537319477275)) (node (lf 125908377182403) (lf 8412616123096857378880) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806339) (lf 630578719320277000) (lf 6778806339) (lf 6778806339)) (node (lf 3326247) (lf 999900283755282474) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 963870381587218472) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731147) (lf 8855419057754612645974) (lf 7449731147) (lf 7449731147)) (node (lf 7584194661) (lf 8560199052099731406856) (lf 7584194661) (lf 7584194661))) (node (node (lf 253969) (lf 954857684640038923) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 8412580083304722071596) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151126) (lf 1130494775867523092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 991349) (lf 82468069965846) (lf 991349) (lf 991349))) (node (node (lf 1237015) (lf 1053952273028038728) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 109964048269376) (lf 16711622839) (lf 16711622839)) (node (lf 1810651) (lf 1130534359494672422) (lf 1810651) (lf 1810651)) (node (lf 3227913) (lf 96761721258016) (lf 3227913) (lf 3227913))) (node (node (lf 990878240020267148) (lf 7084369465202851627036) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027664485213765386246) (lf 9150548936441364922432) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 107598678076771388835266596) (lf 6051207670890045292552) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309887) (lf 1044931877553094704) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (node (lf 10920940892388331913224) (lf 1080969471201902632) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1513271053890732048) (lf 8634103167064992415834) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 62129856929839) (lf 8781343810401557757964) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1695879) (lf 1116992772206690358) (lf 1695879) (lf 1695879)) (node (lf 62126769446953) (lf 8634058105779951190060) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332287348809) (lf 1130514567211335702) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693419988264583272) (lf 999900282413105174) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14563860629) (lf 1026938369496236043) (lf 14563860629) (lf 14563860629)) (node (lf 1432179869500162078) (lf 136352864600136) (lf 1432179869500162078) (lf 1432179869500162078)) (node (lf 105784551419033653416149022) (lf 1130534360165761072) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195157) (lf 999917870841004064) (lf 3195157) (lf 3195157))) (node (node (lf 122056462254230) (lf 128653330300956) (lf 122056462254230) (lf 122056462254230)) (node (lf 7047159881) (lf 8265096218100487585864) (lf 7047159881) (lf 7047159881)) (node (lf 16040878247) (lf 747672307484590088) (lf 16040878247) (lf 16040878247)) (node (lf 3293511) (lf 1071975470918910040) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122313) (lf 1138695) (lf 1122313) (lf 1122313)) (node (lf 33538393350187) (lf 1080983764853276712) (lf 33538393350187) (lf 33538393350187)) (node (lf 14430134419) (lf 675614718748180488) (lf 14430134419) (lf 14430134419)) (node (lf 7584211049) (lf 8191327223218675843084) (lf 7584211049) (lf 7584211049))) (node (node (lf 9731940489) (lf 15033171979) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 125356540198966) (lf 1466419) (lf 1466419)) (node (lf 16711885015) (lf 1130531060154433562) (lf 16711885015) (lf 16711885015)) (node (lf 761917) (lf 101165404782618) (lf 761917) (lf 761917))) (node (node (lf 50029725442067) (lf 1080987063388209163) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235326147) (lf 128657491050586) (lf 15235326147) (lf 15235326147)) (node (lf 6510338137) (lf 1130522267282505802) (lf 6510338137) (lf 6510338137)) (node (lf 3473693) (lf 828759099599880230) (lf 3473693) (lf 3473693))) (node (node (lf 11208532131) (lf 8633977032190565351452) (lf 11208532131) (lf 11208532131)) (node (lf 12175256455500754599946) (lf 8634085142770878251080) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642281) (lf 747672309632122888) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424597) (lf 8781623067663315697738) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 11611185285) (lf 8634085118581622439964) (lf 11611185285) (lf 11611185285)) (node (lf 120959836651660) (lf 8634085149367948017748) (lf 120959836651660) (lf 120959836651660)) (node (lf 13355938164155175485482) (lf 882780298453483528) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 80999653353768227677749252) (lf 105557411561479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 117659287601196) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 972894631594852500) (lf 137998104789004) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13651122103079349665842) (lf 1071957876316946452) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1220755) (lf 981890281211904064) (lf 1220755) (lf 1220755)) (node (lf 7986405415) (lf 8855392018564662329398) (lf 7986405415) (lf 7986405415)) (node (lf 9224371956933029675162) (lf 1130525563267301412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195139) (lf 999883785980395546) (lf 3195139) (lf 3195139))) (node (node (lf 33537319477269) (lf 6715389547731715719196) (lf 33537319477269) (lf 33537319477269)) (node (lf 125908377215173) (lf 7896161332227578953792) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789635) (lf 5534689829625983565832) (lf 15369789635) (lf 15369789635)) (node (lf 3244331) (lf 1044928579018211370) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3359091) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 13422362664) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972619) (lf 8855446079352376918102) (lf 14966972619) (lf 14966972619)) (node (lf 15906726117) (lf 8560289124092278980616) (lf 15906726117) (lf 15906726117))) (node (node (lf 647215) (lf 1008900880973791243) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 8855337969871575646252) (lf 16040452267) (lf 16040452267)) (node (lf 122610110881943) (lf 1130514567077117972) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147479) (lf 1044917583901622294) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777044238822162438) (lf 963886874261880843) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1581241) (lf 123158187999296) (lf 1581241) (lf 1581241)) (node (lf 15101304989) (lf 1130514568553513002) (lf 15101304989) (lf 15101304989)) (node (lf 3178765) (lf 1044931877552914464) (lf 3178765) (lf 3178765))) (node (node (lf 2214846487) (lf 8043600157037493141532) (lf 2214846487) (lf 2214846487)) (node (lf 4899528773) (lf 8855419045659984740416) (lf 4899528773) (lf 4899528773)) (node (lf 130307766132933) (lf 7231799291609604079624) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506497) (lf 8781623053369664536624) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 3473789) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 1026930672914726952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 8855464099248444571744) (lf 6107603027) (lf 6107603027)) (node (lf 7449960495) (lf 1071933684510359564) (lf 7449960495) (lf 7449960495))) (node (node (lf 7600842271574581133446) (lf 12885426187) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91882494649641645491191824) (lf 9150593961442522431532) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526963769429) (lf 1130534358420930582) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775325369) (lf 972859988790263830) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12416360585) (lf 1117010364392734806) (lf 12416360585) (lf 12416360585)) (node (lf 1441187618913386528) (lf 125358553464916) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123710025162959) (lf 138003608961118) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211543) (lf 828753601907441700) (lf 3211543) (lf 3211543))) (node (node (lf 53330676293661) (lf 7822284264148849655836) (lf 53330676293661) (lf 53330676293661)) (node (lf 128107668906181) (lf 9150539933640156676168) (lf 128107668906181) (lf 128107668906181)) (node (lf 130857454813350) (lf 74771488571400) (lf 130857454813350) (lf 130857454813350)) (node (lf 3195211) (lf 999906875724578884) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740205152082650513412) (lf 123154362793995) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 33538393350181) (lf 1080989262411497512) (lf 33538393350181) (lf 33538393350181)) (node (lf 1744981) (lf 1130493675550572552) (lf 1744981) (lf 1744981)) (node (lf 7584161841) (lf 675621312663830548) (lf 7584161841) (lf 7584161841))) (node (node (lf 1543675923) (lf 15301959780) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 7379562420672666271798) (lf 1466515) (lf 1466515)) (node (lf 16711885013) (lf 138000118136864) (lf 16711885013) (lf 16711885013)) (node (lf 2056413) (lf 1071941381091754010) (lf 2056413) (lf 2056413))) (node (node (lf 10404368998033136959498) (lf 1080989263955099748) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1613893) (lf 128657893703776) (lf 1613893) (lf 1613893)) (node (lf 6510288929) (lf 1130525566756962392) (lf 6510288929) (lf 6510288929)) (node (lf 3211553) (lf 909828290939273254) (lf 3211553) (lf 3211553))) (node (node (lf 11476983971) (lf 8265096193911231774748) (lf 11476983971) (lf 11476983971)) (node (lf 13893198019) (lf 9150611991234194735176) (lf 13893198019) (lf 13893198019)) (node (lf 16712016101) (lf 8560036922513145774088) (lf 16712016101) (lf 16712016101)) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 8855464061865049227292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129757137633420) (lf 8855464092651374805076) (lf 129757137633420) (lf 129757137633420)) (node (lf 9224444023324234498250) (lf 8560172030501967134728) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 95118293082253) (lf 125351036780555) (lf 95118293082253) (lf 95118293082253)) (node (lf 401455) (lf 128654404042796) (lf 401455) (lf 401455)) (node (lf 52232775721031) (lf 1130500272888872972) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 999880487445512212) (lf 2023603) (lf 2023603))) (node (node (lf 1286293) (lf 1026926277485690944) (lf 1286293) (lf 1286293)) (node (lf 828762948696850582) (lf 8412679167994082541622) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510321755) (lf 1130500274633703462) (lf 6510321755) (lf 6510321755)) (node (lf 3293443) (lf 8781623041275036631066) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280076) (lf 7822194192156302082076) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14295801989) (lf 8634031095177303195712) (lf 14295801989) (lf 14295801989)) (node (lf 1859747) (lf 828743704423596040) (lf 1859747) (lf 1859747)) (node (lf 3391789) (lf 101166881488944) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128487) (lf 15301640232) (lf 57727649128487) (lf 57727649128487)) (node (lf 7583948873) (lf 9150611998930776129622) (lf 7583948873) (lf 7583948873)) (node (lf 1974509) (lf 7969660049559096819724) (lf 1974509) (lf 1974509))) (node (node (lf 1302673) (lf 12214255627) (lf 1302673) (lf 1302673)) (node (lf 62125695688745) (lf 8412670155297269645356) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798002144061571222) (lf 1130488178931875862) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2040055) (lf 747680006213517334) (lf 2040055) (lf 2040055))) (node (node (lf 12282224791) (lf 1026937269984591879) (lf 12282224791) (lf 12282224791)) (node (lf 4362575901) (lf 136352327729216) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 1130534359763107882) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 127555697704992) (lf 3293453) (lf 3293453))) (node (node (lf 253979) (lf 9150404801462079504412) (lf 253979) (lf 253979)) (node (lf 5973286983) (lf 9150593972437638709312) (lf 5973286983) (lf 5973286983)) (node (lf 1062977070778040484) (lf 8559964864919107715080) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3195205) (lf 118759604551750) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 129204227498147) (lf 1008922871206674472) (lf 129204227498147) (lf 129204227498147)) (node (lf 5839151171) (lf 9150666047623862812768) (lf 5839151171) (lf 5839151171)) (node (lf 132507192090799) (lf 7453250294686092181516) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3288473613) (lf 14228185172) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833297) (lf 9150638997438796218412) (lf 132503030833297) (lf 132503030833297)) (node (lf 12691900407449987498056) (lf 1130496975293464602) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1153058410315186360) (lf 7969903249436533407766) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101165137297544) (lf 1026940568519524363) (lf 101165137297544) (lf 101165137297544)) (node (lf 17181450416) (lf 119861129461846) (lf 17181450416) (lf 17181450416)) (node (lf 1008928926708973774) (lf 1130522266879852612) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326231) (lf 101166076182564) (lf 3326231) (lf 3326231))) (node (node (lf 10625756967207516225552) (lf 8412580074508629049372) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127557845983428) (lf 8634040106774604464200) (lf 127557845983428) (lf 127557845983428)) (node (lf 1908841) (lf 1044909887320227848) (lf 1908841) (lf 1908841)) (node (lf 3178833) (lf 999917870841004102) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13490069641) (lf 10469212171) (lf 13490069641) (lf 13490069641)) (node (lf 90673421184014633310388236) (lf 7084369473998944649260) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 51132995510293) (lf 138001058430984) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419363505) (lf 101165002129428) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10403094675) (lf 16107044871) (lf 10403094675) (lf 10403094675)) (node (lf 12416606357) (lf 8412580088802280210486) (lf 12416606357) (lf 12416606357)) (node (lf 9150593986187843240136) (lf 16844898336) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 140754267504860) (lf 8191120065332397817882) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 711654513434574986) (lf 1080992562489983082) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042021381) (lf 131956697071716) (lf 55531042021381) (lf 55531042021381)) (node (lf 1153045214564942040) (lf 5534653800828964536328) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178789) (lf 1071957877524906022) (lf 3178789) (lf 3178789))) (node (node (lf 15235113123) (lf 9150539909450900865052) (lf 15235113123) (lf 15235113123)) (node (lf 15772246211) (lf 8043744303011894837332) (lf 15772246211) (lf 15772246211)) (node (lf 16712016073) (lf 828759097586614280) (lf 16712016073) (lf 16712016073)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p32658 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x421466251078dce441c099808f01ea06128b8c091228945be07882e2a2db1b94048828504cd45ae87f873aa2d303ec09951678a3e11742a08506a2cb01b48985163811209528b0d12f0492457e3c98844a25f1abc8974183811e1bdc37382b105c602fc078818320ea03fc0d8515d867a0b0c1ab515b865a0c1a8acc2b105c5455e1578268a28b1b948a24ce3a266338c19690850d4a1a64191515580c2038c0db81d90266430c3bc51538dee1b9c37985890abd45463e583aca29f1e6c8a6c8090e7d452e66d914981e20a2c1714ce3a2660cb467150f1811a03c414590f08e4b1c943f4514784060c2a8a2c1f7056a09a238fc8090e3d450e84286e501a6072c3348cd30e02335a8a0c2b1046944fe367913d8de220fc42988508f2720d43c9513b878641f605c907d00e544e600f804b0362061289bc6f302ae0d7289ac337060d44ce88e911f066e1bcc1ae47298e521fca898c2b11065414e8298578a25b1bdc06880bf225a0b8a897c6b50d9d44b614581b0a2570cdc182480190a62002420c843108144a63a580b8a24f1fe440988668fdb214c3f65125823e0c1a891c4eb0b05448619b835ca23b1b9488e511f8dca2cea88ec34515e1446e04786e504ce099401780d120e942160e49084a233023c37380ff034a061288bccdf0c1a33a22b1c56318e5445637986f50dca10ec3478668a2270a6c14e8d1ca22310ec2b2510f8862349283cc0ef21cd32ae05f80c520f132468878cab1922062c64a4cab832a0634655510f995a33640c88c96a21b0c0c636510b9a0206dc6675109836633dc0da81b719be42146635107826603ec07b8caaa20b1e2c11750a5817242943ca510383d208ba880c83b0f1131de11b823d18ed43fe41d872ea1eb019411e90f4a19303a467a471b8e36432287ec4331a4904ee03180b9218204ea87dc6e7093a129c2b48d2aa1f30dac20f50f781d2039463a50f5807601c2879c84d0e71420684082d4a0471a5c3789023106d424e2d5869721262052878c05501591c8639090e6a1df022403281e921a6095c3c3c78721db21343ca50eb80ca434a874c74310961cda873c08d009602b2390c6f7029606aa38ac0390e4201d4114872b002e1c543e383aca1cb10bc2198d64a17f1f44392c0b90e4a1d32390c7850f1a1c54390872b0f9e42fa871c7470171438605c87430e8e1c5438d872b0f9642fe85f8074a1bf02e41d6874721bb20ec3e550db8512099286cc06500ce349286bc4370ad143560f18268a1a707a411450d186d20eca867c369094e0eca866c02f04d1432e2198d44a10b023c84250c98eb204ca863c071000a04ca16bc2d70171431686080b88e3b1c7405c50c390761d62860c75910761d1a38ec71d0e910b5e3a582d70f531c843d450bf80120eb285ec0870112337a85dc84b0ea942e6031803d01c601c485bc0b920fb41f4395476790521d9a85ac35103b142ce3c5871d8e3a1d6c09950b1837a04ca857c84b0f0942b60f88268a05f1b9c2058d6d1ac6019c2128365076e42a46bd84370aca15a42b5849d205d42ae42587c6a153109403381c101721d0c3a387150e361f7c3e5844b0a820eaa853c763214b21343a250a383b2428605c909fa0fa1dd284ec6e72137023c0c1507ba0f606340468ca6a13302fc1715097826601c43aa884b0e55425608887770e9f21343a7509390be20da820c09320814246390878ca11f214c410508d8f1a02e4390874aa10b1b9c842508b8e761c6c3a88110a113023c842508783d2089a842c105030d420e1699081817241fe3d2907d90961d0a83dc1890316063465e8ca720f3014c0565077886235b2419c1ef04691c9e3938832a0eb1b9c839c08f030d41c61c881fb8a72124a0fcc1f903f61ab2394c729108d41be0a18324a0db0bcc18343338d861c2419986e0a0d7050c260506983e600d2407c5790d66115440787ef0905419e0f88055043d419619d8306a0c7118c27290618a76048424a505f866e049c18346d18d5e1b4282ec52f0dfd416e36084ef20b31c2419c86e08fdf210c3f747ff90be1ffa3fac4ad0fd60b8642f87f485b70b8416d80d6a0af14e4321839d0829415631c852f08021052829c8411086203a828c6b309961154240504f879e0f04712504d8e0e1c2c303504b8f0a212c3d25049817e030c2b243cf879e0efc71450478f9a4116414875aa0871bc440c884310a907ce0f981f50d59410621b8404a07f1b042af503d8a6a106a81dc6bf0dc540e6211844ea06f14d420f50358c8e1bfa819c06901e60202818c06907b60202817c3ab205b112c815c7c72053212c3ef44c3822e084401a44bd89861a7425e4563990e140c645455f8ac6034c2af5027843a085401a50258a7a1bfa811c85f109d408615b8264a03f07dc130501d8d5e1b3c2d5901b907e205e4298816a03309f480bc6f10f4220d442b50158c8e404e29a86fea0231aac34e81c90645403e28f8506a01b20f442ec85f10b9402e3838335201313ec370500782160602802c6a70d3a17642e982b90469400e8018c19099a30da801c4d109ae301a800c6af0d721b427ffcb3d067e2742327c46708d200d2326c64d0c9e02e27fec51f0a823fee22e85049ff33fe426884d317193fe65c584db174d2c767fc8b0309b62c727fcc4d109a62c1a7fbc2c90c6209f2366c6af0d99) (ReplayFast.packedGroup 6 0x433c09890d50366018405c87430e8e4634425883b0e721dd43ac82710272469c67c42538312433c0d9806104a6039c8c7918d826243540d980610e861d1c425883b0eea1d64099813901ee46348d3c54503b5463664b91191959094e0c4917102d6338c0d980610dee1bcc04a80db03621ce4135825304ea02e43a1884b0eea060c8c6830306b91ce606d81b300c2025c39c884d0e8a463e15280b8a19f45c409890d5039606cc05f80d1018a01843738d051a76038c04482a5219e02e43a18747109620ec39b87750eb2463c099835106a603d400280f71a96061465d82e30312446413580971949433e0e584251ad104c686a822d039606cc06980c500c21b9c372830f219e34ac682917101c634ec04482a51066345c01e81e7234e42e4038872b10961f1c38991a91ae210146b4836306d600646b08131077a0eba8d4c42b1ad1469e86781cb061e08b469588331a2e45c469d816b19c6034c06880cb018a1b9c3728245046a35e401985cb080a35ec8c8c60d1ae1433e11681b301a6034406280610dce1b948c8917519ea443c8c98d231a3a446c134826b005e00cc0f88185080a342c0c48d270116433c4268739012e326c8bf8d1f06a60a7c1219082a19f1d143bb80b906860762691c22d221e43548ba81b300c2022415280b90e8e20ec3e58d231a4e433c6925193807200ec64d9119195d348e116910f21aa034c06280610dce1b942028d2506c60dac25383ab077a348a8c8c427234e00f48c887cb10761d1c3e3884b0e5645c40d98061235233dc0718071048a464c69e808b0b9602e48d5c2ad1a7d46a68c887cb10761d1c0d9806101120a9407380b8a34f46443e5883b0e8e0c3c0d98061106646546798089054a038c05c51a386a60b628cad171106634328c8d191232745c418781b301a6034406580c500c21b9c3728235005e00cc0c284050312340469b80e301120a9405c874310961dd41a281d8a32345c486a816b19c601848c8860d219e34d2419c0d1019620ca8c8c30f21aa034406580612322464c86788331a25464e86a81b3011645c403090cf19fe34d415290b8a32303440658061046a07bc8678d6d2317172c68982451ad5450e1de83aca1ab42140e58cd3232208b46629171198e0a9466080e30366018404480b90e86212c3ef80d301a21b943808cd70b9619a466a866b199a0f1c85ac57308a1230e1a882ea845b072c84281b301a2018485a822d1982334c07182a92322230c8c980b90e8e20ec3c490b30472330c8b69103198d42ce06880c50dca421c11390d5198d230e842822d0552330407190b50d4a1a64110832900c21bcc1af8cc9047a0d4c4619142845b01bc11690b3218f038c87b8cf8a16708b485a90850d4a1a6411083290396034403090b3047a08e46a58cf91a1e462c41491a1234942ce85a81b3055228c284bc0d1018a1b94843822721aa33da518c0610e6620243c682270026001c84b422da16a072c0d980d1018a01843729195055228c4116873310121e34843822721aa34ea399c0610e661d748634a31a32a0aa485a81b301a2018407180db192e44648bf8cad19ee03dc8599086845b465415490b500c228c4414878b045910d621a9076946342d451891a10d32088406980d10d421b943808d09233f19a433e85d89463465485a90850d4a1a6411083290dce28c28cac0d1017e465417582390482039c85a90850d4a1a641108329039601848cf918b105246948d391a30e02452468b51a78396341c8d08d7b0cfa35e2683cd070cfa34228d2c6e715d5468e11c824102d6338c06880d3039602fc8ca82eb233e031437b86e70dea1b94306870121f235c28d0c77b0eb606cc06280610dce04cc09c80f50a8206140c481daa33f467c8b68d3b234234f28cfcd171a321c0433e8d1aa32b08e412080e70396034c06886e506a246548cf8d0d1a2e446c16e86690e02346a8cfc1cb22da34ec69e919f234319f48ce519fa2da034c06886e50cd246763808d3ea33720a43d6519999ee45b46795195a16a072c06980d100c21b948c588290eb61dec8c78d051a0e1c048be8d08a31f06cc06280610dce04cc0ec80f5231d42d618a90b4a13f02e484f81dea1f343e420250b5a10a01843798cc101c60aa485a835f225a08f41a988d72287421466083530396334c8c881b301a202e43a1884b0f4a0b643359142a16b421485a8c930072072c66991910552330407181b300c203448c980b90e86212c3ba8737017e03143739195030a06240ec809706a2465e13582e2a32b421466080ff1952065404c50b5a10a072c66991910552330407181b300c203448c980b90e86212c3ba872b223232a401d80710472330c85a90f0a32702240428cc722fe324a8c8c4311999463e0c48184a25b0c5466450b5831242140d98cc3198242d4896518d836602fc06886f5052a33cc85a82e2a3170a8c0f49104a23b430c3b250ada23a2cea3cdc8090f35343e3728d0f1a62024485651898f56461e41d8789045d45b60f8916ca30b101468a5183880a351a3e0c83b0f811f463d887d0a3030a648bf82a51a3945fe04686e5050e099287ec6e5084243f469782b322fb19f433450e9a1d202e28bdc7450171429e05c90a702e140a605c9029089545e605c8451205340a43a1517785661a128bac0e319e945ce07c80f719ba)) (q (ReplayFast.packedGroup 6 0x1762685c2a901a2082412981310dee1bcc66e8cf51a560a9414f8d1d1a3e1cfc8bf916d1a5a06b464d8d0b0b0a09140c68573132508261048cd5855a0aa4697420981ce094c09881b301a2031403086e519aa34bc6788d091af641dc04380b90e86212c3bf8d0f1a7e09a413281e303e209ac68d8239007a0822687c13119e2021c0d9806120ee02e43a2884d0f2a1d8c06980bf018a1b9c37281e904aa09ac83d817102ea00542818d75080a35b41b58d63077a42a266ac0e704a61c046958cd5086635a266accd51a7607a40988ced010e06cc06980c500c21b9c37280b90e8a1d1c426883b0f2a1f2c12d860d1ae210146b4836306d6450c6b04cd5826233b404381b301a6034406280610dce1b94134803303c607c42028d171ae208e4217864c995f0f0c225478b8dce1b94680860d0a062dba326d08d0451094e12981cd198a193411e8cc90482335439f874b8d421a642ee473f81a60344372917c8c9b094c0e68cc519821a6406980d10d421b9432683531992343c39f8131197e021c15480e3036601843c5878d10121d2c21480b88f170aa41a282268c9b094c0e68cc50e7e0aa4030864d04511cfe06880c50dca078c0f48269198d19360308253039a04c465f8cc51982038c3c58087055206cc06980d10de61b943c687851012212c3a587a50e7e44b41af82d9223e19ac326866919ad1cfe0e682531982038c0988cbf010e331415481b300c21e34404874b01721e2441d87970e7e034c06886a10d321b946578cc703d2096c32a8d0fa33e335a657c131039a32fc0438cc101c6034406286e504ca45fc1358d0f19251e2e15481b3195e42ca129c1b300c2094c86a878b05520c548a59097195f32bc3c4514d886633fa8a5c239047a0c5415481b300c233e48cc81e923120d3a825c29d01a6034437286690cd608a482582d8a22709a467b483990a620e434b478b86a2435412981310f1633623ccd14d0f191e2e0438315055206cc05f80d100c245a43ad88290f161e6484b823d047233e48cc82e303d2343287ec83b0eb245a286ac25319e9431e1a28ae89a470d148d247338dce2cd2169c061047200f40384253836643541698d2304a6038c03082a91462090439990c702621b9406880c504ca42f40d980bf00c233846778cdf05ce07a433e8cf1085202e48c387468e670b4c0d990d51a461a64129813101a6034435086e521fa338439982dd0cd2177287ec1b305520184863d1690eb232be41d87ab069d0b4e86a812f0262073c12980e3036603440308cdd01f645a486391550eb2326c0c4818b107632bc3d58cab05a6347487cc2a5069d43560978131039e094c07181b301a2018418a8cdd010e03ec69090c7193643540c4818b195e32ac13582d31a3a0a9487c90f11a16056c01e81e71a5209543cb87951076213439787590eee01cc09a84cf03bd43e66578d210dea0c0c14842d384d601848bf82891a3e342c14f8243007a0b4c03890ff0f4d43560988cdd01c606cc0308d18a18f04c466e80e3036601840c68d1981f6021c0b887658dce1d943b1883b109a1d643bb813503b6252e24e856b0abd094e1a2835101c604c40d980bf01a20184129873319ba021c8b487550eb6212c41487370e561d244a580b91a32342c01e80710486347c171918104d6435464d4d1981c602fc06280611a3201c401b8039193643c40568d1f0512444a68cc13119ba021c1a880e3017e034415e8d1f21e20b8c64d826b1a1f00e486a494b8d421a641a98d1f21fa1762399c0e3026206cc06980bf01a2031437b86e70dea1b944a58d231a1e3384671873319b645b466f82a3146209041758cef0cfa33c487c91168e67038c0d980610472079439988090f1a08aa687c1b31a46252c071806122d21d543ad884b10521cac3c58d19193e343c01c823900e1348e071823d053a28c268cc061036645a43ad88290f161d54425872b0e6e252c07190c71a46038c05f80d100c208e412082e305d609ac8a591050556433c33e8d3d22da34628a5c08701a2031437281e3000e09a464e90d5831a025a867cd3f22da346a863c061036645a43ad88290f32021c05f80d103d20a8c1718d0d84d609524a5c1b301a201844a591690eaa1d6c42588290e561e2c863823d0472343c8bf9149219e3432687c0d11a1e433e0f482a3045d094e1a881310dee06b4129894b010e1bdc09881ad00c206cc4a591690eb220ec3b280fb031205c2863c0e300c2348e03880070455252e0718131036603444a58a31053a0a8c670917f19bd252e09880d1047a08e48a58ce084a704c40c481b300c2337404380fb22d21d6441d876502e108b61e1803f00e504c60d980d301a2031437386a50d321b9484281cb045a43540988253065245d46958cf52326348c68e911b04d209ac0178033030a10140c48d270116252c1a991a51a3e46848bf882919361cf404b494ba32645d40ec91550ef645cc4148caf0e7a446404b8c9a84a743540e5908522e2433c39c842704a51ce637b86990de61a8c0448cf71a6a129c26285850ae6252a129d0cf21aa072c842825322e233dc37b86990de61a8c2c284c51a6a15cc2538b6084a7039c09890d50366018412980050e71094e073813121aa06cc06280610dce094c0c280f50e7304cc3ad88290e92463a129c06f04a6431c12982a50312) (ReplayFast.packedGroup 6 0x24c21c840500660d8c1b5841f225a42a604380e7078642a2896c6e505320a7c06b826901e234c2889c2690786349c0f882a91a2a438605c8239007a08263a390ff00e904c60738130827f35ec2538cd6826304c409f820919cd42e600480729a1b1c048c8476582ee004c12a474d8e9a02e2397ccd30a06333a13ac7011ad1082613a872f039a04fc098820922e242f40d9806119fe333468680fb0ec9343e15291711a69343666680fb02e11cbe68680b70e5e04fc39fc4291ad91cbe0c4813f0e7e04c41049171217a01842e58d6b19fe34d41e9818d192232843cb90f11076462c3974d0d84ea073410491711a1a450c09f873f026208248b890bd0366018405c8745109a1e546488d0ea12f35348704c91831233fc0c5818d196a32848788cab1922344a687c20922e204fc69a4d0d831204fc39f8131041245c485e81b319fe333469a818d054a3284878918b2172344a397c72f00f109d6104813f19fa45c413a4cfd884e35a213acd35054a04c485e81b300c202e43a1884b0fbe09d4661cd690e0235b213ac13f0412034c06886e50cd2172c3358d6919fe343c6b5413f884a444c098820922e242f40d98061228602e409f8274995f425c69f4275884a444c09880d3018a1b9c372914d080a44b41b58ce4827f04fc098820922e242f421281b300c2444c8a180b90e8a21343b1827502e1324e67b818b196104fe09f8131041245c485e842503660184889914301721d14426876302ee09d600a83c322d104fe09f856b041245c409890bd2226450c21281b300c202e43a1884b0fbe32ba0e7c3c300e504fe1049171026242f48899143084a06cc03080b90e8a21343ca873f0e8e20ec09f827502de06243ac86e7039e07342af849d1926330c09a8cc09987062c3c58ca8992704c41049171217a06cc3c58cc71926330c6558c9183ce34323c5c061026909d60c68cf719e6079c13a8254839f1cfc8898131027e073c3c5818b19221a940a68304992332f43808cba8f1708248b891132286109409890bd0366034c06286e70dca342467b8d0522aa1e2c67e836b080904fe0c482090262034406586a50d3207bc878823519220c0c09f8322a2d304c41049171217a10940d980612226450c86f515580c202e43a3883b0f960ef41b283aca29b08248b881312297338c88b8cf087eb18341fa5143854a46aa896c74710761f2c1b18061228508b61168ce4a23f0c3c11a5113884a034c37280d10cd219ac104813122e242f40d980c500c20f0c887c44d21fb1b9c37287e30fd220ec3d887cb0e9a0eb405c836306d20a942028d36a1cb42f466f82a5219715cc8bc4d19a1fe1f8a39fc2090e7e034c06886f30dea1b9468c90cb04a6353a68cc73f1a323512870c60d07e135361528015002e05dc1f6825a9a3304c41049171217a1cfc69882a50366018405c874710761f2c06980c50dce1b9468c8d4d078e0eb41b18369230534663a3883b0eb204c439f8ce1041245c40d980610dea172c6a78cf90e02352c0e68cc901f604cc68c830f0312062c0c68cb3193e20cc1488caaa1ab1c046a5473f8412034c06886f30dea1b9439f825384a619a283fc06121c11cfe83f820922e20a7c39f8131217a06cc03086f30dca34248a680b90e8e33dc1af883b16761f2c30690d4a0ff1cfc68480610262082439f9171053e42f40d9907f19ee18348a680b90e8e20ec3e590d5a29a034c06280610dce1b94680840519fe0d8c1b583ad077a33f2859c38d0b8541fe85e907f19ed425e3808d3aa0ff06cc83f8795109a1d148a680b8a0ff1b9412c82c3148141ee253813a8e7f0d4c39f820901a61b9406886690de60d7c83d907f22e20a7c37a909705b20a440f78209026233c40d980d10196018411a8d5b061e0c6c1a78cd721fa1eaa84bc131041245c485e81b301a6034406580c500c21b9c37286512106090c84b8235232a447c01981ef0c1a461284bc131041245c485e81b300c2194405c874910521eb4187834ea0ff0b1c1648a34a0f71cfc379835f06a62cf239fc6f30dea1cfc3454d2da1ca35b42158d748f4f018401e82430f4e01c2685c74301711e9e397883b0f4e468a39fc6f30dea094c10442d986a62a42129c5cb0d1d082637b86f304a60b6467a8d2b04120d7c68f83530b0a15cc59b420985b233d4071813119ba021c68581b300c2094c695910f01721d0c42587df01a61b9406882090cd219ac39f8d2d1a1f15cc1e9845085b30344372820904a6031403082d91a0a038c83f8d0f1a960d4c82581e303d241ea83fc2d90412094c11e82411a961cfc6bc507b84d234ea16ccd0b01a6034437281310366031403086e720f60b6466c80e320ee41fc134803303c61014326808b19d141fe85e8cdf03d2193283bc43119cd0b6683d8d0b0366018404382d920ee039c326843119fd41de06880c50dca078c0f4911285b31a8434c82d90bbe176216cc0e3010e41ec68580d30dca034410486690cd606cc0308d0f212e41dc05c835320fe0b6284bc0d10dca03142188d4506a6412c0f181e904d234d283dc0d30dca034410486690c9208f4120907b01c6109c83bc1310412425c043864901a61b94068866920f6342c0d980610e4a41da84bcce10e7e33ba83dcd0719f141de06986e501a20824334866b1a1e35142b983c308a1343e35086990e7e))) (q (q (ReplayFast.packedGroup 6 0x1b9481c866b0cd235b2889c43b1ad943860b782a5219d436e338844ca19f0f0c04381bf00c2425e05c874710761f2c3a1884b0e5641fa816c1bf010e425a129c2b904a5208641088531ac721843814c9b80c21b9c1e183ab1296112a0b7c1bf002e021c0b78c9b1ac645a4212873e9ac7109469a4c9b8dce04c421b8569093a024c372840506d60d8c0198061193645148b4826919aa0abc05c87430e8e212c41d872b0f96358c81690e11a4940b603083b299371b9c09884370aca15ac04986e5080a0dac1b18d351a66326c1de902c994f1f7c225416f994e10a465382ad037e021c03080b90e8e20ec3e5816f22e2433a85cc45112960eaa64dc13100c21b9c85c416f994e0ab40df90db02de326c0df80871a4a0ab403080b921c302443a1884b0f4a1cac3728d45047a4384135826703e20b4c68950e1855a19c416a4c9b855a021c0df806101721d1c41d87890e86212c3958c9b1a4e351c11e8229000e01c264dc087193542e62b4849d2171326e0308c9981721d1c41d87cb22e505be048808700c202e437282af22da1e9c132826904d6078c0b7874310961cdc0438d61194105be043806101721d1442687170e86212c39b8c99007a43846938c9b06d205ba870c061229932663a2884d0e2e1d0c4258737010e018468a8c9906d200e40b7c16f012d436e1568087037e018405c874710761f2c867cd3722e634d2653c01721c235d42118d3f012245146978cd5037e021c03080b90e861d1c425883b0e561f2c8678d4f047a35b41b483c3012204c403086e70dca0eac03a849d007200f42b48ca71a36035486d50cf8e86212c3958d3f0122451469782d3219d43860df808702621b9c372843b0aca15ac8899171057219a469a917f0cd6172c8708d3d0f8e0f1c42587df08a1444e854917522fe444a8c4c23d14630c54518517f884a108c6b25175853e0aa468f5113a15206fc043806101721d1c41d87cb0f12438403086e51a4a34d46a28091056e09a411e81e3045143863738131087615a424e806122260da485cc3c3075542a621d82098d421a6437282b3233d027e07d83150275005e04f8209002e42060738087037e42a46bd8d6908660a9c03080b90e86212c395874710761f2c6bd8d69086641fe03090b90759005e04f82091af6005c6b484330126021c69d91451a560aac07381bf0126451469590a91ad2420483f823d1a9542a61e18d68a10335a404982af0786438200bc0e7002d1e9e157917e802f08246b8809f041235ec217808700c206fc15680b90e8a21343b187950fae005c8b890971a75005e04f82091af610bc04381bf00c20ab405c8745109a1e5469580171a7618340f4825a802f0824695809f1af610bc04381bf00c20ab405c87a71a9608f4840842f01721d1442687d70c960fc400b864ca103024415686e5210209ac13381e30c991e9e048874310961cdc10480870dca0abc8bf8265194a09ac6b0416f82de0062104c09f0412070404387010f4d40be1b580f1083d1e9e07382a5086a018405c874310961f7c6b68435078645d2104c20901261b9c37287a701aa0a642028363205e45c48548d34a05f1e9c06a8299205e0abc073809f0dca1b9c1048093080a0dac21a81c1010e018405c874310961cac3808d6380c234bc6b68d4f1ac608f401f83bd00e940be04f919c8f4f027c07387a722e246723d3c09f19aa082421a81c1010e018405c874310961cdc38087a69ac300e404d47a78126021c09886e51a7e0994134826b03e2346c817803d0136329a104c09f0a061c046ba409f8dce1b943d3809f012610e42028d6906c60dac6b0803f077a021c03080e7084a44b414c82b30572352c695823d037e0822896c42501ce1b94334866b089a40ac8c2409f8f4e35c4043806101ce108c04f829905660ae415b8d4b1a5634ec11e81e9037e193204fc7a71ae2108c896809f1a7606fc3d391871ae145ce211806106d245ca8c3c42301ce021c03082a501721d143a3884d10761d8c3ca87cb1a9a35a48c2c06122e70f0c1d6409f8dca19a433587a701ce021c09880610dea02448a2826504d234ac135802703e2035c68b82df0472352c14b829d2102027c0b6898aa25b1e9c8968d70a2ab02e48be8742a25b1e9c6b483c306d2032421180e7010e01840df90e11a760a9486f50e180c21b948a282691a5607c415490e11a2d1e9e3d382b905660a6406a80c70a06070404386e70dca44b48b9840506c64552104c209017145f642587df089945560e0808700c2039c21390a91a4a45546a2517380c2351c69380e7084e45560f4823d0c9944b63d382b7019a070489647a782621bdc37386f30dea1b948aa82a522e6024c21c84050cd200cc014802306c60dac33580d7083e036405180f10d1e17d410f90a91a2633fc3d38d44a2e74554152917ca2ab140c0e080870dce1b948aa9173012610e40148404a307328c14982d984e20b628bec0870a06039c0e08061084e02e43a1884b0fbe35941e1917ca3030014039517d884e45d62a1844aa2e7140c0e0808722aa45a4896d12d1a6945563728d370122451413481e303e245528b4c0910dca0adc13480330dce10e4202515580c2349c68a80e7084e0aa48a6c2390c9944b62188503010e04c437b86e70dea1b94896911380c21b9469b8091228a0adc0739112a25b) (ReplayFast.packedGroup 6 0x40b44ad915487db005c21d895b0872108406780c91a1e0a94044806101721d1c41d875907da45348c5c017026201843738ce7210a061c666802f01ea04cc1879140a29b005c09880610dce1f5c6748d71210a061c66780f523490fb66878089054a005c21d895b0842018405c8745109a1c5c21c80c9229a022400b8ce3026201843738ce71a4a35940c381e907da03d407f8019007632d28a6c0170876256c21c8421019204c437387d719d235c469390cda10a061c66780f520f70c5483d4d0f8566005c09886f70dce039c866917119be343c047909d030e03fc8a6873f230f03c40d8514d802e337c8428cc70dce023c098818701fe32c401d8ce300c210e421d8d231a7632641f683c3094e01cc86ac3ab219f42ac39550cd8412039c1598017019210e421d90cd1932348c4ad82a908421f5a64cc01702621b9c3728ce7193234d2866c01702621b9c3728cdd19323472691c01702621b9c3728ce91a6e3266866818692b7070c0e38cd3210a33b23ebc0610116326200bc0e7002d1e161a98b348e67348c39943f3a2d245fa00bc3f30fae108421287851a8a109400b86e71a4a08f451d47d7a19e0fcc37986f50fae1a2c4ad80170dce35b43388b70a19f0fcc4ad8d448faf256c1f98017010e018486790d522e2094c14f8439037e35943eb8d34a1ab06fc043806112b6433c14f80b90e8a21343b183f3002e05dc009914d1a49433e1f98d44a10343546a742538de61bd4372825292b706fc4ad4d679a96129c664495b810e01844ad8d6722e20fcc04380611a620a7c8674d6b8d4217726b3c1bf07e6021c0309175219d256e15290ce87e704c41f9895b1a1f10843738425084633f42b2918b1ac9256e0df8d6707e6021c030895b1a1e02e43a1884b0fbe35ac8409171002e04c437386e51ad215946b6918b1a6a2dbc88ac60d1ac9420688a8d689ad7021c03083f312b6343c05c874310961f7c8cf8d6707e635ac2b98cfe92b7359c1f99171010e01841e1895b230e450c05c874710761f2c3a2884d0ec60fcc8b88017010e04c403086e7210215a424e918f075542068408d3aa30f0f0c1f982b122e21b94334867d230e40b61e1813100c21b9c2b48565093a15ac8165187802e01bc37386e51a76461c8d58d7092b7256c8cfc53f0e02467a8d6c08d0126106a8c2c53f2321256e1f982b11ace1b94334866b22e214fc1e18017010e018437b86f30b0a256c8c251ab91d22d14202838507c5256e3738573216a256c87e43f586d20fd28d4c6e716d615145af51a5894e04d26b3c3f322e2359c8d280170dce1b946b687011a6a2dbc3068d69086e35928d2c1bf07e645c46b39143010e0184867c0b90e8a21343b1874310961cac1e190ce9acf0fcc8b88017010e018421c81bf234a34d46b282a50faf02e43a2884d0ec61e543eb8d66a3231bdc37985730b0a46428d2c43b07e645c40438061234a46168c280b9234f0a9467b51a587e645c400b808700c21bdc3798585230a02e48c88573054a34ea8c8c6e716d546062b981de9acf35341f74cc38f92328642687d687e70fcc2108425085208246b643f399860fcc1048cd50dce04c42b4849d010e06fc03080b90e8e20ec3e58ca10e86212c3ef85650ad6349404f8ccd096e359a650c06107860ec21f9ccc30876335404381bf00c202e43a2884d0fae1d0c4258737086e035406480170dca46041e191131aca0fcc1f7860d001232828c0c087037e018405c8745109a1d8c3a1884b0e56433e00b9180998746448678209198546068c08176a323433c00b8061198606fc21080d50192021c37284391aca349415480b90e861d14425884d0e6e1d8c3ca87d707de00246a68ca19a6a1e9c1328ca104d6026a867d1910412335421290cea343109483f519f8de61bdc2c280170dce35ec8cecd09233315cc5b55191878610940438061037e464466a9096a1c301848705191887206fc212808700c21bdc37a919101720a941548d1d232b1e9c20d5191884a46163a28747109a20ec3b187cb232246128c9c0cf0d4a1a648c9814902aa0c828c9c1bf010e03d40bb5191837e005c043918f802a05da860c0b9218204d2870c07300120eaa816c2b91937109437286690cd6326a815c6e70dca3576049840499370ec48158450802f039c00b473f80da0ac406b416f8ec61e543eb902c802f005c09886e702de0a9487084370aca326c8c7873f23161e1637986f50dca10a41298d6c8e7f024c37386e5002e10dc202836b1aba349439f82091a8a08f40f4803f00c20f2c03a872b10961e14114518f884a326a6afc3c5077a357a64dc6e7002e04c487084370aca15ac04986e5080a0dac1b1816f054a06fc043806101721d0c3a3884b10761f7c3e58c9b1aba46361e5844aa317024c37386e5080a0dac01486f50562035c07890369acf359c1e8844aa1c343842128d65084643828a2c353167543860b782a5037e021c03080b90e8a21343b187950fae43848a2902d1ac94516870816f054a021c0df806101721d0c42587df002e444c6b69115228a359288ac6e7026215942b582b91ad6172c88a4d6b85621b94334866b0cfa11441e98d6aa28b005c0b782a5010e06fc69281e91ada45148a6c0610c9a08f46a251458566451204fc1bf010e027a8a2c06101721d0c42587df0dce04c488985650ad6)) (q (ReplayFast.packedGroup 6 0xfc1de80e5047a01d4395884b0e86109405c413f839e359409f82df039e005c67191711ada183469a41cf827e04dc00b8ce305be45c438d908507da0c5c88b871b0dce023c098818701fe450c6968061039e34dc65b87d7811200ec89d41cfa286018404580b90e86212c3ba872b002e338c373808f0262061c07f909d0312073c3068d090f9f0d4c0ec4715a19a335a18bcd471a6218346a742df8e9604fe09b813f04a604dc16f907d210a0fb48ba8d451a4a10d48c48ccc8623070c51842df827e04dc129813f05be421421a813707da1a9434c917506520c4415b83171a8e349c8c48cce886b070c0dc8cc087db038c0728cf8862f0da4215808b22ea1b9c0478131030e03d4842806101721d0c3a287471096213441d872b0e2e1d643c4831707da331487d813487db1b9c0478131030e03fc07a908500c207a400c803b196632a411e8315210d0c5e373808f0262061c07f8d31196243d468e43118dce023c0988187004a421434c86a301ae03641888569195e1592188d175002e1a64351895b098a0c446a38d27199e35c411e84a7062a28ba188c42b0fad0b7e09f8137002e33a41298369085604dc00b8ce101ca04c437386a50d321bcc66e823d05be15a42b2831119d612dc2738cbf06520d7c66c831507860d4c57b43118dce04c42b4849d00c20f141d587c710961cac03c42df802e337411e82df056e337c0f4842b01160a7c072806112b6193216fc369078644b209fc137002e04c403086e70dca032406780d5084210ec073895b027e42140c3802f01ea03fc13482db05be35146b28ccd196a022c05c87430e8e212c41d872b0eb243d4099911f1a490b7e09b80d50dca03243738131027e061c017826905b603fc00b843b12b6348a16dc2a5053e34c20e7c0e700c232c401d81ce827f005c21d895b01ce10846708ce919ce0a7c3eb413785b604c437b86e70dea1b9416f813722e20ac464c871b01261014817873e826f0b7c00b81310dce1b9409f8137012610146738031030d04de09f82db19aa0b7c00b8ce302620184373907d011e42140c38c9901ea0abc1888569093a10d418b860d1a4e333c0f4831507da04da18bd0851a6e331c0e18316886b018466b8d3f1a5e070c18a81e90e2a0fb63ad882922090c46157827506210c5e373808f0262061c07a9085002e338c030808b085e183468e8cc7062a04cc3ad88290e9202e40718cf68623005c4ad86e7011e04c40c380f5210a018469f8d7b0e2a022421a875b10521d2468780b8827f0b6c66a82df002e04c403086e70dca04fc2b4849d07da024c202803300620d8c1b5907519ca33c466e803f077a10cc1d987c70f921f3c425884d10121ef438b878d07060e048ab801719c618ac2c68c6900c242f466f81e921a6440c00c824104720c5c188845b21250fb616f86e7026204fc2b4849d0aca0b6c66a86990d460fb48428caf89d613021f6cd2d002e018466e8ce90e360da48b683b319b61f3c0f2823910121e34114413f85b60b7c00b81310dce1b9409f8093080a00c483a83ec827f0b6c66a82df002e338c0988d2d205a32641578caf01123434373808f0262061c07a9085002e256c66b813f1a5e0c5409d8d0f81c6342264cc6f70dce343a38dc01722950b7e21080cf01920b6c00b813100c21b9c07382df1932256c8899171228641f48428187005e03d469a8ccd011202e48a08747061e1c6a889c01705be32644ad82db19aa453264cc0d50192005c6719113086e445464c514d81ce108406a80c90262018437386e520fa42140c3802f01ea09a469a8d25199a022484bc3150e391c560308cd70e2a34ba83ec01719cd0b7e06a80c905b6005c67181310dce1b9416f9085030e00bc07f82692286425c21b91171a470f0c073842101aa032403087d71a4632dc044803b20f9425e16d82df0dce03240988187005e0354372826922860f0c0738421002e01844ad8caf0112425a88bc1c319ae333c866c60d198d1c5618a813285bf005c6718cf10e2a45c416f4715802e33c415683c301ce10846718cdd0e2a0b7e88b843705bd1c5600b806122da1e9c66d8c9504721c52816c01707db33c416fc70119d90b6e1f690e5205a082437282b30cd2005c098806d0e7e0b6c67382df030540b637282b30cd2039c21283c3041240b486650e58dee1bd48d650cd802e256c8b8806d0cd6039c09880610e7e0b6c16f818319da439466c43ed87da005c21d895b0842033c06480e7056604c403086e71932339c04482a5210a061c05c8ccd01ea1d1c41d87590266462c18a8d2487db005c21d843907da1b9c34c86a3219a33a46b89085199e13142538b5ea19b43348b880170876256c21080c901ce04c403086e7229a42140c380f522e61f5c3e682a5105234ec663875b234945368669171002e10ec4ad842101ce337c15287d6a19b005c21d895b0872108406480e7056604c4373914d1a4e348c6748d7105520224866514d802e10ec4ad842101920acc09886e70dca45340c3802f04d2461c8c7c2a5055234728c3c0e70fad453600b843b12b610840738cdd05521f5a687c08f213a061c01280ff230e035a1f6c0e707da005c09886f70dce343c8a68ce7011e42740c3873f01fe461a8a6c0e707da0822687c6e50566039c1f686690cd6343c1528089002e018421283c30412) (q (ReplayFast.packedGroup 6 0x140c5748a3a98d345c469d8d791a9a35a41e083ac95d31b9c2818ae903ce09541038b6c95d31b9c67b8d3d0ae642d42f58c468f4b1b9c68b8cf30a0646620bac745109a1e543a1884b0fbe1bcc1ae813f01e60ac48b890bd00da1bd4173826b052a012c0408331076a45040f1825519ee34ec2b9844a827f01b41989130826f05d4674813722ea3384379835f19b22ba43a58cdd084603a40dc8065011602e43a3883b0f9604fc07481b900ca02e43a1884b0f4a0d4c37291a305ae09ac6348cdf18e702448104c69847e33bc00b8c7300d209c459e8c9501de327a09fc43b0dce1b94335866901a215a409f8ce695d304dc0ba8cdd22ea338466c80e919d2022c0dc806519da41dc05c874310961dd41a98ced19b203a48c042098412439a3ebc069009e02023a9c6e50ea50fce37386e5166a2cec28182df8c1a35ea0bac1750e95099600b86e5191e31ec63a860d228905d60ba82b70dca024413481f104ca09ac09b9175037e021c16f8d271a8e34546808065046e0d4c07483f321050b7e37981370dea1b940ba8091056e09a40f881e3004e008416f80bf01a619a43eb8ae9002e31e463a90f718ee01941a9904a8faf009c01080170de61bd45748c7c85bf1bd43728091056e099413481f1052e078c013826b22ea06fc043801707e60b7c21d80d701de326463e42df8de60d7c8ba81bf010e1bdc3738c691932161486c82df19ea1f5c69542df810e06fc8ba8a2f0e8e20ec3c486f306be1a9434c8ca506521ccc28182df1a2e08dc1134ca5810e06fc8ba8a2f0e8e20ec3c48229046e05446884c99802e31e463a90f718ee01941a9908298d31bdc37386f319f2352c2818585233105d609b817518d2349c69b81e900ca351c00b8c870dca034c0688669017e032c379835f1a020d4c07487a72096327c11f8d7298d31b940ba80d301a219a405f80cb026e1a9434c86f30dea0d7c64c81cd06520fb4634801718f231f463a8c7106a60c545714c9f80961cba64cc6f3026e0d7c37a856305b231a60258ae98d1e1cbe2fe808082eb04dc0ba8d470dee1b9c379835f1a020d4c3978a318dce2cd437b86f31ae2152c2a18b3322462cda3d3cd371a8e1bd48c147858e9202e216cc6f70dea0a4c0d687850f4e28c42818d0505b23292518c6e7166a2a641a98271192d1e9e3738cf9193e352c0c6850313911e163738d31193a33dc69d818d06a6140c4ed4563802e1b9c63e8c750ac61e120bac175026e347c37b86e70de60d7c67a8353166a140c3978d2a82eb04dc3d391750dee1b9c379835f07da05d4397c43b0e4315942b484eb0b1105d60778065037e021c4ad81e9145e1d1442687630f2a095413590e70e4206240ba817101f61cba517c423017203b40758cf88e4303bc390495b8de61bdc2c286e71a6233dc69d87d786a6140c2b98bb08f4f45d40df8087002e31e463e806501da108c05c874910521eb40df80170dee1b9c3798c750e360d4c21d85650ad20d3c2c48315096e31c23a9c60d2159073e28181ce8e7313e42c4471b8de61bdc2c280170dce158c645919918e908260ab81aa826f1a6409b80d3041235aa21ac017191e10163808c8a826f04dc3d383ed8dea1bdc20d409ba1d2026a09bc13707da06fc8a543ed837e42a44ad42df8a061cbc18a8d2a84eb26b41a289c0826f1d2c3528699026e0ca413a8cdd197e0c5434c86a32152339c2628ced094e2ba213ac1370d4a1a64194918f217a42a410486a30d32131421090d90dee1bcc2c282df0e5e09d407d8d271aca35c4116907a85bf1b9c57591a91a560c5466942758842140c3978d2b1a0a03ec18a80eb0e3904de09b874a839f1bdc37985850dce1c048ce4137856601ac8c78017039e31cc66c80f301d604dc87280d6839f08248c7843b026e08b40e780eb1a0908b60758d00839f055437986f70b0a1a6435185032352054c25d4155802e03ac63a413f893a434209bd0d90876108406182b3217a02e43a1884b0fbe04dc09f815519b233b42b9844f0cd60baa0aac42121b202e43a2884d0f2a1d8c21d80c305660b8c135815482ef0f0485a415584aa004c0f481771a4e140c695413f8de61bdc21d858506ba005c09f8151191504fe00b86990d4605540a884bb0ac646a209bc7491052201c3a2884d0ec6108469b8cdf1a6a34ec67b85030ae6153c24e849f232634e2098c43b04a502d6088807590521d4a00bc137002e04c403086e7027e01d48b882db039e08b405780b512b610dc2b4902b086a12741b1836b210a12dc6708ce719e2357c1d587d70f8d08b637286e70126005c098822d1ada339c0c38031080a10dc13a422d8dca1b9c049813100c208b416f818707da00c407f8405084210dc840871b145e02e40448cc70e7234ea517c7430faf212c3ef83c321b51c6e0308d3f0fae32f216fc017026201843738ce1197e42f467880e5086602e43a3883b0f960b7c815836306d633941de83ab093a129c2b48cec845b005c030908519c242f467880e5086602e43a1884b0e560b7c815836b0459073e21c825280eb1b9c09f8137002e04c403081cf015e02d44ad84370ad240ac21a849d06c60dac84284b719ca33846738cdd1abe00fc11e90d500e9073e09b813f22ea073c3a542df886e40b20e7c0170262018421c9169205600c41b5907519ca33846738cdd217a) (ReplayFast.packedGroup 6 0x18c37286690cd6022c37986f70b0a096468184a10ade2d820bbc13122e2005c6438c7b02ee1834647425b99ee183468442558de61bd434285df0cd6095412d8cf70c1a341a12dc4230116096607590ca84ab0b7c69d4253998203ac37386f30dee162434c86a30982157c6608cd119a633342b88067093e326a0bbc01718ea06e404591710b9605da116c01718fd05562bb844a826304c43a54137809a023c37b86e7227104c637b86f5232a0acc05890850d4a1a64194813101e601a437b86f30dea04dc0aa835d05c60a5488c804b02c6073e040817587b210520aac1310d4a055c1854137816242143528699065204c407982b3231e04dc04491330de6013c81983b502aa0d7417591490cd6354c3b28733027e0fac66581c322a9055615986f70dea0cdc8a4841a827f018c0328cc4826f421469b8d1d19ee4424663808b00ca0c5421180eb01721d1c41d87590f1204cc0328013045d04c68999085011e005c3728c79190e31d463882a903720c540988c8f0c1a31ec1578269005e41d40e584048263022c03280170dca0acc0aa842301721d1c41d8789045e078c0f4826918f502c60588ce9026e45c48a58ce706d210ac66f82a5217a172c67783c119b2019c0dc80eb21bd02c637980b106be04dc8b8806d002e1bd4372813f190e351c68087a706a6012c0778b3b146204c46ba864b167a1cbc343416f83de087a09fc13701621bcc1af813f22e205bc0ba81cf045a1bdc37386f3017e030c390422da2e21bcc1af822d039e01b437b86e70d321a8c04082530b12157c260815102861d4c6ad42538dce13e4276855e845b1bcc37a868b1a6234fc67b83530ce22cf20e7c95b039e352c682835307e505d637b86f5086905be09b80b10de60d7c09f81bf22e20b6c85e8253018610ec16c895b15d2012c51787450e8e213441d87630f2a1f2c6a68ae900da05bc1da808082df108c1d68d6919fe140c8c2413fa2e2005c63e856302620992058c1750162096400b8c8701e604dc09f8d7522e234dc0df9143217a1bcc37a86a1045a1a1421480b902de095212cc0671ac9095607982b10e8a1d2442688290f2a1eb412a871b232d05be8b88d37002e321c03681e706363452058c13f02ea04dc8b890bd04b6096439f80b122e2450c350866b0f4a18340b7884d104e19623d2c0eb1a111cfe8b880eb19ed10d602580510839096609b9171217a05d409f825b037e450c37986f5086a1a8434282590dca34b405c806711f218346b6425981e60ac403687450e92213441487950f5a1c6c171826b04b209540f3872f009e183468d471b81e606fc0368351069e0c3c397802122811a8607982b10dee1b9c34c86f30d460bac1ae815102ba1624260855e886b45c48a18d3f085e34d407986e700ce0da405c87430e8e212c41d87750fbe1f2c21a866b217245c403683b5076e02040288d32886b45c467b80f305620bac1a891371926076212dc1bf22e2450c00b86e5191e31ec217860d11f205bc426874502aa02e209fc13705621b940ba843b0cd219f43359171217a1b9c0df813f1a6e08b46b28d73054a019c21283c101721d0c3a3884b10761f7c3e5845112960ec209fc1bf026e0ac43728175087619a433e866b0c9245c485e817701e6108c09f82e304d60824152843504b603ac67f8d0701c20da41e08c97075a45243e48cf3109a079c3ca825484b70a941358423037e19ac05c874310961f7c12d844d19fe0f0468344358876018c033886f199a073439f425b854a108c0df866b086a02e43a18745109621343ef87630f2a0954009817103ae40e2104c42322e233dc69e8d3501d60f040338369075a45f43e3413f826e108c8b890bd0dca0ac40ba843b0cd219f40df81770cd6192435086f30dea0d441ae82dd027e16fc12d871b086a08243b2c0eb01c2325a104c0f30dee082221ac2a5037e02e421a874719fe341c41d83690782454238dc067112223cc45382071a2510d615280f3037e01b405c87430e8a1d1c3a4884b109a20ec41487750ec61e543e587ad1a9a0d3c1879141004200b4040873f076a07641d68c9084b745c467b917f1a7a34d407583c100ce0da41d687c710961f7c228857702ba34e20bbc01718f605546418c8d054a108c03383690782437a0bac175002e321c6b88d010dee1b9c34c86f30d4616142b98b6b0a962d8425d8153098905d60df8137056245c485e8175086a03cc12d82eb22e201b437986f502ee1a1418dc04f0e5d096e0df9171217a1bcc1ae813f02ef073c68280eb08461bcc37b858522861b943d281cf1af634ec30681e711f2429412d4175837e04dc1589171217a1c6c0798ae9192a32640ba82e305d609ac335867d063605dc0758cfa82ef02e43a2884d0f2a1d8c3a1884b0fbe355c281876519ee34d40bb8d3c86370ac407982eb0cd645c464c8ae90de61bdc2c281bf18d202e43a1884b0fbe0c6c6bc8d690782113218dc6990d46140c399831b098a46a20bad1711932325457486f306ba31a40ba4c99854a469c69d8503232132562158cfc98d31bcc37b85850d321a8c0758d050a0646a40ae84ba95d31bcc37b858500ce35a467f857311d505d6379835d027e06fc8b890bd017205d4335867d0d421bd42df80b90e8e20ec3e58745109a1e543b1874310961f7c37986f70b0a45c437387a518d2))))) (q (q (q (ReplayFast.packedGroup 6 0x177c8274177836e05da397c0690e5d1e2e0db878a8f4b02146b047a1854643ba1e7c3d1079d01c6030807080ef018403b407380c201ca03cc06100f116b635885ac8b5f1ac42d74171810e05c2113c065044d095e044825682e7021c0b943af80ce0eba1d6c0670759025e042809687e3022c1f843ab80ce0eaa1d9c06707650ec603383b084570194115422f80ca08ba114c065045104d603181348273018c09c413380c604ca1f7c08b07dd02660428098890b1acc24244898d661222243c6b3090d120e35984828d9f1abc36746d38d5e1b4a240c6b309011e7e19e8ff68b631ac42d845a98d6216a22d5c6b10b551e5642188188e2b214c38a478d90a61e7a3b6c8530ed91a8641d86a08f0720ec3c1475190761d423c4c84b1a15189642586248f03212c3ea477b8f761ee23b9c7bb0ee51dc640988108ecb204c402476390261fe23b0c8130fe51d6e40987d28eb3204c3b84755906a20923a9c83510351a5e42f86968e93217c40f47478f6220b23a2c7b110151d0e3d887e88e7f1ec43e24733901220aa391c829100d1c8641487fc8e3f20a43bd4699909a1a6238dc84d0f7d1c6642687808de3216c378471790b21bc238ac8510de11c4e42786f08def215c37846f590aa1bc234bc8370d2d006639180188d431c6400c46998e2e0062312c7130031188e0df90f88c4303ec03190b0846b01b411a461f8dca1882134c09104d10986048826084c7024413145838122407a133c09104cd145e37385168ac71b9431245198dce146228dc6e70a3514563738514829301ac0a440ad811a02b2281c6e50c4510d6372861e810301a40404421811e401a0c0c08f030105fe047817e830b023c0c2440587d202c21f9c04f20650fb600b8c8a8637005c6444317802e321a16fc01719050b6e00b8c7085b3005c6364265802e323212dc77903b1096632186fe84ab168401a4253906a1e820e7c0e521e906ce3879012830f191c14841838e1e40520bac647082904fe2b2856708d6146a09dc8090f5d04de0a5830682631ec43ee40b990961d82058c0b9045a02c409b80690172421437b86f5026202fc04083ed223205d40b14131816204dc03480b9210a023c37b86e70dea42740c380ff0362058c07781ce81eb006438f878c81731bcc098835f0162421400b86f70d321a8c05c8c871a8e3404667815701d20d4c0ae8d6f01ea072c6b88583097e12842b88ba681eb35bc8428ccf196e03dc0318d01221642740c481d90ef220ec3ac8135093a12848a98d70817304c409f917105b61bcc1af80b10172055c0ae818300c6070c09d80d10396325407a8cad1a06341407b84a104b103d634c90850d4612fc37986f70b06070c0d980e906a6018c045808f0dce03d40c28189214506ce6a482531a9503d6031806d005e03d411a830f036604ca09dc0b1026245c416d81830386018c04786e7030e03d4211813b04aa09660d9813484ab340c24e84a122a6341209dc0b1213a062409886f306be45c416d80b90306070c031808b027603a41a990a2827702c437b909d036203bc373808f030e03d40178063011604c48b882db210a32cc09d831722660c3c0bb81b38eb620a43a48254827701b415c80d7046a351421d830f1ace03ac09d4183811604c48b882db016242140c181b3085633320c1c067199902e60459085002e31f487b8c7118ea018c0e18353030631b407b82590396322c21680b90e861d1c425883b0eea1d640ef8133026a0c3c2a0873284b3005c8428c7100c6022c373909d031207643bc877b107620a43ac8749026a02e424e8421085a15a46454183802e31ec63e86f5223231ac1498271152104fe0589085027e04c400b8183190e349c6a3910b1a02333c0ab831501d20d4c65b817702ba1d546b7884b0eea08262bb81de830702c484286a50d320ca4379813106be1ccc8ba9133027e022c1f5818302ba06cc0e18209017e036412c80b8841302c409890850d4a1a6419486f306be1ccc89983eb0306055c0ae813700d202041da9085027e45d404581b3038609543a18747109620ec3ef875904b2072c12d8189041203dc6598cb9197615bc22580e91959096e0e19085027e023c3738185220e03d418a81351a5212846954259a10a04fc04786e7213a061c0c480f5041109560458a2e8413070c3a18747109620ec3ba875902660c5468f8cf521921f3a0d9d085198233240dc80e906a602e43a1884b0eea077c0ec8cd10ae2062466981cb2139060e399913307d6022c8ba9085027e005c63c8c7d21ee31c463a831503860d4c05c8a290e8e31dc41d8759221a05de07b8132826304c4158917100da02c484286a50d321bcc37a820906ba0c8c0c191332262450414a8177004200bc078808120ea0bac1da80d30366072c3358d5322661ccc047808b07d609540318cfb1aa2355c07590fd21690956842808f1982334c66680eb216a019c87e4209816204c4036832d228200bc83a81cb0d324214351913302ee008405f815d097e06cc069808f0dce061437b86f30b0a08246808ccf1ade35c4129c57109422d82104c06d01020ed40c482b122e2421410491430e2a018c12a82eb06a2096c211808b01d6428a104c08b0d32421435184bf00da02041da82b122e2023c37285cb192a19a4129866b00c6082415282591a0a35a4075910e84b3) (ReplayFast.packedGroup 6 0x37fa853c23d04723d6a852c6450432428e6698304a13b01b484ac5930bb1424e0348e0d04723d7a843c0691c1a08f47cf50858e621f341e190e08c9b0a743264d5f8d4e1aac1004d0f8a6206c23edc36507720eaa3b4c7c10fb1143e287907283f307e411a476787e2196439987da800f09c40038171000a004c68740078ed21d9c3cd873d22c6001c04b4d0f8536343a1b9c3730d5921be05e80bb06d6016c01a468d854608ba344c6890df21a323d0c1a519cd1e7629783f910dd05ce0de80fb031605ca165c0ef01010b16045860d03d20b1432682290f421e3c16587470cb10b1616282570f3a43b43a3917b05a21962162c2c7058a357c32c48038eaa200a841c83f102e16a2840c6c90d5941f61be907b8b1a16a283bc5370b09413e196906c85db18a42a182ed0d2a1a4c410c8210c1d0bb62a1862905da40b2825c401083939562c98e54a0631b2425d502f85ee0474185502d8a3e150c282439b8c8e02ac149438987120e6c01a50218c660cf410382c3050520c62798cc69013024c04888088f2b1e54418501f8d7e404e38486dea00f3e4473382711f4d3fde32183a49cf714d438787b89cab17e42de4e3b840e16c26bdc6bf0dbd13a627488c09af31c3c8904d758126023431c841a9ae71d842404d718a7a106a6b7c715107e1b4a6b6ce7f1cf6063471d4983811a024432289829ad713c42494d49811a024416e8d489ad31bf41494d67811a023c29d812b035d359636284c09ac314cc2708ca89abf1ccc8944c6d98da1bd26adc0c9018a024c0478d3b0ace14626a8c6af1aa1354e2c685aa9aa344f46a7c5ef0d9d353622b84829a97024c047852d08ca146a6a4c6410525351e14980c701760baa4c1c219052925ee405850292eb25d4317862b130525d64ba862912f5351638785889a7f0fcc1b04d3d8a86141a69dc093011e34e6235851a9a6300e4039916b0f49240e046808f0a6e06b2474c11f03512366394848291831b04370413f918234c446c80c9018e03140498091011e1be437986fb0e1a1c3c481813f101623c428c850311d223f42a1864b1fa534d639386f6991f323c37a4ccf999e120263dc6af18f52366460835d1a6123064608337068a2362699c1911ca934c646c8345118134be3488695095934b60fe81ff0d5934ae044829b225134a603281e50c49349e21783690765349607d8d089a47022c21687889a3f048c1864d1d855e0a1468dc1f104c1345e73380411d29345680d86ce9a2701ac25e4d118cf21c9c422489191220eaa687c271012e453c8b14d0d8c72187a685c10920e51a6634c872c9a13018c8604d0780ba00d2682c59d1a071b1c3564d01839204140a44867836e431409c42ed8eca219c40187550c96183c348870285cb0bb406082e499ff14f405581b099fb1bbc67b85450fd633ee42e870299f3271419f8b30901f1bbc264880e99ef1154264848299eb15e43b8886699e714cc37f4cf18a66124a677c6c30c0233b638286de99d711ac28b4ce781fe05fa66cc70919b133961db84ac99c711948384ce188ca124a66ec7051025336e31a86fe99b30ce41ae4cd78f2a208a66ac7050dfd334e35485c2999f1d8438b4ccd8e0e1bfa665c5431993147c2bc4cc78a5a119424a4c778c5631da662c7ed102e16a434a84808a1b152c2864cc186ee415264cc629193132fe2328498997b08641854cbb8c0616f265cc0ab083d32de19b830c995b14bc35a8595080214546568434996b050c36484c499671514268857899630e5c24d4caf8e161622656c6490a7e1c0a654c463092932961ce849a86130bcc1844c9f873a170a64dc6c902860c8a64cc64b0c25325e2ca8434992b14bc20085149927166401a45098a861422648c8470da1323e3f78482991b1ad43684c8b8e1a1bfa644c5990b2e00d2638c52718e1321e26b848106ee107a641c4650a292ba62908ae898ff04ac1854c7d85920a0263dd13d0d9931e60f8826298ef022c0448c6a98eb21044114c71810e021419f81d7033d31b642086d098d7163430a4c698e1e1bfa574c4570a1528c6297851a8eef07643bb8096945f35741b590369453065404b495b8b3610d24a5c53703610ef601f83bd11f30eb4448d0cf00e521be2ad846b0a29217e0e4810502fd216e323841c90b3166c334458789f216062c386fb0b01215e084817e90ab0144818485383860c540994851843e0bd418347f38c6e1fca427c04f07ba020207ac0f5045109562d18254909b14042b4484b811a06ba421c089054a429a1acc3590dfd20ee1798304906f0b9c41ac70d06b920b62138788905300e4414482b8d061bfa414c18d0131209e15982e90cff18fc33f86fe904b18e42b1481f8b2a16f240dc3dd02c520663e98072902718fc37f48118a721bfa405c6691013166c2b144e389c6118c838480786ca0eaa32ec65d01ad201607e81488ffb076c04c8777a1e61dda3fcc32707491fce2ca85628fd31d4439d47dd9a32112a3eac73b01311f4e39690f301311f3e2bb81da8f970bf435647c783e6087a3e2d09503b505ce09a911d02e51efe1b283ac8f7718bc38a47b98c721bfa2d7d0430b5d1ec62dd83a4864f0dbc1b686ac863f0c7c34f83268137021404d464d80ca193225fc6c5097d130e09184c28f5f039c8c647ad884e42d21fac08b07e9027e154809e8f4f)) (q (ReplayFast.packedGroup 6 0x1a4272816080270fb4009849d07960f4c1e8806d00d63f547eb8da11da63f647c084b5096603dc7a1878b208a1cc41698f630b661f2a2dac26b05161e947344013893a0f4c1e883ed00da01ac0098e371f0e3b6c7f08ea1096a12cc07b8f490f16411439882d31ed616d43e54013893a01b403580131d7e3c9c744803b01ee1e2c3ab874f00d601b475f80f7019600940888189031605fc77d40138b76169403580131cee3aec01d886d83ca08e416987198e5a1c6410640138b4a127402f81c310da09ac00982d31e463a1407b878b0eae43cc3d28e590816219c0458f648027017c395872d21761c6409a8139001e001400980f70f123a14111820a90db033405e89190e560b4c7918e85039e3d74171833110d9330e39590bb10a532e62fa86c52139258635a87029287100421a47478cf60f2c1e983d1013e110c1da874690cf0c5415488668e8f1274014801b02b63f847ea8f4512861d1c1d2494380d63b5c0db806d1f0616ec7b382d30e56246685d831502711d1e36290b88cf7027c034867b0aee375a33dc09f00d2389c33d843d0886033c0658e2502b6368c6eb8747093a159a3a3c06900d636e40db80f700da37bc1548d088cf701a406780cb0116021c7118dc5076714442b241738c8e32e204fc43d0886110444c83bf07820f0c1db809f130e1b4c41f88470fda1dc40b989430a4a4144240857908b6116433d887900da01ac034805f1b6206e415490bf076519ee0db81350ebe0b163e883b282e70f0c1df806902e6362c7084173813e14e40b98899077e0edc1e183b50cf613940ad82c5019e032c0348e1d093211942b0467b876a01a470d82c5873a181a0b9c8990882027c4c383c1077e1b4c41f87ed078601a471b8e1502e601a41e083c3077e2464719417380d20f041df83c31c660edc21e8441076a226427f8943093a1494240817308ae258204fc3c3078210f406780cb00d2027c71b8e1521a612742b2817387820f0c03483bf1c66056c6d58dbf1c6e377c0db850101ee05cc09a8dcb0eae144465090a91c5d027e1db83c3077e10f42218441076a226406780cb00d601a402f8de70df619ec34182c5013e370c3a385671c62384c70e8dbd1c1213fc245815b0a2a36a46ee80f7036e330c85a8e3905421c72661c069010a102c6c84747888610f41df83c31bce19ec34183b508820edc37d82c5013e330c3a34dc38a0201b4035806900be37d46d88df91bd214441508df101160da41f781310e9a06dc6e74cc388d6127428080691a4e14446e48e35198638aa693c06b098b1b142624cc386d2349c66183ee8e8f0edc1e183bf087a22640348e1b1c16370c70e409f876a1104221843d077e0f0c1db8de70df619ec34182c51132033c06580690e8e159c04f8dc91c16370e2728dc2813f032c0678567093a01b403580691b7637cc04f8dc69b931394014801b0bea0e923a3ce311c3a145c675848b09fd0b1606780cd019601b4035806900be00a401385651c62384c6fa8e1d1b7a38e470482ab1c1e372404381bd0e9a1d1c32c86091aba38b416282691bf9383e034806d019e032c2b28df51c720aac0358dbd00be00940c0815b036236a46ee840b01ee06dc716808b216a1c726f3c3b707860efc21e8899019e032c0348de71c36382c70e8dc30aca1194296815b0931370e03483b700d60f0c6db83bf1c360ed427f815b093a37546d081b701ee04d43ab8ca11c1e14040b98dc30a223864854c36907dd383e06780cb0ac9379e1e18443076a383c6f390a89a4b06f469250878196009481281809bcf226427f849d0052006c1d285bb0c7e0fb40358069210e384c6f38dbd02b637746d481b7008a03dc09a875721e61bfc0658069004a14f42978411030236446c08098a10f18fc1f680cf0196421a854c63f077e0fb406780cb219e421e82e85649c1f18fc1df83ed1c1e433c1f680cf0196159429686fe90db017c18a82a910da219a1f6c0cf019601a4373856507d9383e31f90869b0336046c181911b8136060ca818b1b01362e1e180691c26246627290d28fd302643f48112921701a4042808b1b16102c7074899a182336486d86dd1216246427b8898a10f123437f4899876a033405e806d00d200a400d90a91c1a3dd47f283a50c0222641759086a1530ed406680bd00da01a4014801b07860edc6f58e0b074a180444c85bb05d642a248cc6dd0bf6227448c80cd017a01a44b682eb059e37fc1e18f9ea1d33f9470650e78d3201ca872c0691b560f046d150e18ace37726dfc06b00d236fc1e08db89bbf01a46ef83c11bad25fe31f863912fd436e4858e372182033c06584ef0acd242e66c90c1067642c4870890b21b5438627e90c0a1b713f4462471b807e01cc1c1871b0e5938ee3198e3aa1b30b741b050d580d201ac0af50d3819e032c2b34da19b420f0c1e58e989b4301a46d183b71b413f961e183cb1f7116de014801b0b6e0e9271bc0691c6e3f941e98e269c6f0f0c1e08e36a1a3191437f50cf80d238c41e18fde9133181430088990882228a866c4550901432619c8709218b1afc37050c180d601a419d81669ee30b3c1ab43bd86ca0ef27acc06d00d237bc7ac82431ee142f60368069077e0f446f750b980d6118c26050b580d601a418a8dbc92170d1448550b180da01ac18f50ad81ee3422854cde1046e) (q (ReplayFast.packedGroup 6 0x56c6d0482b876e37b23d8c53d09311e961e583c3002e027c7dc815b1d310fb62c985bc802f0fb404f815b002d16de036806901d6373a222c5b5041b0d644158404802f005c106843100d20f0c1e08dab0f4a16dc03488750b76366c3d8806b1b2e071402f84450e4a03ac6cc47258e4a113a222c44510d921d6042808b1afa102c6d2486d80d201b46ce81e50f6201ac6cb81c500be438c8808315045d1e9610683c307da0f040348dab013e1b7400b8431076a1e9443a80690f6201ac6cb81c500be3664075844f0fbe348c3c48da5010a102c6be47a5841a01a41e180170b6f15cc6cc420d87da027c00b85b7041a15cc740420d80d2368c1e98ea110da1b740358e77038a109c073806d1d120ed402f87a521c61d343c18743041a113c43ac66b0c0d08362d285bb1d0a00f411c81e5041921b603682a91d111e96042808b1c7a102c74d45b787da056c04f44b38e521b4a22fc54b12b10fb604f806907da123c6cf83c31d210fb600b83ed00d20f0c6e980eb00d2374c0358db5094e242c218806900d636d40368deb00be219a1f6c0691c1a0fb479d42d98d6e1b4204fc0170a7e1e942db85810966027c22f83d11e8a15cc16c44b38a7e160425945b78b6e0f0c1e88e9c8b6f01a42db8da28f4b1e941e183d11f7d12ce1e183bf0a7e344c03580691bb636ec2b984a71291089e43a8866813f14fc689806b00d2375c71285771b7212844a440178966005c04f82270fd10c4615d823d1eb1089e387870b044e0f0c20283d11f55089e1e1845f053a08f411380e50621089e03583d11dad027e00b84b3013e01ac03487a510da117c6dc83031bc607943f4870f0e1610146eb8e0301d608dc1a98227087e2482436c7a500d20efc2128535060637942c4806d00d237cc0f2806b1b761c3c38584051bb6381c0758237044f0a740db805f062a0d4c113887121191fa629a85888f4b01a470683bf1c2115ee32086fe84b306dc0ef4017802e027c034825902b6384a202c0cd017a0baa12cc09f0966005c3d283b500d215ec2be83b702b613cc11682591c150c5e0678069005240ac20283168f4b005c464809e8d3314846a64017802e12cc04f83b50d3215ec2be815b09e609647f243ed8052006c1da83a50b4a038c03683c307a63f0c7ba802707d91a6e014801b1fed1a661e1815b1f810966014801b04b20e92259c699098e12cc3d2889910ee027c1da806b00d2017c014801b07861fa4436815b091e1a6c6da84ff074a12746e985f512da1114212886690db12cc1e1806910da259e1db8e0a90db027c0ad86988fd30f0c44c80690fd2056c70a83bb1c151fa64b883b500d2056c2478e150fd213fa34cc69910d924663668cfb107921b625987a5113225c4034893b09b2246443683b71c3521b603687a5113225c449d84d900d224646f9806b1b7612cc1bb87a70da620fc3f6848508a612944a484c10d9221b248cc3c309671e9444c8971013e01a425986991276136448c8e2507963f5248cc06902b643a2464c06902b638323f4c5e70bda259c65c896c89671e9404f8699113225c4034893b09b21fa4259845e8fd30ed4036806902b638347ba83d31f86009c849889c8d33049c04f44b39c4a3efc16cc3030fd20b6222fc06d217a3e0a16cc3d11ecd0b4e1e883d31fc1027e3d282d900d2368c1e98ea11d220f4474e86dd013e25c443b83cb01ce36840368e8900be117c259839d12920b4c4b3445f80d2368c1e98ea11b4201b474483b5004e1fa4742409f85b201a46d183d31d420f4474e80e71b4201b474483b50052006c2798027074a027c74242d38d6e1b3441f883d102e0b8469784ad0b5a117c230803d03ca1a6416942d987860b62436c31511911fa611c889c813f169404f42d98f4a01a416c87e910ee12740368d9d00d6365c02f84251b3203ac43347e980d601a427581608f6301a403682a91b3916de1df8da685b301a46d4806b05b20ed40b087b10af615f42798da121ca16dc37f47b180d2434c6d447a58ad6004a007c7cd21ba4114871800f02691d6e2c6862b0b551c662c985be8d3701b40348df302b637aa2edc75b108d175e30385930b8516d606680bd0d02181c32282e6896b176c34d85d6891714e4654409f807a21b2013c02900361ec2009c3b500da01a4014801b0886027c0098e0d1eea0f441e98fe51f7e3f0c0138e91091e0e942d285bb07db424c7af803d05a6079438c40278026027c0348e0d07a23f941e583d300d63b340368f75088611041da83ed113203dc66180691c1a3f0c7df806d1eea00a400d82d3039e3d7c7cf85bb074a009c303848d1055004e04f806b00261e9476c40138026027c2da80cf0196122c2b38e9e8917004c1da88990886027c33d84b509fe11dc1e580cb004a00ec07b87a51e8e3f5c0db848b091a1f2c73587e90312062c78b840b0a2a06023f4c06d1f0a00ec06681130ea201d43bc873103b20b4c0e783511ed245247d647cb832a1fa23d2c01321a51d1e3a38ef10322394a3a3c1950316391a25ac3d1019e032c25a45b58026033c065867b07a2056c25ac567219d009e313863f12fe261c4bb858d21061b4a009c49d0cf60f2c04f843d08860ed4036806b0052006c01387470966004c1d28da11da63e0407b8f430f161d5c82290f30e620b4c0e78f631f5216d410f44b380d6) (ReplayFast.packedGroup 6 0x8943fb435989e61d72012c09f0052033c81583190e8a01c42038409081600941ac87570cfa1012112c73b21e6430c0668135016e0e9c112467d802e010418c874501c208346ef81b70f35101618c807100da01a402f8d831b0e10941e080eb096206dc6c984050cd619f439282ab1b291d5e0348085078208346c94025813e102c1da8379063201c40368069004a02146c18d871b120f042588d9310ee13cc0138d85046e21aa012c09f0816101c18c8071002e043c0658069004a1d5c6e88d83084a377c0768115038a06f46ee8dc10a2206c40c04115808201a40368dcf053a03dc1da805f019a026c3a78279022a37323abc09f08160c6400b80f700e2032c036806900be00940db87a51b0e362421280eb09620a743ab83a9094e076c6c881891b021f2e28881808f4b06dc00b804101ba1e6e25887ca8eaf06dc0748d08862f1c341af40cd8eae0c5c8bd409f80e20c644158069019a027c14e8745124203a40db801701ee017c3cd84b103be0ea419b88708f3701a418c80cd00e2027c1a989208b6b458c3cd8d2a87531de43ba90c30f120c5e1d48134819b0c641bc874500e2005c1da80691242242c0db86dd0b6a0c5c06684050bae09ac1a8828b0f4a01043bbc19501ba1dda18bc07100d20c6400b874506f2242c33e8853086620ac36e8921036e0c5c07b83b501d612c422288690a6a21da434c2ab00be425a429c3b71c4120ae03680691055033606680bd05cd1f161da84448ebb1a6c3a3c57d0dfd1b5e0ca818b1c951a06420912e86f3005c087837887a71a743558328844b010404280f7036e1fdc06e873b0e6e430c3508789044a04ca18cc3c300e10c467e98fc70c1a3e3a146c06b02c9088e0e284a70269045601384770229025e13c8096839f0b2419e835682ef0f2c1e98fd880e30c6400b80711e7605dc79781cf06220a3403482df07a63d24106841104450c4603482df019a02f400d80ad0a7a0f4c7a4820d0d020b9a0e7c03b1ca6036c0e783110e76025c13580cd017a21ea188c06b1d5e03dc03686d71e4d088e1e58f42839f032c012818902fe1d1a0bbc01700d601c475780f700da3c9c18c8cc3039d01c643c817703720c6400b80e300760ed4036806b07960f4c25881db0ef243fc3a8807106221d740e78ebf1f02088c7c3475d80d63ea47d78ec50447009c07b8477022505de3a284b106320f4c1e8817710f2005c071803b076a088c07b81b70f8912c62b5875c844701a416f806b1dae3b6c36e853d088905de43c8017021e01ac034815f02c2131c4348319002e038c01d83b500be0f2c1e988130ad613cc27584fb10a6220c442888d0376109c22a86b703b61b343bc8775107e20f487f90c30f121fb41708071090212c42908177110e088c03482df00da3e1c29788a58dba111243dc33705c521e600b818906320f2c1e9887b10f1228e297841a90f70094065817e90f3062c071806905be01b4035805f0e8e3bec7838ea51e223c640db84110816104c789820d0116108c78181cf053a42da429c4c709e613ac27d8883110a223422a86b7095a1d8c64848138eba22223a2c017087b043c86a43d5832a422c3fb431186223d6411c8f5c863301a400b831907aa38946eb843d0ad601a40358db9036e03dc09a90c30ef21d7c3a282df019602f4012801b01d6076c0c481950316363c6e280ad030214d432385010dfe15f471384270a9d10f6034806b1b72005c18c8dd7036e03dc09a90c30ef203ac3ae81db0312065421e8d8e8ebb15cc009443d81d601a40358db9036e03dc09a875d0f5241140368def017a017c00d80ad087a37ec4098287088210fc7018877053a1e1221ec0eb00d201ac6dc81b701ee04d4861877900da37bc065802501120a8c684843d03b605fc0c58dc4902702f400d80ad04d601b40348def10260a1c6f18e03046e0a7407482d48fef06543fb4813817a006c14480ac8fef037404c44a98d920ca21eac06900d6131c08781608633005c087831906f301ac03481608633131c1ea84f309f60de429a831886f3005c03483d51026375c075806b1b7206dc27d84c70ad603dc0368def0afa389c254842706f2076c3bc86d7a186214a1bcc3d50e1e01a40358db9036e15ac0368def1902005c06680bd0332065c1bc82eb1c050de6075829d06f219d4636835312450de602f88790e490c6600b806907aa375c40982df076a02f400d85850dfe14fc36b869b0bbe385c18c8189032a363c32380ac8633005c023806901d601ac6dc81b707aa15ac07b806d1bde320402f81db0ef21d44861811302ee11541bc8313063212b43fb87631072211c0f586d310f61a82409c06905be1ff6385853510251f2e0ca87fc8daf01a471486d70be617b445146d780d238a44c385f11149176e02080dd0f95117e353849887ab01a4706806b1b72256471283b50052006c1ea86dd0dae13dc485909d07490f56034801700d636e44ac8e251bae176c2b984a9093a043c1da84ff12e20f541bb85390932119422f43d587aa17cc44e45db80d2127406780cb0ace389a1eac6cd0bb60f524acc4a1099e134c44c8970924301a46ea83b71bad242e034890b1c2e0f24714490b878223261db8e1e8f4b0edc6c6409f876e380200bc7a5002e01a404f89671c1921d603686c50bb121b60358069076e36da04fc017013e)))) (q (q (ReplayFast.packedGroup 6 0xdc41b94c878bea31bc25a868906aa4592642c4cd09ae30ca640d01b0da531be2c985f50b7d31ae04a8296987f31642648c3e97ef1b142e94bcb88ae11546154a79899a280a52bc4cd186928a62c6862b130f410c2d5497f8d7e17724bbc0c31ab925b636285dc92b3152c28249538a8a30aa4a4c5e10bc62fea49dc4db09a630d2498c013126124be009892e926b0abc1344927805e00c413480d51ab9218e06880d310c5221e31788869233135c48c86d2924711b401a49218c5631aa48cc53d107e1fb464344bb8d8a12ea21cc439056e218e13480331ab91a063408862921711bc01a48b587263952452c1c9020a060244ec4cd18d922362f08678911310e433448878bc235ba0d1c1d703450fb62fb83ec910b08d425a48838d7e174a440c18b1e1d21ee26884db179521e622b902c90ef3394240431388de1ab2169c2d3062521c6076915490db18ac5dc486b8e1616121d9c3b302cd21a602e841e90cf13542648bde90a70e5420f48438742086c2e143318e2a20fc897431f86620c7a415c62f0de1204e66b85aa900b18a4632480389aa135c5fb47f78d6a40723e2ce7f0ae63a4a3d6c01311011e9e63a8c988f4b004c493419d83ae06723cdc4cf18091e560fb82b504d11dfe26a84d709922f8a3b3cc670c5e318a217c42f0ecd001e14f80068ebb18e46564757837e210a112c0e70449006e218801a804f03a4013474b81ce42123a3c0e303b51d1635d8cfc85db192c17647258c5641f236ec52f20951b5e0208a288a1b117428645098a3e142234dc70b0d1d1a3607587ac87eb10ac1fa467d8a6635aa08ac423022902f60e580bc8cf7072c3e5467580821fda0b9c53d02e5193638690d88b6f14d46ba45838a4a33da287c087011633a40448cdf22e245a43a544e98dce061401886e52136034c6ae80b0896318dc64b42278396089a255c70709d10b2e08f904e8097012c16544a5856a160a246c43b056e035a222c445117218dc45d44458c8a18ec4b9444383de08d2203d01705011016417867887a3165431b85be879f1aac19243b3900a05a21d4c1e90d190e9e36b8d331de50de62998494858b178c1624359878605da1aac6c70b26174a169c2d30f4d0c6607982ea86270b4c1e78e3285a70f0c16942db858a2fdc2f78a56858b17c42f68a7884531e5433c42278216143a112c3d10aee1142106c1f1043d082e0e58ce683d7167c01a41e58d6a246208ac36707dd03d6085851320e5033602483c90b4e0e0a05ec4370765025e31c85a107fe10d2038c70b0af500a602b80ac8037021c033849f038242fc3ed4017802e24ec2688934802f135c2668948802701c40098017078601ac03483bf1b75005e0358069002601c400b83c31b59005e03883c3002e004c0358069005235fc0ca801b021e204c022c53d036100a6034801300d601b46d88c6f0036131c16d874500e2005c1da80cd082210941e08dbf09621b7422289711b660a7402288890052065c0cc86d312da20fc33a8714808b01a4009806b00da36c41da874500e2006c6df86dd019a104416d84451b660a742588425015622d4014896d058e2272014c87701d6017c33581b90e49009e0ca80968037005c03887450026033418c8dbf0dba0ed429a856b00d601a416d8029003613cc6d683a5004e16946d780450f8a36ca022c06900d601b46d881e5084a0a7411b80f500d201ac0368db1046e079402280eb017a006c39b87750efe1f7c3fb820b089e35fc13582c9015a06240f040f5a15e08a2066c3c310d9027e29c8498804b148422b848080331c0c80686d080270de400b80f700e20ed403680690632027c01280b10026021404a804101c2006406686fd0df614d4246852f004e421c29e8d81102602646e78dd91b9a1cdc1b48d28819b005c03883790e8a0c64012809f002600640708095010a109405883b500d2229407a87a51ba203340e2811481eb1a6c20d40cd8e8a0de418c84f309ca19ec2034019878201b4034805f1bbe08946fb401380e2005c3a283790632027c01283c1084a02c41da806d00d2004c2db8df11b0e37dc04584110dba00642228de8803301a40368dcf036e03dc00c829f1a1100661da841100d201b406780cb093a129c6fa83590acd004e00b80710e8a0de418c809f004a02c41da80f700d2017c00984f30a6a1a6c00c8dd91bbe022c1b48027041a37346e8804503ca08dc14e80f480330ed404f8379002613cc00b80710632009434d853509d615ac21280b100d200641d384a7095612941548227019a022c3a38e2c819b03ac0db842501ee01a402f9129019a0ea438e8725212232840ef81db062619d43388355059e062c0cc864d21d607ac1628c8520450b161f783f10a0e200c3084227802e01c43a28319004a03ac0db83c1084a02c407b805f044e022c84b422780d238141068e2e803303ac02f8226802701c400b83790632027c012842500be004c24e84e5003203ac258887710cd00661da842501ee01a402f8dd91bbe022c1b480271b9a01140f282c50031004e03880170e8a0c6404f8025084a02c407b8069080a37646c18ddf0116104420380130882110c0e284a712a6342431f829d041a3742203c31900e201a406780cb1292129c870440580e2005c258887701ee017c15480eb036e109484b42258082021407b81b701ba) (ReplayFast.packedGroup 6 0x11bc3bf831b0b2618f46378215014217d48138e89023621d434e85d90cc2456434446618a7a198c3308e8090eb340c719446f8b2617d431e8c6f10ea1b148138e8908de02c435648ada04e3a2475d482788163b4c31e80a1115a14f40588827190d22b676988ad0c7a31bc04685f5042a0e34813811b00ae0284344868f0cc6198437d8e8085630e741584ed98d8e0bec3564ed38c7a08646374e479c8e2cfa158c5930bea18f463784ff0d8a3b4c14580f105c6198c15885d49da713fc36285930bea18f4637821505961a2433182350bb13afe3478ccf22dd3aee08d83069d4b0d145724ea1867a2cba74fcb7b0a8a2da274ec03b00e5289e7428a269d3318f41338e99096108de11b8de1214e3d5a74dc4db16810c4e36483129d33158c32f82609d2716fc35485970b320c2c748c11b00693a2617a82f700690bee17c82fa9bff07340b34237846e37fa17dc2fb00693a161a28a3480331ad400c4c318a8a30c2740c03501ae05e40d54e7f82f6146a44bc06500c2093444b4243a05e0c2c17a8034846f090c11b8dea847b38547d3823d1ef939ae73587029cef14fc34044a98aca157c0e684a89cd70d14576854315d539a6364906e9cb302ac6b84d9f823e0c3265accb509fd30266cf8b18977f135c5734b8d971a2e545d184d5177d2e3660484d909ae2e32729c4d91685392e7d183531e7937fe7b790a71bfd391e1a28af4999b14dc66641018202040c356423f847e3dbc1208dfe90b714f442d4e3d8df606aa71cc5310a2908fe11f82471bd51a063408960945f1ad423dc6b11a2a11ec19843f7a07a28bc1fb90409c6f38dc26c84cd17bd38de5e984d3180938d65c484d3172d38be6718e2e9b67115c2908db29c67047c0d580811a020582718cd01035538be29b839120e2119c71686f9082a41042c04e2d8a6e1622456c0131159185612883e90c2938ae2c6860e9c4f179c52cc5e90bc22962712c6c70ba9293e2f48a4e974b115c22a8ba49c47192c68886d29c4313e46574e1f82b616226d9cdb30e25381635d8e050e0512160878484903b0df42f1881c9c3b030c2b44e1b9c36418c6194e1b89a6376c5f64e1989a2300a707c6c50d5a07ae2ce81ea9c1b362401a4e0b8d7233ea704c38b0931381e019821e9c0b449c2574dfd8bc237ee3408ad09be3192c6f84cfb8b1a18ac67d4c81990216aa55cc4d109ae2ae26f7c62b1bdd33ee2f48cfa9bf30fa42824df78c7e107a6fac78d0f6509be32585e504dd37ce2368d049be317841374d538ffe368a514c7810e6d09ce46c86d284df18cc358826f0e2a1c4c514882f0e9219e41368dde84df09bc4178817211e354c1398dde9bc7081c6f186d28b6b0a6c2da4def8d9a378e80d8d528e47205c3f68d531bc6120a2a7c7850e46153a114c62b0bca0b3c1148d529bdb04a46f4c0a70089379e0b581aa9bcb1f641f74cdd8a7a337265cc7050d860cbc65c4de3821e451a56dc05902dd204e349900e84ef0b3c56d426f8b1a19e413782771026377a56dc5e50cf12b6656c86290c5a18ac56d4c2f8a8615146174ddf8b1a1842203c2c9080d3776292851f1799376e1c88d949bb310dc2b04dd7806611d2689c4d51a25375655582071499374e3588a289ba30ae40fc4dcf8186159a6e6c11f0615372e23690269b930b3c5524dc788da0dd26e2c2c9058e29326e1c3372249370616386789b7f11b43564dbd8c9636426dcc10f226936de1f48377082936d6197906c9b671ffc2834db1825208741854daf859e2892371c3350dc536b616486789b57192c35e87029ac71c546b14da98b262fda65dc63d19751e5e15c823483cf079c350879722c5314e0f88c528b83164c2e0489d8d6e22726d2c63d18dd368e22b900e9b43050c2544d038b26340a69ec4571a79367e59584d516193676259848498132e6c26d8b88979f2c4c26c8b0690f70fe420a477f979e1dfc43d8c0898033d442b98ff0979f2f3c6cf8d9c979f300460d84d3179d367e26684d917b536765f884cb1871302660484cf17ad31b63578c6c83cb192c0f24d9b81861582425c08f109536660d880ef02c1365e35c86b715f5314e157826295a3192c4b04acf959e314c3168ad0959f18a43188ace95bf2b7c316862915c12a3e3168629151d365629d812109ea126a6c9c54b12c13646688912e916b190c45a4d8f8a8a13440f24c618a961c0a5fcc16b0a15256622e895897e713f481d4adf98ce18c456f4add95ba17842f68bf295bb31842f38bf895b32b74318862f15b12b76630863315b9363602980ac941f149c28f8a0e833b149c0ce4d8b89a2136c5ef49538a86254a6c4c6c70b3e1ab26c3c54b0a8630e26c2c51f1321360e4ed851f13b936062a58c329aff414c3684d7da0361b326bacbbf0a4e27926b9c63d0b2617d42de4d6b8d8a1ab2674c62b19d134ce27a84949a5f14b4232805d00b21262605cc0b0a3e148c4fb4c0b9816149c4fa4d158c56345483d4d298c661c52689c37d103b207483d472586fa1c9440ecd731039282e2948a0a99fb08d42ee4a0b8a4214945054cfb840e407267bc4d7165133a63168aae99cb15143814cdf8a4a26e2649c5c50b7e0e846494ccfa2ee1a3a3b1c7630ec21aec43bc4550a8a21da192c6c70649330e3598cce997317ec36f4cad8bce1c9264bc5fd0d093246324868a86e7)) (q (ReplayFast.packedGroup 6 0x17cc87d4d6b88c635aa87ec5371c4123de47b801d0bd2225287dc8b511b9212e08f884a929b080c184c32d061124f649e84cd09ae253249ec93909a224f2788c455099a120a71fc6431e2133ce3858cf2874f0e9c71f4f118a720e7478850f98a6613c465850f789e20de287ac4e5024e122a872c093011a0e4c20b4c978c7e325a676c093012220924c2c6e712fb14ac37f48858c762022405c64720490f1e34f86a90ba505de317862912fa42444c2402d8bbe0f1c0bb401d8bbe242487a8885003a1b0c06380bb011a0244676832f05d6439436f401d910a1b0c06480c701260074048802d0bbe0bcc676832f060a1b7c10f86f910160d52442c33b110943d62ef901f866e407a877c32b06b934c606d8d30a1db14ac28d50eb8fa23bba442c6bf0192031c0498091005a177c36f86f90e0a202c44250e58df20a4a649c643192543863258946a1b71a7c18250d38c8616f266ac64119a9117e29c839d08be327a867c5e70d6e35f2860d0c1139614944e250c18a4e14a45aa50bd806211c485cca312036145285acb9b0a4e275a6becd7d1e4d42be2f39070a14f192c2f086b50dd61b347118291108942764ff85251435426684c85230a42271284cc9c90a522d4a6c1cd8316d6149c4e44d838a46147c4e54bb19b06149c2918bb0a12f0e4420f509387f2154c28a50918122024c3f94c498b32084c64f4a0f941e285c2918c4898db18a4636508d8682149c38a488d8c5e22322bfc4e70aa215fa845d0ab0ff52fb68798674979f070c5e7474b81ce1d2a401cbed10062f42843c04b02c13d960238f64a10b18ec2cd861e99df0cbc677429185760a42841c2070eb5082e518820b0a294206037824ea0fb0b9432282190e3141ae32285be9d6b14e41ce849281bf037c01a41c1837a06d40e08eb48ed3118c364906a87e3150c4b0438386ce0fc43b48382a0f72c1c1b580b0a0e332b426c8d7ca0df358429984e120bb016c24947f5a19a11543fa4e518d72353a715c59b1c55064682e81911ca141a607f81030a2d418e32d895aa0bb06547284eef837203ac3a64813856e09a2381c54310ba1ffc40987029d0714e424d4e7d8d6614a438a4e3f9c7e39f40c68e829ca339440c58e448323064477750518bd63192123c24700f1412e01e8072a08703ec09a50418d96181a81dc36908560eb2811c03900e52ad6318862f1569406e0e5817e9c8702240438e428e7f1cfc3a050178c7633323e7c7070b110ad607587ce83ef07dc15a8234a01f05bc806c2f3065601641834155877e05527b1c6371ec5402e08a8dde9fef10045184fe78ca2151c3814fd9824e0c32664c54119913f5e211844c9fab3a2401a8117060d33b61978cec84e71154266827299370bcc64d4497824e13d424b4fc18256331a7dcc4030a293e1e195906c929f08644a74f85865620ea148c58d0ea61d5414885aa86bf192c1af82bb1b210c5e16e83169f071b9c82e4f8180ba340a64dc32d19352186430866f0e0525c6266897119193dae0d281808fb710c43ed4f69884a128c3ed4f6788560da41d547478ae206ec3a34f6586ca0ee423e83809ec7165430f431580da151418a8f7a88c303dc23084ae9ebf0fa421a4f5d802624a218fc06d00d60c7a699c53b024234ca7acc45509593b3e3248018862b01ac18a8ece9e8f004c2a289289aff149426b8d7e9e8712842518fe69e770bbc34b48d991b21b32148cc0b0406094414846878c821c3416e868692e320fc3f690cc90b31afc42c85d8928f17bc16386311b21005e24e8017128e13244b84ef19a5a09a20cec33f0339009e02080269d3714c474d4e2b8c6a3bc242dc0ab10b5377e3158e2a981718ac6ef4a0b9416302a421c647108510e630d84389e4f18ac83d4c9f8c86327a36ec6390db91b5e06e86d69e0714ac7814c4d8c8a3132670c52d19c11c76361900a8833018c38e400f80c6003a20bc4190dfa105a448c1b7179d1d2e1e5803f00e500163a583c3208a1e2c00a8005112134960438d249e47013c8344d298d6234a278cc6b10e293c5e0eb85270af1034e06880d30cd13c4e30f84a50bb93c46046809308390c4e04780930a35037e17d8312800f037c00345d18ba21ab26c3c457090d302636385d888df11bc6044c4d8b32084c2df4c319b0e30c46264dbf8d9236fa456c21d11593c3e1798d0492571e9400984d712553c1e32f8e330d1538d671a84cd09b22e2a781c55119d53bee04081609de70e3c23384989de3196c30f4d038126340a158c53d05623afe08f81b09d770d1453e4ea18176031c1714e9b823605ec0d74e998d3a1762740c46b210132d665a90309c670abc159861e9c3b01742de4ddd8586093a6e5c0d1213135be38691209a070dac01a4c87866e367a637cc6f168e13645aa4c6f89ae3a6a5e7c0f702690ac6158870d0c7a14f437f8b0d8d4a370a583d02b016111be5e784db08dd198e33183131b950ac61588d728e9f04443a787e0925f02fc70e4875894e3492413c6af1add198e17990808cc30ff420a446f96022c1c26b8b0c856318f463785f505621c2c10c8ebe85630e74205882704d6164c2fa863d18de015c1bb808d071a085474c87f308de1dfc15880cb019e42743d2892f002624a42b3869d0c5a3a8449584551c72377466142b18562012c0468057104e09ac205838d0a7a) (q (ReplayFast.packedGroup 6 0x6ec0e28eb690e344e4040483786822a523eac42910e11d4606880bf106e372a1eac0f700820f52088c1110ea21f52687cd0f0351473e42b90bd019614bc8448e88a39b0e1433041bda08e06f2687cd0f03911bf637e86f90b11086e3228603043631341c4502b839610dc83a80312055175634f86a90ba900a620d80290829080612f8200a397100489d51c989ea3a0a8e3c4f519c5471631786f4a31f463c41f4be58cb6325a4f6c9ed0a462f928e1c4d70d31182e2fc8718885f0a9c305842e8137038404d45bd93ba135c4eb421b843616f273cc25d0a0536ee31583309b4f27042918b348b8b199c4ad421b9912086c2e2414d9b4e05340ab8dba9b4f39e40a88da699e3118c678409b8846026a8c7c7ed0d3145de33b866f1e7142d685a85290a4a2772436c86d177544b65e1862b178933ae30e86ac85530aa41528f6c897f11ac675885f097d42f60848184895b11742a584ac8233046409280349b5b18c46d6476389961d8a854c6c5231d424e075912c848b03ac1224ce58d763392844c3fd2179091e07282469d331a9c74c4e2f89e238ba003c1bf000d41be21590a8900f109440350678c8e3e0a831c6c522ed410e14490669c1314e470450238a56424a80bc6e5202d1da606d902289cb13943b447db893e1f6a641c52d1905207e31b881e9e4718d48314e43810a390a783c46320dd07260e49088945f18ac5174e8180d23c8a44ec6b311392076315881c895310ec2544d138a4a344a330c52f0cc136263738e809a7b18d478347398a6a1ce243dc52f10f5214e2908d3c85f30be46c4409d813a214a5eccbd90a8a2f92248c511092106f60de9042a2870a2c8a151498a6a45242c44c79856e186c63c43cf8d3a0f3a8e0c5350c860e4c20a51b38e1246ca829c3db02e50e3e093838e996313d46584a558a0a0fa452a48138c7a180c34746d1a0a60b62257c1f11025118638c82b90885096e22a86b709ae14943688d7f107e20f43f682e11e2243342578461008e06dc08880eb0ea2096a7a0c6711e8102d605a87848ec714943b151bf8c921a02830c2ef1071323e3598c8e9bcf13cc8304d119a221b3a6a6c4571a9a141c0878de68e6718c4198c6af06611bd619f86f48cb31ccc32c45858e1614d42c251bd873a35ca5f9c5ff17e51f1e37384651a5e1f1a711c6291c452ac63158633156146ee1968fd5024641b28dcc6b10d662f42134c59b0b3e09a28dbc393197546d6197883aa3670ce48d8c3050d3e1b823b2c76510021c5c40681970af1198e1798662a35f047c0b451298c6e44a28d5c203225546a62358c94a34f080c41d51a5a0da2b6e56d883a8e7f1094226404380860e0439f8098a347134416c519f8e1a336a8cec4550d6e2362002c425000946660db81daa32f0e4c2e0508b93320cf44e04aad86820cfc556492386822a8a26ec4310ae2127c1d5908b09b9040e08189228aaf155c2c050d98e160cdc86c4e0d85e63c3c7065195991208648ac4cd381fe0602121c2190dfa090c669830aa32711cc2389026a3231c2c66d4b079d122c1c356518f89da130257dd0c715f546362b1840b0529250e31c8942a31700cc1308267056e025a8c4c4d718f5461e2d1914ca2bf00bc00f821e99b71b9466d4d4f8e1a190416e868e8cbf17bc6a7915f0495197632f865ca30b3a241855183873e027a8c0c6390cb6325c8bfc6fb083d40368068f84a2fb050c2758da1046245d48b9846d098145d6196883aa2e70cb48ba9172a2ef16742e9517580b2013c0b25173806a045c8274da185e636828b6c2f30b26198c6d2516b8a6616228b4c33f139144de29489ea9bb330bc6254ca98d8e0c8a248c1cb1bb101b60369136871f13946544243871e0e8c2488242a2c70bdc08d8cbc9d070e4474151598c8a170a8abc6491ec5454e30384b48d0f17f4343515186ee05ca71ece3d06c1453e19e8d28a29b1004412514b842e04b4185509da13a14a42938c1aa2931be420a4db38d6636ca72cc6471cb1451621381c70f11450e07890f10a7a452464582e69ed703fc7b551418df606c2416c0eb105944f61fd913b8c72256a89cc0c1046944de0f78d06a26b134426b8b9680ef00fc1e58076a2630f0c03b512d884a06dc1df84a3225a004411f512d877e06dc251800e8f7f10941db87bea25316542e1510f8372443a691c1bb1a4521d62188874a24f15ac2b345d18b9e1742891c7350e861eba865c1bb2195448621482ad21c5447e211844aa23b038c039400f801e0eaa83fd0ff21ba41fa403c3b7100d44663a1844aa22f413c22151158386442a889c36907593f5e33b8fd6819b0d9c066510f86a6077a438c67110e1432e21390caa21b06e414f8788a217022415290e29a0f0c9c6835109838642fa6b6c0ed0cee11420c8c1911ad9441e59c9105868a2bba75dcebb15212efe723910522060d145df51059662378626b8b3694ab14f420a4139836e128c09c4245884a15dc1df84508483294426b8a54847f3424007823b802a0eaa11cc23b1ec23df411c8e14847708fc120823b1bc108fe7ab82451bd508f611f823ca2070d1457651018aca356c06b499d867e270a39bc19b204105c619e833f133902e607d8737017205c287dc6350cb61a12464c3c107862322028c051010123de27d84ef0abd225601080330749007644a88f7003a) (ReplayFast.packedGroup 6 0x3f8c7f980e9010e21d205bc3dd0bbe0ed40978ea308320b5a03fc0b7003604bc03f884f02c510660318421094e3c6c7f984191f65108678a8fe31f56106604387d485af2d9c57d86711c8e458474240b783de02da00dc0b100360b5c1ef440980ce10cc86f43b1811a024c20b42d783de006c0ac815d016d0a4e363817e82a3052c827401b8b9a054400d817f865a0bcc191414d8126070c8dd401b82a2013c2fc816f03de172c2e385ff00fe1cbc2e6884f016201a48b28235018e034406a829906060fd40a68157022e047c18084c305aa05fc1b1801b04e2102416b42718dce0ec200dc3b50a7e161c5df801b0ae63aca0a6c069009e07bc05885f9046a031c1fa815101a205bc2e385ff00fe1734427806f052614fc20c8271060e161c8298275177e33440a68eb30d5a062c14784211d4d09c603f884f05fa058a00dc01b04e110668b282d484e31c04765401b81da09c476e8ee71d52006c76a429380d2013c0f780b1046a031c14983f58c9e125a149c069009e07bc0a88235018e0c0c06a80d107ea0a4c204c5690b0d0a4e1fa81ef046a0354063804f0b8e1734034852b05260a3c8448b0684e303b421482710fc643741d68ecc87eb01a402781ef02a208d4063830301aa03448b285cb0b8e17fc03f872f0b9a213c16b86e702c60bf41d8c6ad051f11cc1474303a15211b448542d78ac23b8c76386211dd10a4e0f78235018e013c0a885c700fe173442780690a621b9c0b181ab05fa05ec356828f88e200d20a8c1ef009e17e40b785cb0bfe01fc397884f0bbe02c4034814b02a2413c18381f722ca08d409f86ab1d12421416a80d1092e0a4c829828f0406215c330827505ae3ffc8838b831ba614a42918c1085733ffc50582b918b6374c62b42d786060b5c3388f0103163a3216bc8811d2d0ae615c82d70aee0c0e7a08f2c85af3f3c3388fa285733ffc72386af057220fc42287150f2644b41258e4b09ae298a15cc6d30d9e135c35c8b16852703446878d690526215c37c858904ea2efc1d341c386e23c3a085c03102162c1a0e0c647206d04e609781b70382071477a410d899a135c53340b180d20f6c058801d021a04e41ec81ef070a45ca086c3db0162007402781ef00d208d415c810d1f0207ac44181c2821b0f6c0fb804f072605bc0f782350572459409c810d0161070e1ed81ef046a0ae41c981f7009e05bc09c91650162013c16a826b07b61a241ec8069200a359414c80d501a20074086803506c60e1c0e142d5866e0d6a0e1c60d076a293c20482a30ad610640bf818903860b5475683b11e5d0b5607584510fc61f9486e871f075a0ad40db8ec4838718340768d6d0fce1ea416a82d7220d043602783db078e1a2414c8069200a00741ec8031022e3f540869065066e293c18186470526102c0688117175e0a641da860d1cb2426c280844901da11343f08ca106a60fd40e1865887eb3ae47588eaf07ea3aaa32cc06312024552224c0d11cb2426c280860d1aca0a6406a83b508120a8c2b584490fc232845e48bcf01d606e432c4bcf9e723cbc79883f51e512f2603180671d892ebe6998cc7213519661da9155068a2332306c4250852108c7ee440988123d4c7a68f331e8a3acc214808b222603b4033910888132ebc21484091dbe3b5c045911300ce43aa204c42901d6018c0db84091f563f6c7ca8d2b0c1a1962204c063179210247cc4bc9836e018c07580892216432c77790dd0e86444c22891271fd52ebe0758ee71f3a3f8c7f781b900c6022421290bf2225293e8bb86770cde3edc33b866f1d961d7e8498fb082730f6c0f7814b027110662c390ed0ad10ec62518b6686072f0c5278bc885af17a4723413982a202de8368307046a0ae41e340b181620ec4058904f060602dc1da80b102720b5c20c83c7060d188633882a2883307bc11a8299084a019c0a88eb71dc2102604590eb222502de02780b703ee0e4c0b7840b08120a4a1d8c2b9222d0c0e05b916485af3b6c0a88fc284e310a43388450827302c41ec83b5027202dc0fb91651e92018c21282d71ea2128c1d890dd179e3a2c1388e8e85af10943af90c30fa20b5c25183b085af018c7da8f9b04e303b488a4139876a0f6405b80eb036e018c0f781f722ca08d414c82b9175e04e47f08f9b1fea109404483530ce2448416b90dd04e23bac2058e70827303ac0db80630aee424c7cb8fe901120d4c21490a104b102de82780b1822e07bc0348f81016201a40f78f811d9232a405b8083011e055c1818ec3061e341c1ec80eb08323f0a05bc091011e0c0c761830f1a0e0f641da80b71dca3bac3e690450272188478e4eeb8762444c2518fec9dcb0a947cb4419836e1094849841901f63c72764c6c71d852ebe5d78fae8607052c1818ed09d87341c1ec83b503de080c110806f00d207dc8b282350296401414c82b902ae0d6c5f990a920063bac76d8ee51d923b0c21480eb0ce2019c0dc808922f1400e7e18689175e197c2518fcc975f424c7da465f86a6292c5d78bad1b2e197a683c1571e7d32a61808d068c23052c654426d8d9e20fc8478d1104da1842151d00318be31142648c2684af315c2a28c3c83d307a415182568c3f18ec2d1825f0c3d3a8e0e181bf03723a8a89cc6af227d3f5e07683c91fad1236048848c9a47108c0758d23194d3b962bb8ee49b97)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfcc0e48e3c93cf2d3c505912f107e2d244f38a559af231ba4f3c8010fda1bbc3768b41169a2d1466284570d320ddc087853d0f4a2a4c6f88b4b0dca18e46348b470a8629523d2c53d0f491d7e3af8a5913cd296e580852116091f563ea8ab517e90fd61fa89e694b314a42918bcc949f199433380d694173a9459749e98a6e252c0d5804b039205824eacd2d04cd2676293913892930cb44a44749902a1d24605494d824e25324abc12706112526093906c9263270c2938b46925726c42918b0489331264310846908ce085c108803492532674597490b9fb20c1c10b82110d5638244404451965e0cf454942fd85fa1142308c611169d0fd64f884cd13d1004e00983f4891b004c246465980261962138c01304e10a3e009828e81bf004c06f414d80260532181c0130605046600981188437004c10d48ed802646ea121c0130485238e009917c91bf004c8b648db8026461246ac0132325233e00991948207004c08141eb802607aa464c0131c1d23160098b06917b004c706465d80261972456c0131db122660098c889107004c880488180263f5243ac0131d2521ce0098d0290e3004c45646638026198a427c0131d110bee00982fa9067004c649438980260e22261c0130985203e009902681af004c06b4035802600d2327c0130c9d1f9e8a88f2682e305c44ea834115491f56319862f156d1ee608f8cfe8f5b34a454947a998de2d3a3d2c0ab10b606bc1f48bf88ecb166c789475f8a4244da342c5410d0a1a6440787eb031e354a342c1930eca368a308ca59169115a632380ab05290a46393862f052219e222cc521110d10f60178dd685d338cc07882e8863f004c1478fb9006909560098254862b14bc3dc42d984a2455a146c127198d07ee01f80e321cd059631f9036819f0e2c0fd40cb802604a4748406b8e161a12034c2311c49004e30880130672004c3d4875f09fa184482d801311323d1c476405f88aa323a00bc6430365004e06589310026033c06587a50faa0b62009c0cf01961844035806911da004c24e801709fe468c3d2883f0a4a11543f68483021e0cdc0b2401381963d7406780cb0c22004c14688ed1256184419b9001107e1fb435c87a50a4a004c439806b00be10f4241845308b61164693853f1afe006421480eb06960d348908d0921ba0eac766428d863e2312067c4490c21032e308831f01961d7c27684c70c220cdc14687ad11da237c45e88e3200220fc3f68583021e184419b90d481971d7c2768611066e1eb42b488cf11da033c065856706291d7e30883370ebd1886310830a83c304ac63f86ab0f61077631f8c8a815f078405781dc8f5b1eb43eac3370c211eb627c875e8f5313ec3afc06b00d2059a397c52d197d188635584988c23188419686108da3134436847298d7244e2391c0ab0c8e0a5a2b4c4fd09da255a27ac5290ad10a3627a81270519197e2908d4c8c4342c4308c8d5068a22f216cd0d5021e004c035806902ce047c26384eb0f5a24a429482d90e523c42306c52912e1173631587228ad313348664561824e20c21e3c6a90d3e1a9435585d91ba20f1a29dc6070bb10a36034828c88a301744284449a0be1aac0938449013d0d661ac88c91c5111260938cb700ba0cdc836813f20be1a7c17b86a50d56112429d80350026114229dc12720be1aac7044451806a3a0403588db09ea0592224c2f520bd110e29d849a884316640f785be88332ae456284cd15790b6e66b8dde858b013404042b989d6160211fc66f0cee3eda11acadd18c625246334007831a001a0e2c4ff02731dfc7e640b19cce065479f407f80fe389c16d8bf50be629da03fc07f17fa414453d407f858a0b6c2f28a5a803711bc1a28b8c802307bc027801110e2006c149406f9fbe0f047f8401b809e00440f7815110e1004600d812f00220a6414984428023006c09784510ac201fc058853f0b0e006c09785df02ae11241da804f03de080c110806f00d22fcc2e685f90bfa171c2e5816f210a049c08f83010526459411a80c704e20d6c00882b91f8a19c47cf4011884e07142538139001f08fc008800e827303b40758f2c821702140458e48816302c4210856100fe055c00d812f009e07bc03485cb046a031c06880d50b9a171c181830104e215a47e940b18ac201fc0ab84490036013c03485cd0b8e0c04058810b0c224592085c301025e0ed40f78419046a031c06880d5060609c42b4810b0c4204e43064659811e40441388cd2816307bc2b085f9016201a48b881f72086053420b460d80c61f5430646218112021c77f460d9f5a3ecc8498f348bff15cc6914561816211241ef4497925e1602224c15900fd02de35886b3184101fe03f80b7089111ce19f827488a30a4c0fb4449816205741ef410b84e2042a219c5330935108600d8419825e0a4a1fac64f09310b5e1b28408816f413c05b40df9b7e037a05bc07f03de013c17e85cb0b8e17f42ff85cd0bbe006c09780b104060884037806922ca08d441982d5018e035414c830307ea09c42b48587021602dc16b84191e8603b4210865f1e95108684984251a4a3bda20cc75f1e710b5e151867105ae128c2508fac8217042c83940b78b96173403f883303de08d406a8069009e006c09780c706060bf42e382710ad20a648b282d50bfa17fc1ee8203044202dc7a98f1f1f6e) (ReplayFast.packedGroup 6 0x17865e885e118b617a45468a4298b717845468b7e8bc317bc2f08a3e987b28541a08ad2983327341a08a9c8f63273419f8b388f2f2ea47888b9c8e332ebc3cb8da883c304ac0f087b1043a1c624c0c98118ee25e260ac46b17e9302e4d984cd13692fe6594852713752fd627684ba97cf2f9c4fe852718312f9e292852914312f7660f84cd1879254e0b480fd02cd17560348b170bc22c520fcc6ab0d3e07e42ea45d192a6174217bc4d709a2301210dc21b04320bdc08b830a95f72bec59c4bdb977214945ce459d990a167217bc6a905ea0bdc401c389197517ce40185f313bd2f66673830697a322d418e4141828242a2094c305061a04a44274bcf8196213c1834bcd84b62cca5e0cae3067a29f2589c9af0a522be2584cb091626149c4d94a8d863a22d45e64a8b97822a2c3158a8c978318b43198b2c95632ac46748bc0979b35bc0348a270bd2441a5e4c123109d2ebe3629094972713c467143df87220f7a515c03111010e3e299838e8e33085432743c988d2203a1e0c647102100b601683c10792385a2f9c341155d0c765c985f3063a01a438c8a2b068a2c2a515c5ef00d228ac38c431d863a2ebc10e8215066e164c00e85df15b622025d7c069066e2eba5dfcb3d067a2a822f9cb930be617b45214baf8bbe0f1c1824b9b8a7e16025c9c0691ade289c2f98a0a965f0cdc4404b098a52337a583c28f02fa28c2582c4d309b2300a57dc33d153928ae1a28a2a863b01a436581930be60c7257bc15b06b92b6e1c690d2958f028c20d46738a4e19ca249c64f0925291e1bb897091c70a3c28a47f587821fd2272c59711c5043608684e48e33291c2f78b9280d301a42c9801d0bbe190c8698719071a23b253dce6f1e3606347a74397872e365253ccb5109a22d52538c0112129297e89a8ba7099a2e6a4fbca7913ed24c622484fe91db085447648e98a8a3c5a43dc87b0acd238e2cc811890070cf419f89a68067422c12083411521008e0198023043d17466c08c46863b0c7451b43e589e645aa1f1cd8b17dd01a636380690bbe29ec6a782f306563e14807832086130cac326413d817e373a036c33f138d01a6034832d05e61b1c0bf832100da00440a5830880db0cb4116813d05e600742ef83e307ca01b40a783088b9f0ddc866459f872a02a420b459d9c323052272ca5d09a2297a236c33d15350eee56d830680d30bcc034812722b501a603488e311d20bcc401859d0ba21924229832d05961b2c27f846d003a323400c8fbf107e139457d90c10fda11c42408a770776173a2cec01d0bbe30242cf859c91d31b9c2af86cb09fe11b437384e51aed238e47188030a7e192453d88e90031200e36385df096a200c2e948e385e61b1c2c0832d060e053c1914803846200742cec59d11d91eb629c85e7092a124c1c581188bcf14e4233864f02320e7c24d45cf92621eb45a4452d80a20582272c7e70be6179c4a98a7089531514563446d960a11b42f4848b97ba13345e8446d94a61334528406989ca01a218ec5e7147d090619f908a80d301a418e853f1d9e090218ec31d0d9600742458231196a11b4476448b8d96177c57b8cb48483177c831801d1b4208c44764147819606c2034c01d098e0c74120806908c60bcc2458147095214b46638d89100604740f5448b88c640c2034c31d0482131c2ef9063003a173c245811d03d601a401a45cf825a122a18ec6c7003a238a0a3c5cf1aca051c18e8d892221200e82e849484831b2c58288030bd20902582c5f30bce13645304afb96ae179c5a04af78d4e30220c2c0ff03092b7621d82b301ad2b1609391c894f729ec55ec5e90bc2290a12dc54504b52ae61c28414956f043c82747398e1e1ce255ac52b0b112a963638320917b14a42908a0c8ce71514357867290c30a3c45e467390c219cc38a4a938a8a134400c4a7b96fe17bc51f4a7785e6413c19684c3060926c657b89b11602296e19f8e7c94b30ddc10181e09387085c01a47a9969e064e5058449032513862708cf08327064c3d489c294ab1b9c2958c688f53131c3f487a89387064c4438a0b138632344238771107e20043f6870d16922d0429489e71526190486c8b471f062d144298ccb03161a624f3c3411a5123a626387e98e161fa2443c19314162b9435c8b490e1a0c5c5498a3719f62d2c29e8cda8fcf2f642a1854b17b51eb622887ac8fab02ac47446118dce1ff225fc71120490d860fb84b48327064c2248a0a86bf1c3c1b0419383262d3a18ac551097d064e1af819316922d045a686110faa2b9435e862f0dce31ec2928b47062a282a1afcb4f0c220d7c0c989290dde1bb45a48b41169a270c52a83410da62a4c41f88450c8e33141bb905516960a46325829086bf2d3c03f819316922d041af87d5898e13346378b4308b315442c0435f969a1bbc37686d3107e205c662837720aa2d2c6f887e715250c56387835f062a2d2a0c9cb4f00fe064c22c875f16922d343178330832718445058a5508b22b9435c86cd107e1fb45058b4113862d1434c810f03260cdc18390bd0c0e3c3222cc07f08b22d3a3d2c64904a2343222cc9e71416116419b8a5888b346e444386b90d9a1e945a08b4d08b22d123d2c83f10021fb45e88be70a42115c34c8025104e043c1bb87a50fa9221e8dc8b0b1612296c4434a59898e047c6cf816902c6)) (q (ReplayFast.packedGroup 6 0x7842f0824319250f265d883a3873a1cba0f0c1e10c5a22ac04fc39d09ca340c1e4809e848700cc0f0c243130608646928cbd1de60e8c427416b8bc21ae416b8ff90dfa1b3441f881702d62e2c5d48cad172d05ae03e86fd216a178435c82d71ff21b3441e82e1107e1fb40b58c930c5621b45c78877173905ae35c8ff9216a05ac366883f0fda1a9485a81e08dfb1ae416b807d0c43178409387251ff2188437e472597621cbc1bb8d1518d11bf62f08c930c56441a310c1270f621bb42c68d1519020ddc10185390c410b5e45a82d68437260c10d465f806644e216bc3b500fa1ae42f086af0d9e20fc41e885d05c22b1452f90b502d6197c38a862b10da2ea448e8b9d0c1a15146bf8f5919ca0d341a581d505ad197e03686b9158a297c85a816b0d9e20fc3f6865f0d4b2ee43cb81970a8a1b4232fd0b514be1ae40f0c6cf107e20f43578cbf19f105ae367883d107e1abc4ec89df197e275a03ec1e10a6e1ae42f086cb00fa05ac392811f120606ac0f282b119fe37a46a991390a4220c40bdc2b102f6141c32f85bb110d197e321830b0bae14b61c6884e8a0f2b6c407883288ef1b9c29b82b10c8a086465e86ff014a236c43a85d70d5615f41b58e3883cb047c29b81ab2382161c28881cb21ad05ae35c85e10a0e11dc0b58e350d9a20fc40b8193195a441a0b5c1e100fa141c08f8537035605ac35c85e11c4213e4367883f102e33fc2c386fd156214fc6d9852d175213340f2452d9e4e1d6c6ea83770a221052283c1e10a6e047c0d58d010a0e2cc4221c53709e6110c6cc852c8a0f33fc7178c2882c32a9c7058a4880fb078429b86b90bc21b2c37789030d9e20fc3f6807d0a0e1c9445a8e350562047c0d881ab1a02012c0b086a50cbe2eb455490e11495197e29b81ab0d960ac441f88010fda1bbc86683770b82221c59a854b0cbd221e321817b0cc2203a418caab149a43845db45c18c86175c2e046a58a6e458c65e80a510e21aac35282f506ee21cc86884810afa38e45d247259662141e29b812109e632c40d584431a020e8c6cc8efa80fb1ae42f086cf107e200440b81e10dde141c03e811f106238d44438cff0e4a2bea418c1e10a6e178435c86cf00fa20f442e8e210b0e14fc41884cd15a22eb2418c53f0d721784367883f107a1bbc3578cc503cb07945e1407d8bc2078437786b90d9e20fc40b88010a0e423c5ce807d1c6a34cc556407d8d721b3c41f88170eb6080c79383770b1a2e5c48185370d5e13e408f81ab1a02058403e830b0d560bbc354884f107211745cc83750a22161a283c5371bce0484279883108a606ac221816b06ee3c9c5d98b9b0a0d078659b8ce914b2178435c81e114be1b2c48c8dcf0a4a33c46368bbf05622eb25dfc6270d9611546e882b11aa524666748a590bc21ae40f086cb1b9e190c15884510156246422a8b8b08822eb2228cbbf088211426e7c6cb17120ac42208ba099d322d452ccb370bc21ae40f08a5f14b2373c5ce8ba919e211543138ce91ba302ac48c4dcf8bc21b3441f908f0c5634cc6788aa71b2a28d252cc5e114be1b3441e883f0d5e1bbc52c8afb155a331665f8b3294b31bb4366883f211e33140558647173a2ea422a891883c307846ed8ff883c307842f091070d722962443c6cb110d07861ce81e094b337bc52c8d1498531ae45538b9d19f62922501ca030a4630a26d8c603232d01c6373852b00e136a6321838d0cc136563168de29ac32c243858d609b1735f44de4d81945a296c4c44d65946635944c44d7d859e388a6bbc84f0609353e870899a9a9b25bc638888a977f2e845df8d4e926b0a5449a829697b72f6c6a6417382e621cc72c4d699336081c4c64d658a4e209a6b0d0671365354e31686291565353e2f08ab316f218b46784d4d8bc22bec89c4d338c563312696c4531b3921d64c186450b7e1aa443a4cc59bde16346be861584060ddc30a48cb998a232a43acdb110e9349e19f89ac993f0cfc19e8996974f2aa44ec8ba70c5a4232272cc9f1c7e139422f4d25a05e21c48ac86a922950466355811883271b2c0c944ad8d7612b20aac0eb02a90016071800490672b6c41941e19ace07825d7c5f9175d348e3878e2c87cb1c3c1f2424186a20902689c6e51cf50ae62ac82b89a0f14bc8444adb8b2e2b6a085c087021502de35780b69a07119c70449198a4a2462678c525231102e60df80b899bf14e484b40e981d24432416c1bb1059336e26990ce99af14bc1054155884a0552467c62b1a25090e4c1824290e3260c467485b90e204a230ac5690c2a216a668cfbd076e3f0a4fbc9f709ae13444f94837906e2712663ca9f0682273a036c06d16651c9637790710d261c92556cb31067a2a524d7c9af068229fa4eecaad13b93316554834113b132fe2c684551e76173265dcb3b067a2a7a65acaa70682275a654c6c50d521772649cc7b0e522c721c3c3870cf91a5e2318d611e0e047446444798d5e163468a84790d2d322e3738d3b08d62322644cc170a4e27ea5ffc9f30a462ffa642c52322712c4628f8527141926ce4d985290a4226da4d9cb110a4626ca634c9df0a4e2ee2631c9bb0a462c9262dc9df0a462eca5e8cb150a4a2ca2546c9970a4e2a2208cc2f50232460c42748cb972e39f44ec4399950639f44cb438787320e1c08c864f21ed21f643e85271195) (ReplayFast.packedGroup 6 0xe3c717839e869b01b41a686210bc236ea1a6c06d09161ee45e0424384860d34036809f08df2b9c2928aec887f26e42918b2284870d34377806d0bc2090c2378bd1145e01b42378ae684871784036834d048610fc5e884890a4a2a246ca8a3289132a0c6ca8a2c887f178403686d3107e0d3412186eb0dde10fc5fc8a8d1b2a359221fc1271a06205c6b3811918fe080c3ad8aee8487090c2378b0917a21ad421f446fa1ea049c8e48b1c84871474369846f107e049c121881717f221f47938377093111be369883f211e205c3758b0917a2163464086151e4d0f2616b89830432429418281230a590d3603686cb069a027c2e6806d0bc20d341e48bc1104e18b453e43c9813e1b2c16b8219021e047c08b812310e2122c1bb839308de1b4c413883f0c521fb42448da5162d0d362f383c900da178432f8dbb0699197e1e4806d0bc2209c3158621a20a2bfa2f3c3c900da178487a812723922c743698827108e18ac545877115fe2ca458f824311d226ea1e4c06d0bc22f041e48aed15ce122c3238dd10d2610fc57743c9a1ea090c1e445cd916a11ba2a7ca8f2271122e6938ae288a3327c4d743c980da349c6cb8ac50c410d3667b8b1485bf32242928529142d027e71f8127013d0ae62948274854f02440468d46852b1784198406d868a01b459d415b8122023414a4157809637aa036c34500da43d40ab815b054e354c01982de854f178435c806d21ea055c0ad8485216a00cc153415b82b601b429e811f069a13ac0d5845913d2155c8e08d5d057200c4839434d82ae1b2c0ad82f11aa601b487a86b90bc22cc41a68cf1166d0d3603690f502ae1b2c0ad82f10d7211b445a845085e322d4158415b82ae01b487a815b00662ac416fc6b90bc244e459885291381056e0ab806d0a7a047c0ad81ab08b20ae4685907322be37320adc15700da43d435c815b146a382c75d415b95622f6a0abc06d21ea127435c85e10f72055c4c1821905ae043c0918117113221c41bb838d109e0c141c9815b05be155c3f4856b0a6a1b3c3628c8b107e23143f6845305e2367424384d90ebd0bc667c834c85bf1ae436590b5171a1b3441f87ed05be2cc216bc2190c8e0c2c16b86a921650b7e0878123022e0f2424442d78432260c18588db0d52210a0e0c52905bd061e42b8bd882af01b40ab85e1090a441c35c86cf108a1e4c41f908f102e43d432382d70a6a09ac357858d038242bc68a875b03260ddc1bf837b0406105415c83e9124209440c382bb091620e4178889703cd122e10180a9011a191c22b85cd1e0647343d088da82af1784036864721ea055c24587b921ea42d42f38bc30c52153a2f3c6b90d961b3c42287b921ea42d4323871120ce173422b83e709ae0a445de45cd85222eda245c5e105af1ae436782d71089055e03687b902ad0f9e35786cd07ce20fa0abd0f5216a1ae42f086af0d9e20fc24581571671153e35c86cf107e1abc3d8871482af1ae4367883f0d5e345485783771bc243d485a862b0e2a055c1f3845716690f9e2c690610b99055e40b875b0406423c323852f20ce34ec683892909da107c20a80a907d2236c4278921060a09440ab81870d060f9a245d0f5173a18ac67c8714887f454468a434d8d721b3c41e885d13ae244c4888ba1171218a43258dab087e44e4688834d0696148c076854e838334541bb81c085af0b5c5ce448589d61fa223fc5f90e311166275845888f743f4158446d88da2cda0f2c11f129606ac68081e5210d11de315847a888703ac22540a58562458c65e80a508ee226434f82f51a1603440698cfc87eb0a2420b42a7a27218b475d41e798ee377c49082a703cd0e7e29981271c62110a036c34500d90de662385231429090e0938cfe82d72d042698b5082cb1b2c4f984d307e9058660384d317a901f6582848a80db1ae403e816b02c2059412185e10d9e20fc0368d5306f20e7c0198e7c873f2e8455390e114910de64f18d4f13190b7e29089da80db22d471a86b90432191416f85930b860ddc59885290c1a2eb40368c6c85bf191410c89831c6a1ae4367883f0fda27644eb84550b26170c421838d06ee121446d424389e614cc0938ca4843738fc62485e71d69059635c816502d605840b88e350bc21b3441f807d1ae60ddc5988b330fda13d44e041718c7a1c2c27c860304361a6c66782e30b0e2ad4497416582c218f40b584f3024e0de43518cf282c3441c2c6862b02e201f435c85e10d9e345480e883f02ca0584465824308fe197a121c7ed1e2214a46b441658d72178436788451a2a05c40b586cb0486191c0b28193215e0b5e1488ba082cb0ddc0b287fd00960b7c1db87a8848705ac0f085870a7e37f459e41e189f21fa20b8c16b00fa13cc0938533092a126c2b086b906ee119c09385e11a2a247c62d839f0bce05c455885f3227105c610888da82d70b5c7fc807d0d72178435786cd107e211c0b581e1216a090c5d38171227218b46a9899b154e173e30683771ae505c665a89dd0ec605c2121c07d0d720b5c7fc816b03c242d4121806d1da631b45d643c986ee21c2121c16b043201f435c82d70bc23fe40f090b50d96090c1e48c6d13c62e8430683770b810f2610c90b51ff21b3441f87ed079232f43548cf90b9e45621e4d0b51ff21b3441f87ed021e3c4467c42439da605aa0f0c1270792))) (q (q (ReplayFast.packedGroup 6 0x1be224806e84cb196c1b08e2a846b07dc2e58f62838b0d7c6f5414d8abe0b4a037c14d00de1c34069c3370aad01be0a680d3066e07142a78485066e012c1a88d3f009e0fcc00887d70df61c3c05d813d09fe1dfc11a807f042a2204018831f05a601bc23c85ed186108d67f88c011ce23ed47c48f510376109c042829d00ca08d20e2c14d090a034c3038637038a175c2968854838b034c848814d090a0cdc69f804f0fae08542dd86fb0e1e220409e84ff0efe00c418f82d31f7e0edc7dd414d9ade0534069833706e209941e8807f1a260712132c14d04ca0dc60a68cb7073e46ca1afc3c31ee90b4e3f38fca84870adc130414d866e17340a6901f01a6254c121835f0efe0b4c03f85ac848717344a9814d203e034c12182d3a122141a121c16900b2254c12184eb02de087c2d18c088487347402c83010dca22141b8824305a61ea22e6c14d203e034c68984fe88b300b43d4414d85aa0cdc06986e51a3a116466c86070fe6085410c814d09d50dc62cd863b110a130c1b8856286730ce486d90128b53016c1d245579a7e153a069cd6f01a512662dd84f4846b037484f40d3846a0cdc069835f07e603cc11fc2c50619034e11a848501a611dc27f8557066e153c24283f30fae126406080c318ce19a411f4557866e08d42a78235090a181c02583371a7e16e42dd917e890b0cdc242438f9c6e310c61284cb17f508d61c78d79046a3e14895831b878e09961328606846b034c11a845905a62d2a11ac459071e08d419b8607063613aa1c7c0d306a21b2c1c74235866e116406990c91af2101430382350389116666c845889eb381c1d24499866e178436583f306be0712069c0d3066e153c069813987e60b52069c0d302720cdc2f086cb1af2071209cc13901a61b2c8208265866e13d209cc0d30b52155c24c85e104ca005c19b81388933155c2d48219066e13ac6bc849889d713ac1ad44998b52034c365855706370b543bf831b0b7612622d6c3371f9916a66bc83370aae034c82081398bc21b2c09c455781a61b2c22c4285850a314a2a7c30d009a0204296c0f305a913d618282f5061a20ec09185c1071a04fc44044eb8ea20eca24cd0f1042a053420b44858e1234fc24242db85b61d6a244ce01076e380a1acc0e303bd00b60168358890b46cc0ac830c847f08fc7fa86711f6911e6617847888bf1aa41ba40d39af2034a220c5290a42284a202c3370791034e19b8cd90efe13fc22f840517c62fc432585451f9e3f2c069843b0acd101622f8629213a1dfc2208a1b183630e422a864b103a31641e48ad714ea0d042f882c71cfa1012220c44108bf13fc3bf8d55213a2ff462f8a21188a309c2a286bb0ec61214632845f07921c5c1a08ae0890b1154467837d0fe911e661b854b1bb111468748fe512cd0e3e1c78451170a0cdc5f9445188a20e3a23bc47717be2f4c2648bee88ef11dc43384cb186911de3cd8c1688a333646bc8bfb08a2319a22fc3c915bd11666bc84fe88a3110462e439f8e122bda1ccc6b30dee1d4c1be85a90d2a330a1c7cbc7071e0cec5f9438f871e1c1c19d84fb21890e3e5c88bc508822eea02acc110a4627f2009c45f1c7e0e7429c86431de6107c02a8013189202b40618d5d20ad0c5618a8b9c869b14cc6574315899a2ea217fc9d70a462e62177c817211e3c9c6db8dde857322f4606852313f10ac6601852914090abe4c9852314d9090e68281eb115905ee3918569055e3bc20b8c6b709a231ea052c2030b5901b6052806d15e102960368243069a029427581710a3a05ec18a89b282e301b40b88243014a0d3417785e102f60ae4158845109110ac6275898305ae0f24087811702460bfc24588710aae0cc41bb907b0c52232458b82b11a590ae612182ef0c8605ec03681710bc20e4c35a9037057211442a742b985ae02a408b887085632c5c26c8b0a82f7090c05284eb023e11644f488b505dd05c605284850485029605282ef069a01b41c785e102e205ec45a8b13073e2c5c5418477073105ee58986eb05ae045c09186b510e21b3c1c9883f136236040bd852909b2362a0bdcb1708ee35f2052c171071e1474177824300da1784365811f03ca06c40d58903098e13e405282b10a4237a40bd8a87164e371471142b18bc20e3c28e82ef0486079426384f9023e06c40d586cb120602940b8834d00da2be458b8399150505c61c7834d05de090c03686cb02e20ac415c8ae688ef2c3c2698b00871f11dc1a682ef048601b42f0847908a20e3c244ca8f06610e3e2f0806d04860bbc1a6847708f205c4573838f0c5a265c2e78a84871f1144244838f16051226228889c88f311e416b86b5022e048c24586cf10e244e441f83770c521fb44de8b1709ea2c8223cc70b0a6a0b5c70f83c888ef0bbc121806d0bc21b2c29b811f03ca06ac0d88903098e13e415880a5151e2f04413439f8a52302c6c5898887330b24711438f89b2209a1a6c09f05df01b4121834d071e0bbc1cc8b150a5226ea1ccc06d04860d341c782ef16261bac37785e10d6a1b3c41f839f073233ec6c0439f8d9e211437786471ac20e7c2948477214e26f21cfc291162d0bbe883834d048601b41c785e10b1a047c37586b50d9e407441e820306160bbc23c8ae6871f14742798561071e049c24d8377073e318c8e4892b19b62c6c29189b4873f) (ReplayFast.packedGroup 6 0x42140fb896d138d096e68989ca841744bc41f8817080214bc6ad8d0704a2213c12d86a70b16082c8a385aa84b74534352825f051d094605483950db9010e366804f1a26029431c912f107a217441f880106a21d8c021834104a2166c54c84490ded09466898a9a80870ed43768639225e20f442e883f1002205c4e5859b00860f8c37b869508ba138c2d5898f040e2682021c59b225e21143c9883f0f1a205c35a8a11134626444a38e3b058e081c324901d04923434223858f044209444b6827f1402096c02147638d9a344c05286ed225e20fc40b876306822a6c3a886a5128611ac3248a93152d1d8e6898401225e20fc40b87630ea21a944a1846b0c922a4c50489a1128e263a3b1c9a5132628644a3864922751d462c586a9235616aa37bc3e308ae20da1f1c3f107c640b2052cd13009e02943a88d82887f10fc29386f68ea34304200863908ca138c1c88c831fee072c43d40a58d9a344c198862f014a2de43a4d12f107e20043f684490e5f1ad45b889d116b61c662a187188e4b0cc43178af28e3335fc6d1818b23850296198862f16f20cc4317912f107e205c05286a5128611ac3248a9316cd029620086a70b161aa466b905506160ddc05242af855e149c6c247098e12147c2918a188e13312c2938a108dfb1bf428f852313491bf6565852713451bde28f89b68d9b1c345f2804e8d73470c429818b19951a964a18c950c9239da343c65b0d0d18d61be8634869b13c41a646a380d20cc234fd18f0da51a6e2cd88ac8d2707dc84240c5803e03122bfc6370b891256385857e83bb1b9c0ee44678bfa1252037c5a100dd033e23380ce8cb31aac32c46738d7619ca136c62d04d907ee03081fa8d070f6c53840c5818a2c1a2e4c1271215170604791ce82bb32441f84139827244e2016c02d02ba33422dcc08f012614622bfc52b0afd05ae0b584cd1ca513963738d4b08ca22b2244c2cf0911120643988e2828b051419143e38c923d7a1e8c93b07c50ca6118832886032dac0128b54846b29442698a5c84030c044c182010d5245641c685b8840312041e88305046a0c04182820122510f466d8804e846b0cb40364201871a0cb41e885950616260c11a82010c41120618089830902456435485970b3212c6310830a89030c04202830122ea01b41e88595046a260c36584810b821b9408b805b20d6260c100862110e60c9c2e484b089030b5c180c3010596047c6cf8337027e06c40364301a2ea0c021c9c70b13090c063218301009e0e4c19b90a2860301b4894839306ee13942f0868315ce0c0426c8ae4860344bc573883d10ba20fc3f6802500da0c0424084530eba2baa341c4e500da44a41bb83930bc20bf434184d914151a0e17e912f107a217441f87ed004a01b4180834509022cd4229875c8c6b1364012406b8c6a196c2fe806a8cd3097c8c6465f817e366a0f4c78703d1188608b81230069185631885e7858e09fa2f1c7490eb5170645a85b9071a17022eecb7b16ba13245b445d7948a2e1c2f28b80874730fc61040138746004a2e7ca57182d153e10a854e821b043453a8a6b099229922a7c899100512261648a2283bb14bc0ee437996220de21ccc5e307310c6e18d8b3e888311042a7431f863e12222e6c7670c5620120d8c30b0a7a040c05381b08b73190c354884f0742170a15dc2bb18d516be01080ac886b1ac42d7431b867e274a12ac101006900f601e9130825b095418d8034823b04740968035064e10d20b0c161099a13645f041398d2204e202ac0550a521484508453b8a7614a42918aba8b5b14147fd84571805168e2d1862f0c662a822d1ca9d0c622dfa2abca79099a135c5b0454f98ae18c4569453b933e14844d14525966e1494598452d8a5a18c43198bc28a5b2acc3178aae89ef10a42a3801889d7440c59b44958cb6166c5fb44938c7e337a242c5311a15117e1bb827505fa0c343068e4688b309d42918aeb068a369a1b8c37115451106319862f15a910d6096849287e714842948a00876737fc1d9439f8b36171468d8562870f0a3c28b4371867a2cfa1aec6ab08bd0c6e8c5806e861b431c599430184ea14a417e42ff8882304c29189fe8383070417f42fd96620d1457342438c722094121843485a713dc24a86fb0dc10a5e32783868207213c8c5810282731ac44c341038d5201bc42740d39a0e14bc6ad803480df0ffc412404f866e01bc027804b01a6047c8a0404f80de013c09c806f01a61be4851852d00a1013e037804f01a61be4169804b061a0a5c0269032809f01bc83c8103009e34fc22486f90df613d420f41038a9e01be03782cb020501be0818b0d00de1ee408141298252084410b8bce80df0cdc1ad813f02060cdc17e885b0062141c081833705fa01bc180830d060e45942dc8ca902be0acc8a18d0e8603047c08142fd9ade040c6e1831b06020bf434f833706ba3364303435da026116218dcc8702070cdc116806f20b6040c64d806e83eb248c4e94103827e0cdc41a806f0d8a0cdc18d835d060e0164081821503ea07bc29d435d866e0c6c1ad83c70c0e16ec32190f1083e1bec1ae431b86360c12081c3010206045c46443618d8a07ac2ee435f997a0864354906a863f0f2c1e18fa8853b00c41d2406f80de047c19b829d061a0b4e1f9835a853b336414e8d7912610a760378337235d)) (q (ReplayFast.packedGroup 6 0xbee8368059042a0bec33144738bee1b7a22fd1771eaa19c479b445d96ae12cc5e5848288b7086441d43cf879e41b222cc4370ac9111e054893485f7165c0a2415f9036057a0a2c6c905f6051401a443f8c8a166410985c282e305c43368d8e883b14bc20090b887f716544a143f58c6234d46e043e7871a0e8417d43cf8d861c14370814f02fd0cce19983c189fa013a1ccd1a51b410e2e31c80c307f600a21bac3ff06e90dee35d8d6286c318bc1cc434b8a721052189cc95128645347fb813d03961232181c18b22cd0bde293851f09a228020a1c14321520c0c11883ce846b08d426684d914a50b7e5278d0c852f191c03783ff051240f2136c6e50d3509861c2824180de0ffc1fa42058dce21820d8c6e50c76070c4ad41938dca070c7914173823605ca0a3c7950641040e32582ee814f14e4037838b07fe0a2420e40a18a6a0c4c81180d6805b0084050802d0a7a079c03686e51cb2024c1ff80a70cfe187c0658cfe814f39641ff8093015614f43918211028d02860f3806d005a18e4010853d0b4a212c08f81b10142083471540a18a7a029c434402d80421ee401081e700da081401685b70b0237b4050853d0b4a047c08181ab1b9a072c8af9072805b081427c8e270b4a1b2c303819303ce01b427985b7004200b46f6810309ea3732050c6390802154c2aa903d0142171406b420583ce01b431c86e500421b2c25f41f987fe00d20d6c0ab0c7214f42b4872319fe06b412e825f01fe0bac6b8886f083d07de17b85ce83cf00842d2811882630ffc1c285a11b8d046608f83371b3e37b467f88508087222472c402180422af4021806d0b36008436586390dca44bc41f883d1002217409881190e22098437f83c10a3a07e40f3847319f22cdc59a845707c5079e897883f10021fb410241198086079c245834502310506349896c8233010c0f3848b00423ffc37786ed04c204c42b5912f107a2174036863910121b9436585a5166a234c46b824105fa07dc32481410d2e13841c5811883ef18e44048097210a187c08c81f722960a5c8a94241a25e20fc40087ed0c6a115c1a586490e0237e489d41e782621ad4021802103ce0d1459e8b35146a09044e042618262010c01085a50066168c22c833083cf079c098c04300da166c36586a508ca11ac09842418c5e148c6a842058e5218bc3978b7883f30084021848b0e49079e021848b0042081413a413188be4152010c021008617a45134021808601b431c86e50b4a09b401087fd1012196c7918e2b012e187c1f4825d03ce04c40c941e78bfa1a240fc8d1d096104c60218131068a1ad4897883d10ba39ac423877109d6136c0f389ac826344bc41f88010fda010c59b8b350c6a3ff418690f505f90086365804300da18e4010865b0b36119c2fe86891c6645bc8c0849308bd0086136804300da38ac0fb802104c20904021912f107e211c3b88345087e34a40984261808600cc0218bb1066218cc54840219c56166c32d8639101214d43858d3d0d1609841718021005e21ac1b0892e84db010c03684011e4508165798aeb0c5e1ad464241e78e023c5a0c7c4010a5e356c31c846b0f3a34e464a81cb0836028c441865d1cf105066c9830c82632a244cb8a8114fe2a1c26d85431e2d010e2f08042818b166c31c852f04a21004683913b229a097c01a80c5158e293a076d12b179232da052c53509e21622024c5352321010e22480a500860c5c89788450c8e0a44135804f225e20fc40b875b0d6a3454024908f18ee1ce45f38b7911fe290c5ad874909ae08141bd850109ee0f9c22d86a11bca079a021c043014a03b46bc8317225e20fc098844916ee20043f686b516de1c645ac41318892013c897883f0fda0b7c5bb8b59066e1ad45c18a410c5e35440988b650a8a160c0cb8d7e8263135c235814109da061c25d8f0b0a7e063c6bf40ed8086273a052c043225e20f442e85a5014a2b6413684471af22a8432580ed07e22a6a076cdfd225e192c21386b5038e36f414f80ed107e423c63b8d15201604c4453874c888f09b40218a9e84db013c22e85a50086029456c912f107e205c35a86b10682279c8468e7d0a4609b42c6875b19f6096c5318a6f172629ca136d12f107e169402180a515b211741a08e7d0d6242344f3804f1af2283c8e38c1684b71ad4325826c814b010c386804f03ba117412d912f107a217441f86b51b0602944f38a9b088e0fc212dc04308ba0774027870d0a6a18fc897883f04b6331c22382ee88bb010c35a89cf133233ec4c544478c92325a12dd12f107e1ad405285231a520cc4105c62b153d029654c8b6f19f628ea021d12f107e205c05286ed0ea2111c052825b0dda344c0278043041618e4897883d10ba20fc400854d07e20f8c324845d08ae42140fb896d08922d422a6c6391012344c37786e50a9a192404b861f210a07dc4b6855f16be15143688197066e18843e2454d809e1ad43408a930a7e2d7c2b784e30d8a2d4c2a686ab17e9153635684531b722362223c59b014a1bb4689804f0086082c36683b50dde18e4897883f10022dac5bc8aed11de23ac1a5864912b642141f481f712da25645b0434b8d0236441a581c70a9a09fe076902884b70294376912f107e205c3a8825b014a1bb4689804f0086082c31c912f107a217441f880113920fc41f1864908ba) (q (ReplayFast.packedGroup 6 0x448c3a540739e4a0ddc002800900e63af40a583e080e700147bc80730fc603a2039c0051ef243747b48f74800b3dd4792814f1d7a06dc0ac8deb00c203ac00484ed076a109400284a71ef601cc1eb80771df2021c078873b21c60a7c7b780fb1052396a07dc1591bd60184792814f1d7a06dc075800909da00142538f7b00e60f5c03b8ef9010e10941da80f121c60a6469080fb0afe1cac855903b0d1103ee11c8413228503c66f590dd21fe468203bcf7d1bd600241da849103963ddc03b90ff0ed201e472d823d047206948784077803a000c3f185690532035c21d84291efd01ce79281591bd6109407583bd1ee5016e0de8806803703ac2b9823b0eea4662004cf2501e2006c0a78ebd001213bc5a1805b1ee601cc1b28f7480e712747ba801b02b237ac02d8f73007e038c039872b0f02002411d8f7b11ee1404297906f1ab63ddc24883fd1df2188404380fb03c607ea004c01b00b63dcc09384ff02b23c946f580e3007e01dc33580f100e61cd43a180090d1a3dea03bc05b1ee6006c09381591bd600fc79280e3029e3af427f849d01e201cc39590bb0f16005403b803c81e3006c02d83cb1ee500f6303807f1ef9006e093803d1ef21dfc0278da1003500f602d8f73000603c401e82c50abe14046f5874b0e561e0408a8f77086e37fc2b3403d80b63dcc24e83d5007903c67bd86cb1ef23c9402d8f730ae21a0c7ba405b8006016c7ba822506d63de41b78f7b093e03c21b7c36b024e08947bc877f1eea0efc5a18247094637ac75e80e7039a3c941d985670aee1b0c21b843b125a1b847bb8f7f0e0a0da45a68653037210221b5c127044a3c940a78ebd02b237ac27f8f75038a00142538f7b078a16a41b6836f06d623dc51881cb0ace10ec4bf43c589fe0a6c5a685f71efa19dc3378f6f1efe0acc21d885885371c142394225853605646f5829b093a3dd4792800504490a6e24e8f751ef211346f58f25084a0f140aa87e321ba43fc14d83aa889b016c001808081e32d0c1e280f087ab000c16243cb879606360ac8dea81e302046f540efa2321df2074c1551ee901de2d2871a807b37ac3a5872b2156201c7ba40098dbe3dd2001c0771cb603bc7b9800308461a22001c0771cb600f47bc80091bd63c940788f6f0d4a063488e857f0006039603081b901d203920c6c0771cb600f47bc8f250aee03c47b780d90e621c7c88740ef80ee198c72d40779e4a00246f58039007a3de403b86a50aee4474396873521e61d0c35280d9017e19d404c844b1d0e108c35d40099eea109479280ef1cb600f47bc80770d4a05543f187e121ba328487986751d0e063400483ab048f128c11bc14b1d7906360778e5b1e4a19d474380d9017e02641238189031a14046698ef8807b0f5401e8f7500ee08dc792435ba1ba1efa11bce5b1bd600e421286a501b208dc36f873b0fb21f8c225856b0cbe1404123c0d9017e19d404c906f0d9900f67ba86a501b203bc0788deb1ede198c7b9805706b600f4039824700763df474383d7091e028c24c435b9eea109435280d90e561cd43a1835b08991b7e24e84b7000a3af21adc6631ee63c940788f6f1eea109403386a50cee3df41eb835a8d13102c7bb435b86a603a41ad890c8cc703bc6f58f75084a03641de44298852198a03bc0771ef615cc79240779ef63dd403b8e5b1e4a021403384270d4a0364344882d194d1a2636f8deb01e60a7c7b742378d4a1a2203bcf751ef601dc7bb8f2501e23dbc0338f7b0d4a0a7c2ff403d9bd608dc01e8f5680ef109c35280d90fba109c35280d900ee112a14dc009223901de79280ef1bd61a9406c86dd01e23dbc14d8f6d05423dfc0778deb0146102c63c8f73046e01da36fc4270d4a03643ee86a50ed11b7603087e30fbe43fc416800300e51a9635286d19ef20efc7ba46cd9d0e1aee2378f768d4b0f540e246a182a63af21eac0ef1cb63c940ac81531d0e0f5475e446f8312063477c80ff0f9508960a78ebc81cb1f7c3ba80e50aee077c167822488431094073844b20fe1f8a0f8c46f03e21082257c7051af511be257846e874317dc1d041f189ee07c234ec40109c107c608c90c0825b04b40f891868a4b0a3c73f8034895f0b2c8604421868a1492021c4210566010a210c723095e0e6a1f6c80f04010f9e6838a768743190c36186e707da164c1d083e70d5a09c42108e988d37218c83a46978c0a013a15dc1d7067e1dec3b983570576068a20ec46508390a161958f85050a0d6a349c6bb0c963182344d0ff0ed11a0e24f86828ce71bac376867302e11a0e1dc87db0f9a1c8426f467f94520262331c66f0899163e280855e85a7049c2c782d28c8b1c1c80446358c6237021ccc33b09de23043798db5236a0bcc1cc8df3098511ce35f84728b9f086410045c58bc21fda12ac6290bc236f20d8c32f0b361b94363906d0c3e06c48da805904a916663ad820322e9163e355906486531aac34e83288aff038c03c456980ce022c21590e28aa71be48bf44c1898212f423590488a9b1a0c72a451f83ce01b227ec4011cb113de45a804e897f18c41a084bf09eb1e9480c44e18fe615fc68d44bf86820fd225dc4f11d050f8e41f883d100221741f144b388461eba258c3b70e7d08ee85d90ab094e10c411d822285d7034405f82ea89271c1c80a429d803e0a72245c12721f1) (ReplayFast.packedGroup 6 0x396c0058573001e3ddc01e8156808f3dd41da80791cb6002c2b980eb001e3ddc1b480631ee6014c7bc849f075e43740234063801e3ddc1b4800b0ae603ac216803d089637ac3f1804121ba0eba029c3b500f2396c005857301d60f6407880478fc601ca020c053001500ee0a98f788017003c7bb842300163dfc01d8f7b000a000c075806300820aa4023848c80c7019c7ba4047839a058a020cf7b00163dfc21d81b900763de40078f770116001474380030f121dd403c8e5b011a01040c58ef90396035c1598f6f06a60822020c1b9001e3ddc04587890eea0ad2005c00b00f2396a005c03b0da2002c7b982ad00763de47ba8067001e3ddc04580eb0aee0104777400b855a06e401d8f79001e3ddc04580051d0e11f401c8deb0172018c0058ebd0bb6396c066800f1eee0d9c0028e87008e0e043de87c30f0201d41f781130a0206240c588a51df102e60078f77011600ec7bc81b9055a00e46f580051d0e02e40668e5b01ba2fb48bd40cd876a012a05cc03b1ef203ac0078f77011606e41568367000a3a1c23e804721c61f041c0403980c20f3407190b7007101063a1807280773dec01d804100f207140258e5a808301047bd4079800a01e47434041801e3ddc7ba842b06d20eb4020800f1eee3dd41b4842b0f9243743f180b90ad6110a05ccca1001e3ddc2c783ee80833dd40078f77000a02e4743403b9eea003c7bb80051d0e0ed401d84f9008202e624e84b71ece03a475e403b876a003c7bb8f7506d210ac0028e8707b237ac075803b11f101067b9800f1eee01041ee8deb0e961cac3c0858f022901067b980eb076a3dd47be80411df2072c05c84b106b61f8a05cc01d000619dc3378f6f15ba3dfa020c00f1eee03ac0028e87008e0da42158067011603e40c580411cb603947eb842901723dbc7bf8f57056603342d387bd07061d5c31286091eda078c143826281cb062c07c80470e9d02e60078f77000612c47eb84290cd63dbc7bf82b305160b9a05ac5fb095d003e0028e871e4a003c03c8e5a801f3dd479280051d0e02e47b9800f1df2021c07c81b5031602d4072800305320ab4154829f1efe3dbc30d82870b5e098a072c005001e10340d540db8c3631ca05ac42500ce03ac02380b4801f039407780b91ee60edc2128f2501d6103c20680db0126000c69081cb01ae0a6437f857d0922127425b8ebd036e003a072c0b91ee60edc2128f2501d63dec07381bb0ae6076c22581890fc603ec86e80e51bd503be05c8f73076e109479280eb000a3a1c21b83f91ef6039c0dd857303b6112c0c4818b0fbe3be411d88a51d7903a6823889081cf3dd405c8f730ef243fc3a58deb21ba3dec072c053100d02e60028e87081602e472d40db81b6396c2058f731ef200147438f751eca1f043f181551e49036e0028e8701733c9403cc19500830014743804101ee3af407c8ef9012a343c42f4041800a0104743407781720262020c0e10082044202dc0f70445014e24f84a70d423de201ec74b1a3212ca002c0051ee900e601f911c800b01e406d8039000a000c69080771cb6014c6c6805b1d7a03f40a587e910e2124c1f0803c80b7000c01c80771cb6363432380050a6a036c7bc80791ee60ee425180e51686105402d8ef901fe19ec2c340e581b63de4251812f00ee396c03c8f73000a12f42a885591ed6016c77c407781b63de403c8f73077200142b5842501c201dc2258deb0fc6052c86e8f691d7901e600285351eea036c7bc8425077e03943f187df21fe01e47bb840b1cb61da46f5814b1d7a3c9425181b7002903967ba80db1ef20efc21280050ad6039c0728dea81cf3dd406d8f79077e1094002856b02963af46a28f250b12128c84981b701d609143858299002a1dd412c82c101dd0396073844a80f3036c7bc83bf007200142b590dd21fe3d9c1238deb0ed23c9403c8e5a81b700140ac8deb0ad63dd40e2842080ef00142b58076807300e472d8f25034a3be40da80050ad6062407581db0efa1d0c06d80e91ef1036e06d8f730072396c79281a51df206d4002856b031203ac0ed877921fe1d2c0c640db8072396c79281a51df206d40c480050ad603ac0ed877d0e86036c0e2807281b73dd42128f25000a15ac0c480eb02b23de41df80da80e7102c0724039831201cc6f58f25038a00e2039cf25000a01cc0ac8f79031215ac7ba83bf084a036e11b81b72332128c00a877480e70374792401b8ed2036c3e940098eea0af40ef4005800a3de400485771e4900260398f73000a3de400483b51e4a03ac00d83db02963dd47be8ebd0946109484981b7053200543ba87df04b209146b683510cd603be18c8f6e802b42ac85d83ab002a04d200dcf2501d6006c7bd80731ee600147bc8009076a37ac08f80791cb61da401c81670e6a07343a1846f01cb447c7bb407981d6102c7bb808b0846112c3f190ff00f2412c7ab90f101ca3dba01cc0eb0072206200dc0051ef200241da856f084e06f40c4801b1d7a052c6f580e71e4a03bc3a3401b837a062400483b51eea006c79241bd9e4a00140398f73001206f47bc8ebd094215bc29f83b502ce0f6c7ba84bd1efa08ec53387fb09be1f7c2f7868c837b03ac21380051ef215bc00483b5029637ac22580fb837603ac3f187e50dba43fc38f876900f2412c1ac8e5b057a3d5c8788f6e80ef))))) (q (q (q (ReplayFast.packedGroup 6 0x31420e3c1c713d6283424589f4838f071c0e6c75f116a0ae20e3c5e1019e2d240f08a1f0a9637ea067c0cf1c7e3ad423483ec8027048407381bd099a134c0e38523143a004c4fd41c797d222d462741bd940e148c6164121898e1b2c0de8121051a0e3a090c1bd098e048435a803d06ee33840b54121837a039c0278121046a38d403e8171009205820dec0e70ac206f40e384cd039a0ed407386ef098e22d44a089f9127e02e40efc7e917b9076e39c806c839b22d460e41c7837a13340108b59038b034c41f88170bc216620dec3b501ce1bbc26385e119c622d415881c5145e06f43f48c06838b281c2948c04837b1bbc51789f3126e24cc05c40e781ce06f40f88121898e0a32073c1f1098e3f040738ddb03e1039e0de81f10a3a131c1e881210936071426d80e6838b1ad41bb803d03e20e7470d41bd838a131c17b8a0309a627b42f08681141e07c432581bd0e1107162b68004837b17f41ef41bb946e2d341638dc8837333642fb907c836b1afc32241ab867a18cc3c687371e31066e35887ba832b0c0c664418d89c208020c5c0690d9d02e631485e10d6a192c12a899d01721a020b8c2cf04a9059e23181f30239044e165811282af1b9c34d41558b9611820a1c54d0c1504d629a838a814f191c0534105867a0412099c5211b0d0496332913c822b148434241138a6e0792088c5e91b2904163188c7c81fb08742a740fb89f61f3a078c70520cd03be19d91b081d30b2c01640e789a22d0a072c2030575034e034912e815b1afc05640b9838e109c14f827e814b17d413240798e0a17ec87d40758d9e20fc422878d0e4e1e7c16c8dac801f0e44271867d09e202942a98465092e3632002c07311e228f40078b3700f22dec0028b7503ce17a47c3832b201a043c2248b5503e209cc0a18b60800b01e45bd8201042a087403a8a9b001e2cdc51e807311e217e419b80050712153c40f8b7921c22dda03cc00f19b22cda03ac0730b9e08645bd8605232d003e8818a3d06a201cc03a8b7b00d244bc41f88490f1a1dec0078b750402173c1018a9b08da0b0c8ae807906620a0c0f8819b072e272a03cc0730c6218b45bc801b16ed003e16589cb067e28f403a8b7b00d244bc41f881722ea080c3ad8b770dca0cb41798073076a23c40078a9b20da130c08781270b4236fc5aa81f104e62d82007c83f0586003c694407580e60cbc5f9407380ea2dec5a3807916f217b405c81f100e6013c1008219153611b43994079817201d45bd8c6f03e22d5403988f11ae60ddc6468971107e2d843f68301009e1b9c46f84ea80eb01cc02b8b79147a039454d82c701a601cc35f85f700ea01e417283351f4d0396039833b0791034e5a385f11479033619d8d9e8173027c039c07316ea02e45bd86c70596272c1968a3d009e2cdc5a385eb225e20fc47880cd12ae172454d87c71b06453a066c04f166e0cfc51e8b470bd644bc41f87ed0d6a2d540f88c6f06fa42bc306914f06c20c045bb80cd16c102e602780b909d5033654d818f16f102e636180ad168e2dd45aa81f1065e013c59b88f10596272c19f839916c2132c1e7836116f102b619d82d280f31afc275807587824162039c04f09d5019e2c6843480c738742df40498092015e19d829a809311ec6d28585009218f4385839307ee43c42fa868e80a718b419840478b2e170a003cf0d1e7e3e447d380071ccd010622b83e2807b178468a401380260e74321853909e60494067821b083e02b44bb834a80771b0c37140318c5e00ec0208031163e18a43178b2d0232344c4dd8673165100c6023862f0c521bac034803118762adc13940318c4e00c402086e5036618bc01e805300c6254402b40638cda006202bc53f0ba232542388a7680a70104034862f007a011c3758ab72339011e020803b0c5218bc33586eb0c4e1bb460e8c030baa1b940d9817116a9010601886290c5e19ac3758627054e441c034904f22ea0b2c53b810f022e048c1088041183a09cc61d4041821e01a4018862f0dd60a5c2ce80d308b900ee317830f0076441a01ec07d0e72167201dc119006218a431786eb009e1ce451f85ef1ca200ec41f87ed007a19cc5b1403d809e1ce42ce833716aa31544b58c33219a09cc1bb810f196e0c1c10882170d561aa41ba8880807718bc37586ed140a05c450a40318cd6168a015c6970671006e2ca91b6801f18cc41f88451092205c3c687930ef638ec141824f22ba00fc0cd801a80170cdc002c031005600bc44040039e4a01e472d8047000601840ab4003801603ac0078f77085a06ec04580051d0e000c2ff90e31eea00ec0e28ebd008242b2001c0531d7a000c01dcf75007a07141df803a807b003c7bb836921fe437407580051d0e0ebc0208e9d1bd5000e03c8e5b007a3dcc02b808d001615cc07581bb0a7e003c7bb80051d0e000c3bc87e303b6077c81c818903160b0405684111df23dbc143828b020a22942408d5f0a29014e14c800b0ae603ac0dd800300a63dbc031866b00ce430c3bc88c303bd019e0028e8701ee019c0054063800a3a1c07b800b0ae603ac0078f77085a06ec22787e30fca430c38f81330686077a029c0051d0e03dc005857301d6003c7bb842d00c6113c02987e280cf088c7ba4063800a3a1c07b800b0ae603ac0dd82c103be1de4029cf752186088a01ec04700f2) (ReplayFast.packedGroup 6 0x10c07380870d8603c433582c905ca0cbc1798f0110be0c8a078c0f1040646d448340f1817a0cfc4838043010a02240788a43058609ec3d187590e3a3532078ccb9120d036e43f852311cd02ae05580bd01ce235c06d8c71029e1daa06dc0e711ae03c406d80bd18e21dcc293833f120e020c07a834511ea0e8445f40f58d6220aa06dc0db0c76241c0218103000a1c1c4be40db81b603c648380f11201036e05580bd011602240658c710ede1d5464c88fa8197039c46b40bd808621fa055c9070086040c2498004812f0cf40428089012d010e02180ab05962342055c0e700860d14492404381ce048402140978c62101a022c345118d010e089832f0226010c043808b010a39940228f088087044c04b8043017a1b0c2878083010e02146da811b065e0bcc8da8e4506e6203c821409791ae010c05e8111010e022419a8efc80f3022c0448c99080222ea022c1a51b69010e0228043034a01e46da88be8087010c03c8129117d01e61a288d680870114021911b00f204e428986bf13a901e6022804301b6129403c84b5223618640d386ff01b6187436c86db015501e602180db012e01e40428e75120219c41728e62812f1c0404b40ab834a058c4a181c8812f187430c804301b6011488d8005012e069c05586ff05d215cc0658900812f011404b8043000a036c042856f09de39ca04bc043000a025c06d80850ae6395a04bc043000a187430c80db2236069c05586ff05d2025c2b980cb88be15bc36c8f52812f15144aa40458086011406d8043008a129404b826703fe25fa04bc0450086021c04286190c3a025c7268f2101560ba47828671120102ae382868b1a7a45ba04bc0450c3a186402180ab000a021c0428573012e24043458d3d22de3902055c705000a240404bc5730156025c2a18943122902ae4a185431165025e04280890209011604380891dfe021c04480050ae63bb2021ce59008602ac0228e43010a022464e839b012e33741754097a0e603fc67f40458d7e010c21c8045012e342c07a81390dca33aa04bc10b0156021c0428e4d0e02393a022c043087202ac04188630c3e14f404b8045019606ba022c6e519ba025c30f80ab010605e4022803500b206b2085c10b03961f52085c0430156116481f808b010a328c0858d0b044e1ab42b280d5810a022c0448e5f01aa09a2094c08501120cd472e404381561f540218647080235c2021c0830dce14c466a80431d36202c0ab851307fa04a436a817b03e6270a0abc08b010a39b447d864b1201053e47387ff010e022c284412182421c1c80b810d101504e6431892720e50436045808501121b9c28780ab193a043465141218e0e022c04481210a1e446c69b902b20ed0486666811f09f6252c20784132291044e46b8111868a22fa082c1051bea073a086c92702ad040e274850e81cf336448340cf9f0a40347c3821102e503260bf80c7829e41b2049cd4900a9008e01689490192031c011826b01260cf40028bcd1559024e049802c8193079c7c28f870406043c03480c703e2008c31986b501a6407441f86950fda155c24182cb1389031e13585a5005a031c1798f850656403c73440c7804600b4049833d018e0bcc0348633146a081c640858b1b1218cc034802301260cf40638a35040e32042c581110da609ac2368cbb155a2cd431c8040818f0b2c2de409380d207c403ec6330661008e0c480210c66008c1a08069040601f419840238312008403483410c6609ac2d28139012607c422480228127008403483410c6604e403ec95703e1008e1a08633004201a409c8023225e07c4319883f1092205c3bd85ab0b16024c05c807d176102e60d5915c812707c4157807d9a5e139202ac0910126031c064897a80a7024c0fc403d870a0dd2009c05500a635e403e84cd007a014c2638013062a3074530817103bd004e036832d019e01f426686b70bc21b2c367883f00da0b2c0298013071e2e7c4fd833f03360784611407d80a6004c36580b900da0b2c03e80e7071e2eac50380d3067e20fc0cd81e11881039e03e80b9038a01b2067c58d0c56469c2e2407d817200f4029807d062a30ec534817103c22f7205ccd7900a500f606784cd09a600f445a8bd2807b033c45a80b90c521adc266803d02060592067c0b9007a033c602862913e6014c35a80e70207013c00985e11c6a0cfc89c40e78e722e5c0b88a5c819f136445a8b428173014c02488b502c100f601e805380aa014c36585e103ee24f43bf810d017201b428f859d0b9e080410e84190016438407e82a281730b2c8ba80d313ee080c41f8341102e10643ad85cf0b39014e00985e100a6173c02a81f71b761672029c055002617840fb8053083101560938449209e01b2009c4c701ce004c69182cb00d900f626381128027039c26385e10242004c01e80b9099a033c05c86b70d9e20fc40b875b0b1a14743f4805504b6040c323853a819f303c29189fa807b004c09080e7098e033c35b84d3037a071c01e8377024e10ca0e3c1c713dd06f62698523037a2fa40e3c127097506f601085e10d6e1b3c41f8817129a1d6a067c121037a004c2c680210dd6255c10185c48027048426380130172071c0678a04838f02e429180cf185502e61f98bfe8027004c09080e7098e133426981c7039a148c37780cf169225744af834d0172)) (q (ReplayFast.packedGroup 6 0x3854041826b042202147d382cf121e2e540f580df1c6902168788d311ccd020e17281bb1f4d020602e803b065a0bcc363830700b2045c040801d03d6020c283816f0bb1020e00382cb00d227c44a48bd70a52013c5ca833f065a0bcc183811700b200740878211043229dc1028b4903262fac5fd84570c56323c3f48c9b0efd02064a4832d00ba00ec6ac8fcd19361ff43bf405d8d8e0cb40644007865a001c228883b05e60044836814b0649001e8ba8007065a0a4c179805d02a208b482781270d8e1fe2003c293065a0bcc09b832d009e08b417986c7064e0cb422d917511da16ec0478091011a0074750800680f30bec8da4077817e44942428ebe80b701446bb82111101014610b8d1e809b007c00540379b8a36bc5554027a296193a00ac2110462097c6af40099f86009c2128f3f01e63e9c06c80c1009601347e68577077e28dc01b814b1da2128c84981b7002a002201bcf3f0aee3e9c7338e95006e02c436b873d0e821c7c3a180af059e0912026c0271e7e03cc7d380c10096054c76881b7006e0d4c03c40379f4e399c1358279200e346c7b040278086012c73380810fae01440268f611f7a3a5401b8fd11f8610c402d873b0ef201dc7e681531da2372c79f80b101ee129c06e80270dae07646848fa704d60d4414c82e280ef0d9423e83b909ba3cfa01bc081009a1f5c02580771b3e00da03bc0b11d2900de7e1808100a23ef401b801f0096399c1b28f3f01ba01dc78681cb030219ec2808fc9085619fc1f740778096399c04080511f7a013474a8f3f01ba00dc07c80831f9a054c03b8ed0810711f42ed405ba1ba430c3ed8fcd02a6016c7684079809605647338d170eee3a52031c2c709ea0fd2022c52703a615242bc4043808620fc05e4043808a1db402180830112173c47a80790422085c32788f500c6010c04180a704da00b203cc043205e01e418582f3005901e60318079010e0214087812b10fe107419f80db0341022604b878d00f2010c04280890402080c06788a8808b23840228801010e022c57480ab01de239c031863b00f20d4402186cb01061004108821720ce0a3c7fb8c950396032c42f80b30e22063c09e83130ace197406a90430a0502ce0318c95080202cc04580890afa40f48218f991d823e4c8498f2a81df022c043880115d2239c03180830802032c077914d04be03c4355828f02460c2a078c4010a5e3fdc85c8cd702120c2a077c6a70d52335c18540cb89fa018a055c0450b9e010a022c80100c6021c04580970b2a011410180ab15d203bc06588b281df080c3c68079010a0224067c33d04f60b0c44940ab8f1a01e40428089115e0cf413d82c31135025e47a878d00f2021445490211125018e031804300f20d44036809711f5018e47d804300f20d440368063104621040694063808601e41a8806d01562404021807906a201b43658083010e022c044863f01de162c3488695031620fc40088f505e246f40248da50bea033c08181f100c62b6c324850b115a184c31688d50086173c45940ef8116022430b864911ea033e021807906a201b42fa8354817b010c2f0912e80f3010c03c80bd0d9e178402140bd8d6a010a03cc8d7107e205c3b68801211e01e405e80cf03ba20fc400804301de3e1407a40ef808603bc07880f583ce23d2078c087010a02241958f87050a397477e81a5030903be02180870116467c47a88e703ce1424806832b1f0e001404380890a6e0614326820d1df9033e0218083010e022c4bc898103ce1b9402782f31f0a3e1c067896315d21424286894512de255427885330d92059a067c04312f2079c7c2900d0106033c01782110259033e021897903ce3e1c0878f85201a021c042821f01de1bb437581a1019e222a05ec83f1002021c04589010092001428481dd11cd02d6386881280f3235c03c804303ce23d402185cf107e423c04580891932010c0f3883f0f1a02f44b988bb0c62010c10088a1040602d205ed1330086079c05e88b9088a080441f8801010e022c34e88b315d222bc408870f0a1222da065c3fb229a0adc68d40bd907e1e3431880bd0406032a05ec04303ce080447a407991ae20fc40b80790c5e02f4077c0ef008601a4041808701160214806832b05e63e147c38211040616ac2c586c70d5a039c7848e65034a1962077c6e5021a040a073c6c70202070c01a40bd8b4a021c0428089201a0cac7c28f87041a397477e87a1034a32aa03cc83f211e20043c680430106021c04580bd0656173c7c2820301ce02ac45d86e505f60634458850d00f222ca073c631019702d444940bd8f1a02140448f85113e080c30a80ab12e61b947c3810f1f0a0bcc195900d010622e42228211017a253c06f85a1028902f640087ed010e022c286895f14aa25a42c18449128102d604280890bcd02ae021808b01121e9c069409781a631d463b40458402010e06580ab115201140218345111d011605e833f010e021404482c3008a025c14086eb033e1d643db915c808b02f40eb8005120e0114101870709f603ba022c2c3017a0cfc042808904f6011404bc2530f6a4572022c043120e011419d8345016a2332022c2c3120e0cec05580e70cd60b9402180bd0106021c0458085011235047308fa11e023e2c7ad8097208614742918199008a3a342888da920d2203a021c0ab120e) (q (ReplayFast.packedGroup 6 0x8e29a83ff157100861288270803f097c8c3400f803e191c200828f001e40f405180a080070084001870d21de079a001c02103ce034c41f881700d2000c015875a800700cc31780230042079c069883f102e01a418785a51f0a40341958203201e087c10685b10006078c021803b0f1e1f443df8f8c8077034c42287270f2601a4187822b045e0afc024888c8067008c01081e71f0e043c03482cb135211245608529193609cc564402b84063e12011c0231af200860108023005a0b2c0154021806e0ed40108abd0066169455085a3114e2a4451184890d6a44bc688833110921944329877b1ee215d4075911900750086019866b01d2008401f80d30ad62124011877b006e0ed44cc88a71522288c0eb86b5158a0d5c54a829f059a0d240458d7e807f0014015c0810042034c41f881700d2020c03e802b133626348418e3b19822782015c07d0b4a025c01989990042034c424877b108a1e4c41f878d102e01a4319898b040e38ec8ae82c3005640842d5827d049200fc07180990b220a943cc822e80fb008406988490ef620fc03e807f0172453c2948a3880ff0084041807f0a522a5203fc07d006e034c420883f00661abc03f87150c562a7c54a8aa1092a027c54b407d966214a403e8a90813f291c82a407d80d200cc03e4083804201a401985a500160294291809f01062ac419840838a46034c41f80330d5e453c1058082814b0084069883f006642646948998813f1b9400580210066169405287fd013d029600585230042034c41f8841229e01fc37287fd1541027e2968b310a421a8a019c02d059600ca040cac5006d01fe35891c480eb0844895404985420aac1244037801200da020c52f001500de01b831d013e44bc41e885d107e1fb401b813f010218dc2ca804f01120294005807516621364012804106ee28d403f8049166d01fe01b912f108a1e4c10082030b9e013c04482e5167a2a4403f82c7210101fe163831e80eb00dc04082010d6a080c03f8075068a00dc2e78a7c814b080446a875c80ff00dc04080a5068a2bca01bc02d0063013c883400f8aaa05f403f400b80162cd4018800e801713dc08c800a80630b2c005401b86fa0222005c00b0676002c5f9801a8017002c5b9402b840e377200dc04f00360d1459a401b80122baa007c34515d5002e007800b0012006c100860321ca2b6c476401b8016034c41f803100562db454c80af1a51002e0108b6d001e080410e813f006e03f4005801a806f003c33580aa801f00c4015800f006e2b3c14a4037806e002401080a6806f2dc451d800f00621ad40158d510c5e18c445a8acc801f02bc0078037116a020201bc00f116a029a007c03106f20ae4628800f006e0202057c031004200240578023001e4262053c009009e00dc05340ab8156020200dc01b00d900c605880b30c5e18ac018853516de46445b840b1816200ac3518949213102ce2e78b6c8163173c05840318b9e00c4058c02116d900c62e78b6d129200c4069883f005607c40cd81f10056413c08780051392034c424877b107e1db400483b50d6a075c0ce81a311ca28ec5a983571afe06fc07082bd011500c600480690b9e00ac4a481f1066218ac0188bb5122e29dc8ba806f07fe0e148218416815f1bf429d800f801e12ea01bc6b50112002402785ed006e2c9457e82010b9e080c03a8a86806f02242f6804f0d6a025c10085cf040600dc5268075144900de02780970b9e00dc10082030b2a02242f686af068a276c55584bf013e0702055c04f00120294053cbb7068a2c9a015d169166a00ac66c8b72805700ac5b69169166a02c405780211f0a02ac5b7863b014d00ae8b480b10b9e086459a802b16e502c654c80af86822722055c0d3107e205c2f082030eb62db42e78a9880633e1410c80ab006235244ba4031a01a01340f58f8504224034026803506c602ac10c833306563e1c0048309040a1734142894919361ce4057803108f2157c6ab8f8f01ce10bc7e340af8666173403480091292326c39c803108f21a02055c627014f024c7c282110dca3e1c8068f850b36039c2b18d1d05a9025e1878021220d02462ce83a2811f056402581908117151c00e40898012013c5054081809e0024036405d80ba0202043c4a507a5021629a91ac8107148c38a4081989a08641af85bf0b2e188203fc5b9070d01e62a1800480bb180c300805d0b9e0024723405d809e0b7405a404383d20ea2013c2f3002a009a003c3b5000d00e6021803880b3010c8a2403b80863bba00ec04322a90046021878480130cb417983050012016483640098d8e0bcc01d8011045a001c00481ef11ba171c356864f04e20bcc0048c9b003a177c0038307021e2d3c5a28b4102d61a7a01dc2f31549007617986c30642007441d8011045a00242e5821105e60c1c02c845b0d86001c027803b0df21bec82687050db20a9c08e85c70362037c13880e7028e05342af87e7062211da01dc6c305e60c8c36180c70dc1007600e86c305e60eec190401d800e2374003804f19de06ec1728d4300f2013c67782e5000e06ec179830500121b0c00382f3043a08542d982710e3a157c3f38fa480130bcc19683050102017401d832d05e60c1c08b8009003a141c03f4009865a0bcc183811700b225240038081169a017401d82cb146e013c6ac80091f9a) (ReplayFast.packedGroup 6 0x3c01b851d0dd61794325827705de20ba00fc0210a522cc2007c07d002a14742db8639080200a4683800f0152228a007c01f006a004400740298b4a011c03e84010c72005428e813514aa228c01480c112f6410c8ba8068808f01f431c8393002900ee03e801500761844006403b80fa1b9c00a85e50c961d6c1148817105e18d401d85290042060c022403b807e060c598400d801a14a40234013809214a4009401583e22b14027800900fe0d1401d85270029025e0048068811700240454091868a0052045c04f00d100060008b80810f000474f40858002175a041c0010bb90206000831a80ff00046ba407d80020bfa036c00106e101ae00081f480d300047234065800205da030c00116d101660008b3e80ab00045d1404980022652023c0011441011600089aa8087000458c403f80022b0a01dc001165500de0008b8480670004551403180022e1a015c00115e9009e0008b5c804b0004484402380022412010c00113c9007600089d2803300045224015800226fa009c00114c900360008c268007190c1c680468003004c0128003001a00c4000859b0d9618e4562801500320244646883f10020074412839f048607f4001912b220d00760f883e90802002c2e885ac8033000c012800d000218e437281b3220d00560128003001a00c400a853509ce35148834015800218e400986c5004a000c00680310eca19242338ac50066005400c84d716e900660018c1f128e2afa00ac0010c72004c36280250eca1924646883d10ba000c00c853f16ea46a41f8800a80270004012800d000600c4009801500421924019801d0bde1b940c1912f107a21745ba868107e214fc60a800a8043166c0a0401d804a000c0068031002600043438b7e802b004c000802500060034018868716fe00940018001001a00c40098ac50dca060c3658091191a00740f8883f100200cc2f78015001616b41f491bf227500564428014803b00940018001001a00c400986e5030622142e8801589fa0312009c00d004a000c883400d85e60034000859b0d8e1b94356845301a620fc4008025000600dc56280130cb63c8c03591cb07d207c400a4013806e2b140008639002600342cd86c70dca1ab4069883d10ba007401180270c9200844b040278b3634348e58475020e021a010c53f006e161c00ec0250006004c00680d3107a2174000859b006600744a1864912c2095c4a384a915a5007601b8ac503e20004009800d0b361b1c37286ad08a6034c41f8801004a000c005843d0ba214141f48242802b005400540138002004c442863b005600da00ac5d10a09004e000800d004a22142cd86c70dca1ab422980d3107a217441f8801000600dc00a8027004207c400585d10a0a0fa489d864912c10036000859b0dca36fc6768a77001900462cd8ced0182034412e82de801b0004372859b1ad6362401286c70d5a114c00986b500d200dc233800d03e200442209138801b000401b800d0dca166c092863919da139c29a86c70d5a16042ac84b901ae0ca404e80de8027000431c859b00160f8c0694011804a000c1658c3c801b166c333823312d9001e23f81ef175d00060128037158a000c0218001000e004400980370e7217ca003c011000e000402185e10066007419880330086000400380110026000c15c8529143a269c870800d143d007600985e100062afc60e833121c20ae40068c1e802707c400185e118320cc2008c001000600fa006c495006d001e00080430006306401f80130bc2209c00180070a522d5a003c003139900060018b7d0086000400380370bc244bc41e885d0c8e02140ed83e70006004464d800c8023002c3498b7e801b000c5b140078002078401b4001800a0004003806d05ba1c3432085e1225e20f442e815d1f06002a003c001001a326c33585e100260c2489788470ee2000c5b180450a4e000c2a28a9319663c5c32b865503aa246c003801c801b000c02189cc80031784897883d10ba1ad413580430066012401d830f00aa3f9c568825502e2152416882bf225e21143c98003069e1eac8cd8783002201940308001001a083c125405580062dfa01dc5e1225e20f442e800300da015400583f10c96287c01d8449183d01560018b7f00da000c2f0912f107a217441f908f0d6a3f9c56882550a7e1524168864b0c5209ac02a83e91932183c0f688f30b690156323852f235a228c28c85150152170403a828e80931784897883d10ba000c019896518ae2b4412a82d1057e109c02c87df009200c41da844a809344bc41e885d15a200cc12a82bf0006259416880590fbe109c003844a80870b2c08c806c807f2df43168a9c8077135c64688470ee220fc40087ed0d7100ce0018025147d00b68d4800a804b22d401b4003804a000c01680d3107e205c034917504061d6c01988fd14ed00ce016806901a620fc40b800322ea080c3ad904f021e009401b8ac50c8e0e1464d8661002620fc3f6800b0d322d62012c003005a00941d89175048229da012c02d193600dc1c2839500061b9401987fd158a00b401d80250a5e100400f8d5b0a4a031201dc93d14ed009601b8033000600b41c2837701a620fc3f6800b004a00ec1f48f23006500ee37287fd006e2b145aa800b01a620fc4008ffd127229da019c037000600b4323805522ea098453b402b94ee)))) (q (q (ReplayFast.packedGroup 5 0x19e416880050e060074011816d0c4604ec695400f80160fa400a80350c8e013c0ad89350152003c427838506b9003e8958014801b01e46d5400b8052004401b864b006200543238017001e01043dc800d009e19ac01d802d007a00ac29f800b10be1312015c0290c96005400184050002163416d882104061af47c2802a805b000c030808700720dea008c0150c8e005c00780410f72007c02b8011010e0cdc026805b1f8e406c02140118c8e00440164039800a009c0308083010e1d14672819719e900c63dc801c802f1ee400e87b9002a35e40068027005200540018031000a005c030803905da00da01cc337009e007c098805a8063000c38987ff009100a60188029106a0052014c337002b0054018802700aa007402c8047067e1acc02a800d002a000c52d86f50f221ecc41787ef00d20bcc0048019059e3dc40e8832d193601841a3845500be121c36388b5064200040428221005209343288038807722d40424015800601740298001016e009c02c802300aa0034040801d0e261c5c3ff87590ec201141bb837f008e09ac01d8699098e00543f48004802b005443c83470692026a01dc03b008200140488df6808b000c38b87610de2009c320834500562adc099803b008a0014072806680a71904029403b80761c2c01f857a80bb017403481e100110176019801900da01640f8800300ba1acc013405d8e2a1ecc8ae8055012a0012029c02500b9000e0018065000218cc0194047956e01a2001c003062e01a40018065000218ac01b8045a09e45d408b81230422014c7914003800600c2016c02d008a010402b802d158e011a032c8b50115000e31380650c5e18a40008037013a0264001409d8c6200ca001c21905ae000c31040998b2a10fc1098668812b075c00e40938c8e010420d4091812a0052033c067006d015616580688093001443c80268087010c02a8070808f011c024888281130f0c044407f8bd6022203ec4cf011101d626a80888017145c00540718a36002a02bc40100150156201800a8093156c00540478aba002a022c5510015010e238800a807f14ac005403d88d6002a01dc6e70015005e2648016806b0bd403a40298c5e09da00ac5270029008602b81b8803f18ec04940178dd2045200ac33f0345004e2d0803c801f2954005400d801a0054009800b0dce352c232800f05f20f9403440138a460072007c4f30f5900360098015001a000445a807d0dce003c2948017001201541a28042801f00540068001116a01f4373801700120244010400d801e00dc01d8207001a0114294803e801b01f400a801f00e2003200fc01500fa1b9c0c1801f0c8e) (ReplayFast.packedGroup 4 0x1600080c3017e001409e884d007e03ea002c001000a02fc056804b0012013c2c0800719ce13ac004804f05fa09d403a8a7b0ae63cf2003c00500f602fc05d800902c605240178a2a800b02fc0ac830710ae013c004808f04e9000e19d800180060004562809680071124000c015000235e400240018052003c01b864b004e1acc006800b0006004c417871500d600a40078037001a00440058033003209bc00380008027002c019802900320b1c00a804f0cd6000c01d8678800f005402782cb000e321a008c56b001600cc014800d001e00dc00c826f0002009432580270d6600540278061010e020c01684551c0a00740978337009a047c0af8506801f005401386b300520034027800b0cd6000c00c80330076003c000859b040e018c03580150232003e27b8014801b00546bc81f0801700540058405016d002e00a8035009e002c1f4800d003e167c0078011051201bc5974011802a013c00583e9001a167c01a801f002e105a007c015001a007c076804f00261aac895400d8022023400a8035001e0034020800b07d2013c0ba8017870a2cba008c00d00160fa4049400f8c8e085c223400d802a013c39c8037005219ac007820304320004042800b07d600a432587b90c8e00541a8800305221d6c2f18865102a205c00c800d105e)) (q (ReplayFast.packedGroup 3 0x2c03f82fd00360034186800709d601f40f890cd0fe21d4c71d8ebb00a21fb440687eb0ffe1afc001822d112a0a741d287f910e6191c1b683c7001e09d42e08011008201c2008c07d000e00160ca8004801f000408f90250db205a2006c0010016001c27590f505fa01d400684ef01123efa006c001001643d417e800709d601d400184ef1c21002e5f98000800f06d400040058b1e000c027800905fa0c3427580750d3215043f58e1305c202242564003800600040258005019a047c3eb80770351001600287d7047d001600080ad000a13bc00080bf030e12ac360804b009e0024260814b00e60bf413a8075074d) (q (ReplayFast.packedGroup 2 0x4513800500061afc23980210bee164c37c823d02aa174a001c0050006000435f84730df2050a002c001015a00045139107001601fc17e801b001a0c3400384eb00fa07c486687f10ea638ec75d87ed101a1fac3ff8003045a003c7de8fbb0db2191c812827500fa001c81a80050081003e0008a27220e) (ReplayFast.packedGroup 0 0x20cec0008cd90002000c5f980088007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32658 : (runProg 6 (evenMask 217) (s32658,get4 s32658 0) p32658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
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
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h31 h40 h63 h64 h76 h80 h84 h90 h93 h94 h99 h102 h104 h115 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z859,Z5021,Z859,Z859⟩,⟨(R u102 Z1905 102),Z5754,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2703,Z6831,Z2703,Z2703⟩⟩,⟨⟨(R Z190 u84 84),Z4074,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1100,Z5210,Z1100,Z1100⟩,⟨Z2157,(R Z6001 u99 99),Z2157,Z2157⟩,⟨Z2917,(R (R Z7075 u80 80) u99 99),Z2917,Z2917⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4411 u29 29) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 Z1322 90),Z5444,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2295,(R Z6328 u80 80),Z2295,Z2295⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7343 u28 28),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z647,Z4711,Z647,Z647⟩,⟨(R Z1734 u38 38),(R (R Z5575 u29 29) u93 93),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2502 u80 80) u104 104),Z6715,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3489,(R Z7605 u99 99),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3803,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,Z5054,Z917,Z917⟩,⟨Z1977,Z5777,Z1977,Z1977⟩,⟨Z2767,Z6862,Z2767,Z2767⟩⟩,⟨⟨(R u102 Z288 102),(R Z4175 u84 84),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u7 Z1139 7),(R (R Z5232 u29 29) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,(R Z6076 u99 99),Z2196,Z2196⟩,⟨(R u121 Z2958 121),(R Z7156 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4458,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1389 u95 95),Z5478,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u62 Z2354 62),(R Z6412 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3326,Z7396,Z3326,Z3326⟩⟩,⟨⟨Z677,Z4928,Z677,Z677⟩,⟨(R u102 Z1757 102),Z5614,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2550 121),Z6740,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3531,(R Z7691 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R (R (R Z5111 u29 29) u84 84) u93 93),Z980,Z980⟩,⟨(R u40 Z2047 40),Z5811,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u126 Z2813 126),(R Z6917 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4316 u29 29) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1191,Z5274,Z1191,Z1191⟩,⟨(R Z2239 u99 99),(R Z6176 u80 80),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u121 Z3047 121),Z7232,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z526 76),Z4567,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 Z1520 62),(R (R Z5522 u29 29) u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2402,(R Z6493 u28 28),Z2402,Z2402⟩,⟨Z3380,(R (R Z7452 u28 28) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4966 u29 29) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u40 Z1824 40),Z5639,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2610 u122 122),(R Z6764 u80 80),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3635,(R (R Z7751 u28 28) u99 99),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3882,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5151 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2099 57),Z5857,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u115 Z2857 115),(R Z6982 u28 28),(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4383 u29 29) u93 93),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1228,Z5310,Z1228,Z1228⟩,⟨Z2269,Z6252,Z2269,Z2269⟩,⟨(R Z3120 u122 122),Z7281,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4638,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5552 u29 29) u93 93),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2449,Z6620,Z2449,Z2449⟩,⟨Z3441,(R Z7529 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z784 u12 12),Z4987,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5677,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2677,(R Z6796 u28 28),Z2677,Z2677⟩,⟨Z3690,(R Z7828 u99 99),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z885 u26 26),Z5026,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1956 102),Z5759,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2719,Z6836,Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4094,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z5215,Z1108,Z1108⟩,⟨Z2162,Z6016,Z2162,Z2162⟩,⟨(R Z2927 u104 104),(R Z7100 u99 99),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4416 u29 29) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5448,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2319 u61 61),(R Z6348 u80 80),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3303 126),(R Z7356 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z652,(R Z4906 u84 84),Z652,Z652⟩,⟨Z1741,Z5588,Z1741,Z1741⟩,⟨(R (R Z2506 u80 80) u104 104),Z6720,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3501,Z7628,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u51 51),(R Z5089 u84 84),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5789,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u62 Z2774 62),(R Z6867 u99 99),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4199 u29 29) u93 93),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5238,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2208,Z6104,Z2208,Z2208⟩,⟨(R u121 Z2962 121),Z7187,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u90 Z483 90),Z4478,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1393 u95 95),Z5488,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u62 Z2367 62),Z6436,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3337,(R Z7423 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4934,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1770,Z5619,Z1770,Z1770⟩,⟨Z2581,Z6745,Z2581,Z2581⟩,⟨Z3550,(R Z7705 u99 99),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z992 u28 28),(R Z5117 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u40 (R Z2051 u38 38) 40),Z5819,(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨Z2825,Z6926,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),Z4342,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1197,Z5282,Z1197,Z1197⟩,⟨Z2243,Z6192,Z2243,Z2243⟩,⟨(R u121 Z3060 121),Z7246,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z545,Z4594,Z545,Z545⟩,⟨(R u63 (R u31 Z1563 31) 63),(R (R Z5526 u29 29) u93 93),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R u63 Z2411 63),Z6520,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3386,(R (R Z7472 u80 80) u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4971 u29 29) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u40 Z1830 40),Z5650,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u115 Z2644 115),Z6776,(R u115 Z2644 115),(R u115 Z2644 115)⟩,⟨Z3644,(R Z7757 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3899,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1075 u93 93),(R Z5159 u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2119 121),Z5890,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2875 u127 127),(R Z7009 u99 99),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4392 u29 29) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1232,(R (R Z5422 u29 29) u93 93),Z1232,Z1232⟩,⟨Z2274,Z6272,Z2274,Z2274⟩,⟨(R u62 Z3190 62),Z7291,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4651,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u1 Z1672 1),(R (R Z5557 u29 29) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2453 u127 127),(R Z6644 u99 99),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3447,(R Z7549 u99 99),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z823 1),Z4993,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z5683,Z1871,Z1871⟩,⟨Z2681,Z6807,Z2681,Z2681⟩,⟨Z3696,(R Z7832 u99 99),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 Z895 90),Z5033,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u102 Z1968 102),Z5765,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2741 u61 61),(R Z6844 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4133 u29 29) u84 84) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z5222 u29 29) u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2180,Z6032,Z2180,Z2180⟩,⟨(R u57 Z2939 57),(R (R Z7130 u28 28) u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4429,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u31 Z1352 31),Z5465,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2336,(R Z6364 u28 28),Z2336,Z2336⟩,⟨(R Z3315 u127 127),(R Z7370 u99 99),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z657,(R Z4913 u84 84),Z657,Z657⟩,⟨(R u102 Z1749 102),Z5594,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u57 Z2516 57),Z6728,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3509,(R Z7650 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u115 Z958 115),(R Z5094 u84 84),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R u7 Z1995 7),Z5794,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2787 62),Z6878,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4219,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z5243,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2213,Z6124,Z2213,Z2213⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7196 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z509,Z4506,Z509,Z509⟩,⟨(R u76 Z1426 76),(R (R Z5511 u29 29) u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2384 126),Z6452,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3355,(R Z7438 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4954,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1790 u51 51),Z5625,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨Z2586,Z6751,Z2586,Z2586⟩,⟨Z3613,(R Z7717 u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R Z5128 u84 84),Z1023,Z1023⟩,⟨(R u40 Z2055 40),Z5825,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u63 Z2833 63),(R (R Z6936 u28 28) u80 80),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z330 71),Z4363,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1201,Z5289,Z1201,Z1201⟩,⟨Z2248,Z6220,Z2248,Z2248⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7255 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),Z4600,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1606,(R (R Z5542 u29 29) u93 93),Z1606,Z1606⟩,⟨Z2428,(R (R Z6544 u28 28) u99 99),Z2428,Z2428⟩,⟨Z3415,(R Z7484 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z761,(R (R Z4976 u29 29) u93 93),Z761,Z761⟩,⟨(R u40 Z1836 40),Z5666,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u115 Z2657 115),(R Z6782 u80 80),(R u115 Z2657 115),(R u115 Z2657 115)⟩,⟨Z3651,(R Z7766 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3923,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1079,(R Z5172 u84 84),Z1079,Z1079⟩,⟨(R u121 Z2126 121),Z5964,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u40 Z2888 40),Z7032,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4396 u29 29) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1251 57),(R (R Z5427 u29 29) u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2279,Z6292,Z2279,Z2279⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7300 u80 80) u99 99),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z620 u29 29),Z4666,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1703 65),(R (R Z5563 u29 29) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2461,Z6664,Z2461,Z2461⟩,⟨Z3456,(R Z7581 u99 99),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z843 65),Z5000,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1894 u38 38),Z5691,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2685,Z6812,Z2685,Z2685⟩,⟨Z3712,Z7849,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z908 90),Z5039,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5771,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2755,Z6857,Z2755,Z2755⟩⟩,⟨⟨(R Z269 u38 38),(R Z4142 u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1129,(R (R Z5227 u29 29) u93 93),Z1129,Z1129⟩,⟨(R Z2187 u122 122),Z6048,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2954 121),(R Z7145 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4442,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1361,Z5471,Z1361,Z1361⟩,⟨Z2345,Z6396,Z2345,Z2345⟩,⟨Z3321,(R Z7381 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z665,(R (R Z4923 u29 29) u93 93),Z665,Z665⟩,⟨Z1753,Z5609,Z1753,Z1753⟩,⟨(R u121 Z2542 121),(R Z6733 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3522,Z7674,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3835,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,(R (R (R Z5105 u29 29) u84 84) u93 93),Z973,Z973⟩,⟨(R u71 Z2019 71),Z5800,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6882,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4231,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),Z5268,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2228,Z6156,Z2228,Z2228⟩,⟨(R u57 Z3022 57),(R Z7201 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4556,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u90 Z1433 90),(R (R Z5515 u29 29) u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6480,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3373,(R Z7443 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4959,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1820,Z5632,Z1820,Z1820⟩,⟨Z2599,(R Z6757 u99 99),Z2599,Z2599⟩,⟨Z3619,(R (R Z7741 u28 28) u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1047 u29 29),(R Z5135 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u57 Z2091 57),Z5841,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2848 u51 51),(R Z6952 u99 99),(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨Z334,(R (R Z4372 u29 29) u93 93),Z334,Z334⟩,⟨Z1207,Z5299,Z1207,Z1207⟩,⟨Z2256,(R Z6236 u80 80),Z2256,Z2256⟩,⟨Z3114,(R Z7275 u99 99),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z587 76),Z4622,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1650,(R (R Z5547 u29 29) u93 93),Z1650,Z1650⟩,⟨Z2434,(R Z6564 u28 28),Z2434,Z2434⟩,⟨Z3425,(R Z7494 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R Z779 u12 12),Z4982,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1859,Z5672,Z1859,Z1859⟩,⟨(R u115 (R Z2663 u99 99) 115),(R Z6787 u80 80),(R u115 (R Z2663 u99 99) 115),(R u115 (R Z2663 u99 99) 115)⟩,⟨Z3665,(R Z7801 u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3963,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1088,(R Z5181 u84 84),Z1088,Z1088⟩,⟨Z2141,Z5980,Z2141,Z2141⟩,⟨(R Z2900 u64 64),Z7049,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4405 u29 29) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),Z5433,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2286 76),(R Z6308 u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3201 126),(R Z7322 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z626,Z4683,Z626,Z626⟩,⟨Z1714,(R (R Z5569 u29 29) u93 93),Z1714,Z1714⟩,⟨(R Z2477 u64 64),Z6704,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3471,(R Z7593 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z851 65),Z5015,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1899 102),Z5702,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u115 Z2695 115),Z6817,(R u115 Z2695 115),(R u115 Z2695 115)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,Z5022,Z864,Z864⟩,⟨Z1914,Z5755,Z1914,Z1914⟩,⟨Z2704,(R Z6832 u99 99),Z2704,Z2704⟩⟩,⟨⟨Z194,Z4082,Z194,Z194⟩,⟨Z1102,Z5212,Z1102,Z1102⟩,⟨Z2159,(R Z6004 u99 99),Z2159,Z2159⟩,⟨Z2922,(R Z7078 u80 80),Z2922,Z2922⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4412 u29 29) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 Z1328 90),Z5445,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2310,(R Z6336 u80 80),Z2310,Z2310⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7346 u99 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z649 u93 93),Z4712,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1735 u38 38),(R (R Z5581 u29 29) u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2503 u80 80),(R Z6716 u80 80),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3491,(R Z7614 u99 99),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3805,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,(R (R (R Z5059 u29 29) u84 84) u93 93),Z922,Z922⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5783,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2769,(R Z6863 u99 99),Z2769,Z2769⟩⟩,⟨⟨(R u102 Z289 102),(R Z4178 u84 84),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1141 7),(R (R Z5233 u29 29) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z6080,Z2198,Z2198⟩,⟨(R u121 Z2959 121),(R Z7173 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4462,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R Z1390 u95 95),Z5481,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u62 Z2358 62),Z6420,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3327,(R (R Z7404 u80 80) u99 99),Z3327,Z3327⟩⟩,⟨⟨Z678,Z4929,Z678,Z678⟩,⟨Z1758,Z5615,Z1758,Z1758⟩,⟨(R u121 Z2551 121),(R Z6741 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3533,(R Z7693 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,(R (R (R Z5112 u29 29) u84 84) u93 93),Z982,Z982⟩,⟨(R u40 Z2048 40),Z5812,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6920,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4319,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1193,Z5275,Z1193,Z1193⟩,⟨(R Z2240 u99 99),Z6180,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u121 Z3048 121),Z7236,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4578,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u31 Z1558 31),(R (R Z5523 u29 29) u93 93),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u63 Z2404 63),(R Z6496 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3382,(R (R Z7461 u80 80) u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R (R Z4967 u29 29) u93 93),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u40 Z1825 40),Z5640,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2611 u122 122),Z6771,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3637,(R (R Z7752 u28 28) u99 99),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3883,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1072,(R Z5154 u84 84),Z1072,Z1072⟩,⟨(R u121 Z2112 121),Z5858,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u115 Z2858 115),Z6989,(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4386 u29 29) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1229 u84 84),(R (R Z5418 u29 29) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2270,(R Z6256 u28 28),Z2270,Z2270⟩,⟨(R Z3121 u122 122),Z7287,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4639,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1659,(R (R Z5553 u29 29) u93 93),Z1659,Z1659⟩,⟨(R Z2450 u127 127),Z6628,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3443,(R Z7539 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z811,Z4988,Z811,Z811⟩,⟨(R (R Z1867 u99 99) u104 104),Z5678,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2678,(R Z6799 u99 99),Z2678,Z2678⟩,⟨Z3691,(R Z7829 u99 99),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3757,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z887,Z5029,Z887,Z887⟩,⟨(R u102 Z1957 102),Z5761,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2723,(R Z6840 u28 28),Z2723,Z2723⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4111,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,Z5216,Z1114,Z1114⟩,⟨Z2164,Z6020,Z2164,Z2164⟩,⟨(R Z2928 u104 104),Z7116,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u65 Z431 65),Z4422,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5451,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2320 u61 61),Z6352,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3304 126),(R Z7358 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z653,(R (R (R Z4907 u29 29) u84 84) u93 93),Z653,Z653⟩,⟨(R u102 Z1743 102),Z5589,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2507,(R Z6721 u28 28),Z2507,Z2507⟩,⟨Z3503,(R Z7633 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3824,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z941 u51 51),(R Z5090 u84 84),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R u7 Z1990 7),Z5790,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2777 62),Z6870,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u102 Z293 102),Z4204,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1148 7),Z5239,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2209,Z6108,Z2209,Z2209⟩,⟨(R u121 Z2963 121),(R Z7190 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u90 Z485 90),Z4486,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u90 Z1421 90),Z5492,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2377 126),Z6440,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3351,(R Z7428 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4935,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1787,Z5621,Z1787,Z1787⟩,⟨Z2582,Z6746,Z2582,Z2582⟩,⟨Z3609,(R Z7714 u99 99),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z994 u28 28),(R Z5118 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u40 (R Z2052 u38 38) 40),Z5820,(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨(R u63 Z2827 63),Z6928,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z327 71),Z4344,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1198,Z5285,Z1198,Z1198⟩,⟨Z2244,(R Z6196 u28 28),Z2244,Z2244⟩,⟨Z3071,Z7247,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z574 76),Z4595,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u63 (R u31 Z1571 31) 63),(R (R Z5528 u29 29) u93 93),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R u63 Z2413 63),Z6524,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3388,(R (R Z7473 u80 80) u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4972 u29 29) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u40 Z1831 40),Z5663,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u115 Z2646 115),Z6777,(R u115 Z2646 115),(R u115 Z2646 115)⟩,⟨Z3645,(R Z7763 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R Z5163 u84 84),Z1076,Z1076⟩,⟨(R u121 Z2121 121),Z5956,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2878,(R Z7019 u99 99),Z2878,Z2878⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4393 u29 29) u93 93),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R Z1233 u84 84),(R (R Z5423 u29 29) u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u76 Z2275 76),Z6280,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 Z3191 62),Z7292,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z599,Z4652,Z599,Z599⟩,⟨(R u65 Z1692 65),(R (R Z5559 u29 29) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,(R Z6648 u99 99),Z2454,Z2454⟩,⟨Z3451,(R Z7550 u99 99),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z827 1),Z4994,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1885,Z5685,Z1885,Z1885⟩,⟨Z2682,(R Z6808 u28 28),Z2682,Z2682⟩,⟨Z3707,Z7837,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z5034,Z897,Z897⟩,⟨(R u102 Z1969 102),Z5766,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2743 u61 61),(R Z6845 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4135 u29 29) u84 84) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5223 u29 29) u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2183 u122 122),Z6036,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2940 57),(R Z7134 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4431,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1355,Z5466,Z1355,Z1355⟩,⟨Z2339,(R Z6376 u99 99),Z2339,Z2339⟩,⟨Z3317,(R Z7377 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z658,(R Z4914 u84 84),Z658,Z658⟩,⟨(R u102 Z1750 102),Z5595,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u121 (R u115 Z2535 115) 121),Z6729,(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,⟨Z3512,(R Z7667 u99 99),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3829,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u115 Z961 115),(R Z5095 u84 84),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R u7 Z1996 7),Z5796,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2790 62),Z6879,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4223,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),Z5244,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2216,Z6128,Z2216,Z2216⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7198 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z514 u12 12),Z4553,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1427,(R (R Z5512 u29 29) u93 93),Z1427,Z1427⟩,⟨(R u126 Z2386 126),Z6464,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3357,(R Z7440 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z705,Z4956,Z705,Z705⟩,⟨(R Z1791 u51 51),Z5626,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨Z2590,Z6753,Z2590,Z2590⟩,⟨Z3615,Z7727,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,(R Z5129 u84 84),Z1027,Z1027⟩,⟨Z2083,Z5832,Z2083,Z2083⟩,⟨(R u63 Z2834 63),(R (R Z6939 u80 80) u99 99),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4369 u29 29) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1203,Z5292,Z1203,Z1203⟩,⟨Z2250,Z6224,Z2250,Z2250⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7265 u99 99),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4610,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u31 Z1614 31),(R (R Z5543 u29 29) u93 93),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2429,(R Z6548 u28 28),Z2429,Z2429⟩,⟨Z3417,(R Z7485 u80 80),Z3417,Z3417⟩⟩,⟨⟨Z762,(R (R Z4977 u29 29) u93 93),Z762,Z762⟩,⟨(R u40 Z1837 40),Z5668,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u115 (R Z2660 u99 99) 115),(R (R Z6783 u28 28) u80 80),(R u115 (R Z2660 u99 99) 115),(R u115 (R Z2660 u99 99) 115)⟩,⟨Z3658,(R Z7767 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3927,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1081,(R Z5175 u84 84),Z1081,Z1081⟩,⟨(R u121 Z2128 121),Z5968,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u40 Z2890 40),Z7033,(R u40 Z2890 40),(R u40 Z2890 40)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4397 u29 29) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5428 u29 29) u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u76 Z2281 76),(R Z6296 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3195 126),(R Z7303 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z621,Z4679,Z621,Z621⟩,⟨(R u65 Z1704 65),(R (R Z5564 u29 29) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u40 Z2463 40),Z6668,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3458,(R Z7589 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z845 65),Z5012,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1895 u38 38),Z5694,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2686,Z6814,Z2686,Z2686⟩,⟨Z3713,Z7850,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,Z5040,Z909,Z909⟩,⟨(R (R u102 Z1974 102) u104 104),Z5772,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2761,Z6859,Z2761,Z2761⟩⟩,⟨⟨(R Z270 u38 38),(R Z4151 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1132 7),(R (R Z5228 u29 29) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2188 u122 122),Z6052,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2955 121),(R Z7152 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 Z472 90),Z4445,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1375,Z5473,Z1375,Z1375⟩,⟨Z2346,Z6400,Z2346,Z2346⟩,⟨Z3322,Z7392,Z3322,Z3322⟩⟩,⟨⟨Z667,Z4924,Z667,Z667⟩,⟨Z1754,Z5610,Z1754,Z1754⟩,⟨(R u121 (R u115 Z2544 115) 121),Z6734,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,⟨Z3524,Z7683,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z974,(R (R (R Z5107 u29 29) u84 84) u93 93),Z974,Z974⟩,⟨(R u71 Z2023 71),Z5803,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2807 126),(R Z6891 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4239,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,Z5269,Z1182,Z1182⟩,⟨(R Z2236 u99 99),Z6160,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7208 u99 99),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z519,Z4562,Z519,Z519⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5517 u29 29) u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u126 Z2393 126),Z6484,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3375,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z714 7),Z4960,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1821,Z5634,Z1821,Z1821⟩,⟨Z2602,Z6760,Z2602,Z2602⟩,⟨Z3620,(R Z7744 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1049 u29 29),(R Z5136 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u57 Z2093 57),Z5847,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u115 Z2852 115),(R Z6961 u28 28),(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4374 u29 29) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1217,Z5300,Z1217,Z1217⟩,⟨Z2259,Z6240,Z2259,Z2259⟩,⟨Z3115,(R Z7276 u99 99),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z588 76),Z4624,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R Z5548 u29 29) u93 93),(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R (R Z1653 u80 80) u94 94) u95 95)⟩,⟨Z2438,(R Z6568 u28 28),Z2438,Z2438⟩,⟨Z3427,(R Z7512 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z780 u12 12),Z4983,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1860,Z5673,Z1860,Z1860⟩,⟨(R u115 (R Z2664 u99 99) 115),(R Z6789 u80 80),(R u115 (R Z2664 u99 99) 115),(R u115 (R Z2664 u99 99) 115)⟩,⟨Z3668,(R Z7819 u99 99),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3967,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1097,(R Z5190 u84 84),Z1097,Z1097⟩,⟨Z2147,Z5984,Z2147,Z2147⟩,⟨Z2909,(R Z7058 u28 28),Z2909,Z2909⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4407 u29 29) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),Z5434,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2287 76),(R (R Z6312 u28 28) u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3202 126),(R Z7325 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z632,Z4684,Z632,Z632⟩,⟨Z1720,(R (R Z5570 u29 29) u93 93),Z1720,Z1720⟩,⟨Z2481,Z6708,Z2481,Z2481⟩,⟨Z3472,(R Z7594 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z853 65),Z5017,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1900 102),Z5703,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u115 Z2697 115),(R Z6822 u99 99),(R u115 Z2697 115),(R u115 Z2697 115)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z868,Z5023,Z868,Z868⟩,⟨Z1923,Z5757,Z1923,Z1923⟩,⟨Z2706,Z6833,Z2706,Z2706⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4086,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,Z5213,Z1103,Z1103⟩,⟨Z2160,Z6005,Z2160,Z2160⟩,⟨(R Z2925 u104 104),(R Z7088 u99 99),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4413 u29 29) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5446,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2316 u61 61),(R Z6340 u80 80),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3301 126),Z7350,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4716,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u102 Z1739 102),(R (R Z5582 u29 29) u93 93),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R Z2504 u80 80) u104 104),Z6717,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3498,(R Z7615 u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,(R Z5065 u84 84),Z928,Z928⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5784,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2770,(R Z6865 u99 99),Z2770,Z2770⟩⟩,⟨⟨Z290,(R Z4182 u84 84),Z290,Z290⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5235,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2204,Z6092,Z2204,Z2204⟩,⟨(R u121 Z2960 121),(R Z7181 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4463,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1391,Z5482,Z1391,Z1391⟩,⟨(R u62 Z2360 62),(R Z6424 u99 99),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3328,(R (R Z7413 u28 28) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z683,Z4930,Z683,Z683⟩,⟨Z1762,Z5617,Z1762,Z1762⟩,⟨Z2560,Z6742,Z2560,Z2560⟩,⟨Z3545,(R Z7694 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z986,(R (R (R Z5113 u29 29) u84 84) u93 93),Z986,Z986⟩,⟨(R u40 Z2049 40),Z5814,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u126 Z2816 126),(R Z6922 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4322,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1194,Z5278,Z1194,Z1194⟩,⟨(R Z2241 u99 99),Z6184,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u121 (R u115 Z3058 115) 121),(R Z7241 u99 99),(R u121 (R u115 Z3058 115) 121),(R u121 (R u115 Z3058 115) 121)⟩⟩,⟨⟨Z535,Z4579,Z535,Z535⟩,⟨(R u63 (R u31 Z1560 31) 63),(R (R Z5524 u29 29) u93 93),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u63 Z2407 63),(R Z6508 u99 99),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3384,(R (R Z7470 u80 80) u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4969 u29 29) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1827,Z5647,Z1827,Z1827⟩,⟨(R Z2612 u122 122),(R Z6772 u99 99),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3641,(R (R Z7753 u28 28) u99 99),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3884,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u93 93),(R Z5155 u84 84),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u121 Z2115 121),Z5860,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u115 Z2863 115),(R Z6995 u28 28),(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4389 u29 29) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1230 u84 84),(R (R Z5419 u29 29) u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u76 Z2272 76),Z6264,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7288,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z596 76),Z4649,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1663 1),(R (R Z5555 u29 29) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2451 u127 127),(R Z6632 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3445,(R Z7546 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z814 1),Z4989,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1869 u99 99) u104 104),Z5680,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2679,Z6802,Z2679,Z2679⟩,⟨Z3692,(R Z7830 u99 99),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3759,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z888 u26 26),Z5030,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1959 102),Z5762,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2735,(R (R Z6841 u28 28) u99 99),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4114,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1118,Z5218,Z1118,Z1118⟩,⟨Z2173,Z6024,Z2173,Z2173⟩,⟨(R Z2929 u104 104),(R Z7118 u28 28),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨Z436,Z4423,Z436,Z436⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5452,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2321 u61 61),Z6356,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3305 126),(R Z7360 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z654,(R Z4908 u84 84),Z654,Z654⟩,⟨(R u102 Z1744 102),Z5591,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u57 Z2512 57),Z6723,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3505,(R (R Z7645 u28 28) u99 99),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3825,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z942 u51 51),(R Z5092 u84 84),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R u7 Z1992 7),Z5792,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2781 62),Z6871,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z294,Z4206,Z294,Z294⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5240,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2210,(R Z6112 u80 80),Z2210,Z2210⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7191 u80 80),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u90 Z486 90),Z4487,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5495,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u126 Z2380 126),Z6444,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3352,(R (R Z7434 u28 28) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4952 u29 29) u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1788 u51 51),Z5622,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨Z2584,(R Z6749 u80 80),Z2584,Z2584⟩,⟨Z3610,(R Z7715 u99 99),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z995 u28 28),(R Z5119 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u40 (R Z2053 u38 38) 40),Z5821,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨Z2828,Z6929,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z328 71),Z4359,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1199,Z5286,Z1199,Z1199⟩,⟨Z2245,(R Z6208 u99 99),Z2245,Z2245⟩,⟨(R Z3092 u64 64),(R (R Z7250 u28 28) u99 99),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z575 76),Z4596,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u63 (R u31 Z1572 31) 63),(R (R Z5529 u29 29) u93 93),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨(R u63 Z2415 63),Z6528,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3390,(R Z7475 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4973 u29 29) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1833,Z5664,Z1833,Z1833⟩,⟨(R u115 Z2648 115),(R Z6779 u80 80),(R u115 Z2648 115),(R u115 Z2648 115)⟩,⟨Z3647,(R Z7764 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3915,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R Z5165 u84 84),Z1077,Z1077⟩,⟨(R u121 Z2123 121),Z5960,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u40 Z2881 40),Z7026,(R u40 Z2881 40),(R u40 Z2881 40)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4394 u29 29) u93 93),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R Z1234 u84 84),(R (R Z5424 u29 29) u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u76 Z2277 76),Z6284,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u62 Z3192 62),(R Z7295 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z603,Z4662,Z603,Z603⟩,⟨(R u65 Z1694 65),(R (R Z5560 u29 29) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2455,(R Z6652 u99 99),Z2455,Z2455⟩,⟨Z3452,(R Z7568 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z830 1),Z4995,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1888,Z5687,Z1888,Z1888⟩,⟨Z2683,Z6810,Z2683,Z2683⟩,⟨Z3708,Z7838,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 Z899 90),Z5036,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5768,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R Z2744 u61 61),(R Z6846 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z247,(R (R (R Z4136 u29 29) u84 84) u93 93),Z247,Z247⟩,⟨(R Z1127 u94 94),(R (R Z5225 u29 29) u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2185 u122 122),Z6040,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2945 57),(R Z7135 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4439,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u31 Z1358 31),Z5467,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2342,Z6380,Z2342,Z2342⟩,⟨Z3318,(R Z7379 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z663,(R Z4919 u84 84),Z663,Z663⟩,⟨(R u102 Z1751 102),Z5596,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u121 Z2538 121),Z6730,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3519,(R Z7669 u99 99),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5102 u29 29) u84 84) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1997 7),Z5798,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2800 126),Z6880,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4226,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),Z5252,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2221,(R Z6144 u99 99),Z2221,Z2221⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7199 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z515 u12 12),Z4554,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u76 Z1430 76),(R (R Z5513 u29 29) u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6468 u99 99),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3359,(R Z7441 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z707 7),Z4957,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,Z5628,Z1818,Z1818⟩,⟨Z2596,(R Z6754 u28 28),Z2596,Z2596⟩,⟨Z3617,Z7728,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1044 u29 29),(R Z5131 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2086 57),Z5839,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 Z2839 63),(R Z6942 u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4370 u29 29) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1205,Z5295,Z1205,Z1205⟩,⟨Z2253,Z6228,Z2253,Z2253⟩,⟨Z3104,Z7271,Z3104,Z3104⟩⟩,⟨⟨(R u76 Z582 76),Z4611,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1620,(R (R Z5544 u29 29) u93 93),Z1620,Z1620⟩,⟨Z2431,(R Z6553 u28 28),Z2431,Z2431⟩,⟨Z3422,(R Z7488 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z773,Z4979,Z773,Z773⟩,⟨Z1842,Z5669,Z1842,Z1842⟩,⟨(R u115 Z2661 115),(R Z6785 u80 80),(R u115 Z2661 115),(R u115 Z2661 115)⟩,⟨Z3661,(R Z7799 u99 99),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z164,Z3939,Z164,Z164⟩,⟨Z1082,(R Z5176 u84 84),Z1082,Z1082⟩,⟨Z2131,(R Z5972 u80 80),Z2131,Z2131⟩,⟨(R u40 Z2894 40),Z7035,(R u40 Z2894 40),(R u40 Z2894 40)⟩⟩,⟨⟨Z387,(R (R Z4399 u29 29) u93 93),Z387,Z387⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5429 u29 29) u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u76 Z2283 76),(R Z6300 u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3197 126),(R Z7304 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z623 u29 29),Z4680,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R Z1706 u99 99),(R (R Z5566 u29 29) u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u40 Z2469 40),Z6672,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3469,(R (R Z7590 u28 28) u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z847 65),Z5013,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,Z5695,Z1897,Z1897⟩,⟨(R u115 Z2693 115),Z6815,(R u115 Z2693 115),(R u115 Z2693 115)⟩,⟨Z3716,Z7851,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z910 90),Z5043,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u102 Z1975 102),Z5775,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2764,Z6860,Z2764,Z2764⟩⟩,⟨⟨(R u102 Z286 102),(R Z4162 u84 84),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u7 Z1135 7),(R (R Z5229 u29 29) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2189,Z6056,Z2189,Z2189⟩,⟨(R u121 Z2956 121),(R Z7154 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4447,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1381,Z5474,Z1381,Z1381⟩,⟨Z2348,Z6404,Z2348,Z2348⟩,⟨Z3324,Z7393,Z3324,Z3324⟩⟩,⟨⟨Z675,Z4925,Z675,Z675⟩,⟨(R u102 Z1755 102),Z5611,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u121 (R u115 Z2547 115) 121),Z6735,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,⟨Z3525,Z7684,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z976,(R (R (R Z5108 u29 29) u84 84) u93 93),Z976,Z976⟩,⟨(R u40 Z2035 40),Z5804,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u126 Z2809 126),(R Z6894 u99 99),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4314 u29 29) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1187,Z5270,Z1187,Z1187⟩,⟨(R Z2237 u99 99),Z6168,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7217 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z522 76),Z4564,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 Z1515 62),(R (R Z5518 u29 29) u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6488,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3376,(R (R Z7449 u28 28) u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z716 7),Z4963,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,Z5635,Z1822,Z1822⟩,⟨(R Z2607 u122 122),Z6761,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3632,(R Z7746 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1053,(R Z5148 u84 84),Z1053,Z1053⟩,⟨(R u57 Z2095 57),Z5848,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2854,(R Z6972 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4376 u29 29) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1223,Z5307,Z1223,Z1223⟩,⟨(R Z2264 u12 12),Z6244,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3117,(R Z7277 u99 99),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z592 76),Z4625,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u95 95),(R (R Z5549 u29 29) u93 93),(R (R (R Z1655 u80 80) u94 94) u95 95),(R (R (R Z1655 u80 80) u94 94) u95 95)⟩,⟨Z2440,(R Z6604 u99 99),Z2440,Z2440⟩,⟨Z3428,(R Z7515 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R Z781 u12 12),Z4984,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1864,Z5674,Z1864,Z1864⟩,⟨(R u115 (R Z2665 u99 99) 115),(R Z6790 u80 80),(R u115 (R Z2665 u99 99) 115),(R u115 (R Z2665 u99 99) 115)⟩,⟨Z3670,(R Z7822 u99 99),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4064,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1098,(R (R Z5208 u29 29) u93 93),Z1098,Z1098⟩,⟨Z2151,Z5988,Z2151,Z2151⟩,⟨Z2911,Z7064,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4408 u29 29) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1316 90),Z5435,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u76 Z2288 76),(R Z6320 u80 80),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3207 126),(R Z7333 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z638,Z4688,Z638,Z638⟩,⟨Z1726,(R (R Z5573 u29 29) u93 93),Z1726,Z1726⟩,⟨Z2486,Z6713,Z2486,Z2486⟩,⟨Z3475,(R Z7595 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z854 65),Z5018,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1902 102),Z5705,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u115 Z2698 115),Z6826,(R u115 Z2698 115),(R u115 Z2698 115)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z877,Z5025,Z877,Z877⟩,⟨(R u102 Z1955 102),Z5758,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2718 u84 84),Z6835,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4090,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,Z5214,Z1105,Z1105⟩,⟨Z2161,Z6008,Z2161,Z2161⟩,⟨Z2926,(R Z7097 u28 28),Z2926,Z2926⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4415 u29 29) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5447,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2318 u61 61),(R Z6344 u80 80),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3302 126),(R (R Z7355 u28 28) u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4722,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1740,(R (R Z5584 u29 29) u93 93),Z1740,Z1740⟩,⟨(R (R Z2505 u80 80) u104 104),Z6718,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3500,(R Z7616 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,(R (R (R Z5088 u29 29) u84 84) u93 93),Z938,Z938⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5786,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2772,(R Z6866 u99 99),Z2772,Z2772⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4197 u29 29) u93 93),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1145 7),Z5237,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,Z6100,Z2207,Z2207⟩,⟨(R u121 Z2961 121),Z7184,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4474,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R Z1392 u95 95),Z5485,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u62 Z2364 62),Z6428,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3335,(R (R Z7416 u80 80) u99 99),Z3335,Z3335⟩⟩,⟨⟨Z687,Z4931,Z687,Z687⟩,⟨Z1767,Z5618,Z1767,Z1767⟩,⟨Z2576,Z6744,Z2576,Z2576⟩,⟨Z3547,(R Z7695 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,(R Z5115 u84 84),Z989,Z989⟩,⟨(R u40 Z2050 40),Z5817,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6925 u99 99),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4339,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1195,Z5279,Z1195,Z1195⟩,⟨Z2242,Z6188,Z2242,Z2242⟩,⟨(R u121 (R u115 Z3059 115) 121),Z7245,(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨Z538,Z4582,Z538,Z538⟩,⟨(R u63 (R u31 Z1562 31) 63),(R (R Z5525 u29 29) u93 93),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R u63 Z2409 63),Z6512,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3385,(R (R Z7471 u80 80) u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R (R Z4970 u29 29) u93 93),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1828,Z5648,Z1828,Z1828⟩,⟨(R u115 Z2643 115),Z6775,(R u115 Z2643 115),(R u115 Z2643 115)⟩,⟨Z3642,(R Z7756 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3885,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1074 u93 93),(R Z5158 u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2117 121),Z5869,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u115 Z2864 115),(R Z6999 u28 28),(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4391 u29 29) u93 93),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1231 u84 84),(R (R Z5421 u29 29) u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2273,(R Z6268 u99 99),Z2273,Z2273⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7289,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4650,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u1 Z1666 1),(R (R Z5556 u29 29) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2452 u127 127),(R Z6640 u99 99),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3446,(R Z7548 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z817 1),Z4992,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1870 u104 104),Z5681,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2680,Z6803,Z2680,Z2680⟩,⟨Z3694,(R Z7831 u99 99),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z889 u26 26),Z5032,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1960 102),Z5764,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2740 u61 61),(R Z6842 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,Z5219,Z1121,Z1121⟩,⟨Z2177,Z6028,Z2177,Z2177⟩,⟨(R Z2930 u104 104),Z7126,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨Z440,Z4424,Z440,Z440⟩,⟨Z1341,Z5464,Z1341,Z1341⟩,⟨Z2334,Z6360,Z2334,Z2334⟩,⟨(R u126 Z3306 126),(R Z7361 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z655,(R Z4912 u84 84),Z655,Z655⟩,⟨Z1746,Z5592,Z1746,Z1746⟩,⟨(R u57 Z2515 57),(R Z6724 u99 99),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3506,(R Z7649 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z943 u51 51),(R Z5093 u84 84),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u7 Z1993 7),Z5793,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2783 62),Z6872,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4215,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),Z5241,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2212,Z6120,Z2212,Z2212⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7195 u80 80) u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z493,Z4498,Z493,Z493⟩,⟨(R u90 Z1424 90),(R (R Z5509 u29 29) u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6448,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3353,(R (R Z7437 u80 80) u99 99),Z3353,Z3353⟩⟩,⟨⟨(R Z703 u94 94),Z4953,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1789 u51 51),Z5623,(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨Z2585,Z6750,Z2585,Z2585⟩,⟨Z3611,(R Z7716 u99 99),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z996 u28 28),(R Z5124 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u40 (R Z2054 u38 38) 40),Z5824,(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨Z2829,Z6931,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z329 71),Z4362,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1200,Z5288,Z1200,Z1200⟩,⟨Z2247,Z6212,Z2247,Z2247⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7254 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),Z4599,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u31 (R Z1574 u29 29) 31),(R (R Z5530 u29 29) u93 93),(R u31 (R Z1574 u29 29) 31),(R u31 (R Z1574 u29 29) 31)⟩,⟨Z2423,Z6532,Z2423,Z2423⟩,⟨Z3413,(R Z7483 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R (R Z4975 u29 29) u93 93),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨(R u40 Z1835 40),Z5665,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u115 Z2652 115),(R Z6780 u80 80),(R u115 Z2652 115),(R u115 Z2652 115)⟩,⟨Z3649,(R Z7765 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3918 u29 29) u93 93),Z141,Z141⟩,⟨Z1078,(R Z5169 u84 84),Z1078,Z1078⟩,⟨(R u121 Z2125 121),Z5961,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u40 Z2884 40),Z7031,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4395 u29 29) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R (R Z5425 u29 29) u93 93),Z1235,Z1235⟩,⟨(R u76 Z2278 76),Z6288,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u62 Z3193 62),(R (R Z7297 u28 28) u80 80),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z606,Z4663,Z606,Z606⟩,⟨(R u65 Z1695 65),(R (R Z5562 u29 29) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u40 Z2459 40),Z6660,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3455,(R Z7578 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z840 65),Z4998,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1893 u38 38),Z5689,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2684,(R Z6811 u99 99),Z2684,Z2684⟩,⟨Z3710,Z7839,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 Z907 90),Z5038,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5770,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z2745 u61 61),(R Z6856 u99 99),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z268,(R Z4137 u84 84),Z268,Z268⟩,⟨(R Z1128 u94 94),(R (R Z5226 u29 29) u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2186 u122 122),(R Z6044 u80 80),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7136 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4440,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u31 Z1359 31),Z5470,(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨Z2344,Z6392,Z2344,Z2344⟩,⟨Z3319,(R Z7380 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z664,Z4922,Z664,Z664⟩,⟨Z1752,Z5608,Z1752,Z1752⟩,⟨(R u121 Z2541 121),Z6731,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3521,(R Z7671 u99 99),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3833,Z35,Z35⟩,⟨Z971,(R (R (R Z5103 u29 29) u84 84) u93 93),Z971,Z971⟩,⟨(R u71 Z2018 71),Z5799,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2803 126),Z6881,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4227,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z5255,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2222,Z6148,Z2222,Z2222⟩,⟨(R u57 Z3021 57),(R Z7200 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4555,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5514 u29 29) u93 93),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u126 Z2390 126),Z6472,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3372,(R Z7442 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z710 7),Z4958,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u40 Z1819 40),Z5629,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2598,Z6756,Z2598,Z2598⟩,⟨Z3618,Z7729,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3877,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,(R Z5132 u84 84),Z1046,Z1046⟩,⟨(R u57 Z2089 57),Z5840,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 Z2840 63),(R Z6945 u80 80),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4371 u29 29) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1206,Z5296,Z1206,Z1206⟩,⟨Z2254,Z6232,Z2254,Z2254⟩,⟨Z3107,(R Z7274 u99 99),Z3107,Z3107⟩⟩,⟨⟨(R u76 Z586 76),Z4614,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5545 u29 29) u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2432,(R Z6560 u28 28),Z2432,Z2432⟩,⟨Z3424,(R Z7491 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z774,Z4981,Z774,Z774⟩,⟨Z1858,Z5670,Z1858,Z1858⟩,⟨(R u115 (R Z2662 u99 99) 115),(R (R Z6786 u80 80) u99 99),(R u115 (R Z2662 u99 99) 115),(R u115 (R Z2662 u99 99) 115)⟩,⟨Z3663,(R Z7800 u99 99),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3947,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1087,(R Z5180 u84 84),Z1087,Z1087⟩,⟨Z2136,Z5976,Z2136,Z2136⟩,⟨(R u40 Z2897 40),(R Z7046 u99 99),(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4400 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5431,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u76 Z2284 76),(R Z6304 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3198 126),(R Z7306 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z625 u29 29),Z4682,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1712,(R (R Z5568 u29 29) u93 93),Z1712,Z1712⟩,⟨(R u40 Z2472 40),Z6692,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3470,(R Z7591 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z849 65),Z5014,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1898 102),Z5696,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u115 Z2694 115),Z6816,(R u115 Z2694 115),(R u115 Z2694 115)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z913 u84 84),Z5044,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5776,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2766,Z6861,Z2766,Z2766⟩⟩,⟨⟨Z287,(R Z4167 u84 84),Z287,Z287⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z5231 u29 29) u93 93),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2194,Z6060,Z2194,Z2194⟩,⟨(R u121 Z2957 121),(R Z7155 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4448,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R Z1388 u95 95),Z5475,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u62 Z2351 62),Z6408,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3325,Z7394,Z3325,Z3325⟩⟩,⟨⟨Z676,Z4927,Z676,Z676⟩,⟨(R u102 Z1756 102),Z5613,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u121 (R u115 Z2548 115) 121),(R Z6738 u28 28),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,⟨Z3528,(R (R Z7690 u28 28) u99 99),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z977,(R (R (R Z5109 u29 29) u84 84) u93 93),Z977,Z977⟩,⟨(R u40 Z2036 40),Z5805,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6897,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4315 u29 29) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1189,Z5271,Z1189,Z1189⟩,⟨Z2238,Z6172,Z2238,Z2238⟩,⟨(R u121 (R u115 Z3046 115) 121),(R Z7220 u99 99),(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4565,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 Z1516 62),(R (R Z5519 u29 29) u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2401,Z6492,Z2401,Z2401⟩,⟨Z3378,(R (R Z7451 u28 28) u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4964,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u40 Z1823 40),Z5636,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2608 u122 122),Z6762,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3633,(R (R Z7750 u28 28) u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨Z1056,(R Z5150 u84 84),Z1056,Z1056⟩,⟨(R u57 Z2097 57),Z5850,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2855,Z6976,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4382 u29 29) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1224,Z5308,Z1224,Z1224⟩,⟨(R Z2267 u12 12),Z6248,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3119 u122 122),Z7279,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4627,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u95 95),(R (R Z5551 u29 29) u93 93),(R (R (R Z1656 u80 80) u94 94) u95 95),(R (R (R Z1656 u80 80) u94 94) u95 95)⟩,⟨(R Z2448 u127 127),Z6616,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3430,(R (R Z7524 u28 28) u99 99),Z3430,Z3430⟩⟩,⟨⟨(R Z783 u12 12),Z4985,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1865 u99 99) u104 104),Z5676,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2666,(R Z6791 u80 80),Z2666,Z2666⟩,⟨Z3689,(R Z7827 u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4067 u29 29) u93 93),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1099,Z5209,Z1099,Z1099⟩,⟨Z2154,(R Z5992 u28 28),Z2154,Z2154⟩,⟨Z2913,(R (R Z7072 u28 28) u80 80),Z2913,Z2913⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4409 u29 29) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1317 90),Z5437,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2289,(R (R Z6324 u80 80) u99 99),Z2289,Z2289⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7340,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R Z646 u93 93),Z4710,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1732,(R (R Z5574 u29 29) u93 93),Z1732,Z1732⟩,⟨(R Z2501 u104 104),Z6714,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3488,(R Z7596 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z856 65),Z5019,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1903 102),Z5753,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u115 Z2700 115),(R Z6829 u28 28),(R u115 Z2700 115),(R u115 Z2700 115)⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32658 ok32658)
