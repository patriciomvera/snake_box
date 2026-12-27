import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s21817 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 119856096297044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 105560230494272) (lf 29140078338053) (lf 29140078338053)) (node (lf 16040730831) (lf 909828290939273254) (lf 16040730831) (lf 16040730831)) (lf 3178761)) (node (node (lf 81000834017446539126980612) (lf 837755299711893532) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 1103472077786349576) (lf 4228243499) (lf 4228243499)) (lf 15101305051) (lf 3547567)) (node (node (lf 46732801187861) (lf 126450682986536) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992669) (lf 108863463317574) (lf 12684992669) (lf 12684992669)) (lf 131407277777063) (lf 3506553)) (node (node (lf 121506840682645) (lf 1026926274868150324) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027736550504854511622) (lf 972891878654083092) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 2007267) (lf 1116987273641295879))) (node (node (node (lf 1409359877) (lf 136348770959446) (lf 1409359877) (lf 1409359877)) (node (lf 15503515811) (lf 112157300260940) (lf 15503515811) (lf 15503515811)) (node (lf 15101206733) (lf 114361558761552) (lf 15101206733) (lf 15101206733)) (lf 3293463)) (node (node (lf 647215) (lf 981870487788011548) (lf 647215) (lf 647215)) (node (lf 864788446912544912) (lf 96766419492876) (lf 864788446912544912) (lf 864788446912544912)) (lf 1008928926708908190) (lf 3424597)) (node (node (lf 14564139159) (lf 1117018059967332392) (lf 14564139159) (lf 14564139159)) (node (lf 12819325087) (lf 1103496271471706186) (lf 12819325087) (lf 12819325087)) (lf 8121032805) (lf 85771235426332)) (node (node (lf 14966595743) (lf 126450683002932) (lf 14966595743) (lf 14966595743)) (node (lf 15638143185) (lf 8560226081394077073430) (lf 15638143185) (lf 15638143185)) (lf 7986798679) (lf 125351036878859))) (node (node (node (lf 13221798021) (lf 1117015862219309152) (lf 13221798021) (lf 13221798021)) (node (lf 96218878664867) (lf 1117012562409111636) (lf 96218878664867) (lf 96218878664867)) (node (lf 1531287650685304900) (lf 1044949475108126800) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3408169)) (node (node (lf 7600842271574581133446) (lf 1116987273641295912) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416606375) (lf 134702523695130) (lf 12416606375) (lf 12416606375)) (lf 9445746396616225063072) (lf 3490145)) (node (node (lf 1269787) (lf 864785692227010604) (lf 1269787) (lf 1269787)) (node (lf 9445602264933595545760) (lf 828747003226963980) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15906676909) (lf 9328558120)) (node (node (lf 15100813471) (lf 9150449853951027707962) (lf 15100813471) (lf 15100813471)) (node (lf 927853687049044106) (lf 118759068221466) (lf 927853687049044106) (lf 927853687049044106)) (lf 2105533) (lf 102263910203450))) (node (node (node (lf 1187977) (lf 918820090991149084) (lf 1187977) (lf 1187977)) (node (lf 97318390292621) (lf 136347495776342) (lf 97318390292621) (lf 97318390292621)) (lf 12765696389844703002698) (lf 3359035)) (node (node (lf 14027202705) (lf 102261695397928) (lf 14027202705) (lf 14027202705)) (node (lf 11585104751532957909034) (lf 1103490771363348516) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 13134604253569890156580) (lf 3539307)) (node (node (lf 6862900449933387776138) (lf 981879283881033772) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235375299) (lf 8560181039900245147660) (lf 15235375299) (lf 15235375299)) (lf 202317522337872) (lf 126452897726504)) (node (node (lf 3422871587) (lf 981886980462428218) (lf 3422871587) (lf 3422871587)) (node (lf 8117504253868195217548) (lf 1044953871544025120) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2105593) (lf 105562176667712)))) (node (node (node (node (lf 1335429) (lf 7114227723) (lf 1335429) (lf 1335429)) (node (lf 94569074278532) (lf 1035933474257289280) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972615) (lf 891809494651682858) (lf 14966972615) (lf 14966972615)) (lf 3178765)) (node (node (lf 112710479126669) (lf 918820091662532636) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702699) (lf 101164197568520) (lf 11879702699) (lf 11879702699)) (lf 15101304989) (lf 3211591)) (node (node (lf 85771907383428) (lf 125351037157416) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738356244511) (lf 14496956539) (lf 35738356244511) (lf 35738356244511)) (lf 1071984270166999238) (lf 3375485)) (node (node (lf 8117414157133615939724) (lf 112155958018100) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14027382981) (lf 7010456384819777716246) (lf 14027382981) (lf 14027382981)) (lf 1859763) (lf 102263909990452))) (node (node (node (lf 2483134469) (lf 1117012563415990362) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 9150566957436944203852) (lf 57727112241189) (lf 57727112241189)) (node (lf 1008921229322190992) (lf 118760544796742) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3375389)) (node (node (lf 1302673) (lf 8486529180390187106332) (lf 1302673) (lf 1302673)) (node (lf 105564995960976) (lf 1103509461450686476) (lf 105564995960976) (lf 105564995960976)) (lf 193520556818464) (lf 3359063)) (node (node (lf 12416360585) (lf 864785690750517292) (lf 12416360585) (lf 12416360585)) (node (lf 1564847) (lf 792723703497785352) (lf 1564847) (lf 1564847)) (lf 13282196222757368004648) (lf 864776894657298443)) (node (node (lf 14966579351) (lf 1117012562409111604) (lf 14966579351) (lf 14966579351)) (node (lf 1044949476048404616) (lf 6125057707475405668378) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 206716307161204) (lf 7113965575))) (node (node (node (lf 188423) (lf 1117018059967332359) (lf 188423) (lf 188423)) (node (lf 837765199746654346) (lf 125351439925332) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 52232641372183) (lf 8560181067388035842110) (lf 52232641372183) (lf 52232641372183)) (lf 3375405)) (node (node (lf 5435957261) (lf 5771788328) (lf 5435957261) (lf 5435957261)) (node (lf 12819161239) (lf 134704671178778) (lf 12819161239) (lf 12819161239)) (lf 7181492323) (lf 3391845)) (node (node (lf 50031738740763) (lf 8043699245025388494892) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 6272640659568023879692) (lf 4765294659) (lf 4765294659)) (lf 7449960551) (lf 112159514787880)) (node (node (lf 15100813469) (lf 918836585679126586) (lf 15100813469) (lf 15100813469)) (node (lf 1679437) (lf 972888580521803802) (lf 1679437) (lf 1679437)) (lf 1941725) (lf 1008908580172857402))) (node (node (node (lf 352267) (lf 1035913683047612444) (lf 352267) (lf 352267)) (node (lf 130303739125901) (lf 9150612001129799385178) (lf 130303739125901) (lf 130303739125901)) (lf 104576584825607806998102042) (lf 3506491)) (node (node (lf 1812111379) (lf 1026926274868150312) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276699) (lf 1103509463061299236) (lf 105015911276699) (lf 105015911276699)) (lf 125909316706469) (lf 3441009)) (node (node (lf 1286173) (lf 9150611975841031946284) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 792716007721582612) (lf 55531042086981) (lf 55531042086981)) (lf 958515) (lf 9329000488)) (node (node (lf 15235063971) (lf 1008908578226700346) (lf 15235063971) (lf 15235063971)) (node (lf 8707854109071898083468) (lf 101166882258980) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17249018049) (lf 105560230330379)))) (node (node (node (node (lf 1335435) (lf 136348770959444) (lf 1335435) (lf 1335435)) (node (lf 125355869642884) (lf 9150566950839874437184) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436465229) (lf 909828291207708714) (lf 5436465229) (lf 5436465229)) (lf 3211535)) (node (node (lf 112711552835717) (lf 85767679016988) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 118756383612936) (lf 11745452199) (lf 11745452199)) (lf 53332690034775) (lf 3342663)) (node (node (lf 1302679) (lf 1026940568519524392) (lf 1302679) (lf 1302679)) (node (lf 106115691405487) (lf 134703329247300) (lf 106115691405487) (lf 106115691405487)) (lf 1071983720075411622) (lf 3473789)) (node (node (lf 2214846487) (lf 1117004865827602484) (lf 2214846487) (lf 2214846487)) (node (lf 15638077639) (lf 855780696290476054) (lf 15638077639) (lf 15638077639)) (lf 991349) (lf 5637570571))) (node (node (node (lf 9463472261) (lf 1026943867054456843) (lf 9463472261) (lf 9463472261)) (node (lf 1333122667058085924) (lf 1117004865827848268) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 6107619411) (lf 1044946176036372554) (lf 6107619411) (lf 6107619411)) (lf 3490077)) (node (node (lf 1433739) (lf 1116978477548781596) (lf 1433739) (lf 1433739)) (node (lf 1532083) (lf 1103509461987557396) (lf 1532083) (lf 1532083)) (lf 123710025212113) (lf 3440987)) (node (node (lf 14563942537) (lf 1008900880973856812) (lf 14563942537) (lf 14563942537)) (node (lf 175926223028256) (lf 792727002032717832) (lf 175926223028256) (lf 175926223028256)) (lf 16712016101) (lf 85769020735499)) (node (node (lf 53330676293661) (lf 1117015860944044084) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 7231871359099246788634) (lf 1663051) (lf 1663051)) (lf 1153058410180837560) (lf 136347495333895))) (node (node (node (lf 1237127) (lf 126450951569419) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 1026940568519524438) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104419007622332438) (lf 8560226107782356140102) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3506477)) (node (node (lf 9731940489) (lf 126450682724392) (lf 9731940489) (lf 9731940489)) (node (lf 104465954029718) (lf 1103486373048336416) (lf 104465954029718) (lf 104465954029718)) (lf 15504023779) (lf 3539301)) (node (node (lf 87421711769747) (lf 1008900880974118956) (lf 87421711769747) (lf 87421711769747)) (node (lf 13356277955) (lf 7305658327697637818380) (lf 13356277955) (lf 13356277955)) (lf 7449927727) (lf 9328836648)) (node (node (lf 15100813457) (lf 1026922976333430842) (lf 15100813457) (lf 15100813457)) (node (lf 44535388872717) (lf 7305658338692754096160) (lf 44535388872717) (lf 44535388872717)) (lf 17248936127) (lf 1035930175722176523))) (node (node (node (lf 1400971) (lf 9150359765465805717532) (lf 1400971) (lf 1400971)) (node (lf 6936768500368374268044) (lf 9150621011627589025888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 122610245066907) (lf 3309887)) (node (node (lf 14161191059) (lf 112155823800360) (lf 14161191059) (lf 14161191059)) (node (lf 855787295844155546) (lf 909820591069544490) (lf 855787295844155546) (lf 855787295844155546)) (lf 9003074085041039229092) (lf 3359091)) (node (node (lf 18143888187405) (lf 981886979388424244) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311491) (lf 828750302298767380) (lf 125907840311491) (lf 125907840311491)) (lf 974899) (lf 918828887084204043)) (node (node (lf 8338730055520019054755) (lf 9150620990736868098106) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449747535) (lf 8560181053094384680996) (lf 7449747535) (lf 7449747535)) (lf 3285391) (lf 1026932871938015243)))) (node (node (node (node (lf 1597603) (lf 126453166162006) (lf 1597603) (lf 1597603)) (node (lf 10847144904496058220550) (lf 1116998268758081600) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6510223377) (lf 972888581595545642) (lf 6510223377) (lf 6510223377)) (lf 3162391)) (node (node (lf 7527046280383705464964) (lf 1026906483659030556) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 1103472078054785036) (lf 16040452263) (lf 16040452263)) (lf 15101321423) (lf 3490125)) (node (node (lf 10805764233) (lf 1026943867054456872) (lf 10805764233) (lf 10805764233)) (node (lf 1581247) (lf 134705745166440) (lf 1581247) (lf 1581247)) (lf 57731273498665) (lf 123154362793995)) (node (node (lf 4228112407) (lf 136347495596084) (lf 4228112407) (lf 4228112407)) (node (lf 14027366537) (lf 1044931880640380950) (lf 14027366537) (lf 14027366537)) (lf 2040053) (lf 119852807651339))) (node (node (node (lf 11074117765) (lf 123152416636939) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 7114244180) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107586579) (lf 130856380661870) (lf 6107586579) (lf 6107586579)) (lf 3277089)) (node (node (lf 1695879) (lf 94563771711528) (lf 1695879) (lf 1695879)) (node (lf 12550824083) (lf 1103509462121775126) (lf 12550824083) (lf 12550824083)) (lf 8302034753247350751392) (lf 3318163)) (node (node (lf 972865490509791368) (lf 8264979109117012951084) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115691323553) (lf 999917873659625480) (lf 106115691323553) (lf 106115691323553)) (lf 13355992209000575549482) (lf 94560953106443)) (node (node (lf 10805829789) (lf 1117019159478976564) (lf 10805829789) (lf 10805829789)) (node (lf 99740291233317385788735498) (lf 8781397861293667696666) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 25502367860) (lf 864793387331960843))) (node (node (node (lf 9740061023700435124228) (lf 136348502524010) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 164929764409356) (lf 125351439925334) (lf 164929764409356) (lf 164929764409356)) (node (lf 16711950553) (lf 1044953874362597450) (lf 16711950553) (lf 16711950553)) (lf 3424565)) (node (node (lf 10805715081) (lf 102260219002920) (lf 10805715081) (lf 10805715081)) (node (lf 2039993) (lf 96768030056484) (lf 2039993) (lf 2039993)) (lf 15504007331) (lf 3391851)) (node (node (lf 120407060603027) (lf 1116987273641639980) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 7453250294686092181516) (lf 13624729795) (lf 13624729795)) (lf 7449944145) (lf 125351036780551)) (node (node (lf 2617548835) (lf 1026922976333447226) (lf 2617548835) (lf 2617548835)) (node (lf 1495239061920055308) (lf 999895885037682720) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 17181819070) (lf 1116994971229945914))) (node (node (node (lf 42333143932933) (lf 1116978477548339228) (lf 42333143932933) (lf 42333143932933)) (node (lf 8707709974640019669132) (lf 1117019159479009382) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 999920078253867162) (lf 3440961)) (node (node (lf 14161240211) (lf 5772050472) (lf 14161240211) (lf 14161240211)) (node (lf 12685107373) (lf 134702926528574) (lf 12685107373) (lf 12685107373)) (lf 1892455) (lf 3408249)) (node (node (lf 1279039888305586188) (lf 1116994970222805044) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907840311429) (lf 7453232284685629177876) (lf 125907840311429) (lf 125907840311429)) (lf 811091) (lf 1035922481355735084)) (node (node (lf 29140078370853) (lf 105558888316992) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449862223) (lf 118759068319782) (lf 7449862223) (lf 7449862223)) (lf 3449251) (lf 1117004867103031372))))) (node (node (node (node (node (lf 1106053) (lf 123154631229524) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 1116998268757901376) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893198023) (lf 101166882308138) (lf 13893198023) (lf 13893198023)) (lf 3211529)) (node (node (lf 81000834017453136398098442) (lf 9150422815860589019164) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228243495) (lf 134701986676744) (lf 4228243495) (lf 4228243495)) (lf 14832853197) (lf 3195205)) (node (node (lf 46732801122309) (lf 7114227752) (lf 46732801122309) (lf 46732801122309)) (node (lf 864795044787617948) (lf 134703731834954) (lf 864795044787617948) (lf 864795044787617948)) (lf 128108608413863) (lf 3539321)) (node (node (lf 6936696433977169445004) (lf 105560230330420) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15503777987) (lf 1044953870738718740) (lf 15503777987) (lf 15503777987)) (lf 2007251) (lf 1116987274648551468))) (node (node (node (lf 2483101701) (lf 1026940568519524363) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 1117004865827668044) (lf 15503581351) (lf 15503581351)) (node (lf 14027432081) (lf 1044939578966605886) (lf 14027432081) (lf 14027432081)) (lf 3326231)) (node (node (lf 81605370723245044590002182) (lf 9150566931048665137180) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995961004) (lf 134702523580428) (lf 105564995961004) (lf 105564995961004)) (lf 1843297) (lf 3473749)) (node (node (lf 10805747849) (lf 1117019159478976552) (lf 10805747849) (lf 10805747849)) (node (lf 1564859) (lf 1103509465611436106) (lf 1564859) (lf 1564859)) (lf 7047258153) (lf 774704900767711243)) (node (node (lf 10671579287) (lf 7114244148) (lf 10671579287) (lf 10671579287)) (node (lf 15638077577) (lf 1044953870872936470) (lf 15638077577) (lf 15638077577)) (lf 2039929) (lf 125353654517812))) (node (node (node (lf 7231862348606289805445) (lf 1035953265466703883) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102816082665643) (lf 1026943867054456916) (lf 102816082665643) (lf 102816082665643)) (node (lf 1531287650685304852) (lf 127557845844072) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3457321)) (node (node (lf 1187857) (lf 102258474123304) (lf 1187857) (lf 1187857)) (node (lf 12819308711) (lf 909811794976522266) (lf 12819308711) (lf 12819308711)) (lf 1859683) (lf 3514795)) (node (node (lf 32437673631771) (lf 8043645201829859950636) (lf 32437673631771) (lf 32437673631771)) (node (lf 9445602264933595480224) (lf 7453178237092054122508) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15906480301) (lf 102263641554984)) (node (node (lf 123708011454623) (lf 8043699252721969889338) (lf 123708011454623) (lf 123708011454623)) (node (lf 981897982156300426) (lf 7453340374375221149722) (lf 981897982156300426) (lf 981897982156300426)) (lf 2007277) (lf 102260353220619))) (node (node (node (lf 1138699) (lf 981870486713860124) (lf 1138699) (lf 1138699)) (node (lf 130304007577771) (lf 1008926170412744794) (lf 130304007577771) (lf 130304007577771)) (lf 12765696389844703002650) (lf 3391803)) (node (node (lf 7674638256168252833928) (lf 1116994970222805032) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11585104751532957909018) (lf 1103492970386636836) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 13134604255219358924836) (lf 3285391)) (node (node (lf 8043492070650799079562) (lf 9150566939844758159404) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8338874188302428700867) (lf 8781559983183671934988) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 24696914000) (lf 126450682626059)) (node (node (lf 11208532131) (lf 9150566947541339553850) (lf 11208532131) (lf 11208532131)) (node (lf 8707800064226900869260) (lf 792724804888477732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2105569) (lf 105558888153099)))) (node (node (node (node (lf 1597573) (lf 9329000532) (lf 1597573) (lf 1597573)) (node (lf 125355869642914) (lf 105560230510656) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040714439) (lf 909823893161197610) (lf 16040714439) (lf 16040714439)) (lf 3195149)) (node (node (lf 112711552868493) (lf 8412634117704157593628) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 1103486371437723656) (lf 11879702695) (lf 11879702695)) (lf 14832738461) (lf 3227975)) (node (node (lf 1237015) (lf 126450683002920) (lf 1237015) (lf 1237015)) (node (lf 1432179870104141854) (lf 134705745100904) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 1071984270166999206) (lf 3391869)) (node (node (lf 8117414155484147122316) (lf 1008918473160097844) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14564253893) (lf 792721505414021142) (lf 14564253893) (lf 14564253893)) (lf 1728691) (lf 105557411659787))) (node (node (node (lf 4630618117) (lf 1117012562409111563) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 9150593979034708475980) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 1044943977013116998) (lf 1728595) (lf 1728595)) (lf 3391773)) (node (node (lf 1433745) (lf 1026906484061798428) (lf 1433745) (lf 1433745)) (node (lf 105564995944592) (lf 1103472078591655956) (lf 105564995944592) (lf 105564995944592)) (lf 1585320401457250336) (lf 3424599)) (node (node (lf 14563844233) (lf 918828887084269612) (lf 14563844233) (lf 14563844233)) (node (lf 1564831) (lf 828752500516749320) (lf 1564831) (lf 1564831)) (lf 136904835916005) (lf 85767544340491)) (node (node (lf 14966841503) (lf 1026943867054456884) (lf 14966841503) (lf 14966841503)) (node (lf 1044953874094915720) (lf 6272640667264605274138) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 206716307144808) (lf 9060565044))) (node (node (node (lf 319495) (lf 1117018060974129252) (lf 319495) (lf 319495)) (node (lf 837764100167843978) (lf 1117018059967332436) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12618104422856248672326) (lf 972888582937722942) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3391789)) (node (node (lf 2214731785) (lf 119852807651368) (lf 2214731785) (lf 2214731785)) (node (lf 104465954128038) (lf 1103472079396962336) (lf 104465954128038) (lf 104465954128038)) (lf 6913024067) (lf 3424613)) (node (node (lf 50031738707987) (lf 9150503889449974857772) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033730115) (lf 792724803277864972) (lf 5033730115) (lf 5033730115)) (lf 7449960527) (lf 9060384808)) (node (node (lf 106113677893777) (lf 9150503897146556252218) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535388921925) (lf 972891879056736282) (lf 44535388921925) (lf 44535388921925)) (lf 1941693) (lf 1008908577555300363))) (node (node (node (lf 614411) (lf 85769020833820) (lf 614411) (lf 614411)) (node (lf 103915728511141) (lf 9150621008329054142554) (lf 103915728511141) (lf 103915728511141)) (lf 122610379350219) (lf 3522875)) (node (node (lf 1812127763) (lf 1035933474257109032) (lf 1812127763) (lf 1812127763)) (node (lf 102816351084699) (lf 134701986922534) (lf 102816351084699) (lf 102816351084699)) (lf 128108474179749) (lf 3457393)) (node (node (lf 18143888236565) (lf 9150620983040286703660) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953940561512599404548) (lf 6272586620770541846548) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1007735) (lf 136348502523944)) (node (node (lf 11476983971) (lf 9150593969139103825978) (lf 11476983971) (lf 11476983971)) (node (lf 5436465227) (lf 118759068303396) (lf 5436465227) (lf 5436465227)) (lf 17248821441) (lf 1116998269764829248)))) (node (node (node (node (lf 1597579) (lf 125353386082390) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 9150593972437638709312) (lf 1368103) (lf 1368103)) (node (lf 6510223439) (lf 1044936280029069354) (lf 6510223439) (lf 6510223439)) (lf 3244303)) (node (node (lf 112711552966797) (lf 85769021194268) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 1103509461182251016) (lf 12819226795) (lf 12819226795)) (lf 53332690001999) (lf 3195211)) (node (node (lf 10805764245) (lf 1035947767908483112) (lf 10805764245) (lf 10805764245)) (node (lf 106115691405471) (lf 134704134553680) (lf 106115691405471) (lf 106115691405471)) (lf 1908841) (lf 3506557)) (node (node (lf 4228128799) (lf 5772050484) (lf 4228128799) (lf 4228128799)) (node (lf 15638143175) (lf 891809493309505558) (lf 15638143175) (lf 15638143175)) (lf 958565) (lf 9328820276))) (node (node (node (lf 10000343173) (lf 1035951068658057312) (lf 10000343173) (lf 10000343173)) (node (lf 1333122667058069512) (lf 123151745466452) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 5839151171) (lf 118761215885392) (lf 5839151171) (lf 5839151171)) (lf 3522845)) (node (node (lf 1695883) (lf 837764092583575592) (lf 1695883) (lf 1695883)) (node (lf 1466531) (lf 1103472078725873686) (lf 1466531) (lf 1466531)) (lf 123710025212065) (lf 3473755)) (node (node (lf 14564139169) (lf 94565113954348) (lf 14564139169) (lf 14564139169)) (node (lf 175926223028256) (lf 891809492369981448) (lf 175926223028256) (lf 175926223028256)) (lf 136355080093924) (lf 1116978477548142599)) (node (node (lf 53330676293649) (lf 125351439925300) (lf 53330676293649) (lf 53330676293649)) (node (lf 58829979623499) (lf 7305658335394219212826) (lf 58829979623499) (lf 58829979623499)) (lf 1007723) (lf 136348502523956))) (node (node (node (lf 1368199) (lf 1117019160485757030) (lf 1368199) (lf 1368199)) (node (lf 1351104630041640972) (lf 1035947767908483158) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 103367511432038389123694614) (lf 1044953874094161990) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3522861)) (node (node (lf 10805715085) (lf 7113965608) (lf 10805715085) (lf 10805715085)) (node (lf 104465551376534) (lf 118757994225696) (lf 104465551376534) (lf 104465551376534)) (lf 15369789635) (lf 3457383)) (node (node (lf 102815008792731) (lf 94565114216492) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624713411) (lf 7453232280287582666764) (lf 13624713411) (lf 13624713411)) (lf 16040911055) (lf 119856096297000)) (node (node (lf 15101075617) (lf 102261695610938) (lf 15101075617) (lf 15101075617)) (node (lf 1495239061920104516) (lf 7453232291282698944544) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 17248805055) (lf 102263641948218))) (node (node (node (lf 1663115) (lf 1026906483658752028) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488486564) (lf 1117015860944126048) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 122610245001371) (lf 3350935)) (node (node (lf 10403111059) (lf 981896874993221672) (lf 10403111059) (lf 10403111059)) (node (lf 846779546229620890) (lf 1103492970789290026) (lf 846779546229620890) (lf 846779546229620890)) (lf 9003056068993060733092) (lf 3391859)) (node (node (lf 1279039888305635348) (lf 1008908577555300404) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15369609413) (lf 8560027921910960783380) (lf 15369609413) (lf 15369609413)) (lf 1007715) (lf 981879282806915083)) (node (node (lf 1351717) (lf 1116994970223198266) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 8781695104366632828964) (lf 5302214727) (lf 5302214727)) (lf 3293443) (lf 1035940071326973963)))) (node (node (node (node (lf 7158066364012550996100) (lf 7114244107) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794660253702) (lf 112155958083660) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14027448525) (lf 8560199070791429079082) (lf 14027448525) (lf 14027448525)) (lf 3211543)) (node (node (lf 7527046286980976582794) (lf 1035913683047989276) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040583343) (lf 747674511809495052) (lf 16040583343) (lf 16040583343)) (lf 15101321375) (lf 3539277)) (node (node (lf 12416458903) (lf 123152416636968) (lf 12416458903) (lf 12416458903)) (node (lf 12953575599) (lf 909831586185822270) (lf 12953575599) (lf 12953575599)) (lf 8121032807) (lf 126452897726475)) (node (node (lf 6375858207) (lf 119852807929908) (lf 6375858207) (lf 6375858207)) (node (lf 15638143173) (lf 1044936278686892054) (lf 15638143173) (lf 15638143173)) (lf 2007269) (lf 119856096297012))) (node (node (node (lf 13221601413) (lf 123154631311456) (lf 13221601413) (lf 13221601413)) (node (lf 58827831894059) (lf 136347495612500) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698569923) (lf 1071984266475061352) (lf 14698569923) (lf 14698569923)) (lf 3162407)) (node (node (lf 1433759) (lf 981879282806915112) (lf 1433759) (lf 1433759)) (node (lf 1387172460461703204) (lf 1103472078994309146) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 9445746397716005191840) (lf 3408225)) (node (node (lf 972878685320429716) (lf 8412553061706957799468) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115288670369) (lf 828743704692031500) (lf 106115288670369) (lf 106115288670369)) (lf 13355992209000575352874) (lf 94567328481320)) (node (node (lf 106113677910173) (lf 136347495776308) (lf 106113677910173) (lf 106113677910173)) (node (lf 120410416455883) (lf 828755800259641370) (lf 120410416455883) (lf 120410416455883)) (lf 2105589) (lf 864793392365174842))) (node (node (node (lf 1188959098322862084) (lf 136347495776267) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1351104630041640972) (lf 1117018059967332438) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 2040025) (lf 1044953874765250640) (lf 2040025) (lf 2040025)) (lf 3473717)) (node (node (lf 11879456905) (lf 981886979388424232) (lf 11879456905) (lf 11879456905)) (node (lf 16711688377) (lf 134701986906148) (lf 16711688377) (lf 16711688377)) (lf 1876069) (lf 3441003)) (node (node (lf 120409073885339) (lf 8265123224305089069100) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161600707) (lf 909828289194442764) (lf 14161600707) (lf 14161600707)) (lf 202317522337872) (lf 125353386082344)) (node (node (lf 2885984291) (lf 1035930175722405946) (lf 2885984291) (lf 2885984291)) (node (lf 112713566560397) (lf 1044931881311469600) (lf 112713566560397) (lf 112713566560397)) (lf 17181687998) (lf 1116994970222805003))) (node (node (node (lf 42334217805837) (lf 837755298369716252) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 134701181263908) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 999920078253801626) (lf 3473729)) (node (node (lf 7748434236364146507923) (lf 119852807913512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107357) (lf 134703329181764) (lf 12685107357) (lf 12685107357)) (lf 61029808136231) (lf 3424633)) (node (node (lf 88521223397517) (lf 105558753935412) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026932878448541828) (lf 909823891684802580) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 811059) (lf 1035922479140667403)) (node (node (lf 55528357437477) (lf 1008911876090396736) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027448523) (lf 1044931881714122790) (lf 14027448523) (lf 14027448523)) (lf 3482023) (lf 9060401236))))) (node (node (node (node (node (lf 1138821) (lf 125351037141003) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 1008911876090413120) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972619) (lf 855780697632653354) (lf 14966972619) (lf 14966972619)) (lf 3227913)) (node (node (lf 112709673787525) (lf 864776896133988380) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449468967) (lf 96766151057416) (lf 7449468967) (lf 7449468967)) (lf 14832853149) (lf 3227973)) (node (node (lf 10537312403) (lf 136347495596072) (lf 10537312403) (lf 10537312403)) (node (lf 1564735) (lf 134704134488144) (lf 1564735) (lf 1564735)) (lf 131407143526567) (lf 3187075)) (node (node (lf 8117288054694580748428) (lf 1116998268757737524) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15503843527) (lf 5903651740395191353366) (lf 15503843527) (lf 15503843527)) (lf 2007219) (lf 1116987273641295883))) (node (node (node (lf 4630585349) (lf 1035947767908483083) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 1117004865827684428) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123709085556881) (lf 891820490170613828) (lf 123709085556881) (lf 123709085556881)) (lf 3195163)) (node (node (lf 1187979) (lf 1008892085552283676) (lf 1187979) (lf 1187979)) (node (lf 97318457409680) (lf 1103496267310956556) (lf 97318457409680) (lf 97318457409680)) (lf 53332689952801) (lf 3490133)) (node (node (lf 12416458901) (lf 136347495776296) (lf 12416458901) (lf 12416458901)) (node (lf 12819325103) (lf 1103509466014089296) (lf 12819325103) (lf 12819325103)) (lf 66527500738601) (lf 85765396856843)) (node (node (lf 12819095707) (lf 136347495612468) (lf 12819095707) (lf 12819095707)) (node (lf 15638143113) (lf 828750302701420570) (lf 15638143113) (lf 15638143113)) (lf 1693419988264583272) (lf 126452897726516))) (node (node (node (lf 1105927) (lf 125353386131556) (lf 1105927) (lf 1105927)) (node (lf 102815948431523) (lf 123152416637012) (lf 102815948431523) (lf 102815948431523)) (node (lf 12544308434414017740820) (lf 130856380727406) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3522857)) (node (node (lf 1140957193) (lf 105557411659816) (lf 1140957193) (lf 1140957193)) (node (lf 12416508055) (lf 909811795379175450) (lf 12416508055) (lf 12416508055)) (lf 6913040483) (lf 3539297)) (node (node (lf 32437539397651) (lf 8412580083304722071596) (lf 32437539397651) (lf 32437539397651)) (node (lf 9445602264933327044768) (lf 8559982881516640485388) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 130307430383788) (lf 102263909990440)) (node (node (lf 10805813393) (lf 8265060181606887161914) (lf 10805813393) (lf 10805813393)) (node (lf 981896882577490058) (lf 972881983451938842) (lf 981896882577490058) (lf 981896882577490058)) (lf 2007261) (lf 981886979388424203))) (node (node (node (lf 106507) (lf 1008892084880736284) (lf 106507) (lf 106507)) (node (lf 103915460059301) (lf 9150593986731289870426) (lf 103915460059301) (lf 103915460059301)) (lf 12765696389844702937114) (lf 3440955)) (node (node (lf 1204243) (lf 105558753935400) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957843482) (lf 1103496268921569316) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 128108474425509) (lf 3375473)) (node (node (lf 8043618172539944263818) (lf 8412724198492798189612) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1613893) (lf 972891878117212172) (lf 1613893) (lf 1613893)) (lf 958563) (lf 126453166161960)) (node (node (lf 11476967587) (lf 8412724206189379584058) (lf 11476967587) (lf 11476967587)) (node (lf 8707854109071898132620) (lf 828753601907441700) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2105537) (lf 1035933474257109003)))) (node (node (node (node (lf 1335431) (lf 136348502523988) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 1116998268757917760) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040845519) (lf 936845490925469738) (lf 16040845519) (lf 16040845519)) (lf 3244301)) (node (node (lf 95118293049477) (lf 918820093004709916) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 1103496267042521096) (lf 12819243183) (lf 12819243183)) (lf 1008927827197264028) (lf 3260743)) (node (node (lf 1252017190627065862) (lf 7114244136) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1432179320012783646) (lf 127555160989800) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 1044962122311188646) (lf 3416479)) (node (node (lf 8117414157133615890572) (lf 1026932871938015284) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13356277897) (lf 7010483406417541988374) (lf 13356277897) (lf 13356277897)) (lf 134155586912434) (lf 112155286732811))) (node (node (node (lf 2483200005) (lf 1117012563684425818) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 9150611993433217990732) (lf 57727112224777) (lf 57727112224777)) (node (lf 5839167571) (lf 1071965574777389126) (lf 5839167571) (lf 5839167571)) (lf 3440925)) (node (node (lf 1695889) (lf 9150611967044938924060) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 134701986775060) (lf 1466419) (lf 1466419)) (lf 193520556703776) (lf 3359067)) (node (node (lf 14564139157) (lf 94563771777068) (lf 14564139157) (lf 14564139157)) (node (lf 1581121) (lf 792724803009429512) (lf 1581121) (lf 1581121)) (lf 15638257893) (lf 981870486713761803)) (node (node (lf 1318945) (lf 1035951066443415604) (lf 1318945) (lf 1318945)) (node (lf 1044953874766020744) (lf 792724804217389082) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 1153058410180968664) (lf 7113965579))) (node (node (node (lf 581639) (lf 1117018059967332363) (lf 581639) (lf 581639)) (node (lf 837765199679471754) (lf 1117019159478976596) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12617996332616565440534) (lf 1044953873557291070) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3440941)) (node (node (lf 5435957257) (lf 123151745187880) (lf 5435957257) (lf 5435957257)) (node (lf 104465954128022) (lf 96767761621024) (lf 104465954128022) (lf 104465954128022)) (lf 6913024035) (lf 3457381)) (node (node (lf 85231410240267290920763402) (lf 94563772039212) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6644342851) (lf 828753600296828940) (lf 6644342851) (lf 6644342851)) (lf 7449960495) (lf 9328820264)) (node (node (lf 123705863938193) (lf 102260353433658) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535388921869) (lf 1044953871141371930) (lf 44535388921869) (lf 44535388921869)) (lf 1810621) (lf 1008908580441292858))) (node (node (node (lf 1155211) (lf 1116978477548240924) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 1117012562409242714) (lf 97318390243469) (lf 97318390243469)) (lf 122610379350171) (lf 3162431)) (node (node (lf 10403094675) (lf 105560230330408) (lf 10403094675) (lf 10403094675)) (node (lf 855787295844221098) (lf 134704671277094) (lf 855787295844221098) (lf 855787295844221098)) (lf 130307497435301) (lf 3482023)) (node (node (lf 18143888236557) (lf 1116987273641803820) (lf 18143888236557) (lf 18143888236557)) (node (lf 13758931139) (lf 828747003763834900) (lf 13758931139) (lf 13758931139)) (lf 974947) (lf 136348770959400)) (node (node (lf 12013887651) (lf 1026922976736215098) (lf 12013887651) (lf 12013887651)) (node (lf 5436465223) (lf 1044931881579905060) (lf 5436465223) (lf 5436465223)) (lf 3195139) (lf 1116998268757737483)))) (node (node (node (node (lf 1335443) (lf 126452897726550) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 9150611986836148224064) (lf 56628003282983) (lf 56628003282983)) (node (lf 6510223437) (lf 972881984525680682) (lf 6510223437) (lf 6510223437)) (lf 3260687)) (node (node (lf 6346382602072256233604) (lf 1116978477548601372) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 1103466580496564236) (lf 16040452267) (lf 16040452267)) (lf 53332690001951) (lf 3391821)) (node (node (lf 10134659209) (lf 119853881704488) (lf 10134659209) (lf 10134659209)) (node (lf 12953575611) (lf 16443441336) (lf 12953575611) (lf 12953575611)) (lf 7047274597) (lf 3539325)) (node (node (lf 2080595991) (lf 123151745450036) (lf 2080595991) (lf 2080595991)) (node (lf 14564253833) (lf 936845489583292438) (lf 14564253833) (lf 14564253833)) (lf 958549) (lf 9060401204))) (node (node (node (lf 11074084997) (lf 1035951066443415563) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 125351037157460) (lf 1400875) (lf 1400875)) (node (lf 5839151123) (lf 999913478297469008) (lf 5839151123) (lf 5839151123)) (lf 3178785)) (node (node (lf 1302663) (lf 864785690750451752) (lf 1302663) (lf 1302663)) (node (lf 1466515) (lf 134701986791446) (lf 1466515) (lf 1466515)) (lf 141302345490641) (lf 3490139)) (node (node (lf 14564139145) (lf 1116987273641361452) (lf 14564139145) (lf 14564139145)) (node (lf 21475368992) (lf 118759068073992) (lf 21475368992) (lf 21475368992)) (lf 61030076604459) (lf 1116978477548142603)) (node (node (lf 10625612834976808796176) (lf 1117018059967332404) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 58829979639883) (lf 7453232287984164061210) (lf 58829979639883) (lf 58829979639883)) (lf 1007707) (lf 136347495333899))) (node (node (node (lf 1630343) (lf 1117019159478976523) (lf 1630343) (lf 1630343)) (node (lf 164929764409380) (lf 1117012562409111638) (lf 164929764409380) (lf 164929764409380)) (node (lf 16711950553) (lf 8191291228506517274698) (lf 16711950553) (lf 16711950553)) (lf 3375413)) (node (node (lf 11879456909) (lf 136347495333928) (lf 11879456909) (lf 11879456909)) (node (lf 1581241) (lf 1103509462792863776) (lf 1581241) (lf 1581241)) (lf 15369789603) (lf 3309929)) (node (node (lf 120407194837147) (lf 1116987273641623596) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161584323) (lf 792727002301153292) (lf 14161584323) (lf 14161584323)) (lf 16040911023) (lf 123154362794024)) (node (node (lf 123708011454609) (lf 1116994970223018042) (lf 123708011454609) (lf 123708011454609)) (node (lf 1495239061920104460) (lf 891809493980594208) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16040845503) (lf 102261695397899))) (node (node (node (lf 1155085) (lf 1035913683047710748) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 9150621013826612281444) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 120410684874907) (lf 3375425)) (node (node (lf 14161207443) (lf 112157300195368) (lf 14161207443) (lf 14161207443)) (node (lf 855786745484361882) (lf 16443179184) (lf 855786745484361882) (lf 855786745484361882)) (lf 9003074083391570215076) (lf 3252619)) (node (node (lf 1279039888305635340) (lf 1026922976333217844) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13758931077) (lf 6272640663966070390804) (lf 13758931077) (lf 13758931077)) (lf 1007699) (lf 1008900880973791243)) (node (node (lf 24741763391523) (lf 918839882871832640) (lf 24741763391523) (lf 24741763391523)) (node (lf 6375989319) (lf 792727004045983782) (lf 6375989319) (lf 6375989319)) (lf 3318163) (lf 112157300195339)))) (node (node (node (node (lf 1089541) (lf 136348502523990) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 1008918473160163404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123709085573325) (lf 1044953872215113770) (lf 123709085573325) (lf 123709085573325)) (lf 3227927)) (node (node (lf 7527046286980775231620) (lf 85769021210652) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 96766419443724) (lf 106114751783085) (lf 106114751783085)) (lf 14967070927) (lf 3375445)) (node (node (lf 14563942551) (lf 1117015860944044072) (lf 14563942551) (lf 14563942551)) (node (lf 12953575583) (lf 1103492972131467326) (lf 12953575583) (lf 12953575583)) (lf 7047274537) (lf 136348502523915)) (node (node (lf 10805829787) (lf 123151745466420) (lf 10805829787) (lf 10805829787)) (node (lf 14564237449) (lf 8560181045397803286550) (lf 14564237449) (lf 14564237449)) (lf 8121147495) (lf 123154362794036))) (node (node (node (lf 11074183301) (lf 1117015861950873696) (lf 11074183301) (lf 11074183301)) (node (lf 58827831861283) (lf 1008926169741606996) (lf 58827831861283) (lf 58827831861283)) (node (lf 14698569875) (lf 1044943977549987910) (lf 14698569875) (lf 14698569875)) (lf 3227943)) (node (node (lf 1695903) (lf 1008900880973791272) (lf 1695903) (lf 1695903)) (node (lf 1387172460461703188) (lf 1103475377529241626) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 9445746397716005126304) (lf 3440993)) (node (node (lf 972878684649324680) (lf 837764095804915756) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 7121298999747529801888) (lf 6125012663782550487052) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 13355992207350703931434) (lf 9060122664)) (node (node (lf 123705863954589) (lf 864793388808405050) (lf 123705863954589) (lf 123705863954589)) (node (lf 120410282221763) (lf 7453250302382673575962) (lf 120410282221763) (lf 120410282221763)) (lf 2105581) (lf 102263641767994))) (node (node (node (lf 1188972292932182022) (lf 136348770959466) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 164929764360204) (lf 126450951569494) (lf 164929764360204) (lf 164929764360204)) (node (lf 1794139) (lf 1044957173837004894) (lf 1794139) (lf 1794139)) (lf 3506485)) (node (node (lf 11879587985) (lf 1008908577555300392) (lf 11879587985) (lf 11879587985)) (node (lf 1531963) (lf 96768030105636) (lf 1531963) (lf 1531963)) (lf 13134604255219359170628) (lf 3457387)) (node (node (lf 120409073901723) (lf 8412697176895033917484) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235342531) (lf 8560145011103226118156) (lf 15235342531) (lf 15235342531)) (lf 24696963176) (lf 125351036780555)) (node (node (lf 6644080675) (lf 1116994970223034426) (lf 6644080675) (lf 6644080675)) (node (lf 114912724033677) (lf 972881983854592032) (lf 114912724033677) (lf 114912724033677)) (lf 140753462083774) (lf 1116994971498381370))) (node (node (node (lf 80999653353768227677749252) (lf 8264979100320919928860) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 134703731400778) (lf 1433647) (lf 1433647)) (lf 990912328639266970) (lf 3506497)) (node (node (lf 1220629) (lf 123151745450024) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 107763951689796) (lf 12953559213) (lf 12953559213)) (lf 108203214782563847118798918) (lf 3449251)) (node (node (lf 103914386186381) (lf 105558888153140) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 972881983049285652) (lf 1630279) (lf 1630279)) (lf 679987) (lf 94567060553772)) (node (node (lf 29139809902597) (lf 1026926274868314176) (lf 29139809902597) (lf 29139809902597)) (node (lf 14027448519) (lf 1071953479478394918) (lf 14027448519) (lf 14027448519)) (lf 3514795) (lf 5772050443))))) (node (node (node (node (node (lf 1204357) (lf 126450682986507) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 1026926274868330560) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714443) (lf 882802295396925482) (lf 16040714443) (lf 16040714443)) (lf 3260681)) (node (node (lf 95118293082253) (lf 9150449837458353291292) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 134702523547656) (lf 7449600047) (lf 7449600047)) (lf 15101305037) (lf 3162439)) (node (node (lf 10537312389) (lf 119852807929896) (lf 10537312389) (lf 10537312389)) (node (lf 35738356244527) (lf 16443441328) (lf 35738356244527) (lf 35738356244527)) (lf 131407143297191) (lf 3219847)) (node (node (lf 8117414157133615939732) (lf 112155823800372) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1035941177349128326) (lf 792718206879088662) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1859795) (lf 1116987274916986924))) (node (node (node (lf 1409392645) (lf 119853881704459) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 981896876067078220) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101206673) (lf 936857585956028486) (lf 15101206673) (lf 15101206673)) (lf 3293467)) (node (node (lf 1187975) (lf 9150593952646429409308) (lf 1187975) (lf 1187975)) (node (lf 864788446912544912) (lf 134704671064076) (lf 864788446912544912) (lf 864788446912544912)) (lf 193520556818512) (lf 3539285)) (node (node (lf 14563942549) (lf 837764092583641132) (lf 14563942549) (lf 14563942549)) (node (lf 12819325087) (lf 134705745428584) (lf 12819325087) (lf 12819325087)) (lf 8121032745) (lf 837755296490422283)) (node (node (lf 14966579355) (lf 119853881704500) (lf 14966579355) (lf 14966579355)) (node (lf 972891882010476680) (lf 7010483408616565243930) (lf 972891882010476680) (lf 972891882010476680)) (lf 1693419988264583272) (lf 126450682724363))) (node (node (node (lf 73735) (lf 125351439925259) (lf 73735) (lf 73735)) (node (lf 783720904639398026) (lf 1117015860944044116) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1531287650685190164) (lf 972885284402790462) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3195179)) (node (node (lf 2214731789) (lf 112155286732840) (lf 2214731789) (lf 2214731789)) (node (lf 12013854871) (lf 936833393143447578) (lf 12013854871) (lf 12013854871)) (lf 7181475939) (lf 3309923)) (node (node (lf 50031738724379) (lf 9150449846254446313516) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445602263833815416992) (lf 828750301761896460) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1957999) (lf 112155286634507)) (node (node (lf 12953329821) (lf 8412634134196832010298) (lf 12953329821) (lf 12953329821)) (node (lf 981897982089117834) (lf 8560181047596826542106) (lf 981897982089117834) (lf 981897982089117834)) (lf 2007229) (lf 1008908577555300359))) (node (node (node (lf 221195) (lf 1026906483658653724) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 1026940568922259546) (lf 95119232770189) (lf 95119232770189)) (lf 12765696388194831515674) (lf 3473723)) (node (node (lf 1543675923) (lf 105558888153128) (lf 1543675923) (lf 1543675923)) (node (lf 11585104749883086422042) (lf 134704671260708) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 130307497681093) (lf 3408241)) (node (node (lf 8043618172539877081226) (lf 9150593961442522431532) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 46734412128323) (lf 999917873928060940) (lf 46734412128323) (lf 46734412128323)) (lf 958547) (lf 9060565032)) (node (node (lf 12013838499) (lf 8486511182484352008250) (lf 12013838499) (lf 12013838499)) (node (lf 8707854107422429315212) (lf 8560036937906308562980) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17249018081) (lf 105562176831552)))) (node (node (node (node (lf 1204363) (lf 136347495596043) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 981890278997311552) (lf 125355399856260) (lf 125355399856260)) (node (lf 1712209) (lf 118759068352554) (lf 1712209) (lf 1712209)) (lf 3162383)) (node (node (lf 112710479093893) (lf 9150503880653881835548) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040468655) (lf 134704671031304) (lf 16040468655) (lf 16040468655)) (lf 1826911) (lf 3293511)) (node (node (lf 1237139) (lf 136347495612456) (lf 1237139) (lf 1237139)) (node (lf 12953575611) (lf 134706147754094) (lf 12953575611) (lf 12953575611)) (lf 1071984270166769830) (lf 3441021)) (node (node (lf 2214846491) (lf 112157300195380) (lf 2214846491) (lf 2214846491)) (node (lf 14564335815) (lf 792727002972241942) (lf 14564335815) (lf 14564335815)) (lf 2007157) (lf 9060384820))) (node (node (node (lf 4630683653) (lf 1026943869403299936) (lf 4630683653) (lf 4630683653)) (node (lf 1333088032240467976) (lf 9150621000632472748108) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6107603027) (lf 118760813232202) (lf 6107603027) (lf 6107603027)) (lf 3473693)) (node (node (lf 1302667) (lf 9150620974244193681436) (lf 1302667) (lf 1302667)) (node (lf 3959857203) (lf 1103486372243030036) (lf 3959857203) (lf 3959857203)) (lf 123710025212121) (lf 3391835)) (node (node (lf 12416458889) (lf 981879282806980652) (lf 12416458889) (lf 12416458889)) (node (lf 21475369022) (lf 828753600028393480) (lf 21475369022) (lf 21475369022)) (lf 16712016103) (lf 1035913683047514123)) (node (node (lf 53330676293663) (lf 123152416636980) (lf 53330676293663) (lf 53330676293663)) (node (lf 1044953874766004360) (lf 828753601236353050) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 1153058410180968632) (lf 9329000500))) (node (node (node (lf 1122439) (lf 1117018061242564708) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 136347495776340) (lf 1417261) (lf 1417261)) (node (lf 12618104422856248672278) (lf 8560199086184591867974) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3457325)) (node (node (lf 5436088337) (lf 125351036878888) (lf 5436088337) (lf 5436088337)) (node (lf 101167016493206) (lf 134701986873376) (lf 101167016493206) (lf 101167016493206)) (lf 106993846205060452603936802) (lf 3506533)) (node (node (lf 85232590831888008332066826) (lf 981879282807242796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 7010510422517748121612) (lf 5033746499) (lf 5033746499)) (lf 7449927759) (lf 9060401192)) (node (node (lf 123708011454621) (lf 1008908577555513402) (lf 123708011454621) (lf 123708011454621)) (node (lf 42336231399437) (lf 6272640670563140157472) (lf 42336231399437) (lf 42336231399437)) (lf 1153055660864929980) (lf 1026922976333217803))) (node (node (node (lf 1269899) (lf 774704904928591900) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 9150612004428334268512) (lf 130304007577741) (lf 130304007577741)) (lf 122610245066955) (lf 3244351)) (node (node (lf 12013707411) (lf 1116998268757737512) (lf 12013707411) (lf 12013707411)) (node (lf 855787295844221082) (lf 134701986955306) (lf 855787295844221082) (lf 855787295844221082)) (lf 9003074085041039229124) (lf 3539313)) (node (node (lf 15944730714125) (lf 102260353220660) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369543875) (lf 972862191839690772) (lf 15369543875) (lf 15369543875)) (lf 974931) (lf 94561490010123)) (node (node (lf 15235113123) (lf 9150611983537613340730) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 1044936279626416164) (lf 6376005711) (lf 6376005711)) (lf 3227907) (lf 1116998270033264704)))) (node (node (node (node (lf 1597587) (lf 126450683002891) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 9150620994035402981440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436448785) (lf 8560181056392919564330) (lf 5436448785) (lf 5436448785)) (lf 3326223)) (node (node (lf 7526974222789667537028) (lf 1008892084881113116) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 693631316683603980) (lf 12819226791) (lf 12819226791)) (lf 15101321435) (lf 3457357)) (node (node (lf 12416376981) (lf 1117012562409111592) (lf 12416376981) (lf 12416376981)) (node (lf 12953575583) (lf 14497022075) (lf 12953575583) (lf 12953575583)) (lf 66527500755045) (lf 3383707)) (node (node (lf 4228112411) (lf 7114227764) (lf 4228112411) (lf 4228112411)) (node (lf 15637995657) (lf 118759068188694) (lf 15637995657) (lf 15637995657)) (lf 958517) (lf 5771788299))) (node (node (node (lf 10000375941) (lf 123154362876000) (lf 10000375941) (lf 10000375941)) (node (lf 32438747504683) (lf 126450683002964) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107586627) (lf 127557845778536) (lf 6107586627) (lf 6107586627)) (lf 3244321)) (node (node (lf 1433735) (lf 918828887084204072) (lf 1433735) (lf 1433735)) (node (lf 12550824099) (lf 1103486372377247766) (lf 12550824099) (lf 12550824099)) (lf 9445746397716005191888) (lf 3539291)) (node (node (lf 828750302433935496) (lf 8043618180232095678508) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115691389105) (lf 1044931879700856840) (lf 106115691389105) (lf 106115691389105)) (lf 13355992209000575549514) (lf 1116978478823964700)) (node (node (lf 10625756950164884652048) (lf 126450951569460) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99739700883462732043010058) (lf 7674593216869081333786) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1007675) (lf 136348770959412))) (node (node (node (lf 1122313) (lf 1117019160754192486) (lf 1122313) (lf 1122313)) (node (lf 1351104630041640972) (lf 1035953265466703958) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1843417) (lf 8560226109981379395658) (lf 1843417) (lf 1843417)) (lf 3391797)) (node (node (lf 14026940557) (lf 918836583665713192) (lf 14026940557) (lf 14026940557)) (node (lf 16711688377) (lf 1044923082735419424) (lf 16711688377) (lf 16711688377)) (lf 15504007363) (lf 3359083)) (node (node (lf 102814874558611) (lf 1035922479141011500) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235326147) (lf 828755799320117260) (lf 15235326147) (lf 15235326147)) (lf 131407076245678) (lf 123151745089547)) (node (node (lf 8265006124671624773776) (lf 1008908577555529786) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1495237412451287052) (lf 118759068270624) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 17181819102) (lf 102263910383674))) (node (node (node (lf 42333143965709) (lf 85769020932124) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709976289488486540) (lf 1117018059967381604) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 999920078253867210) (lf 3408193)) (node (node (lf 12013756563) (lf 1117004865827602472) (lf 12013756563) (lf 12013756563)) (node (lf 12953559227) (lf 12349472891) (lf 12953559227) (lf 12953559227)) (lf 9003074085041038983332) (lf 3375481)) (node (node (lf 1279038238836817932) (lf 102261695397940) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15369543813) (lf 7305658332095684329492) (lf 15369543813) (lf 15369543813)) (lf 1007667) (lf 1026915279751708683)) (node (node (lf 29139809902627) (lf 9150503900445091135552) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449731143) (lf 828755801064947750) (lf 7449731143) (lf 7449731143)) (lf 3350935) (lf 1117004865827602439)))) (node (node (node (node (lf 872488965) (lf 136347495612427) (lf 872488965) (lf 872488965)) (node (lf 11745419427) (lf 1026932871938080844) (lf 11745419427) (lf 11745419427)) (node (lf 15101206735) (lf 108864000622662) (lf 15101206735) (lf 15101206735)) (lf 3277079)) (node (node (lf 385041) (lf 1116978477548617756) (lf 385041) (lf 385041)) (node (lf 106114751766673) (lf 134701986709516) (lf 106114751766673) (lf 106114751766673)) (lf 14967070879) (lf 3391829)) (node (node (lf 12416376969) (lf 1035953265466703912) (lf 12416376969) (lf 12416376969)) (node (lf 12819325103) (lf 134704671473726) (lf 12819325103) (lf 12819325103)) (lf 66527500754985) (lf 85764591550475)) (node (node (lf 12819112095) (lf 125351037157428) (lf 12819112095) (lf 12819112095)) (node (lf 15637979273) (lf 972891878788300822) (lf 15637979273) (lf 15637979273)) (lf 8121147479) (lf 123154631229492))) (node (node (node (lf 13221666949) (lf 1117015860944044043) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 119853881704532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119860928987282) (lf 118761215950928) (lf 119860928987282) (lf 119860928987282)) (lf 3309863)) (node (node (lf 1695919) (lf 94565113888808) (lf 1695919) (lf 1695919)) (node (lf 1387172460461588500) (lf 765696607303057434) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 9445746397715736690848) (lf 3473761)) (node (node (lf 972878685320413320) (lf 9150422824656682041388) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 9445602264933595545776) (lf 6272586616372495335436) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15906676941) (lf 3489988619)) (node (node (lf 12953329823) (lf 8265006138411358617658) (lf 12953329823) (lf 12953329823)) (node (lf 8043708269824413548682) (lf 8560054946807259938842) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2105565) (lf 102260219002891))) (node (node (node (lf 1122437) (lf 774704900767809564) (lf 1122437) (lf 1122437)) (node (lf 97318390292645) (lf 1117019159478976598) (lf 97318390292645) (lf 97318390292645)) (lf 52232909840411) (lf 3522869)) (node (node (lf 14027071633) (lf 1026922976333217832) (lf 14027071633) (lf 14027071633)) (node (lf 34638576050203) (lf 134702523777060) (lf 34638576050203) (lf 34638576050203)) (lf 13134604255219359170596) (lf 3506539)) (node (node (lf 120409073868947) (lf 8486484153190006341676) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161633475) (lf 7453376395475658784780) (lf 14161633475) (lf 14161633475)) (lf 24696963152) (lf 125353654517800)) (node (node (lf 2886000675) (lf 8412697184591615311930) (lf 2886000675) (lf 2886000675)) (node (lf 8707854109071898132676) (lf 972891879459389472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15973728446) (lf 105558753935371))) (node (node (node (lf 81000833945388945089052676) (lf 8412553052910864777244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 720650715424620552) (lf 3154468903) (lf 3154468903)) (lf 999919527894007962) (lf 3522881)) (node (node (lf 46732801122323) (lf 125351037141032) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953559197) (lf 134703463399494) (lf 12953559197) (lf 12953559197)) (lf 108203214755541699262988326) (lf 3473785)) (node (node (lf 121506572230797) (lf 1008911876090232884) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736546106338197510) (lf 972888580119150612) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 111830139851395718072385586) (lf 94565113888779)) (node (node (lf 55528894308389) (lf 1035933474257272896) (lf 55528894308389) (lf 55528894308389)) (node (lf 14966989007) (lf 891813892429758502) (lf 14966989007) (lf 14966989007)) (lf 3383707) (lf 119852807913483))))))
set_option maxRecDepth 524288 in
private def p21817 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19468046dd8b6e335a02cc04700b1016e023805a80bb011c02e453b8b6614ea29ec5b30a7914e62d985388a6f16cc29b44698b6a11a2232c5b508c911862da846089c3164c270414d80ce0532040c0650101053e033814e86ff01341bf407d80ca01f21c0c04d070108660258218843b012c10e43b780d60eda03fc06500fd020e03280828d9710541e942bd8b2e0af215fc597057d111e2ca8446888b165422244438b2a110a15dc59705750b862db82e088cf16d423344638b6a118a173c5b705cd0b962db82e485c716dc17145ab8b2216aa220c595088113762c984dc89bf164c26f46ab8dfa1aaa361c6fd0d951a5638686f08d031c3434a464b8e1a192a315c70d0c5517be37a85ee8c1f1c14307467f8d0219fa335c6810cd5197e340865e8ca71a0432946458d021912319c6810c651b0636186c08d6b1b0c35a46a58d861a9234cc6c30d3118c636186308daf1bb436e46d38dda1b4a34bc6ed0d2d1b3637686cc8aff1c5c2bf46b98e2e1b5a267c6b9099d1b5635c86d48c731b8c31c46838e0e1a0a2dcc7150b711c2e38985b88de31c2c2dc46c78e2216e22f9c70f0b7115fe378857e899f1b1c26740018be600022f7c5ef00013346075804919a1337e2cb8cde99e316d46784ca980e232a2652c071194932862cc8ca0877f01cc1df409d80da027204cc06d013113c62cd84f0878301cc1e043c580e60f12112c05304490936038824c848f01c4123424b80e2092a2d6c5990b59025e0368096813701b404d44ef8b3613ba27bc59b09ed13ce2cd84f289eb166c27a45af8b3216ba630c06f18c1058e037816282c301bc0b046718bc6173a337c53f0b9d193e32d81858dda193a0c1c1850b9a060a1c3c055070d18f635c8670868b18f437a866e867b0d142e0833c821b039c0864d1584f2344e06a82a89a230a2c152464783c6083a07dc10f01f508360f1820c847f191c11f4c6f80e231ba687c11f05a5343622b84c09a1710c463b4d0987fe0302683c1c7068d33f634386008bef011c03585f719f91bbe37786810cfe0cd21dcc34f07711a4e3838692878701cc1e143c780e60f1a682c05305160302681c0ad017e0a92680c01f0101086e169811b0595028e10d80a299ff02b41544cfd87d6011c1a7837e99f702a405d82a4877314d41dc460f8c1e028a67cc2df06191bce38686f30afd322e18282d28c2b011c012805a8437185410d45ed8002028c64585ec8d0b1bd4342469183ca09da339c6730d21189e33886b90c4d33de01c826703ca0822308c611014533d602380c500fa016c679c6050c1933c6218849108c533be05d8cee8cc71c343314cef81520aa2676c0dd055133ae0e984c099d31bec33c45a78b4e339e2dc86f90e1a1c2a321c65b0dda190a30fc0a30c3e016a2fec5fd0d493396440810113a51abe38686ae8df71bf437d4ce385aa0d0234fc70d0d3d19862cb82af057917fe2ff866099c3073c1a14cdf855e0aea66ec40101810256068809499b7078c1044cd78b2e0abc66b46478146322c32346058dea181266cc0490219335e15d8cbd05c5335638b866099a7165c15d8cc50b4d182e383860a98e315fc2dc8c710de1185630a863c842f012c10b4617831e05b4051807f0c1e1c14304409580da00c404a45f78d22028c2fb86168c27184c0514ccb81460dfc309868b8dea1a2a10bc1df042d18fe03983fb018117c62f880a28c3b1bd430e46158dea184a2f8c5f10c29186638286188c3f332c30045f18be2187c086463b8c7e18ea668c1950219333e296820e999b1c1431d46258e0e1892343c7050d0d322e38386108c6b18d40db416580de059236cc6190c7f1c14300420b80e2082a2fac073191509262fa863e84231c3436c41b5819e06d2105c2930491002610580090421332e382860e8dd715742fdc5fb0dd53326005801904111c2638485b882cf01bc0b34cbd997a1982653c2ff0916329a2fec5fd0e01331e0a38172998b1be432bc70d0cad17e637d85f90cf20cba2d4c5a90bf21c3c2c885b88b53167c2c886fb0b5133062ca842d088519d62dc84ab19821c2a2d8c5990bd20b5c2d845ff8bfe19d235ec4a90b2a10b435e86a10885330e34f8cc18e1a1aea65fc1b10661196632c83310bf219e265ec7170ca932ee15e81e98b7207a432c4cb98b2216a265bc62d0d431bf435046ad8d5a1c5c3144cb58d3a32ce38b86ac8d531c5c3544cb185de0bc415b8246995f18b4656c6fd0cb132ae2458089039a0622654c1ef052a091a653c1cb01120622652c291048d328e37d86fd0d7932862f085ae993f16542168440993b0bbc179807103ca0a4c1234c9b862a0bba64cc2f905e5325e05480ad094119b6382866c992b1794649c2fd0b9d3246371861e991f02cc05c801a89c7164c2718c8d8b721b2c0f4c6fd0e1d079e0f381e90b19322e20283c6991310340604c87890e0f92642c1a10941320e24383e89903150c2e74c7f8b3216c225ac0dd06760aa2258c4b50962173a63ec5b9065e1c2c386867698f7122c18085ce98f3122c2e74c778b6a0ecc63ac46118e716e43568c718e2e1c22637c295049131b62da83b30a751b2638686c898d70954634c5b90c9e1bb43884c67890e173a632c5b50766119a20fc41f084e0302631c5910b3e16a2630c0f902c5317e2da8491086211822d2c5910b49) (ReplayFast.packedGroup 6 0x10543784dd19ad612a25b8c1d302752db624583e496772dc45b6816d1675370e2408dc29b9f0af46e6c65f0e0632e26e5c6cd0cb536f617f806d00de36f26e4ccad19bd1d7e29385210ebd352e6a585b89b8f07a466f4dc18b2237026e2c4c709bd370e039806f092e11ea6e0cce71b7f149c2d24dbd8912073c0c44dbb8a2613c26dcc3b30a6d36de29184de9b6b0ecc2304db3885e110a6d8c443057a1a9e32f86a69b5f148c3b64dad8bca176a6d5c5970f6d36a636385fb0ab5369e17e806d000a01c40088c951b4b348c13c4da38dd61b1a6d0c6c70d9a13726cfc6d70a71367605880a5055133f61f98cfc9b370014008820e9b331cbc29c4d978d8e17ec2af4d858b6e1a52267c5b71b09000626780009b2b0abc65d4d93803e1b8e02d8cf30dc536460e383408bfb17f4221478982021e226c7c0b1014a0a923f9c7f30be536366a284409b1716442d286f91b131b2434a857309bd361e14881eb0449361611c870919aa0b820f6c1ed03de16326c1c5c10b760adc2c681ef05e536060f1822497632ed41e78bb09aff00dc06a8261013135f60cf80c09af703746bcc1a1018135de14482a49aeb10bc23144e1898e13826b9cd69018201bc1794d718aba35be2fd86fe9adb10bc63b4d6b8d821c2a6b4c071052603026b3c4850315359607b81669ac7010400d4d618bc6175a6afc4d70b190c2e14081df043a0d1418542ab860a08d417642a3855602ac1514d5d995a19e26adc30f1ab30ac41764d578916024c0c64d5588ae12ea467c8cf11aa148c4da48cf8a4e14844674d538a3a15726a7c4c509bd35362ca86c685b70b6c63f4d4b8c6605da6a4c6c70bf6158a6a3c0d701313516352870a9a6b1a7c36484dd0af21102694c36907ad2b26032806904b12b062418093157b056c0c54a958e121ae429d4a7d8d8e1b5c29e46658cca32b43304817902e110a42ac48510692146318870a906b056c23c482589aa006a40bc6a50e0232e2403c06700d634b421786b10fe71a8422146df89aa134c00d446b90a211ac2d985e110aa164403580690e121a5435c86f90a7a15b465c446b90a21b7c35986d708d620d43f98825092e01ac034853b0a8e175a3f9c5b51a9a1b7a3f2c2f90b9d1c6e2cf8cb9039b33a419841bd839a06f40604469886211a236fc46b106a1b7c03580690e36209424b88170bb6175c14d854710a2155c29d84010db612dc37d845518c621523e8c10102ed1e9e14d85da8e5f1b5c363471b80ce01ac3f946df80ce01ac24087f3104918be18283308ad33354314446b8dbe1c6c033806500d211ac2b48825100e1f9453e87d10c5e173c2c1858f0b32161442a877b1a661cbc0ad8a9508f22af41778ac11592127c24e82931a5204b40c3477b8c5a18cc37d87638b7215ac65c462f80ca01a469a82f90c5e1dec3d3818504b607e43b14a7d9a8a16dc033806914f9201e0338069100e1f442db87a70b2e210a53ec7a710871c241578cd505cd201e36f846b0ad2209403582f7062a173c2ed858f0b3216142cd88551936210c40b84730b3e148453e85a68ad311ac36f85690e5e16d4033806b1a8e173c2c78709100e32cc6964d478b6a019c0358d471a9a119a6a3c06700d2159c2be87090b72335431982e71a661f4417b87e48ad316d423586df00ce01ac2b487f39a5a201a2b4c06700d21adc659866b0e1215a42c782e70b9e0bec3e8446b88d6352c397446b88d61f94033806b1a6618bc31486330d2e32cc6a488250b6a119c2b385b888d7019c0358d470fa20c542ed848f1a9e2094241846d08d61fcc5628ac31aa3028c6a04d4f80ce01ac2da84651a9b1ad46a2870a9a97019c03584850916201c41287f31a5a350434b86b29a8f16dc033806b00d2351c17282e7060a15a42ed86c70e12123c34b8cb308ca20946a4cd4109061fca6a3c66b0b7235162ca88069a870abc1734d3983ca091a36fc6df1a7235043f9853f10a234bc4214d4180d6019469b4d3980d601a434b88510b6614f42b286c69a5f01ac0348d2e8dbf01ac03286df0dae1a6469c853f10a2210c2d985930d8d34fe2ed85d905da0a5420685569a7b1bec36d4d3b99ce32e269cc7f31a6f10541ea4d3380ce01946994d3580ce019417d872f1a6706c40ba4d3199e21ac437d8cb89a5f131c29e4d2d885e119a695c6970c5d34a603680d30181349e0038208994f122c65382ff018201b40c44d25807a083a67ec34f06fe33f402c4d098342037c6844d238b36083a5b1c48903192d7e012837f19fa016a04bcb6309f62d7a018c031012d34861478d1f8802155a68ec1a301e6058268dc54307cd34662388c60897f115c25cc4bf0b7e12e268bc28d05490206064802b07a20202680c16102ca03e423b435d81c20a921adc35d06b6163211fc06905020b7c11f4cf5885e118266bc0e10551322600f83d100b61c5e679807e829b0b7c0cb814c86270c4c060471583560a6c6444713855e0b82388c3d100fd187630e8cd08e1f335438446358c1e18d21a8c351070d1c361a4837e84eb0ff41c3427184ea172c1384707991a1382382c0eb031e183430e8cd886af16e433f833086ab0d5c1aa858c8dfb016436c8cd08deb178463f46f18e161b0425340a38d321c2a025c04b0145185e06386168bef0fcc2fb43b980d60ee2376c06519e904360c8810c8dc7)) (q (ReplayFast.packedGroup 6 0x36962e18da4861706641854cf9850233e22fbc0cd0bed37b62c48e6a88a3167c228471181921c42560c2fb158132260648c8887730fcc1dc46ed803e1bb235fc4850d7d354e0138e4c9a57122c71c410d80920432563c2f719352afe2f28e6e81a3069c0684a978bc216b254ac1a71a3120d62f085d884970f0c1e0801906be20d412547778b7a175a3b8c57908cd1afe0ad847a8d37172c2e484ab82b611e42c582f284b7019c0348d4284af103414a80c082eb095c6a98d2b0d2e1a6c319877100ce01ac2478175152a11944138e730e6239e435f848f0ee2096c1e4859700ce019420a84ab0d8e06b455f8777152e37b406b8ac69ce71dc4033806502ee04044044db7882a129a695c77100ce01ac2478175152a11944138e7b04b52a563b8825b0b9216f4033806b00ca1acc35b86970c6635041ea8839081e115c26081ad039e2a523bbc77104b6056c24b8db71a8220e20bac7771cee1dc412d873102ea16d441384971a5505d63b8825b0b2e17242de806700d601942dc86c70c661a5c0ba8d3307aa06b441c840f1a191dde3b8825b0b2e01ac0328e730eee2afc363869707ae0da44044abf80ce019403485b50b6e209c3ea815b157e09a454b4e738ee2096c3bf8ac90ca2061434c8e731cf7350473cc497107139de3b887e89aa7095c6a98e791cee1dc412d85c90b7a01ac0328db71a820f5441c840f08ae12da6dbc6971b6d39e63b8825b0e621fa473c8d2b907235046958d329cf3096c2e485bd00ce01ac0328457096e12ec20781ad07aa34ac0ba4e7784b60f242e485bd1cee056c23c847b08760f0420385d69cef1dc42cb806700d6209c2da870b0d6a39d669688089ce7165c41385b50d8d354e12b877104b616f46a988391a821a5c6db83150bb537c62cb85b70d8d36de2cb86c70b6e1f526a9c5c90b7a115c0e984ba952b05d439848318efe1dde2a088468ee7073c6f8477184b61dc42cb85bd00d601a43bb8d2f0a7614f42a385790bae1dcc24785b30d8e31dc34b88231a82125c41847738b7a175c24785b30a821b1c63b86970ee6350424b87748fe314ac2d782c30a151dde2d9872f8b2e1cba3b8c5b30b2e1ce603280690e8d096e2cb806500d2096c2a0853f0fea1ce43b8474798d2096212dc25b0b2e019403487f10a861ddc423873984b216cc634425b84b61ce42a187f51a5e131c36d86c30ede1d1a12dc06900ca080c12d87978c9a32b43298597057615dc2dc47398efe34bc26386db0d861dbc39c478d85620b2a3b7c1ff1b6d1cfe2d98a9484af1eb473a86e10ca61cfc12b846a8e7f39d410886e70e7e19ee2a48d5284af39d436d86c30e7e095c3b785410a861e843c684c70a4639cc26e42578f2e1ed439f806500d219ec12b8ca103f614ac3d04e758f2e1ed40358deb1a5e11ac3d0852b0a82328433d876e9ce70da43c847978e7e1eb473986db0df636fc2cf87969ce701ac03280691a5e14f43d0856d0a8236fc739876e8cf71cfc035806500d219ec3da82590c9a192437d86b91b7e15b429e4e738df2192c12c4e71862a1762737c3190bb119ee16b85bd00ca01a43c582591cde061433d8dd9065d39be39f806b00ca01a42a38e6f0ede096432486b90a761eb2737c5410f421eb46978523042239b6373855c9cd70bbc17a82f9195139a62b18d6f0b5538262c582ce8db31b6402d4cdb806a336a0efc1df1c11399e2f185da9ccb00f408444e186d21382228c42d08a1398e26885089cc3036c1544e0d949a0da451746e98dd21572068c0f91c1900c60688030994b07ac6524e5f838e0bfc72ec5e50681396e14582249cb3339c2d54e57885e110272ac69f0d7612b26b8cd710b4935ae6b584ac9ca7082427a4e51860a0b42674cce90b55393e24183e49c9b05c4063807e9c971bfc2d545619ade1582724c67f065d391e17d8162998b197c15f427f8b4a331415e421784fe085a722c15b05620bba6e6cdcd0cc1390e0ff879c9c8315c415e4e3f8b4a38f62bf86f69c771344278461780ce185a71cc54301260fa21dbc34f076d38de37c8657057538d60ff8cde9c670b646504e2585f63892718c541192917a616b85e89c5f15042e74b5f86922d7a716c2d91c4d2cd61138b349c57353c714cdcb0575389e22d86f49aaf0c046ab4e25890a056c0c34e23862a0bdc1a14e21890a173a70fc05300a20c8c15882d29c3b01540298e1b89a2143270cc05300a20c641684da58b8e369270bc5870b1607c270ac24d048e384e1588e1185f20bba707c353077d3836238816698f30bec63c4e0b86c21632704c27f0439381e01e84f4839b07342d54e058d4219e2701c30103122d8c700c0ed02cd37fe36386d70a6d37f636b86b29ab70bdc6ad4dfb8d5a05d26fcc2f70b9d37de2ce85a4992717ac6494275875609d41d74df5898e13726f9c56f0ae236c26f8c489097937be18c8dac99c3172c2de8ce09ad3067c6b44ded8b9617240c48187006e02626edc4d11bb50f66363869707b1028e05186ca9bd7152426485369bd30c042a1809304ed379e2438425011232ac2e583e49bcb0dbc1bb801a9bc700ec04e4de183e6371e2cb8dc68dd31b0c3744ddf90ae14743b647658a4e146c3b24ddd8b2e37722f4c5e90b5d37762f98cad0575376e29684ee9bb30c142ec4dd7898a164c6384dd580e601bc242847a9ba7) (q (ReplayFast.packedGroup 6 0x253c2cb82fb06463ccc11a87630ca6197c7b985b30e1217cc69d86b90df615b42b785710b5614e46c682bb0a26151c1b281f30bb216f427b4f7392c209540fc8914929f165c6c186c7030a253c17d8f33046a09540fc88fa9437174c50d8f698b2e3a627a3c4d109e53a662da82fb0b363cd40a0870b1df61ad41b28d75091e3a647a34a39891e176a50ec3cd0abd286e50d8a1d0b6a165c17d8f351e66050411a870b0d6a33c47b48a38943728742da85970e161ad417d8f35028233c450d4a1d85f63cd47998141046a28727b8c48f08c11a8e34b86a29edf31cc6ba4f6d830e062c06980989ed710bc6324a639ab632947854a3d8b6a16cc5314a1d9b06287451e8a451ed30ecc3b84f678b3613442c64f658ec6197c15d85770ae234ea743c5770575381e1b884f4934f3bec4d34d838b6a16cc51f4d69891614fc0478e86993b122c29f800b011e0de476b45d39e76122c29f82fb193a056c6b485d305de0bc42c58589057201c423e8d83011e0de4703818a9ad314fc6b486be993b0dcc64e4f53885a36327a0c015087e3d0215bc2b705d9394e03780111e29327629f8e531c3e122c29f8ed7193a01b40478f411ea5327617d85870b1610fc27a81571939394e00c800b09a6394a7b1c3c31ec310142038e8a9ebf13242a485389ebb16d42d989a69eb712444d24f598b2239627abc2ef05e201c415b4f5580de01c41784f5385f60adc00d81571e293bb61918f4905da046c7764f5192c633c44ac42b7856e0ae400d4f4f80de01b40c54cb185e201c46584cbb8b2e32ea7a6c31506813d2e2da85b314d9283e2da85b3141d1d8e38187629daf3b5c1f34cb18bca0c5465882f11d2b0a542ec4d8382b60bec79d83bd0ba6360c74a8cb09e930ac41918f1705a53d1e1588ec1064632a61768ca90b193a662c58ec106460bb414a8e989e8b1c246598c649d33162c2ed82ed0b7a3a627a1c35307813d062cd82b709aa163279fc1cb06853c2e1878f0a9e7b07e415d41a38a7e068a79dc59b0a7e31e279cc14108cd3c7e15882fb1e3d3cde03a82589e6b0ac419182ee9e670ac419182ec9e631484797c2031e5b38dc6c54efb8b6a3bea795c6951e5319dc19a4f278a8e1572792c09507513c7e1768ca51e3d3c8e1a983c49d1717842eb4dcf9d1615ac2bb8dce9e43165c3168633195a16e42bb82bc9e3f0b643c64f1d840607fc45e4f1b840607fc4604f1998be296a78bcca505d93c5617982ef0526091a745c5911d153c4e2c88d3a9177080c45d45a78b22169a745cee10be615c47454f1183f2246271bc5711c6d3c3e158831f05d93c362cc82b10b193a6674c82469e170b543c64f098bf21692783cc5f14753c1615882f49e0710c451d4f0198be264a45ac20303fe22d26fac5950d2932366468df49d33135474c4ef58cbe3bd277fc3691b193bf60a0823505e53bee2178d8c9df30da469a4ef7995a3bd62b882ba8eef080c76d469b8b021422125c5c90d36092c20387769de708d46ad4ef1864e176a221c42d0885209627b84f106f22092777cdcb057d35a617d84830776056c25584790b0e162c64e82ef09ea0a4c1ed824703123bbc0068d689b1b16546c6458385f6056c2c14eef811207140c44eed994a1e32735c1ad066913862eb85470a6d0f5e01c809c84a30da42ca870b0be639ac34c86c307ae094427044ab890a0bec2554e0b86be382a662ccc50b71160e23c85830b9d326e17b82b119353bae0808e729dd306c41ab45178a2e37da739cdf31ce53b9e0ff89029dcb197432f86a50b7215d42224ee38646176a737ce6f08893b862cb8d3a888f35142234edf86b2100c1e04edd8b6631f276dc5b3098e3b6664684de9bff16cc2638dfe900f04044034ed581523b5265bccb719813b5e1e383fb07d13b560b180ad1da7005c1e34ed18b22164c4da4ecf8bc2176a766c5910b2e1eca765c28904993ad600a8017049a02fc1e340bd817602f475a4ec98282350a211c42301813b1e2cc85e70b9d1b9635c86e49d8b06e40604ec386c20f1a760c3230bbd3afe2f285d69c7f16cc264859d1c7d32f626885108e2732f43894d958b6e165c6ca46cf888a1a943674ebd880e0a5475a47718ee215942b3853d1d7737f423347718e1229f465987709d730d841a984ee83df07bc0f284f09d6f151c6ec4eb5849a00641e34eb38a3637da0d1c3731bb503ce0d180f302c539ce65c86a78df2195c34f8e7288871a9c2214cb598be32d46604e379c6e16aa6d6c3151b593ac637d85aa9d5f148472c4ead8df216aa720c6950be61be46568e410b4939f673e84429d5735142224ea9898e1dba753ccad057d3a9608088a09d4734d437c4ea183fe24926aecd5d06693a4e2168e929d3f002c1074e9d885a205a651cca30b553a6e6a18cbd19bd3a660f284f49d2f04046604e55820206c472a8cc09d2b02dc00d4e938202205a748c37309e9205e2cf88169d1f108c746c37507d13a2e65682bc9d1316442ca89989d0f0de41f44a7d8b6629f2742c56b0d293a0e14482a89d031be42d24e7f82760e7409b4e7d8d4e0afa73dc5931cd539e60d881729cef07ac148824c9cd716cc7354e73888639be2be82bc908716dc4214e6b898e29f26a5c5950202352a726c59f1a7538e62db85b312ed38ae28a8e2a9c071224701477b8b221dea11fc197047d) (ReplayFast.packedGroup 6 0x2dc154871910660854716883d0b3a36fc37f85fb0089085641980a7016e0aa40298bfd0a9220da022c51d18560154028804f008a085461d8c29183e2ccc5c98c2d074204cc1cd854f184e2f5461280cd0322009430f4c3b89f61572615c05500a630ec61584fb17f5390e2938837098e390c51e4f1f8bca3d32768c0931e3d34362428d0c8ee717ac3b945f18bc21e9a2f3c5411f8911662cb8ed087c7179c16c8458809301242f843e187c617241f04fe19aba19826c4c5931b113f7e14f829d01813f462f184811fa132c618a8343053e32c23d3c7a70bad3f762aa85d89fb710c40a3846298ff0404330445988b231fa7ecc49b0979331e6638caf995e198207bc5d9052a107417880f702c53f5e28d85a69fab0cfc6bdc28f1af53f4e18e831b018133862f1831b0bb20a3c6704fd1892e12f27a6c2f71e993f3e0d884a89f9b01b403983e69f9701bc039847c9f93043c1674fc78b120b325b1c2ff039e2d8a7e2c4d5040a13c20f7c1ef049906760ce81669f870564082818a9f83006c0ab8f569917322c78440fb820a03ea421c23910853efe11c825483fb07f466f42f380de01c41794fbd8b8206327dbc0731f6d0bbe0d582ee9f77029c05b82a08e230104277402b80561c427dcc1a502cd349e00a8d269f6f0d4c00d4f9d85260932744cf9d1269196632c82ba99f3165c744462785960484169414d852e0892074c0e9029a189c67c4c8f877a0f7a23bc485087a056423b8a1b08f911de242847708f20f040ac8c8e82ab055423c4fb59f0e16327d9c2af099d3ec60fc82309f3f07e466f4f9d92f208e44dd4f8785663e1a7c9c10f027138fe2c88e3e9f0f0ad400d4f7b853208927a9c1550372061a7a8c09316d93d262c582ca9e8b165c4214ec789123b1a077c0ef01e21632762c1c51d89049e0c4812703153c7e2458d1a88ef121423b4f0385b20b2a77fc0870311380e0de80c1010e380a189c31106253bde21d83c09cb30a3c2ec4d0d82b611f252aca2f076629aa4d3c4b7098212640de424b8562092c52a8fb10b26396477f85931dee054c4d387ab06d234344c74eff8b663eba776c59f1e113a562cf85a694ab0ac452a4e5384a217ac0e782fb061e338a726cf7b0e1116b62f384550a5e16b216dc5e708b20b6a0a9c2fb064e054c1774d0d84a2178c17d8e5309123d2479983231dda176414a8f17077604842604a5594aa343472685830b6a164c17d8e95098e3cd479983231ea13a565278eff14612956686824b1c9a3d2c5208a551ea628a2726c2fb04a212242a28ec69a1b09442f18cab8912072435fc4211a19160e2178f02883b0c9474a82ec8777109420e80c0849709442f182fb1ca612240ad849705de3c5477886bf0b060c94006824b19560eec0604dfd9bfa3192725c5371bfa1192528c5b31e8928f672584de8ba7148c48b42519e3e174c128859105f6266c5338a3d1c9a296251eca670b220c8c79a8f33028208d47268d3b0ada15bc51e8a509e3f094478f85d31496174c78f8a770b6629bc2ca82fb0e161ad44cd8a691e6a3e4c52d4f51828208d451ecf870e121ad435c8463147a14e277bc2031ec9392e3668e4a94c7164c6d14a3d891e1dde2a385de84a3298c12882fb0eee3d4479a815b147a3c742c98fad1dee17ca7a8c2510eee164c4d78987933a16cc72647778b263c7c539896713622474291877684a3164c128899b130e3d941018e599f3e3aba4c3c2511336164c78f85d31eba233c72c42519f3a266c2c98f1f1e960bec128870b0d6a3c7c2e982fb06463cd47a48f17028204847a880090546080c5f542519e96164c49a89a5135226ec7c3849104a21a9435a8dd11aea264466081ad0282122c4c34f9d9e3e3e744cd8fb19b063ebe2c98eae9f3b164c17d8a3b149e16cc79a814102b63e745204fad8b2634ea77ecefd18c93eae7bd86549e7f3cfc06042518b66094278bc2b11e2e1e32374c5230dd237127d4c6d10d9219fc373832f1f4f3e042ae48bb83fe22ea7d2c141030d09461d982509ad710546b54fa38b261a527d0c4c70a7132362d98c8c9f3f16d42d989609c5338a46e246ef8dde158a533c5b50b66299a6cfc6c7098e367a7cecc7319e13e6e2f088351f3310342ed43bb893a0eec23d4f97880a1282211c4071c160f1a20dc41b08453e566fe85369ef33de46ba4f93828233c27c8c3b307a53e3e20a8d489ea70da47a94f8d8b261dda7c5c49109510d6e1ad83869db7164c76d4f8988b62a5e2988a969f0f16cc3854d318b3e34c23f8c4d10fe13e162898e329f0710342504f818a8e0c1441a4f7f882a3df62938e689ef732cc2314f798d621a8472b4a278b6a16cc51345d39e3e174a7bbc3051d9d3dd67b6803b03153dce20a855e9ed337942774f5b85860bb27a0c37709e53c7e1918f1e9d3300647a045af85b216ba658c3151961286e20283c08ba7174c4cdc15b05f63cd24c3c0fd030d253e07f85ec8ba7253c74485d313523d74726899a8ba7253c4c389990ba626444d88e89085e26ec7ad8c76930f174c4a78e8914363d747b48e99130d3c0624784a6930f261c1d9870b0d6a3c02270c48f09c13da674c899694373d74726899c929f174c4a78a1b0b2e3d2c4b186c7030a0bec799823504aa3c1e0fc891694373da47a585970e161ad45238a4f14460ecc783494f9436)))) (q (q (ReplayFast.packedGroup 6 0x1b4031807100de3c143ee85e31b86399c2ec882d1042123c283843105420c2418384b104e20ecc1da8787054e1fe411c8421034630345aa8bf5109e0324291804a896302c4052807300e212c43c382a70472302a258c5b300e601bc2588ac31ede2042258c07300e20b7c0a38af315e21cdc63b8301091232043fc42a19042370c41684310bc601cc03782a104e22f0c58d8b1d028e31dc39b87f9095f150c63d42a1816202940388787054e3ffa138cff10766150c3fc416f8f6e165c7f240479f0a011a0a1c22b045a2f8a023c143008e0bfc0b782f30fb905be3b6885d0b6617a41168dc70f6d011e3f781430eda21742f4822b008e02c4052807300da018c038801100de05bc78287dd04e20a843c3823917ea302c6048b55180a08941f9834f018a0c2418384f9199509c605880a505520c04257416f82861db442e85e9045601b403880111ff61f740b783011b3a24ec13882771e9e150469244af80da01c413b85411b5d05be05880a500e20a843c3823917ea0b0c60141438bd21db4116822b016202940028071002201bc0a187dd02de3c1432182a104122f8c1618be882df01bc64d41438e6e1db442e85e9045a08ac02b80b10022144c0a182251b5e398c0b78a9b095e1e1c7df864d195a1b8a257c59b0a820bf46498def096212bc1d64a9b8fde1edc66f86550cae32cc66a867715362cf417183050bc6370c2ed8821105a2d2e2478b498862118a59ec2df065d2a6e74d81471b8620b20b7c16f10811b8e66f87b682df36ac2a385b70d8e068c2fd8f730ff105160d88f2a82871cdc2f48b4d028a1b8c0a1806d00e201bc5d58b4902da05bc5e7812516e91b8e039806d00de2d4c5da816d02de2f4c0928b78828b01b40378b51176605b40b78bd1024a2dda0a1c5e9169a01b4037851302862d2c59e8a9b05be2d3c19b8fe50fdd050e1a783f30a6a08f411c823b008e018c03780c5003e050c5dc8bad17521b8c039806f07920f345d88bb71fda13a42868d208287050c0a285ec969b011c039806d00c601c40378c01169a2ebc5ff8bf7018a007c0a1814507e60d3c11d823d0bd917a62f48c079f0a377a598c53f06e63f32179c2b105e5190e038806f056232622f4cffd01620294037851309a214341098b31054a0aa42a085e9193638ec3b687b70fba07cc117864319bd2cc660380710a263fec8008f8510ba1f743c38239166140067fd806d00e209c40f98e3310ba1f743db85b31b8d301e03680710a2638cc0d1885d0ff216cc8008ffb0fba301c3c382711bc21eda603c07300da01c411c8b5518160f3c1e68c0707323032800c5131c66068c3fc885d0b6602c405282a505520bf46f782d5063217943db848f0682165c0d681d30cea21027ffc23918093ff62898e331b5d3fee038806f06463c127fcc5bd04ed3fde038806f1fe53fd6038806f05f20bc27f9c2f705e136be6d7884e9fe301cc0368dc3105a0ecc3fc8421190d3fbe15482709fdb004c002837a904b14fc4124f778a7e13ba7abc5b30d2914962928f769e7f0c0479f42b785f23d5c12282b69eaf006c0af8f569fd70bac2c64fe98b663c4a78ecf1d1331047608e82cc9e3b0da44c84d05819a2c120f0cd050a1507660ec81e1057508660ec822704313c4646689ab03f624c24b2cf1d1e2225927f3c57b05753cfe7ef8f3e87b70f6c1bd4fd5914e04045234f9b8b8a16ec213c427098307442604ebb9c960ecc63685791d75392e1d98e4a9d733ae41e041a1834236b278fc3151f363b3c41a82f70bca3f5478f4fe58b6e31f27f1c1fb1b8911be1af846f078d3f16077801a9f3307b41234e819d6e0cba69acd351d01027601b809c9eef07fc7964ed98b6a17ca721c54109e11fc62f087f1106938662a38abe9af710346bd42ef834e0bba6dfcb3717f6089c5f64d8b8b92172c0c44163890212240b1493b8b92173413b49279276249c0ff88b2968310c46da491f9b16247c5a04d9f8a7e13da6c5c17116812efe0348067177d30ee7cc8556974b0a541264b478bca3f4c2ed47c1896e037c25d47898f121f025a0cb4702d62d0248fc16f1749145648f8c3b124214544914d6f9242235410188c0997b07e40fd89b48bfb17f42b1491f8a4e148428d891e9877148c28e8a74985b0bfc0c44b8983262e22615c34f07e60dfa02dc01f00b530960348067167d307e01a820f04122ff62a084ee8807100c1ac838697b30fe41f884a689ff146c27f4bd58902125c23c4b9384420822599c513194128f62c98d8b0ada15ac76c4a1b8b0e11e423e8361143508061008cde947301047db483d9eee0cc2365c5931b3d1a8e36586a3193d20de121825086b70b041ad483397b22f542248b8a905f0b5470c4675882a19d23aac7550ced110e22186608fa70c1451c46d98b3e3732065c0cb021a008436c47c987da012209ec051009e04f23cec101101910d60738435089d1d5633182e28e3316dc2d987d28c3f051c67842e3855e0b8a2fecd6f0b4915fe2db82af0afd01160228754842b17f42d240b980aa014c028850d0b120b4a022c0450f3a38b441e8527042a14b441781ff106e02e46e242159c5a20f4293879d008a0154029850d1c3a130c41781ff147902e6368865f19be387c3e44045808a02e405b8556808b2afc0298055008a32f4417850f0a5e390c41e4045814e) (q (ReplayFast.packedGroup 6 0x26dc30a86010d0e1c344cb8365081e015c4d1842d097226bc5ba89bb0b3e033430a86010c32318c37c86f70d3e1aa466084510896039c24a8cd896eb116c29783ae96cf0ebc1a883ac90430bfc4104b55844207c25a8c2d71e3d12e625c83e313752d3e2438670965f051c72644b98972125c5974b4d885e36cc2318b3d81fa3e9225cc5e309711eae3d589ba96770d946ed4b399efa234a3e0c5430fc91ebe2cd8e2e8973115c25c47ab8a4e234a25cc5db0f5e1eac25c87c1097612dc2eb883d88020a6a25cc83d0972176c3d587af06520cac20f483d932e16542408f5d035a074c4c185b90cfe2ce441e89ba96731204597cf5d132e16542f986fb18c6268a596c42d13452cae19485d882e704040b943bd890614fc1de837107cd2ca603d8b1d98d2097258dc4d904992bce17d815b1e292bc67778d4e953707fc777876e94a70ecc6fe85368fe716543f9493b82d63742069c0d30bb5241e18285de8ddf06c437748e983fe21062cb86c70b721b3432f88409087080c364865710833f9c26f483b885a167c10a41b7832206da19fc4990aa6175a069c5e506820cfc6bd85d88137034c04d43e187d2120c1e383e090430b546c84037831200dc0c3481784723d7a408c5f30ae61372405c15b1c4a35fc61648018dbe13ca2adc4150ab50d861b083c48fdf165c63e47d786d213723ddc4d10a5a3d023d1c301030d1da63b487868f370fa41f28353078d1e4e65282d28f13391c17647878ad63d623b6c59f0b3a294a3b4c5270b3e241a3b2c967082a252a3afc073080a35e23a9c5bd0b960cfa3a8c42119051d362c582cc8e93165c421421780a6085a129c2530c9e0aea3a2c54109e91d06216836908811cee2da85951edd1c862a18f5087df1624165419b87de066c307429b853635f230ec2ff068509862df8fbc843303541308d76842f078c30e4025804a17a202cc2190046016202ec217199a180402e470d87da1c322abc0e10aad1bf61268e11048d1b8e282858c8d7b384465282f48d6300541264557851e3372124c28f0aad077e12481de8d5707b4126463b88920e021aac2c70b1a0d5407a843e869f0d3c1bf40598c76016230ec3551ac517a6066805888df1014237448d8cca0b8a23ec301010e06321edc5b307b5114e48f8b3a889b280c4438101130905562428154888f10c422943db8b6a16dc4f042298b36191a0b7c06902dd04260628d92807700ec2cd8228807f00fc084422986a60f6a0e0c1c1045608a459541c197ca08b45974143838212ea059cdbf0166050c5944181918a22d447440b39b7e08b41148b2c815f1874306404b871213ba009c0130ebe3fec00981810166012c29380b1014a1d1415280130a4e02bc11c873a815f02bc1d9807300e2302a059c181000a004428980b304120c2e1b98d9e830306042a080af0162029403680710552113413b81a3060202cc02583b3000a003c084801300e6149c3a687210e8204045bd40b38166004a0c0c0af089a068c0c04271894237ba0c0c54105fa0b5422e85e51bde0c646d383411cbe12cc246404b8096004a057c07300da003c002806f015e03f40c081091b160c2c242818908fa0bec2c386ab00261644289844704e214841b284ef0f45111e6e7801284e3111c3c94181815e003c0028109015e03f4009807300de07240c082711baa11f4247842b002606b429387510bd2205c40145e98d7a202c258c5b30b5109c63cd8e73100102be138830b0026370c29387510b3e1644057879f107616cc77040af835a02bc05285e903ae3754258848f05f61ac22f4c1ad0bca17a418c85db091e1ac66e886ab8b6e16cc3eb44b180da01bc6b34429882a12b2138c01304e2004c29387690026149c25884290d5617a43a246ab9ff61eea2f4c3150b5910a6009806d00de060c29384b10e4216cc3a080130a4e164463e83050b5a1e2421445ad80e601c403782f105ea17342c5847c8963004c293806d00de060c39085b70026149c3a082af0e9a11fe0808cba889b1d94009442999760abc3a24387891219c2185c01304e3149c3a940b38a4e1d22025c5270ed1011e2478dee80273e14025804700e601bc4088271002602cc416848308f502ce7c2881100e601b405983e106ca10bc0258f851082011c1be882107160c2c1c68491193e213c59c8f7916ce1a74291801f018a1aa437e844c81673e1442e85b3009621042ca840f10421244378401390ba02cc00983870ff216cc42080b3014a01cc0378429082a12c4416847f08f610ac2e48d8d06ca0da46ed884e896301cc1d98c5509222082138c0470166004c138838688a70ecc7ca8460861701cc036837307c109c67c2885d1022012c7fe848f0b6621042ca81a31ba61fe20b7c2810091032666085951a89012e02380b30026012c2d683868097301c27c804706fa01cc038806f00960cb46ad8dbd0fba1cdc0b7878710ba2afc6e18def063203242a38507105a123c41087f904e2051c5a08431177a2f0c5da8e4b0d620c2c2b686ab08a50a9e0a38a5082df012c6de873700e2356c3ee807300de2afc6e18def0a8e20b4247882110ba051c2188239177a118c75d8ff10d661fe429f86d71f42213a025c04b060a1fbc7fd816f0fb90a862c98dfe8193011c039806d090e150c68d8389190d012e0238c0710ba1fbc27c80b1014a) (ReplayFast.packedGroup 6 0xd408a8225017e083c1b983c082df0d4c01a804f03c63edc03982291f0e221c1b9864680930e74041804917c204645d14049809206b406cc0db1a2209ac1458e6105aa39fc1648e5c813f2e741628c3c81070e741cc8c5b073a078c0418e5b186d020e041839d009e13e4111816f0322188c339809f07ea2f8462e80d90ebd064608a8505073a00d411481e3009e334410780a1179905be1ce838d18a503c60398407077e1d8c4a740a186de01bc6f280f91f69020e024839d071a00d4114804f0142020c6c381150a0a2e0c08686230ce6314c27c8071013e0fd41a98fb508de3172041c38d073a02840788d8109f2033c0c881ad0216012401a804f02760b0c5c180e7021a188c3398083013e305c6248c4f07d605ba04fc3ed013d04561c680351cc62b4c284820d0a86135c1bd40f1871a0e7405080cf0322012401a804f052e2e0c04180e718b2314c60e8c4d07e605ba050c399073a316a041c1e31f6e0ad4114820f09d20dcc2c6843d1e4501261cc804902523102024c049162e04541ce838d18a603940c880cf01da0ad401a81e307da03c46c38bbf074d012602781e3147204541ce838d073200d456b806f0162360427c804918a2315c1f9868c8093020c031806f0252045458b839d071a033c0248c3c810702c46c084f900da01bc08a8b17073a0e341cc80a10d1a3144041824f19b51a3604f868d192233445e6409f869e3162041c09f16c2313c5e383cd02da1c14041404983220fb402480eb179903c60788f67041d045608a812917352c5e091839d17c12b5e6f2820e95a72b4c323c0350c8d2b4e731838d1bb52b1e2478db6952303c473244bb8bc6399c25d80df096d2a26732803f09e929fe01c820e889330d42248c26831f063c0ca819103322e9a0c7ca7f031e065c5c64a7f97122e12531c597020233123c4c78905e9253e029801b044a10f47b34887880e3dec707843d0dc5095e038825690a33acc69e8f5e8067013c0198fc4895b0db425644cd90a239e2265c0930a863b5a142c4c318e107f6180889f112a10b443c82f911060abc2db85970e661cd417e888714c622bc2d085b90d8e31c433f865f0bf6132c266886d066a14740fe855d0fde158c65d80cf050a0fc4184894e94c70c0417c88830b6e21e453188ad135e21b2531c2f90602220c2db88790b9637844bb49bb892e399a4dbc48f18ed1d560a08754936716846eb49af8a4623a24b8c5b50b6e25c24d1c59319191e6e2e685cb0f35265e20a8562931f164472048d38986234a472c52511c9260e2ce851f0b4925de2968e3a926713443a247558eaa0cc2469c3650e8921de0d683568d7f051c08086be90e7179c7b4404b8722012a41ec1471f5619823d6cbc105be303a3a6c74d052e38220b9c1011e4205ca3d5c5b71eb11ea62908f2c8ee30abc0ff8e288ec7162415a8f688da726ac43981b113011afe65781728c7733940154615879a042206fc0df10790fd61fa863a88ef005423b424b89b6092a1dbc3f3076d016e062805a8c1f115c7cd433f8bc60cfa302c065184903de19280f68bd316d43b8456185f63f022a8c5b314c513fe2cb8f6489fb16443b144b98b2a3b9223bc00708ed03a60cb80e8895b120c6474495890e1afa228c4851ea5106624f8ef0810b021474744138b22165c4d443a7844a09f40244333855e38f211bc023045a17a20d7c4870a7e10841b983de83370da469a402b846e0ccc0d7819b005506be25c89af158e260c0d7845109fa1252199c7ab097226bc20984fd17b215841994237897226bc5638983083206cc27e84ac833704c471689bb0b220e9c5638983097226bc4cb84fd092a06c443b8237165a38b44dd89970f56066c4db85ab0df21a7c2a08b3b088108de09887ab1c5a26ec25c8591158e260c49982510b4e16e44bb85710cd60c1c11b82e089fb1eac7168ca3137500ae3d58e2d13761ea43d686110c1600ac2288ca3092b066c4db84b9135e10a40d1898e88a304c471689bb0b220e9e75789b2805738b44dd802b16710cce3d58e2d0b5626ea015cac7130612e44d781b110ee066c4db87ab1c5a26ec4cb8591082a263c0d189b311a600ac75185aa833738b44dd89970f5637dc37c8df502631eac71689bb097226bc4cb87a90f5a15ac2ba8f5d1c7208542d280fd0df21bfc380869f0bf61b042208b79095a12a4209841908a226dc142813114fe18544d18601092a183a098cac7130612e44d787ab1c5a26ec4cb856b0b4a1bfc2fd8451136e0a142ba82151c721c043608f5d01fa2de437c869f088212b420c841309521ea43d6819b026604c44d184950c26181430a8a88850b15442ae419b881e0d942b585a50e0619fc37f86d30ae62b5c1d38a9106fa185427f84fd0c020a140cd833288a338b44dd87ab0aea12e44d789970ad6085471c85a50e021b047ae80fd16f21be434f8441095a13e42288a7f15a62a4456bc12f162d2b4e0998131151129fe53f8ad7074a2b4a5bccac7130612e44d781ad0362389443b47ab9c5a1eaa5bbc40f0ac52c76128854318f12b1e58e89bb0b63116c2d8458b8b1636b42388ac6963b2c7455f4b7589b614ca58ec5471346167c46985271ae11bde2f282f71961034e2f280d28c33164434a402b936612e4207836502d234ac30c802b126638e40fd8b1c8c3334ac1284451819a))) (q (ReplayFast.packedGroup 6 0x212c3ad85271e12167c40940b9817202d402a82d90256048c3d981ff065e19dc36486571fce1dba091c053009e02dc05382a9001a000c10780b90166144c09580b900aa14947768794817302d416c876b1c3e1c647d6859f0e9d015605a82d900aa014c028830505a602e42c485130a22151c0c7876b02461d3a0c7c05300aa014418282d30b1214442a380b90a2602d416c818f0f66048c3ca418f80a60154028830505a616242888547016a02e4296851305b2063c42c85251089063e2ae86e70d923aa44258123102505ee0298051055a15c4645413d8a9235c209dc3010126150c13d413788b62072097c05500a2123c41984a508922e5205ac0b5025604bc3fd859f00a2013c09d813701fa1e3c6e68e1f0f7904ee0d6813b0f1d04be09780b59c4e02d43d980b500a2013c09e81ad026e1e5407e8e9c827b014402982d1060a02d4095871b0f2902d60958051009e05ec07e8137035a02d409dc05300a2013c16882cf060a0ab41988659039a19e40f981c10df6318c3a740b58256389c0bd813d008a014402780fd026e06b409d848f016a029c0eb8053103a1244414848505a2382470f830508f21d543ec413b80a60144254813b0d8904f607e8457027905ee7138e73029f2074221814d9c3e1f6209dc67f1ca20cc2097ce27101904ae71687eb0fc2167c7f487e68247167c6b8411983963bfa086cf0b1a39042e6c3878c81d73e0419740e986e63dda073c4b9057a15dc2be8eaa81cb03e47b6409f89aa078c278408392ca3c42024c481087d00d63298fbe806716dc6e3402f80ca01ac5a1400f801e027c017812901ca00d40f180491ef63112007c09f006a078c667803503c6020c085809f029a00bc0948fc70246396c0728397044a1d3405f80bb0162151c1d1800f0452177c01980f106c611cc610814d0216063c1f88bc100ce03ac1d380cf17ad027e01781290106042c00781e3013e053408c40e5825600be041810b001e078c074814d005e0e9409a8118805f078c0748e5b027600bc0f180e91cb630a4074803503c6089405f814d0106042c0078229072e0d6c08c402f83c603a472d8d87029a3dec2ec85bd006a089405580830412170413b800f0bc6177c097820f017e02ec058804f06fa03c4050802f19a204340cc8cd901ca039c36f801b16de11cc1b1410d96fa2f140868bdd02f6075a017c00f0106078c0748e5b1b0e08940a68035041e3dec2ef85d90b7a08242e08277017602fc078845d09b6186c31286930d0606446238b7d182a0d24073802f07720dac62583c908e600c45e28169032a053a0c8c6210c7a186c349808303c603a472d8d87044a05347bd85df017602fc078845d04fa06641868c0f0f5a0ee42398c2e82df0be4176413b9ef630e2097c1e301d23dec55f411591ee148c516404d86920132074c1e3006a333c04f4083801e078c07481150106078c01a804f044a043c10780b10dbe307a08ac00f01d204540f18e5b029a046409a8b9682333f1c60f411581d2027a026c04d07ee332a074c0e9022a0e940f18e5b172d04560f180e9044a02fc05d80b11ef6053401a8229009e0b1c087820f0dbe02bc2ef80f180c21282074c035009103662f18fdc815f1634050c43d0876006a04fc00f03c6020e01a820f09a2307a03ec59f1b8101260f18cce804f150c3a8400f83c60e7c007802707323dec72d839d009230ca030c5e30bb101261ce807c804f0124030839f001e004c1ce838d03c600d40278223013e191c1b784ed06e637947c380f10412009c13682670062020c082816901ca013c01a8013013e13e405082cd025e30a40c78b9719b2188c3398c2b1832312c5e480e916fd028616180a10275009e1cf8647009e003c0098061009200d41c6809f06de3e1c013812f059a02862a9829a804f009c01a81e3009e0e7c007801300920e3404f864706de082411184ed0a0a08a405080331cfe03641618e1504ed015e44785a91111009e1cf8e330c8e013c0f18399073a003c0098061009200d41c6809f06de37947c38cf90412039411184db0a0a13e411481f30426015c2e085cd04d6099418082f905fa0284019894f07b602bc09782c3004e063c2dc85f30c8a1bec1178115170e2da45c88b8b171e05ac074411599b2188431186d50ce614a461483ed18c60e02013c03503c608a4323839f071a003c009809f0a0a01241cc839d06de00cc0138b80815f0b3409d8715096e067c0eb409f83c6398c107407d8ab230e2024c39f001e004c0f18035009e083c0878de4804f009c1ce8399022a2f7a013c09f00c20e741cc8b9f1796009c5b280491865009e0b580c7004e02bc03e824f1a2230ca08ac12f187d027e0078013006a013c041c22903c6083c27484ed0ec6379407c858c801f0e64041800f17420e641628c40809309b4688400f806a078c10781150532078c7bd85050092020c01a8229009e0dbc276800f00e21d8c4a783551731003e1b78115009205bc1c68083013e06445cc8035001e078c7bd84f90452046416482c5058e1b8c21f845d18262f6c6188c23019e0a04036806300de0fb4026834f0d121a2c3498613076e0f345ae8197168906461b7811503c63dec2828049010600d4114804f1bca2e6407a8fb4822b0124041803503c6013c08a82250162083c6f2810f173105be0b7835303c6) (q (ReplayFast.packedGroup 6 0x1a0a09cc53f0271106e009851300be043c20d451b8a362342341c51b11d509d6279858909a6189c13a4679844a0a2c13946738a4e146c339435d85160d721c6c1f309fd027e268809f00aa102c70d400f871a003c70d467391a221a477589008273004c28984f706e20d6a06fc0df02711966195849b0bb5191e08087f281333f3c3e98cbe800f001c04c46138b6e184a31fc037013230b231ec8bb1195189626c822081e7326c6ad80f30f250886110805518de07c2311c89714663bac4ce46219a1e0b2a30dc37507c10c7e18f83210181143e1398a7f04ed0e161c2850e8003148400044c1867e03640a1429b9bde103455f40b985aa02e20e8c1d10535050e22b85e302860b3c26040018a4e242400085270c36168c47f8e93119d17e615a8fc88003168c0008514886b178c21a40018002004c06c82658bc6122422b826502860b3a000c0010c4113a6110850c87e710341f9434d8aaa154c06041dd848a0e92016c31909d100062fc85a3119e149c484852711be0abc2db875d0eb2146c63186d90df2195c66f88ff005a318c37c869f0b3e164421680ff193e3fa4379834d03ba00022fcc5f90a4e0bec1918f35008a05044888d311211184e2d989ec8bf317e430946218a4e246230dc52710cd184e29388fe8bf3168c29388cf1dd6219a2b0c3010aaf024c24581888a5317ac0e7861c8383122c0e041a9856206a40d386bd05a5147e07982d28287126c0a145179bf6119a288c2391f410cf618c8abf05aa0fd419e44e985aa034a26ecc3b0bb1130626080c0886b10d42eb44d78986137225dc4151b5112e62e085d88397072c0dd8c850006056c7f944b79a2e0d02255cfb902ce126c73340b5816a062a254c167185912965bb8d2a88f303f4225444f8a8e176206cc32901b1112e7358d56832f0c040cb44498532177a21ecd1504e510ee18a85e51b5a3e0c2ec42658912099212bc3050fdd000e0018256815f000c05740a18006028221ac0030975107e001887281bf000c06f40d38006034a20dc00310010fde001863e87eb000c2ab429b80060a6a1f9c0031e7d0ade00182b687d7000c7da43bb80061b7a1dcc003168d0ede0018fde874f000c7e943a5800615821d1c0031d890e760018fb68627000c189439980060eea1cbc0031f0d0df60018e0286c7000c20d435b800620921aac0031bc90d3e0018d72837b000c0de43338006329a170c0031a11030600180c0859f000c20f401b8006006a166c14109990b266618f8a858f050414bc2f91e690a4e0d88334850b144c2d7427d90ee12f2136c1b11ad509ae1018a6284cb000c2f189a6849b125c5ea8ef708f508be3738fa71fc90856680847a841f150c64a420d8a8e241a0ebcd8d0ade3c4a0e6c24d174a0a4c2ec41c18602024c768818b07623ce201ac0351b8906761828c7c832f150c0498278806b00d436841958a8e0a820c8cef91d5905ee24187c0829f0bec710414d85f62af209ec1b1085104de0e88fd0825f125c6b0412b80060c547fb8b508247125c6f740b98632397a05bc0030956215412280a0816b06740c640b38b6a31d2053c0dd1d050156110850a80a715ac2ba821480a336dc2ad848f0a8e3afa001c82f0005013e2da85a6808b0bec722400d8a3604f2001c0b505b201540228e1f00063b343b5873d0eb61d843a5874f0e86145c2ce84c5085a16dc1994003801a000c05a8045041e015416c80b7014e014c02782a90a6602ca022c0b505b204ac05b80a700a6014402780b90552048c09b86550cba195c35486a50d8219dc19a832f035a064c18282d305621f6440e8307008a04e440680fd1981011602a80b505b2214c40e85a1035a1ecc38e812b08ae0e844068045025e10b40a781b3094e10d422587c9089d04de0c88123017202d416c814d0f6601544298ecd05763cf40bd81f30f0604dc1cd8541101a168427a842d1c3e1c64142414d816a0b643d982af029905ee09580b505b2048c3d98191016e029c1548ecd00a6014402782bb057a3cf40f980fd0f0604e42a081ad066a19dc331817b05a60c1470f87d905c208d4139879d03f905ee1588d850fb1048e0c880b90a260154095805300a2013c09187a502f6065437c87030cfe0cd419781ad060a0b4c2c48657057a065c07e839b0271065e15d8f3d03e61d143bc41958b4a167c40a413d8b3a04f2091c195025606444c187030cfe02e4289805300a20cbc18282d3055a1e54091878e832b04ac0c889830e0619fc37c86570b3a02e4289805300a2013c19a817b1e1206b415d82bd1e7a0c140f980fd05a604e42c4839b0e8a3fa43be419180aa02d416c81908173015405a82d9017206463b587610b3a1d9c2d98fd68173014c02880b903220b4c182812b016a0b647668edd10b1064605a82d90f662034001800d055a16240ca881d03e6082415d85410cba13bc352818f86ca327a05cc05300a202e418282d3055a16240c7819503e60aec32f8703130606420cac053009e02cc7218fba8323015405b80a700a6013c40a859f19721be432b82bb055207cc059418f80a6014405c830505a60ab402a87a50f1e1e5428f8123885a38fc01540b98256015405c87a50bf2260a05cc12b065e19dc32b812b016e029c029804f0a4e0aa459b8bfb02f6089c15d405580aa14b470e4055816a015416c812b0172) (ReplayFast.packedGroup 6 0x1e22085c2f90646042c799413d856600041a787050ad616cc6c185a51126288450081610e022914360813c896316dc2d989d28133291404c8892869f0d3c00084b10c4a167c3b08f590d4e16dc2d9888089630be41918f33048613742f184f7096216ac38086c10dfe17ec01586a7114a22346db855b091e151c76044f789ee1bea312c7ab0c491bee01586a711390d6e216835a8c4b21ec353896e869f00041a787050ad615dc2d985a500561be437f827f0cae17ec3128f3d121a1bec7498902869f0acc00081610bc61c142b5834f141d1c162d3859f0b3a268444d875d146d11062208f590b6a16cc7ae8ea51b0503961b7859b072e03941aa44f585fe0b5468343ef848a0e943b184d30e890e7e12885ab0df21644742875f0e0a3702159c31905650b2e27a839f09e10ace16a82b309a214b44bb8e430b961d4c6c7802c85670a6c55f85e505aa30ec12480b105321d4c1f782cb0bf213d415983548ef32afc2a387188ed71d141cd8e42800f001c254463f839e122417f863e81df03bc544476785662d52086c2b1061e356c64d8ca5021a0b4a021c043003512a60e7848907d612a2069c31901a51d8e1bb836f07491d8671c85a68ebf08842d346a7820237cc35385a48ebb04044c7475b89ee00aa3acc52d1e8d1d5624d80c0887b069c060421f9b0e087c21e451f8a3e38423a8cd871eb512d664b808708fa175c25a8ff888eb335c23a872083e3296c5348a77168228b2057c3bb03e202ba294c3bb015d0cae038806d014a02c47f740bb81760cac26e426384c614a23a7ca2d14d20ecc53b474d916e156c45e43858aa60e123a5c52312d11a0e46c88df0d06235a3a1c51d14e1133e11c84cf1d6e130239ec52312491c764828523149507b60f681cc8637179418d8fdc8e37238c29189ee8e3316446d147158992051c529470794de22b40d88a148e0b16dc2d989e91efe272237dc861132e2192379c5b50b6e24da265c48b099504de6e1813702c11b7e2a484c08db310bc05946d58b261c1a367ca5b1982292a365c3b30bd1050e22b81428d7b16dc2d989f2841731bc10585d8893f0da44d1419f833e176a0aac49f02a9085620382148d5300047ac469386d21b3c3eb468d80f61d1a213c4570b9a170421346838a42064233cc5b50b6e277a205c40b1d7d0f065fc8b3517d509361e8810882c313b42408673092e04bc10a84070782093400b81608ce70c8c4dd413789da0cfc06c8399026e030232cc15900351896437810112a5188e2d286f90df61b2425e45f5890219c20e0cdb31cae03f40e044a586ca129202fc05f008515fe06786348a3704ec053819689fb09e4765827a873b34ac1ce872089ef16cc7ac44f3916a06040fd89288643165c7ab41a9864206a21adc5970afd02de6ea80b682330bf408c409f813e0d6a0a6c485029904c62d9813088ef005c23b44ed8bc6196204fc4d3013d00be033802e89cf16dc59744c18b66366225ec593102112ce242880a81ef02ec07b42278b661b2a02cc22700b10ade7fa82b6888300047ac80531b0510fe000843587b63d6220fc39909790d3e2d287030cfe1bfc2fd8e810ab90c9e1938325069d106e19382ef0bb5100e18a84dc87d7073c2448b6301da30b2072c5c90b1a03bc07241c186ca07021d1c5bd0b8209ca185c45706150e262aa850a861717ac675427583a604fa110c5b70b66238210bca491dd622aa104c42f1b69079e2018f2483af166c29f8b4e8223075c2ba844081f316dc2d9893c81c717d42eb40a186021eba04fc3711eed01566c386788093022c1f24001814200041918319060a07cc2c884ff1c7231f4071403d9a4e3324104843f03cd000600080a1071a146a007c3b703aa0bf41a1400180021344050859b0026144c01e804106de003c1f5805509820364733826508ae01242598a911f25015600980a1007a0104000859b09a20dbc1f5842b072e13b41b281f30a2601542f3841f015e03e470883db09fe027a071c5271189027e7898d8d0b3e264a02ac013014200f402080010b3613441b783eb04ea0e5c289800f09da068c0f98d270546082410b8055013e386c16582d30a8e15541c4811b022203040718de304a2088213ac2d501e22e4c7a4403d80021344050851309de16f42e585410bb23f7469c85471e6609d201cc039007a063213ac0a103e608862c884ff005638e4789856d0b3e36644b78239125903d61d1818c81e30bf401640a181e20c64050830501ea1a0a0a1c143093210d207ace4909f903c605080010b36004c110837706de0e5c07885bd09ce13742ec86890b1a0a5414c80f51c2e0d52078c01300020284110837706de0e5c289830b09e213541dd810f05a608947bd80bb017e177c07884770ce5088628984f309ee16242de868909ba176420d829904e9028628980010b36004c2688e3b1e8e390c2e485cb0a7e0d943dd836f07d60e5c2158625060a0c64191822106aa028407780f907b63dd426085911b1a17cc37d8c6313f2188c77488908c4b00042cd84d100261eec2898f4706de0fac1cb83651c76172c2de8e430bb618942de85d90aa6176c2e4801309821a3425046258026144c05784711e6a1892346c5bd0bb610ac24f81a907b63c4c27e8d8d0b3e197c47c8993129a3e7c4e6451b8a4e146a344c4dd0bb20a6416946838a4e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4c4dc42618ea626e415785970e0a285c2db82610b7232ec33f847884c31c1450b89b90b6e1fbc2db8a79145e26e42cb870919660c14130876b0e9a399a130ca79145e26e42db8705142e165c6c286e70b7219fc53884150efa39ac130477d860a176429ac5470abd09864dc82af0b6e32ec07e8df10d2e1d4c2df82610f4601d40a08d371e8a14d411a87531372165c0198d8503e61b9c0cb8f73145d1d4e4b5875313711dae18289ba81cf165407347678cbe09fa047c54306c6023c1ce47618b2e26e23afc5970be51d760d68d6a8e0b02e438247538e3200ca3a6c48f14d62d0452f471983f2248a382c9b90e0a27c445787138b6e0abc23f8a4c8983165c2d984c10af632ea382cd5b1b0e3c2a380c8f7132207e44a546fb886a24d2379c00915d21b4e6b786c3197a3c6c49a46c3924232f44b445698ad21f4209fc2ff0b36179409f46a785f6075c1918f351e66266c0ab8c9d0d4e091412846a78a7e0eec70383a48d1716e477a85a68d0b1c4c3304683908639b233cc2f91e6519ce2cb8d84815f35c4057855c855731f41558c6a8cdf07fc12a864d195a1b0c79e857b0edd193e0fc8fbf0c9e3e7a25ccf33064612e2306c33f09da03640604377840e081400d436b87a20d2630686850d160d24386836b09f22dd20c0c377030226040fc89448c8714ac721407380da01cc1f2463d8a6a157a04dcacd01362a72312c53f1d21188e0f980328bf331ac6d181f31b7515be2cd856e8ba3165c662425f84be0022174c2e91ac9161e05f8cfe877f382c1df456f8a7e319a279c5971f6513862478dd2813f179c00d8207013d0d3e2f184ed0ce60d3a210c5990bc212ba0f3c1a3084206bc29f837303ce320a04ec5b50922374a04ac0950136027226bc4c90981034e17f80d2827f122c337409d813a04fa19ec5150a662fb2185c4ed01a6074c2e6833d061512ee291886c896b22c40808a4e888b293408088ae88830404482443592aa04044384429891e139a20ec2fd01a50fbe01581ff07dd0fce31e88bb03f624ba1f7c02b040622fa1efc14705c50e7e2de85cb068d09c614d8270872f0ac417c841d064613721bbc4db09e509de038806d04ed0cae76d802a861f0c8c3c6408f8916023c74642f39da6059a165c5e505fe0c540a9841d1b5a0fcc2ec42b3951e1bb4553401980323a7a13fc661167a0b8a003c63f000e059a10bc3df06ca135a0b0c9031dd621aa09bc10110d5049e0ff886a81f703ec02a827f1116049c4c640fb84fe013c02a8137000203ec0b0859f0b4e16cc10b40fb800226ac36980fa82c3015413f8899133e3bac51a4137826e000474a8160826f09fc02a85b7026e299a0b0c00104fe01542c88a590b661c242d386b90ada058209bc00104fe0154339813712e909fe13f80010b460acc1658057911a16cc02b42cb8a4a098c08088f0856700ac2d985a9131109fe13c80010a4a09941b489030b661aa213cc0010eb505862b785910bc605843b483b309c231da132c5910c4615b42b58da084c7263c2b5857704fd091e2f18fd8839710340e540f58b6a3932007c0a5001d020e7a780f480fb0a6c6de84ed06f9013e00080b900aa013c041824100fa1de2041c0830a4a013c1208e390ef1020e55f8547009e015404182410f0e16942d386ff0b6e17ec4f2855b138d090617e86430059020e6f7848f05362afc18c85e509da26ec04186790b22169c2b7859f0ed2276427388988107190c6ad800f000501f62db8682809f01541208abf0a8e013c09e807d0a4a3cbc3a688b30bf637c203ec591147a020c03e88c3048e231a03eca3d0b22098c0fd856b097624aa027c319048226ec079804f00fa3cbc45c86f31d2901f61208319137603cc292804f92e228f403e88c90b3e013a03ec1fb00fa24b2079c319137603ca131c5a7147a16dc0fd8926809f013c4654241957e04f412042478b6e12ea120c547048215ac38c424180aa184c2d3413d85ee0bcc01640f386320ac4079413790fe1a9c4e841279dd6287a088c30f04c6356a07dc5ab0e021b0421440e585aa3d32057c5710dce195c79e405f85fe388202ac05500be15044bb405f80aa017c26880010eb214b43dd89770b7a17242e580af04161d9c072806f00da3d3c6c58127024a310a057c2b104a20bcc20e8264814f3a64123409985f63cca02fc0550eb20d9402a89770b7a0acc00085ab08821be43808703026e1a7c360867f02223d642d980991401015609e839f0602150421a82b307de029c02a874509aa16242c3854106020cac02f80fb077618940508105021e17e416983291f3a174413984b50551029e1bb836f05660fbc1cf8541027a0c04195839700aa029c26a83bb021e0b4c1948f9d04f209cc04382a8814f0fbc21f859b06ee0dbc15983ef073e150409e8301000216ac19583970b1a10ac165876b00aa0d9437c869f08ee121429480af04821bec1e082a9014e11f407e844509623d6237dc2211eb103ee3a284d50b12161c180854100be0eec08780fb05a605fc7ce827887df04f41cf83010c860c8c79983ef06ee017a1cfc435027a00041cf46258b3611dc2428fcb0a5113de64b8002886b04f400084ed0bc60724083834f0869087e2c88ce6820f04bc4dd8fd10652347a02fc08d020e017a02ac21f00a90d3e15883230bb21a2426e810f052a) (ReplayFast.packedGroup 6 0x18c463284651a8605dc2bc8437087208ec11e807900ee14dc1fc85ec859f165c3854215842a080c12e859703d20afc0b88f2a842b080c3cb41918b3638c2097ca951fd5034e06989eb1f1204bc4f24181953615cc4d7412f81a627ac4b98e330a5e23740c089e681a7034c4df82cf000203f4097812b06ee271410a81f300aa06444f2437782d21f1c3e5837713ca068c67489e70b3a0cd47848d710bfa064c143854f0afd0dde67489731e5e112c49c412f825e25ca069c9730f9a04ac16a82cf0202034c43e42cf800204ac41d89d6842b13fc4b941d1885a39f2097c87d020204aa083c107025e15546e184ed059e125c2f181070bb60cfc0978dc303a23f42083c215020d0dd62a4896c842b26ec09784970bc63b8c2768dc30902072410a81d086e329a40ff891686db102420543558bca388a195c5930b6a1a52188c4870f8100f62688e3b062200f218fc10101cd0c4638884f085730ac428f41638b9a0bb417882b902c50bce18f8f0485d71b4c56f42e78da62fba0eac2f904f60e8c04882450035070e0ea81c306360cfc06042d783660cd2109c2f704860c4417841c1885e07020cbc0010b5502d62458301012602d40cb412b932a084c16c812a85a31bac6f8412b8256290c1098531194104ae095821311fa27ec130c52304c10a2616b841c84c326bc7d485730edd04ae401821305ae04ac20e8950842729142d98a470002169c2cf8a32825729142d9812b148e0004109877913f504ae522821313f604ac13089ce842729141308a33139e16cc10985a9148d084e2d9824f05b226542cb87ef0d2a0c14320878d1e2e084c2e085af0a263ec447e426191fa193c4ca418183fe26bc2bb8e2a819f008413082a3019e14cc16840cf84c2008415180cf15ee3d62067c02104c20a240c082a3019d0b465868f58819f13e42d587030cfe0cd437f85fb1eb22c345848e690aba0e6c1c9813507e2033c57e8b0116be2a12144c02104c200241518add1eb109860008021804209843a588c084c30a8c00486d300422b7446784590b7231ac01981dd0cfe194c32f82350e3631f419a825d057e0ac4182817105da0bec119c4bb1159008600486d30546008422b8bea80430a8c00486d315ba11642dc86c703ba098433f86450ca6197c2fd8969136a248453783350466097415f899703620082130c2a300121b4c56e84590b721b1c271884103ba19fc32286530bf6235449a89b1066a08cc12e85630362322212bc841065507ee2bb8f3c83c32474539896713d6193c4d841dd91de26144d78a148043008406241c586320d0a0dcc5e51ce105662e585bd096e0e7a09dc0ab051e0782062c05b018a1c5a092ccf30101044e55885ce820b16642f08b1c817b3efc6e4864c806b07ec2918034816b062c11a8ec8813f198432a8cd5055e0c040cb823505ce3f840a081ad0aad01ce29885e680df08141038528808b132436f4017802e355c180855701da01bc022809300e6065c6f48207040a0ddc1ce8cef077a335c787816680e7005c6ab83010aae03b403780930b3601cc1bb8371077a3b4470582eb017a3592039c0171aae0c042ab80ed00de011409d809f193a0eec3a2837100360914039409f82760a2418080170aae01142cd815b08ea1aaa039ccef02cd005e022809309160c042a081b9002e35a46958b6d00e60dc404f818b0a3608141bb815702b2077475a80bf19da37a204fc541002e34ac1b8848b00e6041412b4017802e02d42458b3101260c0404f8105031605641b984ca816b01142458b31002e146c049848b060213ac1bb8fc30995005e0e281b90126122c1808371077a3b441fb83fb002e090c04c40178392005c05a8113024a3214194844905a1095e02283770a35077617983bd0cb105362f58820808b122c2cd820e804f1c1450b826113e20114457814d149a009c53881b113720b1c0b94027829a009c2a0859b149a165413089f105f22d3c2fa8a2f14d616d43848a7919660b1c7b54027808a22bc526814d14ea07744dc84451e42039c1b28e0d004e01d40bc81ad0bc612520eec9b914f201143828a17115e29c40d88a4d0b2a053413089f10b663ba40b983050282384a0a6c96b008a22bc52689b9088a053438c8a62829b15d42bb8db0808b09844f8871304a2011453a870504c227c450b88571372095c0a68a79098e16cc1b287ef0daa0c140f9837506da07740cb414d94f21c4c5388a2f082a095c1b289b9008a29d42c98261029a27c212bc9b9008a29d42c9871314e209844f88355145e095c20a8a79029b16cc1ec80a300ea0ecc5358a4d029a03f407343559da20ec453c804514ea09844f88e7b046a026212bc0451c1a29d2022c71314e21a9c5178415008a09844f8825104ae091411a876114f2215c3a68a6b090a056c50d847706aa1d123a6c5b30e161a641d98f9111a629f2353c04504c227c442b86a6808b1c1450b826113e21c4c12889b903e6095c11a876114f216cc3f786950b721c2418286770cbe1ae419a82bf057606b407e857b008a355c52a853c84af1c144dc8a790b66285c12b826113e20bec6ac471393721c4c3a68a6b0b6a165c13089f105f6178c52f84311e6a3b8c0a0848f1c991d361828261008a27c2389c705142e165c63e85b314f10d5e2cb85b70e120d5c2dc8cd5035a1d9a130c261115e)) (q (ReplayFast.packedGroup 6 0x3a5c3f1402f802a00bc031808d0eea34cc318867d0525018e00a802f00c6019403482590ca218c469980bf01a2025c05b40d1805e018c0fc80b6817f0f8c3ab40978b2e01940348096816f0f8c11d4015805e005403280690e461cac2ca87250e3e07e404bc2530aee1ce2049c48f08d100be046802f002a000c033806b00ca024c3cc878b0e4a01e43c8842f0362145a049c097011a018c0178003012602dc0808807092e1f1205bc7ff02561f7c0e586ad1a65025e0468063005e0054033806b0e5a1cac69686b70cd6096c39380938bc2091a039c0150006019c032872900e61e2a046c3e300c500be0178063002a000c08387250f1601e469981b10c6219f43178092805f00bc0318599002a041c2f0808d01a60be479a8f3306460ac47718471025e090c0f68f030a0a1372046c097005e000c04687b90f7e34cc080862d0d421232046c17500c617842cc82f90119025e01780630b32005439385e105f205d4046c7e5010f3cd42368ee2805f00542db80870e4a165c0174087810e019c032810700f202340954087810e018c03380691a6618a466a82e5060a024e69986330d8a3b3c2478fce810f0054001806700ca021c394408d8ad2096a043c78b04b619a431880738fa21f7a031c85b00c6000c3f680150e6a16cc039870b0c6234cc083883e80e7165c3da40639056203c00a873500ce019425b806700d618a465984aa802b0054035806700e619246598063095620aa039c01500e62b243c2407380e6041c00a882b010e1acc36b885b002a05a40fe80731a5e21342cd8541070d021e00a806700d612aa039c0150f6a20fc031882b0b6a165c639806719e2207a031c01500c6266c3ed4063802a05543da402f8e1e096a00ac3e3005e0054128402f805e0054033806900c60b645dd40638bc2082a017c5e1002a082c04985e10b3205f40bf84ba802b01ac032806900c601cc0468015010e2d640178ecf0be21ac47dc40879ec2005403980630b32021c30284211d9e048c1df4087802a02340398ebd1d150056046807300c6019c0328069002a069c0d5802f167e3af441a401580e602340318f970b3200bc0b38d6501a200542c684a100ca01ac0348b59017e10342048b1b010e11aa046c10500c601ac032808d05b22d6a046c0730119024e032806905b22d5a046c361078a0d7c7864087812e08945a94073860216642f0848080c70c042cc85e10902018c039806700d2023404387c51e8a1e62043c06700d616d40438d2c811b019c03487bf1e8a1e42043c6b50b261c2a039c06300ce01ac03987cf10461e8412d86690d6a34b4402407380c6132c04980730bc2019c03580691ec607345de40638bc2132c049859900c6019c0358069010e3d8c5de8ac3158a099c04681a508d601143fa8d5110710236031859909961784043806700d601a426c88230bd2211a043c087011a0c0420c814f016e09a424e82f1064a030226cc0930b26019c03580691ec62b143848e7b196620246968826899717840bf83010b3212ee0ba85ce896f1f443da44ab9a5a203a001c0630b62000c3ed849f85ee00b2001c06b00ce000c2d8882b101e34b435b866b04b61ed224bc66504b5072e033806b1a5a317c3fe415580ce01a47a2400380ce01942d887b500061f6c12d86690c62055439a87d1101d05563da80030fb6096c33386d702aa2134697885a82ab0bfc2f2859b0901000e2f282f7062a162c40f84970e6a056c42a815505e2176400181cb0ded125e3da806700ca203c0808cb70fa1123666087c2890305d471044778b46033a23ac4db019d11560008f2f04f111260048b72888b120c10744398d2209ea0f6c1ed0646176221bc0cb157105de0bb85d888173d642bb840a883b16e465d865f055e0afc47181f9127d102e15d875a837706ec30e436b86d602021fdc1e314fd08660ff851915e1010e122821900850c2e16a830a848f0be479a83231e663b8c0d384f70bb1067e2f1849b033e091a1fcc8ed10d606c448d43f78b6e1c2a1f8c2e302d619821ecc4150b2a353463e85fb0ef90ef62c884151f1e15ac2fe43bb871a01521d1c1f90065028624480a0818b115454b401f803e0312007c5eb001d0e7e08384aa85d3136427441a589a2190a091c1a505d101f6091807c873b166c29441cb839e072a160c2c10ea1003e054800e872f04042178147107a1f4c24642898a8614fc06742858b221a2a11ec5970be607e4753421f899236e203cc02b047601e43cf821f0b22261a10fc289136101e60158079119a087c4d58523047901e603c88cc845f1a7c35781c080f301e41ce89ad0a46068c4d5407992fe1d6c4d8822f00f208ea10fc131073a26b410f89b10a5638ca10fc21f050908be06985b7025616546fa822e86ef17841cb423b805608ec466802b06ee26c449885470a9226b42f087f10bb226ac18280350a46034c7f183150da239244bf4377800200ac2d98376850b000414285a486df0dbc6ed439d8056152411d4377850a169a11ec23d13150a162cf899c847b127c095423b8b6608ec0958df50dce0b64599855c847726744d8859f042300046b8417786460ac46548d191e6901e619188350a8e0ac401581310bc205bc11a80790dce0a142ae4079842214e42b2869480ef0ecc0a38cc7091a19840c9865b0caa197436b8cb319aa) (q (ReplayFast.packedGroup 6 0x1be47ab8a5c80ab0b6465080550a62295a02ac1cb1216268402a82d9021632844ed85130b6e23a202ac9a10286295c4ab805514123cc401380eb028606bc52b414392ae3e240a18026835f148c48540558b6201520a1c1af134101564d08027146e072c52b81af12ae20640cb8eeb0df2226c32b801700aa07cc66f814313b5072e01389a1032e1be43648001121607fc6e28a5c835f13fc0fc890a834f38b450181a713fe06bc05b89fc835f25ec71688e5140506ae2528264834f069c7168a030b3a38b41088a02834f152450041a58ede372c0aa40bf997615f43f940978b361344158858d0646025c69c80be82c307cc0b04175877609e205bc27909a20e3405b403d8002093c1c686a90b6a00f40b080b703f2162426a822115e603be00080ef02e90586142856b0aee334a077c0011eb21d6c2d981f902c101de2cd80ee8007000c03b41a1800618d2026c0030099066e00185ec82ff000c308417d800617ba0bac5ab0df2195c2054163882a01aa0aac9af03fe3a1a0a7c5fb132d03ae42186830cee03aa071c1a106a902be15784ce814f055401e80a7015e038c1dd411b822e046c0c640e381c60be400b81a306463ccc6c382b881c705540718017029d038e0aa80e31c5a104c02a81f302c6000465c86f90dfe195c2fd8cdf01a6265c4e141638a8215ac0f48162829f150400085ab0df2195c0a781638ae21db415d81f312ed053e7f488a11dd628fa071c155029e038c0f987690002169437c865719be0c844f040e38bc6166c05b80550b12134c0d7842301c5053e2a0859b05f20e1c2f184ed06460ac414b85d905723184371834e815f00f405780a6817702ac056837c815f02bc0008a671eb102be0aa80af07b63eba057c521015e149405d8264817b14847d7856b144e066c6c140bb91e60da447d40af85f23ccc1218245052e0ac41918f55029e149405740a79c5a029c05d80bd13c5050e15882ca817b20b424f40bb9c5a05547a584130b72197c05c80bc816b02d42ff844a814f38b401e815514da029c53480bb0285053e0a98157011d050e50889170ba61ba475485490da219fc322865f066a0cbc0c9814e817738b40aa8371014f29b45088413014e009c0228235017619e44f140bb88262844053802714da3d2c2dc865f0a9215042cd86730dce02f400b80bb145102f64518c7f148102ee18083871ee62992053c5411e9620b429689771bb6179c52081f314c600cc3f788a313c60c143b1403d9c5a104c01e80bb017a28440ba80a71e96058c0ce8060814f151c05384131e961a5401386e70aba147448b40a79422104c2aa8f4b02c60674053814282c73d2c5328251028a228a0a1c555105a399c24d8163028505d671680ce817b00f405e8155017638b4067800102ea01540f98e3700aa07cc2d28d710df2151c3258255046a12e20bac1a302ea07e40be417583461db42d2817d0df2195c0fd8284817b00f44a180bd12ba00040ba81a302fd05d64a483bd0ed2256c7848d710bc63ada05ec03d1c5a11d205dce2d02aa033c05e817500aa068c0be80bb02ff2584006895e817707e405d417d922a0034489417592c6278c7838032817b07cc0ba896313c602f4536417583e602ee00083db050900f60aa8e2d007a05d2057c8631dd623ea01ec13d157e151c0be8001007a236c0578936807b37bc18c829b0bca05fc1388c8519f60d0c2e580bb0b3614b401e417f8ed232e437c865719be07cc02a80b71d8606ba0bec82d12c6245c24f817c82eb05d44b1891714d219bc11a8d5b02fb278c3278a6c82eb05d41f987a882eb24444ae80011c3202ba0aace2d1352232c293875a829f08c466f81d905060c341a2821c825f0bec7634123852a3e62082c02b03fe29da074ca6d116227cc7ed8a6081a3110446a40b78c4a0152049cdad08760bdc177408d87fe10f2039c10714dd01ae33986e70abd01a6372855a80cf1ddc2af406581fa02d2031c5950b7100be3a38d4d0e7e17ec50e4015932221e403d89348007018c00180650fea005437c8681016e2022001c0630006000401780691a5d00be033806b005e20e408385e3002a209c37c86630d5e01cc40d80931dc500be0018001005e018c0158f2f0efe0234398877b1a6502360018001005e33a423c826280cb000c000806500d33ac436d40658b66000c2c8806b00d214f42b68d3a80c7018c23580150df2198c001806900ca2144039406581a2166c031846b002a1be4340864b0c56000c017806500d20964428877f10620be40468671107234cc6a08731002e1fd2068c06308d6000c0348851108d02fe1588f3301320bd42e08a950bb5025e26882230a5a0e22031c0150df2198c0318323012e0ca41918175017e0b0c2688003000201ac034852d01d20e140f78eb9183502fe001800100d214b40f78c1280c7005437c864b00ca01a412c80d1017e018c3bf40d180c600aa05fc6af0cc618ac033806b00ca096c03188090faa34b43e88e13104e056c398402f800600bc0cb40b780d6019469440978f42096c3e7408d8d5e1a040358065012e209c08384830119025e033806b1ce9023641c8d370fe9018e2d98619000500be031802e80e700ac12d87d480c71bfc2fd800300023c9c55f402f80061fa42d985a90fc500560cb8003805e01cc001802f002a18b4350878b0fbe) (ReplayFast.packedGroup 6 0xaa427c80c30122016c57340918b32166c00585850b1e189c18283230d7a31f40ee40858016144c2e381f301563ccc2cd85990b1e1af42dc82570cbe26d466f89ee80b72a3c02c8aec807f0a3414785bb0bb100860108ced051a0a2c2c2821a80430ce419d8585023a2c5200fc5c50b36171c2cc85c3003e008401f80ad01b6037407080d50c1e0eb41d4836500b6024412780f9023e3d0c38e8515119e0d4c04280e7063e0ba41e38d2301fa03b456084fc8123166c2cc80090da603bc5408acb025a048404840f98b8a171c2dd85c315262b545548b190dda04b40b88112816f143428a405b86ca035407080db015a02a42cd8599053e03e436980b715022a6453d8ae115ca1c7428a805b07da13e4300868706fe0e042198d8c807f045c01f801f0b36166428a869b0aa6045c08480218b8a171c2dd85c300022c6407d813502660082084c5c70b760b54077829f076e0e9c0df8340807f0b5458c401f8b8a171c2dd85c3003e000458c8b2702660e54010c12d02422b5454984370225007e010836d0042007c01f40ed8b361664119403f807e0a740608317037e171c2dd8ce2807f166c2c0859919f6340c15280b70276145200fc59b0b3202a405680db01ba038406a829f01f21b4c05b8ae515022b2c54c85150706007c76f8115079a2b8a00fca9900b6180c30585c307920f8400f8d5302d205b45558abb01da00fa010c59b0b32170c2c3811701b6038406a860f023e3b7c1ac83c907c20d941c580210246093c54981091551048e2cc859b0042233c38e824f063e0aca08fc5c50b860f942cc859b0042093c08f88cf0e3a04540918a8d16422a941e7831f0dd9048e2cd8599082a24742918a6e822b166c2cc8114823f2a4c5928b230c2a2aa208bc58719de16ec060828d1cb103ee0008b2681f3166c6cd83b7001103be2cd859900120baa05bc59b0b321bca05ac5990a2902ae2cd825e81232acc0658aaa811703f405a406f8b2e368a029c12f04a1012629187708087178c1918ee309da05da01ec4c901d5006e0058e2d14950036006801b001600ac25a8a611d420742006c5b10019006e006800b0b62293a006c00d034e00ac0058a4f04c2240a006c01b00161cf4006401b9f0a0036015800b003619dc0068a73143222c425a81b10056002c18f8d951e4205cc198836506d227cc0bc8141060a28c403a8f35052e3c142e585c10b8e17341f38ee30bb211bc091400d805600f400681ff1d0e23a2006c02b001a21ac1fc8577055e09ac0b988e1058e22fa01ec5e10b3200ac2c9865b0cbe32b436685b9097a16d42b985b706d2029c26f81ff07de23840bd88f4803700ac2c986570d2a36242bb81ff001b04dc15e400b8002003400d803d00161aa42d9808b024e00aa006c00b032e1be47d185b301163b9c015400b81220034005800100373bac3ad400d832e1c0c33f81ef00a6069c00582930255002e01e801b001600ac0068874801700f40cb86f90cae1644005804900a600f4151859b0002006c19182b11ff601bc77185d9039a137434480ab05320a54179830f152a048408f858d0086139461b406f85620c8c00085c11e663294310862702c2010e029803d05460f04077885e801700f42cd81970df2006c2a080b706460ac47fd82f902160a5c05e816f0582091415c862105a6057c08b806f073a03ec00583790086075205ec2f91a7d02de32b85910093012434a4091803600f404888ab001a22a2048c2791dd6014c0cb87030cfe07bc0958293034d006e05b803d003607ea045c5b309fe00aa00dc03d00a6065c37c86570d52012400d8476809316dc2bb85b31c7218ec15e401b807a065c37c86af0b220c8c1588ffb052e05bc121801b017a022c07c8ee30b7e01240ae81ca811700f40cb86f90d5e006c05e8323056205bc12182971ff6150c2c88ec10bb206a454a85bb0b7e0d8c6af83e501220adc0e5401b86460ac40b7824504860a5c0a08ffb0762006c760848f08e61194053401b85f2150c203815306c60d340458ed5095a057c30d801a82a7106c0ae85bb084502f619182b102de090c14b8ffb007a065c37c80bd01f23b8c2df804902ba0cac05340498a860d8c024834c81f30c8c158816f04860a5c7fd854303522a541b1834d01160f9472785c50dc60ae205ec323056205bc12182971ff6150c0cb86f90d92000401e8ec10bb206a454a85bb0b7e0d8c10b858c807b02f401e801702e902f601e81970df2164407c899b02a602f40e5415383de00f407c8099048a20dc047c3011e6a055c15881531ff6023a07cc1970df2164407c8211032e1bfc2fd8001035508460cb86f90002164407c869504ca16dc2d984b106d2272207cc6130d2900f62c881ef032e1be4128803d0d2a03e422a8612807b16440f781970df2094410886a9007a03e2108ce390d2907be0f783230bc617642a381970dfe17ec000855c83f709e41c680fa83df041c21f41ed85f60e1a0f4c5b509221cec49d80c883b30024173405380a604f421f4189831238040c641cd8bb610342ec41bb8bca0c7467d81ba8397299c34a400f867e0c6c18a8dad1fee003c3aa4143876e0a7c0a141af867e0c6c21283990287126c1dc40538172050c00080531eb1050e17b83150b5a00b2029c5b70b6612c431d805281d716841ad405580aa009c4d08597032e)))) (q (q (ReplayFast.packedGroup 6 0x6445689b5149604040218a768023116405385b5002202141288ed90e121a8465981c100350216053808314de26d445687071496040452d82c90d9d00460538083136a27bc00888ad0e0e1afc525401193de029c04189b5142a021400881f319be195432e8cb30d4a07045254085812229ba041c085011a020a042c84f01e101f64da8397149501ce3a78f1880a3058c2a384e11d7d00660398091133627bc0288a1500fa0c242db807314b626d422c81691496110c019867301fa07cc33b801105ae28b43ae801880fb266c4f78051142a11647f2405180a201f2041c0ab13dd01460288083038e355c4da89ef010a296a041c15b038e1582028c485136a213c22c8a2d038e014405a89ef02b6215468682130232101418980c10106038a05ac4850b6e1c242dc8cd50cbe071c05a8a6f05fe17940b18eb704fd01460e380b514de28b417f8485109e292c52d858b13de16dc3398dd301921aec373848f01fa014475f845108fa0d3428a40b5865a28540208a1500fb25a44da8a771ca627bc327892080830bfc020805d19c201f2020c5eb0912044402040639496128c03985b708b2018c50a85f30e161a8435a80a71bde123c0e782ff09122d32031ca4b0bc611640b4832d016a32ac03140ad894601cc05385e3009a1d3c05640b59fca2852056ca4b08b21b62055c9b50d8600ca04fc5970e11018e2db8a2d00c619fc50a8309060e0c1422c88490bb2151c19a8d9707b2105c20881a0812325a44da84a308b20244456825113de16dc15785f3195a3cf44904091936a292c251845902d204040488707011a27bc1fb86a50d9d024652589b50202116404885f30d421b3a048c5b713de023450a86cf1c0a0cd2046c84f093d022e0a082350bd100664da8443020603fc2168485142a0abc2db8459109200644b481fd1aae1e8c51681411ba60d5c6ee8d8d1e8a124c18381db06ce066a042c0fd0886292a041c15b09663fca01fc543090e00fa02ac2f901ed014e4be8053140e01542b981a511cd01564be8053140e26bc4734053810a282c4be859700a627d40418a05082a3e1402a4083818a021202ac0850b6636a42a385490fe20152029c97d11ce014c4428a0b0b66020a029c53f1416021400b80531282193c4de4083834e0404041406599be19840f98064810b002c50640838302281c0738d9506ca26f4531823d197607cc4a08571126637041bb8a0c8103041c05340438b6602fa000c001008501c600081ec80db0004222405f8002017a02ec001070d016e0008b4e80b30004107404f80021b8a026c001095d010600087e4807f0004649403b800237e2012c0010b9d008e03c887912f2187c4d240218aee16cc0158a191aba0af200fc483014d007615881f90b2e0aaa009c60b02fd0046045809e800b0c44000c011000204d4010400180260004002801f09f200740118a8315de2bac682805c804700740028013003e00045828aef15d601b4585802500462bea012c4f9000a009457f870d03be1a3a012c005007d00760098001000a166c2cc803b0012079467b824f1a4600740208025160a2bac54f8afb00da02041e88b0b06922bfc01fc393160d009601d8cf70002079469180410b3600241278005160a2a0c54f8afb024a009201dc00515b6004c5758a830002341400f84f900b100e600586d2803f00142cd8599003d004e002859b0b32004c00fc5330a2a2c2a009c01f09f200040028b0b160a2a0c2818501019a2bfc5878013153e2bd416182c515f22ad41438199009a17dc01c8afa802700145858b0500262b6c2e2859b0b8e16642e1807504f6033c369804f07d2008e1cd8b06802700142cd8599002608a41fd800915f6007454f824f06d5007e0028a8300022c1428984f90ab22c3c2838aff07520eb400880cd000a004c56d822d046e180c305801f153e008c67e803980762c0a00fc6070c720014096813302422ab45678ab51aa605c420a81b68027010411440018042000400285c70b860e3c01c8013003e100401f827b04e6035c2c285c70b76176c1938e76807f0004002859b0b32002c3698ada803f0e3c00f85130b3616042cc803e80270e3c00f85130b3616042cc8013007f142428a4013871e00e400f8013000200142cd85850b8e16ec2cc85c30baa0a641708343019e09ec13980d703d6023437e4039803e144c2cd85810b3202da00fc021000a0e845854019849e033a000c019007e016c07e801f0a26004400285c50b36171c2cc85c303c608a400483fb119e143c14880010e3a04040768039010604cc1fe83aa807f004401f8121004101b6002822b150500fe2c282d300b603f400f80130a26160401f850d0a160e3c06f405b803e0044002805b071e2c1a02dc513000a0eac0968aac807f007c2cd80b4803f007c1c8838f164d007e00885c50b8e16ec2e1801f007e0eac096811300b6048455c405b819604cc56a403f874200860028b06803f2a4c1d08a8e80330104002859b0b8e170c00480191a460dec1ee843880232bd4002c01f000a01c4008806d1b4a363a00fc5c7005a007c01f80210b32166c29980cf0516344c12785011cc2335c02d8085073602ac5518091162502ae16182c5025a2abc5688a8b01962ada048ca87049a2c42042cb1f05862c5202dc5bb1bb100fe00f803f010a16642cd8e610a66) (q (ReplayFast.packedGroup 6 0xe6413e410788ba0f0a079c45d02c902f622e8166814f11ec053406d82b6029a02dc485014d012e02081ba801f003c079402f85f204c4017805b00f2012c03680cb018602f403e81b11bea3ca205ec02f0096030c0988ac101fa0324078404b814e030c67c82f9005e016c03c80f1092207a403e822f0d76129c7c5840f035a1c846ab83b101fa32d2017c0bd01e2012c03c802f0022038c06181210d4502f6071804b00f200bc22c8131000e0ecc053813d019609b44cd807c80d306c433a404b81c6001c08380a7076600bc0088195000e00bc0718107014e11646b080f1091e342a017c0e3000e057c2a3802f00f2041c0b08d61014e32cc078848f168100be034802702be151c0718541005e10540dc84d10a82043433b86e7017a265c28985e717fa142c28487630586012c1c58c3e82c304c467c870882bf150417c815f00f20174027415f81c6105403480270a82157c373802f8d3e00ba05ec0cb052601f2017c0f1005e030a034c0e300e2001c28e854909f20be419182b11e6602f411a85e31ebe01a403c403598be03c2017cb3b193d00a621880f0802700bc2a38abf005e001c2a6854b049e049406285b700f20f2408480cb19f216e463587470cfe00a463e8145066a0c240d98012805f093c0928007018a16dc67c80c300e200d4017801101c614fc6358da309ae07cc2898e3b004d057620a80e282af165c34a8677052604520a9c0df01ba015c166829681d703ac070415197e22f9c27d8bf2815f02bc041405b8a86016a09dcc7d01bd002e0058fd480e7002c039401180160042011c00b004504de00581d8802b002c00a413580160dd2068c00b01a104ce005841c825f002c0f0412d80161bea013c00b004d049e0058700824b002c7444123801610d2090c00b1e39047e0058742823b002c38d411980161af208bc00b0ec90456005844c8227002c2c1411180161fe2086c00b0f6d042600587b0820b002c39940ff80161cda07dc00b0f0103e60058a3a81ef002c4ee40f180162692077c00b138103b60058a1281d3002c51140e78016252a071c00b132103860058a2481bf002c4fb40dd801628aa06dc00b0fed0366005886c81af002c45340cd801621c2065c00b1309031600589788187002c4cc40bf8016247205dc00b12a902de0058966816b002c4a340ad8016272a055c00b127d02a600589d4813f002c3ee40938016220a048c00b11c5023600588f68113002c4ac40878016243a042c00b1269020e00588c080fb002c43c407180162352032c00b11dd018e005889e80ab002c482405180162252010c5f30e1232b466a8064801b002c1258f3b0021001e00580070042286402a89f3021a002c00680211432064402a89f305ee01442f282b1010e024a02ac00b00c501460058107004228642f2800700e2014402a89f280e3002c0108a19000e014407989f280ab01540078402801b002c4928105001a29cc005802114322174038849f13e501c60058107014e008450c85e5000e22c401582dd19be051c32a86dd19661f4c074400d8016004400384a3001900860058007116201c453981b1065a00ac2cb8145096a0082038c00b020e029c015807114c210c400388b1064601842a38e67091e3d2c1588597009e25b400082150b9603d4008814105ea37b411a85f8809f0c8c03084ed0bc6041c1588e1100aa0ae4630804f09b901c600589f300c700ac0038a4f096a110c53040518016041c05385e30056001c4588397149d001e0058007143200ac04689f3055e1af46ee807100c5001e005800714e601f4518802b011a27cc35e859700a101f600585e5011a27cc015813f009a00444b682030065001e00580850112286409f807d020e0234041863f000e05441cf40838016041c0448a1905fe020c2f1808d015212a406a81c4811301c40424083801602140e78082810b002c04689f3005601f44b680110406337c656800b0056023435e875e80fb002c08380a70bc600ac04689f3055e1af442e807d014200443068a61004e10c44d94083943201c604180a7011a01c2041c00b0056266c4f98083060a024400589f30d7a041c539802b0b2e005c518870b082a1b0404285df0a8e058a042c00b020e3c0453940718016027c00b8a3113e61af40428a730056165c38584151b2a1a5435a80fd0dce01c4044870b0d320c040a0818b0f4601d40d68d3708be19d204fc00b13e600ac048c96d07462492042c00b0056165c08385e30142029c4b68c7d1b2a1a5404f85b9060a03f433b8cb30ca60cd404281ad02820b7c79b8182811b002c4cd8f4b014e0bec79a8141064600ac04f8cb3010a29cc044ccf114c102160058e6716962982041c2dd0056002c35e87ee8027004c03f407d815202ea02fc05f014d006619f80d909da041c244860d037a0e6400c40738d7a24d474488790d1a2642031c1051249010e19680ce803302243cd818880230044516804314de020c4da8a151496105400c806311590066008804314de116400c80a70b6a1c24659807280e316fc3be87ee80c7395452d40438022010c45685e3020e029c03e89ef0b6a11643848cb31dc6123c0f84043839212242f18011008601c42a280ad091e3552021c06313dd004600885e31956004408380a70bc6020c456807d13de0014067401b860a10a473340118022) (ReplayFast.packedGroup 6 0x16d42bb80810576034c020c14f0cb500c604880c5023200c406280ab0122165c08c85b90cbe3cf42bd86c703f2061412e86d70e161ad400384d100820f3420a853701a6151c08880808083046406280ab012207e40208365009d022e61683eb0179013e06280ab012207e42cb8b290d8e16e40998d49009e024c0c2867f01fa144c077805b04ba0cd42778075035a172c0c6404f818a165c36385fb1c32157a020c119000e03142cb870b0d8e31ac34c85fb0c7a0f4a017c0070b6600bc05680c50b2e0104069870b0d8e1a942fd8091135e265c008851d0a82009c0548ddb031e03da020c0c50b2e16cc04083b30e121ae46f580270bc6031404889af002215044bb80a103e6024c53180a8805f0904020802f0b2e001c2d9804f01021c2c36386c10bf6022c005807b02ae105407685351d81022e17c8f33046a0a5c0a08323008200bc2cb85b3010216e432f870b0d821a940a98cbb01e613042bd8e6f0a8e29f41e783cb0bbe352c076404f805e165c02080070b66013c04583b300f6054a045c2f9052e022c799411b8a92009a027c041009d04462f185d702263dc2086c9af0121042e00f805881e701440d384cd025503063ac802680f703a4080805680ef1524003404580f60a8c5508b288087386404083c90a8e178c2cb82dd000e0ecc6b080610416050c18282a31fca302c11c80b48057136c02140138186136c04282dd021a004c24380810bc6044c01580cb004a002419f81af0636070c0cf813101e2123c6d9869d19662d240a08147066601f2015c08505ba004c04085930b6e1c2435c802b091e03d40598141076201142a3807709ce379c03e40778932126c2f1810d16560302015c2dd0026164c01580458a22001a00cc08505ba004c02280270bc615bc0868125041601dc00c830280ef134429f8081090e0b7408681af027e00940cf807d00ee03cc0a38b6a808b0b7467c8007024a011207fccf90e161b041e48121021631f41068d9680d3032c03e8029091e01a2000c04f000103b678080d681cb024c08080a8816333d4232814700a1016e02d85b519f216e433f86c70bf616fc07680b1034e1df419740b180b616d40728cf90e1232cc0588209000d03b6244805b0b6a33e43848cb30162039407680fe8217057403c40ff882a04aa076ccf507963bea072c05b0b6a33e42dc865f0b92017424585bf01c602b406f803303e61fbc18285d90a8e023471a806f0022147405240b18b7e123c2ed830519f2122402d85b50162124463e80ec816303c43f780528147151c1a68027043e001a04ac0e7011a038c32780ac806f00dc24481cf185a351c3b9400d8b7a0104006408f8082025407382fb00da023c0eb80ce812b0ac4020808f012a009c0368085019e165c7b3842b013302041918e67136e001a04ac06d09f20d3a047c0411ca500d638586b50069017617d805d00db0944020c2fb011e026411a8f3500da050400380410a8e3b042478094811f02641228243011d025639d86cb01d101060208011044e001a02ac9af017d01062a0802f012a010402a80991d8208d405180a592ee009a051c5470b2e135c003405585f6150402e8055106e3c3a02ac207040a0bec04a804100aa1504051832306de0e92051c205012a010411282fb05623b8c04c832302160b4c2df8267023501562a080a5016209dc6d682a880830bec2a0804106ca123c02e802f0b2e001c00b80551df603a202ac5b3076635b4051812a808300bc00380410a82015407240418a82001c020854901cb376c013409580da0a5a02ac5490b661cbc10f4041802e023401785b30082009c28e806e8083005c088854109a2010428985e709de0c8c3b14041805e16cc037403f827a037a01cc5b3000d0026020803f0072002419e8d0304922afa020c0110a2a025402a8027004a08640204055804e1314012808d010201542178692812b009428a80390a6604dc00480e5067a04a404a40e58a66145401c8448812b0b6c0138515012a039422b83ad00720d740a840e599f6363c68183f508ae2d9a04accfb1b1e340c1a8809507ea115c1d7409585b614540138007007215245f94041808233e40114031935e0042012c5eb03a6125422b82db012a009402880fd05aa03945b882751a3a00c448f40958bd6074c07285eb03a6125422b80ff029a0b540e9802501fa2dc404a8d1d08a5053601282db01a203fc096807d0746024a07fc59505b60094011810105b6009407f830a81a3034406c402581fa2d8c0a682ff039e12242f58025066e13d20a1c405020d035606180bb03f20152012c347004a035413781588263121c20f4029805204c40a18c7c82b7103c25f414380520c1473341318b6a0202015c0810b6a178c2a3819d0bb900a6098807d028a01e2011c07d008e038c0158023005e031401482a6804700bc062807d0046032c6c2867701020a4c03c4023808e00bc06280231b0a1aec0718def0243020456380788047011c071802f018a01f40a38023018600ac17e85e5021a0ecc7b586b30dae37ac013833f0386050c0e24023805e03142db87091966008a023c02f018a16dc03e87091966048402c801f0186051c0238d74824300bc062812100fa361433b80790526032a090c02f018a16dc03e810d090e178c040803f019603c421884e7091e399c27687a7060a))) (q (ReplayFast.packedGroup 6 0x16cc00e8f570cee00042e88d950152035414980050255008600385b3004215f42168cbb002a04040314021804233e400385b3002a16e432f8f570dce000406881550022068c33d80268043001c2d987f2803b005408a81a700a6001c2d980c8802f368c0a2851303ce04aa00ac001001a05a400a80c501de007400b8011021a003408c401d815233e40558119018a0f2434a8c7d0cee0cd400e81930d8e06142e88c6b04ba040c14080c700fe0c343368608802b0a2400a80cb004216dc67c870b0d4a1a5433b80c3089603f466080f0804300ac00c8010802b00cc67c8021004600bc2e081f30b6e33e400a820318fa004418285d90a8e368c28981391c76043c15a8688802b33e401081f3002900be67c85b70d2a19dc01081f300b600bc01a8015819e25dc1b98083004e005409a82d0806b365407e8335035a061c0a08749000d00be67c8021004700bc05a40218b6e0082006c00d00b900162f18004803b07e4048400f99be039415f40098bca00ea001c001090e178c01d800f0a7e0022000c003000233e401b82dd004601ca001c037007a014400180010b6e00d401f8cf90e1233542f98cad003a17946e98d6b091e176c18283f0807b000c00085b7094600d401b803f082a33e434a86bb003a1794216864701da175c2a3803c807f03a403d80c8806f02e400e4035803a00dc67c80030bca00042db80f901e2038420a85f3195a001c6f886d70d2e0abc2db8cdf08fe07cc031803500be021c2a08155002100f6001841500d6000201bc00101e202241d18086806303341d180d8803b00042db8cf90be61a8400e803101d2327c0704031800e00042db8cf905ba17cc6568031003a337c0f980e90e120d9404a808d135e00443ac8745004e130c075401d803a000c67c8037013a03e201bc0010b6e33e400185f3195a00c466f81f3003a105436386d70d2e001c01acf9107660d941b48deb0182004200ec001006216dc67c87090be61a846568035034e337c0f980530e82327c0088365003900d600080310b6e1fbc01a8003082a00042db8cf91ad60c1400085b70006128c67c870b0d821b1c2fd81b101da019a01ac003000216dc67c870b0d822b1c02d8003082a000401882af0b6e33e43848cd50d8e17ec34b8cbb01fa00d40a082e3060a019a01ac5b7014e0ec469b80750eba060a018c0010b6e000c25180e3019603fc01880010b6e000c67c80348063038c01883b3000d00c600085b70006128c06580ff01c500763ac8007007a009a001c003003a001c018801108b2000401b8081076616dc38482a11966151c08840378002038c024808c8063178c00080a10062038c03d8d948063178c0508001000e00c40138cf9004615043118976806302041d980010b6e15246f586d71be21b1c03e85670e290076000800300f200cc0f9801d0a2600c400885411c76047c05f403180f200042db8054803b01e400080330b6e000c003805503e616dc008854100de25dc08d400380020b74001812f0002001c018803701ce37c46ca869701fa02041d985970226048c52881c90282060c03a801c806f00c404085e3000e000411c85970b6e37c43398f4509e616e40c286d70cee0c1432f844f18da14ec06d80df076a0c1c12c83350402185a018c0cb0102001c07183b300020b7409285e30b6e33e439f8eb718f9000e0038001000601e405b864f017d000e00080070102000c11c803101c600dc03e81470d9500de00380010472020416e8489039e012c01b86e10ca6096403a808a806f0204003803101c60ecc00082390bca0b7440b8c6d004e151c19f80610416041c6088337181500c60008239004a020416e86610d0a196c18286d700c2151c6368094800700940408001010a039c07d80430cc20ecc32d865500061b5c65980cd0a6e0bfc24481cf0af21184233848f028200da015c02b019500be1d18064803b02cc1ea848f02b5000601780310002039c071808d003a16d42bb80811e7a01b406e865700ae19dc149803e803b00040738041027a037c17d808d003a038a020c00101c6165c073808d024e015c09e80cf01be04ec03b8c6b028a0c14013823501ba0ac47338f67152a3c12000c13d0001005628e80c080030004047805d00da0bec2de8007010200540208cf900da02040788431013101062d985970ebe07e43858cad057631ac35a857d055a3bf200ac5b300e20194043859718fa10c43e98c7680030a8c19180410002021406580f100e2042403e801503ea00e4022807900d206c404d4045807202040308e670862151c24780450aca111c003404598fa1a346cb80f518ee105c208823e800301041918597000207e4032808701b200e40a2868d017e08d40408e671e0a10c4247814101e9000605a8039019a165c7fd83230d8e16e436b867f052602dc04084ed0002018421380a280830a8c0228add15b2013c2e8812305462b7456c804f0d8e061419182b1019e31ac594825d046a036403a82ed0082172c052404f810a2ca403e40458646033c151809707ae009c027808500fa005454e8044809f165c0278083008a0362027c51d008202d4066804f010201842da854700dd013e05b81170ddd010628e8597008a01dc2da857701020aec02080d6806300bc05680c5015602440fc8031004e147402780778a3a165c03b8da2809f) (q (ReplayFast.packedGroup 4 0x140008013018a06e4006854701e201f4001807903d2007c004853f000e00444678550802700640098010801f002c002800100b233e4245804680170014007800b002a02ac17e809f0059005600282410072003c2cb8d450039003e01c800f049e035400580a90b2e00147798c6a801f001c2d9800f002a165c00282cf0d8e1a940c2801701a207e47798254802f17440fc8cc1010d003e127800b002a165c07281328017165c2db82af001e16e432f82bd002a0014012800a801f00542db85970e1232cc00b848f000a000400d810b016216e432f870b0d4a0b74196811309ce118c028810500c605240a58cc1193e374437881b502060d2c31b817d001e07dc06c401d802a02ec0968cc10111006e00a8031002a165c2db85b90cbe0abc16e800f08fe035200bcdef000900562cb80050002179409f804d0022001c2638015009202ba00ac005000204fc00685e5009a02ac0038011023a3e32002c0070b66001406180f10192007400385b3002a001403e80c319f203c42168029091e3d5c33b8145066a01e40b580f50101001600a80070b6600840288023000a055c0954005802a00840288cf9000e16cc2dc866b0102044c00280a900360f7a002ccf9002a178c028801d0002001c2d98323000a113c00b80ce804700540288cf9000e) (ReplayFast.packedGroup 0 0x3000a1bd4000400588b60002001c2d90003003c00580c319f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21817 : (runProg 6 (evenMask 217) (s21817,get4 s21817 0) p21817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h44 h46 h54 h56 h64 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s21817 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4560 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z881,(R (R Z5613 u106 106) u117 117),Z881,Z881⟩,⟨(R u71 Z2013 71),(R Z7591 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3351⟩,⟨⟨Z270,(R Z4975 u117 117),Z270,Z270⟩,⟨(R u7 Z1143 7),Z5974,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2377 126),Z3620⟩,⟨⟨Z459,(R (R Z5152 u84 84) u106 106),Z459,Z459⟩,⟨(R u126 Z1546 126),(R Z6507 u24 24),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2646,Z3863⟩,⟨⟨Z691,(R Z5346 u90 90),Z691,Z691⟩,⟨(R Z1790 u36 36),(R Z7163 u44 44),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u121 Z2951 121),Z4245⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4616 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z958 91),(R (R Z5713 u106 106) u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u100 Z2067 100),(R (R Z7692 u24 24) u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3428⟩,⟨⟨(R u7 Z316 7),(R Z5032 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1229 u84 84),(R Z6059 u24 24),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z2449 u107 107),Z3710⟩,⟨⟨(R u76 Z582 76),(R Z5181 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u91 Z1591 91),Z6654,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u56 Z2677 56),(R Z4052 u84 84)⟩,⟨⟨(R u71 Z740 71),(R (R Z5385 u90 90) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1861 100),Z7285,(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R u57 Z3032 57),(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4668,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1050,(R Z5766 u106 106),Z1050,Z1050⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7761 u28 28),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3509⟩,⟨⟨(R u71 Z333 71),(R Z5071 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1369 91),(R Z6254 u28 28),(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2506,Z3762⟩,⟨⟨Z599,(R Z5238 u107 107),Z599,Z599⟩,⟨Z1655,(R Z6922 u28 28),Z1655,Z1655⟩,(R u126 Z2816 126),(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R u76 Z791 76),Z5519,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1920 u117 117),(R (R Z7349 u24 24) u44 44),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 Z3203 126),(R Z4384 u106 106)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4910 u84 84),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1105,(R (R Z5812 u107 107) u117 117),Z1105,Z1105⟩,(R Z2316 u46 46),Z3589⟩,⟨⟨(R u71 Z370 71),(R (R Z5111 u84 84) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1469 u30 30),Z6374,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R Z2585 u54 54),Z3809⟩,⟨⟨Z646,(R Z5288 u117 117),Z646,Z646⟩,⟨(R u65 Z1704 65),Z7020,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R u56 (R Z2903 u24 24) 56) u64 64),(R Z4170 u84 84)⟩,⟨⟨(R u1 Z825 1),(R Z5562 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1972,(R Z7484 u44 44),Z1972,Z1972⟩,(R u127 (R u126 Z3291 126) 127),(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4575 u106 106) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5620 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R Z7636 u24 24),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3372⟩,⟨⟨Z288,(R Z5003 u107 107),Z288,Z288⟩,⟨(R u71 Z1158 71),(R Z5991 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u126 Z2390 126),Z3644⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5159 u84 84) u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1556,(R (R Z6519 u24 24) u44 44),Z1556,Z1556⟩,(R Z2660 u123 123),Z3873⟩,⟨⟨Z702,(R (R Z5364 u90 90) u107 107),Z702,Z702⟩,⟨(R u100 Z1845 100),Z7179,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u121 Z2962 121),(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4642,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,Z5730,Z974,Z974⟩,⟨(R Z2080 u120 120),(R (R Z7714 u24 24) u44 44),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3451⟩,⟨⟨(R u71 Z320 71),Z5042,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6094,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3716⟩,⟨⟨(R u76 Z586 76),(R Z5195 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u127 (R u91 Z1597 91) 127),(R Z6795 u24 24),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,(R Z2690 u36 36),Z4071⟩,⟨⟨(R u71 Z749 71),(R Z5395 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1867 100),Z7307,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z4297 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4685,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1073 u117 117),(R (R Z5775 u106 106) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2207,Z7780,Z2207,Z2207⟩,Z3527⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1384 91),(R Z6278 u44 44),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u57 Z2518 57),Z3776⟩,⟨⟨Z615,Z5260,Z615,Z615⟩,⟨(R u1 Z1663 1),Z6959,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u56 Z2826 56),(R Z4148 u84 84)⟩,⟨⟨(R u76 Z797 76),(R Z5538 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1924,(R Z7384 u44 44),Z1924,Z1924⟩,(R u126 Z3207 126),Z4394⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4916 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,Z5826,Z1112,Z1112⟩,Z2321,Z3595⟩,⟨⟨(R u1 Z392 1),(R Z5121 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1485,Z6394,Z1485,Z1485⟩,Z2596,Z3828⟩,⟨⟨Z652,Z5301,Z652,Z652⟩,⟨Z1729,(R Z7042 u24 24),Z1729,Z1729⟩,(R u57 Z2937 57),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u65 Z847 65),(R Z5568 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1976,(R (R Z7512 u24 24) u28 28),Z1976,Z1976⟩,(R u126 Z3303 126),(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4584 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5630,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u56 Z2033 56),(R Z7646 u28 28),(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3384⟩,⟨⟨Z292,(R (R Z5012 u106 106) u107 107),Z292,Z292⟩,⟨(R u71 Z1167 71),(R Z6015 u44 44),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2402,Z3651⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z5166 u84 84),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨Z1581,(R Z6538 u28 28),Z1581,Z1581⟩,(R Z2665 u123 123),Z3877⟩,⟨⟨(R u7 Z710 7),(R Z5371 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1850 100),(R Z7239 u24 24),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z992 u24 24) u28 28),(R Z5748 u117 117),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u57 Z2095 57),(R Z7721 u24 24),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3456⟩,⟨⟨(R u71 Z325 71),(R Z5052 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6162,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2482,Z3737⟩,⟨⟨(R u76 Z590 76),(R Z5201 u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6818 u24 24),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u100 Z2706 100),(R Z4107 u117 117)⟩,⟨⟨Z774,(R Z5401 u90 90),Z774,Z774⟩,⟨Z1871,Z7324,Z1871,Z1871⟩,(R Z3120 u123 123),(R Z4305 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4695 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R Z5790 u107 107),Z1082,Z1082⟩,⟨(R Z2213 u44 44),Z7825,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3533⟩,⟨⟨(R u71 Z361 71),(R (R Z5083 u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u91 Z1392 91) u123 123),Z6314,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,(R u121 Z2535 121),Z3783⟩,⟨⟨Z626,(R Z5270 u106 106),Z626,Z626⟩,⟨(R u65 Z1689 65),Z6964,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u56 Z2832 56),(R (R Z4156 u84 84) u107 107)⟩,⟨⟨(R u76 Z802 76),(R Z5545 u106 106),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1937,Z7416,Z1937,Z1937⟩,(R u127 Z3246 127),Z4403⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4935,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1123,Z5845,Z1123,Z1123⟩,Z2334,Z3611⟩,⟨⟨(R u65 Z422 65),(R (R Z5138 u84 84) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1497 u125 125),Z6469,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2608,Z3833⟩,⟨⟨Z663,(R Z5332 u90 90),Z663,Z663⟩,⟨Z1744,(R Z7072 u28 28),Z1744,Z1744⟩,(R u57 Z2941 57),Z4211⟩,⟨⟨Z859,Z5579,Z859,Z859⟩,⟨(R u7 Z1987 7),Z7550,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3324,Z4531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4604 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z941 u27 27),(R Z5648 u117 117),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u56 Z2050 56),(R Z7674 u44 44),(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3422⟩,⟨⟨Z296,(R Z5023 u107 107),Z296,Z296⟩,⟨(R u71 Z1174 71),Z6046,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u127 Z2435 127),Z3677⟩,⟨⟨(R u76 Z577 76),(R Z5172 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u127 (R u91 Z1586 91) 127),(R Z6562 u28 28),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,Z2670,Z3947⟩,⟨⟨(R u7 Z722 7),(R (R Z5380 u90 90) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1857 100),(R Z7246 u24 24),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4659 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1032,Z1032⟩,⟨(R u57 Z2102 57),(R (R Z7729 u24 24) u44 44),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3472⟩,⟨⟨(R u71 Z329 71),(R (R Z5064 u84 84) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1280 121),Z6226,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2502,Z3756⟩,⟨⟨(R u76 Z594 76),Z5228,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1640,(R Z6878 u44 44),Z1640,Z1640⟩,(R Z2741 u54 54),(R Z4123 u84 84)⟩,⟨⟨(R u76 Z785 76),(R Z5410 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1897,Z7331,Z1897,Z1897⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z4371⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4714 u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R Z5803 u107 107) u117 117),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u76 Z2287 76),(R Z7838 u44 44),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3566⟩,⟨⟨(R u71 Z365 71),(R (R Z5105 u84 84) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z6357 u24 24),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,(R u121 Z2548 121),Z3803⟩,⟨⟨Z632,(R Z5283 u107 107),Z632,Z632⟩,⟨(R u65 Z1698 65),Z6976,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u56 Z2884 56),(R Z4165 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5553 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7441 u24 24),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127),Z4414⟩⟩,⟨⟨⟨Z265,(R Z4950 u90 90),Z265,Z265⟩,⟨Z1127,(R Z5864 u117 117),Z1127,Z1127⟩,(R Z2344 u125 125),Z3616⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1535 126),(R Z6498 u24 24),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2613,Z3859⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5338 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1757,Z7101,Z1757,Z1757⟩,(R u57 Z2945 57),Z4234⟩,⟨⟨Z875,(R (R Z5608 u106 106) u107 107),Z875,Z875⟩,⟨(R u7 Z1997 7),(R (R Z7584 u24 24) u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3333,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4564 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,(R Z5615 u106 106),Z882,Z882⟩,⟨(R u71 Z2016 71),(R (R Z7633 u24 24) u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3352⟩,⟨⟨Z271,Z4977,Z271,Z271⟩,⟨(R u7 Z1146 7),(R Z5986 u24 24),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2382 126),Z3633⟩,⟨⟨Z460,(R (R (R Z5153 u84 84) u106 106) u117 117),Z460,Z460⟩,⟨(R Z1547 u90 90),(R Z6510 u24 24),(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2649,Z3864⟩,⟨⟨Z699,(R (R Z5348 u90 90) u117 117),Z699,Z699⟩,⟨(R u100 Z1794 100),(R Z7168 u44 44),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u121 Z2952 121),Z4246⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4627,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z961 91),(R Z5715 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u100 Z2069 100),(R Z7703 u24 24),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3430⟩,⟨⟨(R u7 Z317 7),Z5034,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6062 u28 28),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2454,Z3712⟩,⟨⟨(R u76 Z583 76),(R Z5185 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u127 (R u91 Z1592 91) 127),Z6666,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,(R u56 Z2679 56),Z4055⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1863 100),(R Z7288 u44 44),(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z3071,(R Z4292 u90 90)⟩⟩,⟨⟨⟨Z87,Z4675,Z87,Z87⟩,⟨Z1051,(R Z5768 u106 106),Z1051,Z1051⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z7764 u28 28) u44 44),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3512⟩,⟨⟨Z334,(R (R Z5074 u84 84) u90 90),Z334,Z334⟩,⟨(R u91 Z1372 91),Z6269,(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2507,Z3763⟩,⟨⟨Z602,Z5239,Z602,Z602⟩,⟨Z1656,Z6926,Z1656,Z1656⟩,(R u126 Z2818 126),(R Z4134 u84 84)⟩,⟨⟨Z794,Z5534,Z794,Z794⟩,⟨(R Z1921 u117 117),Z7364,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u126 Z3204 126),(R Z4387 u107 107)⟩⟩,⟨⟨⟨Z194,(R Z4913 u84 84),Z194,Z194⟩,⟨Z1106,(R Z5819 u117 117),Z1106,Z1106⟩,(R Z2318 u46 46),Z3591⟩,⟨⟨Z386,(R Z5113 u84 84),Z386,Z386⟩,⟨(R Z1470 u30 30),Z6378,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2586 u54 54),Z3823⟩,⟨⟨Z647,Z5290,Z647,Z647⟩,⟨Z1706,Z7026,Z1706,Z1706⟩,(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R Z4171 u84 84)⟩,⟨⟨(R u65 Z840 65),Z5564,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1973,(R Z7490 u24 24),Z1973,Z1973⟩,(R u127 (R u126 Z3293 126) 127),(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4576 u106 106) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5621 u107 107) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),(R Z7637 u24 24),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3373⟩,⟨⟨Z289,Z5006,Z289,Z289⟩,⟨(R u71 Z1161 71),Z5994,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u126 Z2394 126),Z3645⟩,⟨⟨Z493,(R (R Z5160 u84 84) u107 107),Z493,Z493⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z6526 u24 24),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,(R Z2661 u123 123),Z3874⟩,⟨⟨Z703,(R Z5366 u90 90),Z703,Z703⟩,⟨(R u100 Z1846 100),(R Z7191 u24 24),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u121 Z2963 121),(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4643,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,Z5736,Z980,Z980⟩,⟨Z2083,(R Z7716 u24 24),Z2083,Z2083⟩,Z3452⟩,⟨⟨(R u71 Z321 71),(R Z5043 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6114,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R (R Z2478 u46 46) u64 64),Z3719⟩,⟨⟨(R u76 Z587 76),(R Z5197 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u127 (R u91 Z1598 91) 127),(R Z6796 u28 28),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,Z2694,(R Z4083 u106 106)⟩,⟨⟨(R u71 Z751 71),(R Z5397 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1868 100),Z7320,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z4298 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4686,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5777 u106 106),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2210 u44 44),(R Z7783 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3528⟩,⟨⟨(R u7 Z339 7),(R (R Z5080 u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u91 Z1389 91) u123 123),Z6294,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,(R u57 Z2521 57),Z3778⟩,⟨⟨Z618,Z5266,Z618,Z618⟩,⟨(R u1 Z1666 1),(R Z6960 u24 24),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u56 Z2828 56),(R (R Z4150 u84 84) u106 106)⟩,⟨⟨Z798,Z5540,Z798,Z798⟩,⟨Z1925,(R Z7388 u44 44),Z1925,Z1925⟩,(R u126 Z3208 126),Z4395⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4917 u84 84) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1113,Z5830,Z1113,Z1113⟩,Z2323,Z3596⟩,⟨⟨(R u1 Z398 1),(R Z5122 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1490,(R Z6406 u24 24),Z1490,Z1490⟩,Z2602,Z3829⟩,⟨⟨Z653,Z5305,Z653,Z653⟩,⟨(R Z1735 u36 36),Z7056,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u57 Z2938 57),(R Z4182 u84 84)⟩,⟨⟨(R u65 Z849 65),Z5570,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1981 7),(R (R Z7518 u24 24) u44 44),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3306 126),Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4598 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,Z5636,Z917,Z917⟩,⟨(R u56 Z2038 56),(R Z7650 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3385⟩,⟨⟨Z293,(R (R Z5017 u106 106) u117 117),Z293,Z293⟩,⟨(R u71 Z1169 71),Z6022,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2406,Z3663⟩,⟨⟨(R u76 Z573 76),(R Z5167 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1582,(R Z6550 u28 28),Z1582,Z1582⟩,Z2666,Z3878⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1852 100),(R Z7241 u24 24),(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4276 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4654,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z996 u24 24) u28 28),(R (R Z5754 u106 106) u107 107),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u57 Z2097 57),(R (R Z7723 u24 24) u44 44),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3458⟩,⟨⟨(R u71 Z326 71),(R Z5059 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6178,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2484,Z3738⟩,⟨⟨(R u76 Z591 76),(R (R Z5204 u90 90) u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z6832 u24 24),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,(R (R Z2714 u84 84) u120 120),Z4113⟩,⟨⟨Z778,(R (R Z5404 u90 90) u117 117),Z778,Z778⟩,⟨Z1879,Z7325,Z1879,Z1879⟩,(R u62 (R u57 Z3129 57) 62),(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4702,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5791 u107 107),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2215,(R Z7828 u44 44),Z2215,Z2215⟩,Z3534⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z6335 u44 44),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,(R u121 Z2541 121),Z3789⟩,⟨⟨Z628,(R (R Z5273 u106 106) u117 117),Z628,Z628⟩,⟨(R u65 Z1692 65),Z6965,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u127 Z2868 127),(R Z4160 u84 84)⟩,⟨⟨(R u76 Z803 76),(R (R Z5547 u106 106) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7417,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u127 Z3247 127),(R Z4406 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4946 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1124,(R Z5848 u117 117),Z1124,Z1124⟩,Z2336,Z3613⟩,⟨⟨(R u65 Z424 65),(R Z5140 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1498 u125 125),Z6470,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2610,Z3835⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5333 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u100 Z1750 100),Z7093,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u57 Z2942 57),Z4223⟩,⟨⟨Z864,(R Z5582 u117 117),Z864,Z864⟩,⟨(R u7 Z1990 7),Z7566,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3325,Z4535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4607 u107 107) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u27 27),(R (R Z5708 u106 106) u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u100 Z2057 100),Z7676,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3424⟩,⟨⟨Z297,(R Z5024 u107 107),Z297,Z297⟩,⟨(R u71 Z1175 71),Z6049,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u127 Z2437 127),Z3679⟩,⟨⟨(R u76 Z578 76),(R (R Z5174 u84 84) u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u127 Z1588 127),Z6577,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u56 Z2671 56),Z3955⟩,⟨⟨(R u7 Z725 7),(R (R Z5382 u90 90) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1858 100),(R Z7255 u28 28),(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4660 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,(R (R Z5759 u106 106) u107 107),Z1038,Z1038⟩,⟨(R u121 Z2126 121),(R Z7732 u24 24),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3498⟩,⟨⟨(R u71 Z330 71),(R Z5065 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6238,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2503,Z3759⟩,⟨⟨(R u76 Z595 76),Z5229,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1649,(R Z6891 u28 28),Z1649,Z1649⟩,(R Z2743 u54 54),(R Z4124 u84 84)⟩,⟨⟨Z787,(R (R Z5413 u90 90) u117 117),Z787,Z787⟩,⟨Z1899,(R Z7333 u28 28),Z1899,Z1899⟩,(R u126 Z3200 126),Z4372⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4715 u117 117),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5805 u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z7844 u44 44),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3568⟩,⟨⟨(R u71 Z366 71),(R Z5107 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u76 Z1439 76),(R Z6358 u24 24),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2560,Z3805⟩,⟨⟨Z635,Z5285,Z635,Z635⟩,⟨(R u65 Z1700 65),(R Z6995 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z4166 u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z5554 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1957,(R Z7442 u24 24),Z1957,Z1957⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127),Z4415⟩⟩,⟨⟨⟨Z267,(R Z4970 u107 107),Z267,Z267⟩,⟨Z1128,Z5899,Z1128,Z1128⟩,(R Z2345 u125 125),Z3617⟩,⟨⟨Z436,(R (R Z5149 u84 84) u106 106),Z436,Z436⟩,⟨(R u126 Z1536 126),(R Z6502 u24 24),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2632,Z3860⟩,⟨⟨Z680,(R (R Z5342 u90 90) u106 106),Z680,Z680⟩,⟨(R Z1763 u106 106),(R Z7122 u24 24),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u57 Z2946 57),Z4235⟩,⟨⟨Z877,(R Z5610 u106 106),Z877,Z877⟩,⟨(R u71 Z2007 71),(R Z7586 u24 24),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3335,(R (R Z4554 u106 106) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4567 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,(R Z5618 u107 107),Z897,Z897⟩,⟨(R u71 Z2018 71),(R Z7634 u24 24),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3353⟩,⟨⟨Z286,(R Z4982 u107 107),Z286,Z286⟩,⟨(R u7 Z1148 7),(R Z5987 u24 24),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2384 126),Z3635⟩,⟨⟨(R u76 Z467 76),(R (R Z5155 u84 84) u106 106),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1553,(R Z6514 u24 24),Z1553,Z1553⟩,Z2652,Z3866⟩,⟨⟨Z700,(R Z5350 u90 90),Z700,Z700⟩,⟨(R u100 Z1797 100),Z7173,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u121 Z2953 121),Z4247⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4631,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R Z5723 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2071,(R Z7705 u24 24),Z2071,Z2071⟩,Z3443⟩,⟨⟨(R u71 Z318 71),(R Z5038 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6082,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2463,Z3713⟩,⟨⟨(R u76 Z584 76),(R (R Z5188 u84 84) u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u127 Z1594 127),Z6682,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2681,(R Z4059 u90 90)⟩,⟨⟨(R u71 Z745 71),(R (R Z5388 u90 90) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1864 100),(R Z7297 u28 28),(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R (R Z3092 u44 44) u64 64),(R Z4294 u90 90)⟩⟩,⟨⟨⟨Z88,(R Z4678 u117 117),Z88,Z88⟩,⟨Z1054,(R (R Z5770 u106 106) u117 117),Z1054,Z1054⟩,⟨(R Z2161 u46 46),(R (R Z7765 u28 28) u44 44),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3515⟩,⟨⟨(R u7 Z335 7),(R (R Z5075 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1375 91),Z6271,(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u57 Z2509 57),Z3764⟩,⟨⟨Z605,Z5241,Z605,Z605⟩,⟨Z1657,Z6930,Z1657,Z1657⟩,(R (R Z2821 u117 117) u120 120),(R Z4136 u84 84)⟩,⟨⟨(R u76 Z795 76),Z5535,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1922 u117 117),(R Z7366 u44 44),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u126 Z3205 126),Z4391⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4914 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1107,Z5821,Z1107,Z1107⟩,(R Z2319 u46 46),Z3593⟩,⟨⟨Z387,(R (R Z5117 u84 84) u106 106),Z387,Z387⟩,⟨(R Z1471 u30 30),Z6382,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2590,Z3826⟩,⟨⟨Z649,Z5292,Z649,Z649⟩,⟨Z1712,(R Z7027 u44 44),Z1712,Z1712⟩,(R u57 Z2935 57),(R Z4172 u84 84)⟩,⟨⟨(R u65 Z843 65),Z5566,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1974,(R Z7491 u28 28),Z1974,Z1974⟩,(R u127 (R u126 Z3294 126) 127),Z4451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4582 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z913 u84 84),(R Z5623 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2023 71),(R Z7638 u24 24),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3375⟩,⟨⟨Z290,(R Z5008 u117 117),Z290,Z290⟩,⟨(R u71 Z1163 71),Z6010,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2396 u106 106),Z3647⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R (R Z5161 u84 84) u107 107) u117 117),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z6527 u24 24),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,(R Z2663 u123 123),Z3875⟩,⟨⟨Z704,(R Z5367 u90 90),Z704,Z704⟩,⟨(R u100 Z1848 100),Z7193,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4644,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z986,Z5741,Z986,Z986⟩,⟨(R u57 Z2086 57),(R Z7717 u24 24),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3454⟩,⟨⟨(R u71 Z322 71),Z5045,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,(R Z6126 u24 24),Z1235,Z1235⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3733⟩,⟨⟨(R u76 Z588 76),(R (R Z5199 u90 90) u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1606,(R Z6807 u24 24),Z1606,Z1606⟩,(R u100 Z2695 100),Z4091⟩,⟨⟨Z758,(R Z5398 u90 90),Z758,Z758⟩,⟨(R u100 Z1869 100),(R Z7321 u24 24),(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R Z3118 u123 123),(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4687,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5781 u106 106),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2211 u44 44),(R Z7792 u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3530⟩,⟨⟨(R u7 Z341 7),(R (R Z5081 u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z6305 u24 24),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,(R u57 Z2522 57),Z3780⟩,⟨⟨Z620,(R (R Z5268 u106 106) u107 107),Z620,Z620⟩,⟨(R u1 Z1669 1),(R Z6961 u28 28),(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u56 Z2829 56),(R (R Z4152 u84 84) u106 106)⟩,⟨⟨Z799,(R (R Z5542 u106 106) u107 107),Z799,Z799⟩,⟨Z1928,(R Z7393 u44 44),Z1928,Z1928⟩,(R u126 Z3209 126),Z4396⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4919 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R Z5833 u117 117),Z1114,Z1114⟩,Z2325,Z3606⟩,⟨⟨(R u65 Z418 65),(R (R Z5123 u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1495 u125 125),(R Z6434 u44 44),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2605,Z3830⟩,⟨⟨Z654,(R Z5308 u117 117),Z654,Z654⟩,⟨(R u100 Z1739 100),(R Z7058 u28 28),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u57 Z2939 57),(R Z4184 u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z5573 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1984 7),(R Z7520 u24 24),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3319,Z4463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4602 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z5641,Z924,Z924⟩,⟨(R u56 Z2044 56),(R Z7656 u44 44),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3386⟩,⟨⟨Z294,(R Z5019 u106 106),Z294,Z294⟩,⟨(R u71 Z1171 71),Z6038,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2408,Z3672⟩,⟨⟨(R u76 Z574 76),(R (R Z5168 u84 84) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u127 Z1583 127),(R (R Z6554 u28 28) u44 44),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u56 Z2667 56),Z3879⟩,⟨⟨(R u7 Z716 7),(R (R Z5375 u90 90) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1853 100),(R Z7243 u24 24),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4655,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R (R Z5755 u106 106) u107 107),Z1023,Z1023⟩,⟨(R u57 Z2099 57),(R Z7724 u24 24),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3469⟩,⟨⟨(R u71 Z327 71),(R Z5060 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6190 u24 24),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2488,Z3739⟩,⟨⟨(R u76 Z592 76),(R Z5206 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z6835 u24 24) u44 44),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,Z2735,Z4115⟩,⟨⟨(R Z779 u12 12),(R Z5406 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1885,Z7326,Z1885,Z1885⟩,(R u62 (R u57 Z3130 57) 62),(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4703,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5794 u107 107),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u100 Z2285 100),Z7834,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3563⟩,⟨⟨(R u71 Z363 71),(R (R Z5086 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z6342,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,(R u121 Z2542 121),Z3799⟩,⟨⟨Z629,(R Z5275 u106 106),Z629,Z629⟩,⟨(R u65 Z1694 65),(R Z6971 u24 24),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u127 Z2869 127),(R Z4162 u84 84)⟩,⟨⟨Z804,(R Z5549 u106 106),Z804,Z804⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7437 u24 24),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u127 Z3257 127),(R Z4407 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z4947 u90 90),Z247,Z247⟩,⟨Z1125,Z5855,Z1125,Z1125⟩,Z2339,Z3614⟩,⟨⟨(R u65 Z428 65),(R (R Z5144 u84 84) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1499 u125 125),(R (R Z6494 u24 24) u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2611,Z3854⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5334 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u100 Z1751 100),Z7095,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u57 Z2943 57),Z4227⟩,⟨⟨Z865,(R Z5599 u107 107),Z865,Z865⟩,⟨(R u7 Z1995 7),(R Z7567 u24 24),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3326,(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4614 u107 107),Z35,Z35⟩,⟨(R Z943 u27 27),(R Z5710 u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2058,(R Z7683 u44 44),Z2058,Z2058⟩,Z3425⟩,⟨⟨Z298,(R (R Z5025 u107 107) u117 117),Z298,Z298⟩,⟨Z1210,(R Z6057 u24 24),Z1210,Z1210⟩,(R u127 Z2441 127),Z3707⟩,⟨⟨(R u76 Z579 76),(R Z5176 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u127 Z1589 127),Z6578,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u56 Z2673 56),Z3967⟩,⟨⟨(R u71 Z733 71),(R (R Z5383 u90 90) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1859 100),Z7276,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u57 Z3020 57),(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4666,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1041,(R Z5761 u106 106),Z1041,Z1041⟩,⟨(R u121 Z2128 121),(R Z7752 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3501⟩,⟨⟨(R u71 Z331 71),(R Z5066 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6246,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2504,Z3760⟩,⟨⟨(R u76 Z596 76),(R Z5231 u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1653,Z6919,Z1653,Z1653⟩,(R Z2744 u54 54),(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z788,(R Z5512 u107 107),Z788,Z788⟩,⟨Z1902,Z7337,Z1902,Z1902⟩,(R u126 Z3201 126),(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4716 u117 117),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R Z5807 u107 107) u117 117),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z2295,(R Z7849 u44 44),Z2295,Z2295⟩,Z3569⟩,⟨⟨(R u71 Z368 71),(R Z5108 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1447,(R Z6359 u24 24),Z1447,Z1447⟩,(R Z2581 u54 54),Z3806⟩,⟨⟨Z641,Z5286,Z641,Z641⟩,⟨(R u65 Z1701 65),Z7007,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R Z4167 u84 84)⟩,⟨⟨(R u1 Z821 1),(R Z5557 u107 107),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1963,(R Z7457 u44 44),Z1963,Z1963⟩,(R u127 (R Z3261 u125 125) 127),Z4416⟩⟩,⟨⟨⟨Z268,Z4972,Z268,Z268⟩,⟨Z1129,Z5931,Z1129,Z1129⟩,(R Z2346 u125 125),Z3618⟩,⟨⟨Z440,(R (R Z5150 u84 84) u106 106),Z440,Z440⟩,⟨(R u126 Z1541 126),(R Z6503 u24 24),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2634,Z3861⟩,⟨⟨Z686,(R (R Z5343 u90 90) u107 107),Z686,Z686⟩,⟨Z1765,(R Z7141 u44 44),Z1765,Z1765⟩,(R u57 Z2947 57),(R Z4238 u117 117)⟩,⟨⟨Z878,(R Z5611 u106 106),Z878,Z878⟩,⟨(R u71 Z2010 71),(R Z7587 u24 24),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3337,(R (R Z4555 u106 106) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4571 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,(R Z5619 u107 107),Z909,Z909⟩,⟨(R u71 Z2019 71),(R Z7635 u24 24),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3355⟩,⟨⟨Z287,Z4989,Z287,Z287⟩,⟨(R u7 Z1149 7),(R Z5990 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 Z2388 126),Z3642⟩,⟨⟨(R u76 Z477 76),(R (R Z5157 u84 84) u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1555,(R (R Z6518 u24 24) u44 44),Z1555,Z1555⟩,Z2658,Z3868⟩,⟨⟨Z701,(R (R Z5363 u90 90) u106 106),Z701,Z701⟩,⟨(R Z1817 u107 107),(R Z7177 u24 24),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 Z2961 121),Z4248⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4635 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,(R Z5728 u117 117),Z973,Z973⟩,⟨(R u100 Z2074 100),(R Z7713 u24 24),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3447⟩,⟨⟨(R u71 Z319 71),Z5040,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1232 u120 120),(R Z6086 u44 44),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3715⟩,⟨⟨(R u76 Z585 76),(R Z5194 u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u127 Z1595 127),(R Z6694 u44 44),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u56 Z2684 56),Z4067⟩,⟨⟨(R u71 Z746 71),(R (R Z5393 u90 90) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1866 100),Z7298,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R (R Z3093 u28 28) u64 64),(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4679 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5772 u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7772 u44 44),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3519⟩,⟨⟨(R u7 Z336 7),(R (R Z5077 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1381 91),Z6275,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u57 Z2512 57),Z3773⟩,⟨⟨Z609,Z5245,Z609,Z609⟩,⟨Z1658,(R Z6936 u28 28),Z1658,Z1658⟩,Z2825,(R Z4147 u84 84)⟩,⟨⟨(R u76 Z796 76),Z5536,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1923 u117 117),Z7381,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 Z3206 126),Z4393⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4915 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z5824 u117 117),Z1108,Z1108⟩,(R Z2320 u46 46),Z3594⟩,⟨⟨(R u1 Z389 1),(R (R Z5118 u84 84) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1472 u30 30),(R Z6386 u44 44),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2592,Z3827⟩,⟨⟨Z651,Z5296,Z651,Z651⟩,⟨Z1717,(R Z7031 u44 44),Z1717,Z1717⟩,(R u57 Z2936 57),(R (R Z4174 u84 84) u117 117)⟩,⟨⟨(R u65 Z845 65),Z5567,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1975,Z7499,Z1975,Z1975⟩,(R u126 Z3302 126),(R Z4454 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4583 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5628 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2030,(R (R Z7639 u24 24) u44 44),Z2030,Z2030⟩,Z3382⟩,⟨⟨Z291,Z5010,Z291,Z291⟩,⟨(R u71 Z1165 71),(R Z6014 u44 44),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2401,Z3649⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z5163 u84 84) u107 107),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1580 91),(R Z6530 u24 24),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2664 u123 123),Z3876⟩,⟨⟨(R u7 Z707 7),(R (R Z5369 u90 90) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1849 100),(R Z7227 u24 24),(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2965,(R (R Z4274 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4650,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z991 u24 24) u28 28),Z5745,(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨(R u57 Z2089 57),(R (R Z7719 u24 24) u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3455⟩,⟨⟨(R u71 Z324 71),Z5049,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),Z6134,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2481,Z3735⟩,⟨⟨(R u76 Z589 76),(R Z5200 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z6808 u28 28),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,(R u100 Z2700 100),Z4103⟩,⟨⟨Z768,(R (R Z5399 u90 90) u117 117),Z768,Z768⟩,⟨(R u100 Z1870 100),(R Z7322 u28 28),(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R Z3119 u123 123),(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4688,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R (R Z5784 u106 106) u117 117),Z1076,Z1076⟩,⟨(R Z2212 u44 44),Z7821,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3531⟩,⟨⟨(R u7 Z343 7),(R (R Z5082 u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z6306 u24 24),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,Z2530,Z3782⟩,⟨⟨Z621,(R Z5269 u106 106),Z621,Z621⟩,⟨(R u1 Z1672 1),Z6962,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u56 Z2831 56),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z800,(R Z5544 u106 106),Z800,Z800⟩,⟨Z1931,Z7411,Z1931,Z1931⟩,(R u126 (R Z3210 u125 125) 126),Z4399⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4933 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,Z5841,Z1118,Z1118⟩,Z2332,Z3609⟩,⟨⟨(R u65 Z421 65),(R Z5125 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1496 u125 125),(R Z6450 u24 24),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2607,Z3832⟩,⟨⟨Z657,(R (R Z5331 u90 90) u107 107),Z657,Z657⟩,⟨(R u100 Z1741 100),(R Z7064 u44 44),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u57 Z2940 57),(R Z4191 u90 90)⟩,⟨⟨(R u65 Z856 65),Z5575,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),(R Z7529 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3321,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4603 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,Z5645,Z940,Z940⟩,⟨(R u56 Z2046 56),Z7671,(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3390⟩,⟨⟨Z295,(R Z5022 u107 107),Z295,Z295⟩,⟨(R u71 Z1172 71),Z6039,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u127 Z2430 127),Z3675⟩,⟨⟨(R u76 Z575 76),(R Z5170 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u91 Z1585 91),(R (R Z6555 u28 28) u44 44),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2668,Z3881⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1854 100),(R (R Z7244 u24 24) u44 44),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4658 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,(R (R Z5756 u106 106) u107 107),Z1025,Z1025⟩,⟨(R u57 Z2100 57),(R (R Z7728 u24 24) u44 44),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3471⟩,⟨⟨(R u71 Z328 71),(R Z5062 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1279 121),Z6198,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2501,Z3741⟩,⟨⟨(R u76 Z593 76),Z5227,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1637,(R Z6837 u24 24),Z1637,Z1637⟩,(R Z2740 u54 54),Z4116⟩,⟨⟨(R Z780 u12 12),(R (R Z5408 u90 90) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1893,Z7327,Z1893,Z1893⟩,(R u62 (R u57 Z3131 57) 62),(R Z4308 u90 90)⟩⟩,⟨⟨⟨Z141,Z4704,Z141,Z141⟩,⟨(R (R Z1099 u24 24) u54 54),(R Z5802 u107 107),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z7835,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3564⟩,⟨⟨(R u71 Z364 71),(R Z5104 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1427 91),Z6343,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z2547 121),Z3801⟩,⟨⟨Z631,(R Z5280 u107 107),Z631,Z631⟩,⟨(R u65 Z1695 65),(R Z6972 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2874 u117 117) u120 120),(R Z4163 u84 84)⟩,⟨⟨Z808,(R Z5552 u107 107),Z808,Z808⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z7440 u24 24) u44 44),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z4408 u117 117)⟩⟩,⟨⟨⟨Z262,(R (R Z4948 u90 90) u117 117),Z262,Z262⟩,⟨Z1126,(R Z5858 u117 117),Z1126,Z1126⟩,(R Z2342 u125 125),Z3615⟩,⟨⟨(R u65 Z430 65),(R Z5146 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1530 126),(R (R Z6495 u24 24) u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2612,Z3858⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5336 u90 90) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u100 Z1754 100),Z7100,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u57 Z2944 57),Z4231⟩,⟨⟨Z866,Z5606,Z866,Z866⟩,⟨(R u7 Z1996 7),(R Z7568 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3328,Z4545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4615 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z954 91),(R Z5711 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u100 Z2061 100),(R (R Z7690 u24 24) u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3427⟩,⟨⟨(R u7 Z305 7),(R Z5027 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1222,(R Z6058 u24 24),Z1222,Z1222⟩,(R u127 Z2443 127),Z3708⟩,⟨⟨(R u76 Z580 76),(R Z5178 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u91 Z1590 91),(R Z6586 u44 44),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2675,(R Z4051 u84 84)⟩,⟨⟨(R u71 Z739 71),(R (R Z5384 u90 90) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1860 100),(R Z7283 u44 44),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u57 Z3021 57),(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4667,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1049,(R (R Z5764 u106 106) u117 117),Z1049,Z1049⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z7759 u28 28) u44 44),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3505⟩,⟨⟨(R u71 Z332 71),(R (R Z5069 u84 84) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6247,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2505,Z3761⟩,⟨⟨(R u76 Z598 76),Z5233,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1654,Z6920,Z1654,Z1654⟩,(R u126 Z2815 126),(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u76 Z790 76),Z5514,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1919,Z7341,Z1919,Z1919⟩,(R u126 Z3202 126),(R Z4383 u106 106)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4904 u84 84),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1103,(R Z5809 u107 107),Z1103,Z1103⟩,Z2310,Z3570⟩,⟨⟨(R u71 Z369 71),(R Z5109 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1461,(R Z6362 u28 28),Z1461,Z1461⟩,(R Z2582 u54 54),Z3808⟩,⟨⟨Z644,Z5287,Z644,Z644⟩,⟨(R u65 Z1703 65),Z7016,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R Z4168 u84 84)⟩,⟨⟨(R u1 Z823 1),Z5560,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1971,(R Z7479 u44 44),Z1971,Z1971⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z4431 u106 106)⟩⟩,⟨⟨⟨Z269,Z4973,Z269,Z269⟩,⟨(R u7 Z1141 7),Z5971,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2347 u125 125),Z3619⟩,⟨⟨Z450,(R (R Z5151 u84 84) u106 106),Z450,Z450⟩,⟨(R u126 Z1542 126),(R Z6506 u24 24),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2637,Z3862⟩,⟨⟨Z687,(R Z5345 u90 90),Z687,Z687⟩,⟨(R Z1788 u36 36),(R Z7159 u44 44),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z2948 57),(R Z4239 u117 117)⟩,⟨⟨Z879,(R Z5612 u106 106),Z879,Z879⟩,⟨(R u71 Z2012 71),(R Z7590 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3341,(R Z4559 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21817 ok21817)
