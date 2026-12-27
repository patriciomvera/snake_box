import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s36087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 7969786163542802956324) (lf 57349)) (node (lf 106113677910173) (lf 136347898544139) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235375299) (lf 94566456410156) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 828744803935240200) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9740061023700435124228) (lf 8455913483) (lf 936857586492899398) (lf 9740061023700435124228)) (node (lf 26940786663433) (lf 7114244120) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 8265006136212335362102) (lf 44535388921925) (lf 44535388921925)) (node (lf 958517) (lf 8781541966586139164680) (lf 958517) (lf 958517))) (node (node (lf 10805715085) (lf 9060401204) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 9150503880653881835548) (lf 16040452263) (lf 16040452263)) (node (lf 14564352149) (lf 1026926275271098432) (lf 14564352149) (lf 14564352149)) (node (lf 3244301) (lf 6051225691885624573972) (lf 3244301) (lf 3244301))) (node (node (lf 10537361555) (lf 119852807929867) (lf 10537361555) (lf 10537361555)) (node (lf 104466222497946) (lf 1035940071326973992) (lf 104466222497946) (lf 104466222497946)) (node (lf 123710025179297) (lf 1035947769519194202) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309887) (lf 7305766419586253045782) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597573) (lf 3219847) (lf 855785095410728998) (lf 1597573)) (node (lf 3422871587) (lf 112155286634520) (lf 3422871587) (lf 3422871587)) (node (lf 1876165) (lf 1116987273641803820) (lf 1876165) (lf 1876165)) (node (lf 7315497005) (lf 6051252706886319079432) (lf 7315497005) (lf 7315497005))) (node (node (lf 80999653353768227677749252) (lf 1008892087766876188) (lf 999910181238816838) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 1117018059967332376) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 100064014549046) (lf 130306155323589) (lf 130306155323589)) (node (lf 2039929) (lf 7305577262904345001996) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 8456142859) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544912) (lf 1116978477548781596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1549304248956297302) (lf 8486484170782192386124) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3293463) (lf 7969732111551181389844) (lf 3293463) (lf 3293463))) (node (node (lf 10477894764999764770828) (lf 1026940570868416602) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953575599) (lf 1026943867054456872) (lf 12953575599) (lf 12953575599)) (node (lf 7181492323) (lf 1117018059967381604) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 828750302701420570) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630585349) (lf 100064618266635) (lf 999913477626265638) (lf 4630585349)) (node (lf 29140078370853) (lf 5771788312) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035941177349128326) (lf 981896874993221684) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407076245678) (lf 828753600028393480) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 253969) (lf 105562176487464) (lf 253969) (lf 253969)) (node (lf 130303739125925) (lf 85769020833820) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448519) (lf 1035927976967716918) (lf 14027448519) (lf 14027448519)) (node (lf 2105581) (lf 6125039685380314759180) (lf 2105581) (lf 2105581))) (node (node (lf 10537312389) (lf 100064618856502) (lf 10537312389) (lf 10537312389)) (node (lf 34638307680279) (lf 105557411659816) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245066955) (lf 1117004866230616140) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277089) (lf 7969687076654419230742) (lf 3277089) (lf 3277089))) (node (node (lf 846764701413179532) (lf 1026943867054456843) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691389105) (lf 864785690750517292) (lf 106115691389105) (lf 106115691389105)) (node (lf 1062975421309026468) (lf 1071941381562155034) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3424599) (lf 828753601639006240) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221798021) (lf 119855827861528) (lf 1071957878195994672) (lf 13221798021)) (node (lf 56627600613411) (lf 1026926274868150296) (lf 56627600613411) (lf 56627600613411)) (node (lf 118761216049288) (lf 1117012562409111604) (lf 118761216049288) (lf 118761216049288)) (node (lf 974899) (lf 7969786148149640167432) (lf 974899) (lf 974899))) (node (node (lf 1433759) (lf 136347495235595) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 8043600157037493141532) (lf 3288719399) (lf 3288719399)) (node (lf 15101206733) (lf 1026926274868330560) (lf 15101206733) (lf 15101206733)) (node (lf 3293443) (lf 7674638245168773726220) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346069) (lf 105561572507659) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651925142) (lf 1035927976698888232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008928926708908190) (lf 1117019159478976598) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522861) (lf 7969741119849947774998) (lf 3522861) (lf 3522861))) (node (node (lf 14966579351) (lf 125352782102539) (lf 14966579351) (lf 14966579351)) (node (lf 9445602264933595480224) (lf 8412580083304722071596) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1108016365720846502) (lf 5534689829625983565832) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440993) (lf 7969930276531855818784) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548869) (lf 3359091) (lf 1071957877390688292) (lf 548869)) (node (lf 123705863938193) (lf 819740897712504856) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953940561512599404548) (lf 981879283881033772) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 109412288176133265261412394) (lf 7674521149379438624776) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1138699) (lf 774704906874748956) (lf 122059348181066) (lf 1138699)) (node (lf 3288670245) (lf 1026940568519524376) (lf 3288670245) (lf 3288670245)) (node (lf 51132727140421) (lf 8265060179407863906358) (lf 51132727140421) (lf 51132727140421)) (node (lf 8121147479) (lf 999913475612999688) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456905) (lf 125353386082356) (lf 11879456905) (lf 11879456905)) (node (lf 4362477615) (lf 8412697168098940895260) (lf 4362477615) (lf 4362477615)) (node (lf 14497235092) (lf 9150620994035402981440) (lf 14497235092) (lf 14497235092)) (node (lf 3211535) (lf 7969687075554907602964) (lf 3211535) (lf 3211535))) (node (node (lf 14698143899) (lf 125353654517846) (lf 14698143899) (lf 14698143899)) (node (lf 1548461) (lf 119852807929896) (lf 1548461) (lf 1548461)) (node (lf 141302345441489) (lf 8486529217773582450784) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440961) (lf 7969876227838769135638) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597575) (lf 3441021) (lf 936849888703545382) (lf 1597575)) (node (lf 11476967587) (lf 125351036780568) (lf 11476967587) (lf 11476967587)) (node (lf 13758931077) (lf 981884780365135924) (lf 13758931077) (lf 13758931077)) (node (lf 130307430383788) (lf 7674566185375712411656) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 112710479126669) (lf 1035913685531148316) (lf 8781623065464292442182) (lf 112710479126669)) (node (lf 26941055082509) (lf 136347495776280) (lf 26941055082509) (lf 26941055082509)) (node (lf 936861435992506508) (lf 981884781439172662) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140754200477912) (lf 6124994649384040972300) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 12013756563) (lf 981884783385329718) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 819749693805658152) (lf 3691421747) (lf 3691421747)) (node (lf 1843417) (lf 8412724216084984234060) (lf 1843417) (lf 1843417)) (node (lf 3195163) (lf 7969759133148945661972) (lf 3195163) (lf 3195163))) (node (node (lf 10478164982626875768844) (lf 1035947767908483083) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12819292335) (lf 123153758814248) (lf 12819292335) (lf 12819292335)) (node (lf 15369789635) (lf 1117019159881777254) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 7453250302382673575962) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483200005) (lf 2684551179) (lf 1071978768245833766) (lf 2483200005)) (node (lf 55528357404677) (lf 7113965592) (lf 55528357404677) (lf 55528357404677)) (node (lf 14564335815) (lf 112157300195380) (lf 14564335815) (lf 14564335815)) (node (lf 909393) (lf 7674593206973476683784) (lf 909393) (lf 909393))) (node (node (lf 81605370723245044590002182) (lf 112159514787880) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 8412490002516081475612) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 100064014712886) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884832141422) (lf 7969714092754625363980) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 47830836387863) (lf 105558888153099) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512780695877238806) (lf 123151745187880) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060489244826) (lf 1117012562409111638) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162407) (lf 828750302432985110) (lf 3162407) (lf 3162407))) (node (node (lf 4228128799) (lf 1035951068926492768) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744817) (lf 94565113954348) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449927751) (lf 101166210785318) (lf 7449927751) (lf 7449927751)) (node (lf 3227993) (lf 828759099197227040) (lf 3227993) (lf 3227993)))) (node (node (node (lf 188423) (lf 125351036649479) (lf 8781541988576371720240) (lf 188423)) (node (lf 88859811084653856798556166) (lf 105561572507672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 1117015860944044084) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811059) (lf 891813890416492552) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 94561490010123) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 864776896133988380) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 8265123235300205346880) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3449251) (lf 7453340366678639755276) (lf 3449251) (lf 3449251))) (node (node (lf 18143619751945) (lf 1008918473160097803) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184567) (lf 918839882200645672) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610177917086) (lf 136347898544214) (lf 122610177917086) (lf 122610177917086)) (node (lf 3260721) (lf 7674638250666331865110) (lf 3260721) (lf 3260721))) (node (node (lf 53330676293663) (lf 1117019160485757030) (lf 53330676293663) (lf 53330676293663)) (node (lf 4765294659) (lf 8043699245025388494892) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 6124985639985762959368) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391845) (lf 1071978767843180576) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 7305676356389798494246) (lf 286739)) (node (lf 1008911880453079196) (lf 1035913683047514136) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1614019) (lf 8486511174787770613804) (lf 1614019) (lf 1614019)) (node (lf 7315742821) (lf 5903651732698609958920) (lf 7315742821) (lf 7315742821))) (node (node (lf 614411) (lf 864776894657298443) (lf 1071975470918910040) (lf 614411)) (node (lf 10994466657705893576714) (lf 119855223881752) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 100344827939109294114947084) (lf 9150503894947532996662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523800631) (lf 5534689831825006821388) (lf 8523800631) (lf 8523800631))) (node (node (lf 14027202705) (lf 9060565044) (lf 14027202705) (lf 14027202705)) (node (lf 4362477609) (lf 8486511165991677591580) (lf 4362477609) (lf 4362477609)) (node (lf 48934106488855) (lf 981896874993303628) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 6272613642368306118676) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 136348502523990) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684992669) (lf 136347495612456) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564909264) (lf 1035951066711900256) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3547567) (lf 999913476552523798) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3359103) (lf 7305766428382346068006) (lf 1335443)) (node (lf 12013854883) (lf 8456044568) (lf 12013854883) (lf 12013854883)) (node (lf 56630687883331) (lf 1116992771199516724) (lf 56630687883331) (lf 56630687883331)) (node (lf 8523735143) (lf 6493992579054663139336) (lf 8523735143) (lf 8523735143))) (node (node (lf 112711552835717) (lf 1116978478823964700) (lf 999917878491414608) (lf 112711552835717)) (node (lf 11068532859376786292772) (lf 85765396955164) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695823) (lf 8486511180285328752694) (lf 1695823) (lf 1695823)) (node (lf 140754200232120) (lf 6051225687487578062860) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 29138736029715) (lf 1008906381418037302) (lf 29138736029715) (lf 29138736029715)) (node (lf 12282388627) (lf 981879282806915112) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 8486529206778466173004) (lf 1794139) (lf 1794139)) (node (lf 3391773) (lf 999913476418306068) (lf 3391773) (lf 3391773))) (node (node (lf 88521223348365) (lf 1117012562409111559) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356162593) (lf 125352782102568) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 891787500862357512) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 972878684917268506) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000343173) (lf 100064618266648) (lf 8781541985277836836906) (lf 10000343173)) (node (lf 125905692565637) (lf 1008906378532012056) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027366537) (lf 123151745466420) (lf 14027366537) (lf 14027366537)) (node (lf 663601) (lf 7305676339897124077576) (lf 663601) (lf 663601))) (node (node (lf 1433745) (lf 123151745089547) (lf 1433745) (lf 1433745)) (node (lf 6936768500368374268044) (lf 918820090991247388) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845519) (lf 8265060184905422045248) (lf 16040845519) (lf 16040845519)) (node (lf 14093884496544902529086) (lf 6494001588452941152268) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 84023517546408279781031942) (lf 1035933476472012864) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 136347495333928) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241869901) (lf 123152416637014) (lf 6241869901) (lf 6241869901)) (node (lf 3309863) (lf 6125057705276382412822) (lf 3309863) (lf 3309863))) (node (node (lf 10805829787) (lf 1117015860944044043) (lf 10805829787) (lf 10805829787)) (node (lf 106115557105825) (lf 8264961094718503436332) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143526599) (lf 5460866824533992112136) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391835) (lf 8781442900588476366880) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1237127) (lf 126450682494987) (lf 8781623053369664536624) (lf 1237127)) (node (lf 819750800901554310) (lf 1026932871938015256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410282221763) (lf 1117018059967332404) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 122058139828232) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 94565113888779) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 8486367050803601473564) (lf 11879702699) (lf 11879702699)) (node (lf 6107586627) (lf 9150566950839874437184) (lf 6107586627) (lf 6107586627)) (node (lf 3178761) (lf 1071978766501003276) (lf 3178761) (lf 3178761))) (node (node (lf 10330573015638421454868) (lf 1026932874555457612) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 16644513974) (lf 1026926274868150312) (lf 16644513974) (lf 16644513974)) (node (lf 53332287299617) (lf 9150593986731289870426) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391797) (lf 855785094336987158) (lf 3391797) (lf 3391797))) (node (node (lf 53328528744465) (lf 126452293746699) (lf 53328528744465) (lf 53328528744465)) (node (lf 13356277955) (lf 9150503889449974857772) (lf 13356277955) (lf 13356277955)) (node (lf 991335) (lf 7969660047360073564168) (lf 991335) (lf 991335)) (node (lf 3539301) (lf 7674593222366639472676) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 7305703377987562766374) (lf 1106053)) (node (lf 1335331) (lf 94560953106456) (lf 1335331) (lf 1335331)) (node (lf 15369543875) (lf 1026915280154820652) (lf 15369543875) (lf 15369543875)) (node (lf 893005) (lf 7305604282303086018568) (lf 893005) (lf 893005))) (node (node (lf 1663115) (lf 85771235803164) (lf 8781587032269226901566) (lf 1663115)) (node (lf 11745468587) (lf 1117015860944044056) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 1026920777310191670) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130791) (lf 6124985642184786214924) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 136348502523956) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 1026906484061798428) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769431) (lf 1117004865827684428) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326229) (lf 999887088138846228) (lf 3326229) (lf 3326229))) (node (node (lf 18143888187405) (lf 8456421387) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956063) (lf 1035947767908483112) (lf 69823350956063) (lf 69823350956063)) (node (lf 1153045214162190496) (lf 123153758896224) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3260741) (lf 1071978767172091926) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1089541) (lf 3473791) (lf 999907980068044838) (lf 1089541)) (node (lf 8338730055520019054755) (lf 1026915279751708696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736550504384708614) (lf 1026926274868150324) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040902862) (lf 7969732104954111623176) (lf 16040902862) (lf 16040902862))) (node (node (lf 7527046280383705464964) (lf 9060122664) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 981870486713860124) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 8486529194683838267446) (lf 5302214727) (lf 5302214727)) (node (lf 1007725) (lf 7453178237092054122508) (lf 1007725) (lf 1007725))) (node (node (lf 29139004465157) (lf 100062672109579) (lf 29139004465157) (lf 29139004465157)) (node (lf 1387172460461703188) (lf 94565113888808) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12765696388745191374874) (lf 1035940071595622476) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3522845) (lf 6272586621870053474326) (lf 3522845) (lf 3522845))) (node (node (lf 720662262378037388) (lf 119855828156506) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1441187619047604256) (lf 136347495776296) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 130307497435301) (lf 693636814241742870) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244369) (lf 6125057710773940551712) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074117765) (lf 112155286503435) (lf 891813893100847152) (lf 11074117765)) (node (lf 125355399856260) (lf 100064014286872) (lf 125355399856260) (lf 125355399856260)) (node (lf 972891882010476680) (lf 8456421428) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 958547) (lf 828759097586614280) (lf 958547) (lf 958547))) (node (node (lf 1695883) (lf 126450682626059) (lf 1695883) (lf 1695883)) (node (lf 8707709974640019669132) (lf 85769020932124) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396644407632502292496) (lf 9150503900445091135552) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 141303889002688) (lf 7453250294686092181516) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 100066162565254) (lf 1116998269764829248) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015642841255) (lf 100061329932328) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241755165) (lf 125351439925334) (lf 6241755165) (lf 6241755165)) (node (lf 3375405) (lf 7969732112650693017622) (lf 3375405) (lf 3375405))) (node (node (lf 10671579287) (lf 125351439925259) (lf 10671579287) (lf 10671579287)) (node (lf 141300197630113) (lf 819749698637578284) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805726941351) (lf 6051162634893771505672) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539291) (lf 936849888300892192) (lf 3539291) (lf 3539291)))) (node (node (node (lf 22541666164741) (lf 136348502523928) (lf 972881985465417790) (lf 22541666164741)) (node (lf 8486322024707295297670) (lf 112158642372632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982156300426) (lf 136347495776308) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1728691) (lf 7453376393276635529224) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 94566456066059) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 8043699236229295472668) (lf 11745452199) (lf 11745452199)) (node (lf 1728659) (lf 1008911876761583680) (lf 1728659) (lf 1728659)) (node (lf 3293449) (lf 828744804740546580) (lf 3293449) (lf 3293449))) (node (node (lf 10404368998033204142090) (lf 112159515033676) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819194011) (lf 112155958018088) (lf 12819194011) (lf 12819194011)) (node (lf 1585320401054597152) (lf 9150612001129799385178) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522869) (lf 936849887629803542) (lf 3522869) (lf 3522869))) (node (node (lf 87046200935750735069642768) (lf 136347495776267) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624729795) (lf 1026915279752052780) (lf 13624729795) (lf 13624729795)) (node (lf 827433) (lf 6051207670890045292552) (lf 827433) (lf 827433)) (node (lf 3457387) (lf 7010555471708161441828) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 90117) (lf 3408241) (lf 999895885305741348) (lf 90117)) (node (lf 123705863954589) (lf 136348771008632) (lf 123705863954589) (lf 123705863954589)) (node (lf 8338874188302428700867) (lf 8265123224305089069100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 58830516477995) (lf 7010438362724686807048) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 9740061028098481635332) (lf 85764591550471) (lf 122059079745606) (lf 9740061028098481635332)) (node (lf 3288670247) (lf 136347495612440) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140427) (lf 8486367065097252634678) (lf 51132727140427) (lf 51132727140427)) (node (lf 2023543) (lf 7969903241739952013320) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 119852807651339) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 1026906483659030556) (lf 16040583343) (lf 16040583343)) (node (lf 14161584277) (lf 9150611986836148224064) (lf 14161584277) (lf 14161584277)) (node (lf 3260685) (lf 6125012668180596998164) (lf 3260685) (lf 3260685))) (node (node (lf 120407060603027) (lf 123154362794070) (lf 120407060603027) (lf 120407060603027)) (node (lf 103366039781530) (lf 112157300195368) (lf 103366039781530) (lf 103366039781530)) (node (lf 141302345490641) (lf 1117012562409242714) (lf 141302345490641) (lf 141302345490641)) (node (lf 3350935) (lf 7969849206241004863510) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138823) (lf 3375485) (lf 882806693175001126) (lf 1138823)) (node (lf 6644097059) (lf 5771690008) (lf 6644097059) (lf 6644097059)) (node (lf 1613957) (lf 94566456573996) (lf 1613957) (lf 1613957)) (node (lf 15906676941) (lf 6125039683181291503624) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000833945388945089052676) (lf 1026906483658555403) (lf 8781560015069509140550) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 125352782102552) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 8265123229802647207990) (lf 114912724033677) (lf 114912724033677)) (node (lf 1693419988264583256) (lf 7453151215494289850380) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403111059) (lf 864791193073483830) (lf 10403111059) (lf 10403111059)) (node (lf 105564995960976) (lf 85770363551772) (lf 105564995960976) (lf 105564995960976)) (node (lf 1549291054346977304) (lf 981896876067078220) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3326231) (lf 6494001592850987663380) (lf 3326231) (lf 3326231))) (node (node (lf 10478164982626875818004) (lf 1026940568519524363) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953575583) (lf 1035951066443415592) (lf 12953575583) (lf 12953575583)) (node (lf 7181459523) (lf 125352782151780) (lf 7181459523) (lf 7181459523)) (node (lf 3260743) (lf 7969714100451206758426) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409392645) (lf 9060401163) (lf 8781587019075087368230) (lf 1409392645)) (node (lf 55528357437477) (lf 119852807651352) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027382981) (lf 1008918473160097844) (lf 14027382981) (lf 14027382981)) (node (lf 131407076245678) (lf 7010510420318724866056) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 253963) (lf 105557411561483) (lf 253963) (lf 253963)) (node (lf 130303739125901) (lf 1116978477548240924) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 9150620988537844842550) (lf 14966989007) (lf 14966989007)) (node (lf 2105533) (lf 6272613637970259607564) (lf 2105533) (lf 2105533))) (node (node (lf 85771907383428) (lf 918839882200645639) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638307581975) (lf 112155286732840) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 1008926169741606998) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293473) (lf 6051252714582900473878) (lf 3293473) (lf 3293473))) (node (node (lf 1302559) (lf 1026943869671735392) (lf 1302559) (lf 1302559)) (node (lf 106115691389089) (lf 981879282806980652) (lf 106115691389089) (lf 106115691389089)) (node (lf 129757741613220) (lf 972865488697360416) (lf 129757741613220) (lf 129757741613220)) (node (lf 3490135) (lf 7674593220167616217120) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7231862348606289805445) (lf 119852807421963) (lf 7674701315354766327856) (lf 7231862348606289805445)) (node (lf 56628003282983) (lf 1035933474257109016) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663051) (lf 119855223881780) (lf 1663051) (lf 1663051)) (node (lf 1007715) (lf 999895883426693128) (lf 1007715) (lf 1007715))) (node (node (lf 1695903) (lf 136348770959400) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 8264961085922410414108) (lf 4228259887) (lf 4228259887)) (node (lf 14027432081) (lf 105560230510656) (lf 14027432081) (lf 14027432081)) (node (lf 3318163) (lf 8781442889593360089100) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768329) (lf 112159246434380) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076626847213796245654) (lf 100062672109608) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269373598) (lf 126452293746774) (lf 123160269373598) (lf 123160269373598)) (node (lf 3178801) (lf 999890386807996438) (lf 3178801) (lf 3178801))) (node (node (lf 14966841503) (lf 125353654730852) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933327044768) (lf 8486367059599694495788) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1071983720075411622) (lf 5682263782215928414216) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490145) (lf 999913477223612448) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155655) (lf 3391859) (lf 999913477492047908) (lf 155655)) (node (lf 123708011454621) (lf 85767678558232) (lf 123708011454621) (lf 123708011454621)) (node (lf 1459221259480481796) (lf 9150566939844758159404) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 109412288167125515646877738) (lf 7969669054559328321544) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 106507) (lf 774704900767711243) (lf 972891881070067792) (lf 106507)) (node (lf 2751766537) (lf 1035947767908483096) (lf 2751766537) (lf 2751766537)) (node (lf 59928820162629) (lf 8412634131997808754742) (lf 59928820162629) (lf 59928820162629)) (node (lf 8121147447) (lf 8781587002582412951560) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940553) (lf 125351036878859) (lf 14026940553) (lf 14026940553)) (node (lf 35737416605737) (lf 981870487788011548) (lf 35737416605737) (lf 35737416605737)) (node (lf 118761350267028) (lf 1116998268758081600) (lf 118761350267028) (lf 118761350267028)) (node (lf 3244303) (lf 8781343814799604269076) (lf 3244303) (lf 3244303))) (node (node (lf 14698111123) (lf 126452897726550) (lf 14698111123) (lf 14698111123)) (node (lf 1548445) (lf 123151745466408) (lf 1548445) (lf 1548445)) (node (lf 123709622460577) (lf 1026943867457142880) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473729) (lf 7969885235038023893014) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1204363) (lf 3473789) (lf 972878685722574886) (lf 1204363)) (node (lf 12013838499) (lf 126450682626072) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 1008906378532012084) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 7969714090555602108424) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 85769020735499) (lf 1071978770393317446) (lf 112711552868493)) (node (lf 59926672416781) (lf 8456585240) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062963875027697804) (lf 9150566945342316298294) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 140754200477880) (lf 828744804203675660) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14161240211) (lf 981884780365135883) (lf 14161240211) (lf 14161240211)) (node (lf 11289650596080848748562) (lf 864785690750451752) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 16711950553) (lf 1008918473831350348) (lf 16711950553) (lf 16711950553)) (node (lf 3244315) (lf 936849887495585812) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397525) (lf 1035947770391609434) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819292319) (lf 1035953265466703912) (lf 12819292319) (lf 12819292319)) (node (lf 15369789603) (lf 136347898544234) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 8781442897289941483546) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630683653) (lf 9328459800) (lf 972878685991010346) (lf 4630683653)) (node (lf 55528894275589) (lf 136347495333912) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027382921) (lf 1117004865827602484) (lf 14027382921) (lf 14027382921)) (node (lf 909361) (lf 7969741112153366380552) (lf 909361) (lf 909361))) (node (node (lf 1187979) (lf 9060401192) (lf 1187979) (lf 1187979)) (node (lf 130304007577741) (lf 774704904928591900) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 1116992771602710582) (lf 16040714443) (lf 16040714443)) (node (lf 14093884496544902529086) (lf 6125057699778824273932) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 47832447000599) (lf 981890277923356683) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091763) (lf 125351036878888) (lf 105015777091763) (lf 105015777091763)) (node (lf 122060489179290) (lf 119855223881814) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211559) (lf 7674566193072293806102) (lf 3211559) (lf 3211559))) (node (node (lf 2080595991) (lf 123154362876000) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744801) (lf 1116987273641361452) (lf 141300197744801) (lf 141300197744801)) (node (lf 7449927719) (lf 14899675259) (lf 7449927719) (lf 7449927719)) (node (lf 3277145) (lf 7674638256163890004000) (lf 3277145) (lf 3277145)))) (node (node (node (lf 319495) (lf 125353386082328) (lf 7969930285327948841008) (lf 319495)) (node (lf 88859811120685952352403462) (lf 112155958018072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 123153758814260) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 679987) (lf 909828288926007304) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 864785690750451723) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 8043645193033766928412) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 8412697187890150195264) (lf 1728595) (lf 1728595)) (node (lf 3482023) (lf 7674755338759085572108) (lf 3482023) (lf 3482023))) (node (node (lf 48930482233365) (lf 1008918476045942860) (lf 48930482233365) (lf 48930482233365)) (node (lf 12886417590) (lf 105558888153128) (lf 12886417590) (lf 12886417590)) (node (lf 1843297) (lf 8412724223781565628506) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 7969786155846221561878) (lf 3309873) (lf 3309873))) (node (node (lf 35736342732825) (lf 1117019159478976523) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033730115) (lf 8265060173910305767468) (lf 5033730115) (lf 5033730115)) (node (lf 843877) (lf 6493920521460625080328) (lf 843877) (lf 843877)) (node (lf 3424613) (lf 6494001601647080685604) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 8781415882289246978086) (lf 548883)) (node (lf 8265006124671624773776) (lf 85769020735512) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369543875) (lf 1008900881645305900) (lf 15369543875) (lf 15369543875)) (node (lf 7315742797) (lf 6493947543058389352456) (lf 7315742797) (lf 7315742797))) (node (node (lf 1155211) (lf 918820090991050763) (lf 130856783380590) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 1026943867054456856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939107644646129676) (lf 918834387998048310) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986798679) (lf 5682263784414951669772) (lf 7986798679) (lf 7986798679))) (node (node (lf 7674638256168252833928) (lf 7113965579) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4362477585) (lf 1008892085552283676) (lf 4362477585) (lf 4362477585)) (node (lf 47834326425623) (lf 1008918473160179788) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195157) (lf 6493974571253223391252) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236557) (lf 136347495612427) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 8456421416) (lf 1564735) (lf 1564735)) (node (lf 1013431976446263456) (lf 9150621011627589025888) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178821) (lf 8781587010278994346006) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597587) (lf 3383707) (lf 8781505954281794551846) (lf 1597587)) (node (lf 15235080355) (lf 94561490010136) (lf 15235080355) (lf 15235080355)) (node (lf 56630687948871) (lf 100064014286900) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523735119) (lf 828752500516749320) (lf 8523735119) (lf 8523735119))) (node (node (lf 112711552966797) (lf 85770362912779) (lf 8781623070961850581072) (lf 112711552966797)) (node (lf 11068532859376786292748) (lf 819740897712603164) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436465227) (lf 1008906379203444790) (lf 5436465227) (lf 5436465227)) (node (lf 1040507) (lf 6125012663782550487052) (lf 1040507) (lf 1040507))) (node (node (lf 29139004465171) (lf 1035927976698888203) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466531) (lf 1008900880973791272) (lf 1466531) (lf 1466531)) (node (lf 51133398212635) (lf 1026932872340865100) (lf 51133398212635) (lf 51133398212635)) (node (lf 3440925) (lf 999917874464882708) (lf 3440925) (lf 3440925))) (node (node (lf 103914654638229) (lf 1117012563415990362) (lf 103914654638229) (lf 103914654638229)) (node (lf 175926223028272) (lf 126450951569448) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778560549) (lf 693631316280950796) (lf 6778560549) (lf 6778560549)) (node (lf 3490125) (lf 122058139975706) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074084997) (lf 100064886702104) (lf 7969903260431649685546) (lf 11074084997)) (node (lf 94569074278532) (lf 1026920777309929496) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564237449) (lf 125351037157428) (lf 14564237449) (lf 14564237449)) (node (lf 1657385143260282928) (lf 7453250292487068925960) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1695889) (lf 125353386082344) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486564) (lf 981870486713958428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 8412634137495366893632) (lf 1712209) (lf 1712209)) (node (lf 17249018081) (lf 828753600296828940) (lf 17249018081) (lf 17249018081))) (node (node (lf 819742003734659206) (lf 1035933474257109003) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091735) (lf 8456142888) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241869853) (lf 1117015860944044118) (lf 6241869853) (lf 6241869853)) (node (lf 3162411) (lf 6493992586751244533782) (lf 3162411) (lf 3162411))) (node (node (lf 10805829783) (lf 1117015862219309152) (lf 10805829783) (lf 10805829783)) (node (lf 106115288670369) (lf 8412535047308448284716) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526567) (lf 5534653800828964536328) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440987) (lf 882806692772347936) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1368199) (lf 126453166161944) (lf 1071978768916922416) (lf 1368199)) (node (lf 1035923583015338118) (lf 1035940071326973976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416439491) (lf 125352782102580) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023603) (lf 1071957875511640072) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 94567328989228) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 864776897476165660) (lf 11879702695) (lf 11879702695)) (node (lf 6107586579) (lf 981890280339488832) (lf 6107586579) (lf 6107586579)) (node (lf 3211529) (lf 5682272796012252938260) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 1035940071326973963) (lf 1269787) (lf 1269787)) (node (lf 16644571321) (lf 1035933474257109032) (lf 16644571321) (lf 16644571321)) (node (lf 1585320401323098192) (lf 1008926171754922074) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3424565) (lf 882806692101259286) (lf 3424565) (lf 3424565))) (node (node (lf 53330676293657) (lf 126453166358630) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624713411) (lf 918828890439909420) (lf 13624713411) (lf 13624713411)) (node (lf 843817) (lf 999880490263674888) (lf 843817) (lf 843817)) (node (lf 3359083) (lf 7969741127546529169444) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 7674638259462424887334) (lf 1138821)) (node (lf 2617548835) (lf 3489988632) (lf 2617548835) (lf 2617548835)) (node (lf 1679557) (lf 9150611975841031946284) (lf 1679557) (lf 1679557)) (node (lf 892973) (lf 7674539163777948139528) (lf 892973) (lf 892973))) (node (node (lf 1155085) (lf 981870486713761803) (lf 999917877283455038) (lf 1155085)) (node (lf 11611234467) (lf 123153758814232) (lf 11611234467) (lf 11611234467)) (node (lf 130305886871749) (lf 1035927976699150390) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712130743) (lf 6272559594774731063308) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 136347495333899) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 9150611967044938924060) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348761) (lf 112158642454604) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162391) (lf 8781370836397368541204) (lf 3162391) (lf 3162391))) (node (node (lf 51129505521685) (lf 9329164374) (lf 51129505521685) (lf 51129505521685)) (node (lf 11732417495893667069982) (lf 119853881704488) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1859683) (lf 1117015861346893920) (lf 1859683) (lf 1859683)) (node (lf 3342661) (lf 6051252716781923729434) (lf 3342661) (lf 3342661)))) (node (node (node (lf 872488965) (lf 3506559) (lf 8781541983078813581350) (lf 872488965)) (node (lf 1351717) (lf 94565113888792) (lf 1351717) (lf 1351717)) (node (lf 12027736550504854511622) (lf 105560230330420) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16040902830) (lf 999889286356828168) (lf 16040902830) (lf 16040902830))) (node (node (lf 7527046286980976582794) (lf 3489988619) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 1008892084880736284) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 1026920777712959542) (lf 7449731147) (lf 7449731147)) (node (lf 1007709) (lf 7969687071156861091852) (lf 1007709) (lf 1007709))) (node (node (lf 10182728842672787832836) (lf 1116992772206690358) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11363716796102272647188) (lf 1116987273641295912) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765696388745191309338) (lf 9150621000632472748108) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3178785) (lf 6493947550754970746902) (lf 3178785) (lf 3178785))) (node (node (lf 846764701413228692) (lf 119855223881739) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 175926222913568) (lf 8456585256) (lf 175926222913568) (lf 175926222913568)) (node (lf 129757741859012) (lf 720658412006014998) (lf 129757741859012) (lf 129757741859012)) (node (lf 3342673) (lf 7969732118148251156512) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221601413) (lf 112159514787864) (lf 936849889374634032) (lf 13221601413)) (node (lf 1026915284114751620) (lf 105558888153112) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114362498449544) (lf 1008926169741606964) (lf 114362498449544) (lf 114362498449544)) (node (lf 1007735) (lf 7010555456314998652936) (lf 1007735) (lf 1007735))) (node (node (lf 1302663) (lf 126453166161960) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488437388) (lf 1116978477548339228) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448525) (lf 918839885556187200) (lf 14027448525) (lf 14027448525)) (node (lf 3162371) (lf 999892585160196108) (lf 3162371) (lf 3162371))) (node (node (lf 819742003734659206) (lf 1116998268757737483) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841239) (lf 981884780365135912) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195727) (lf 1117018059967332438) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391789) (lf 999889287296352278) (lf 3391789) (lf 3391789))) (node (node (lf 12819095707) (lf 125353654567012) (lf 12819095707) (lf 12819095707)) (node (lf 7121298999747529801888) (lf 864785692227010604) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143297191) (lf 6124949611188743929864) (lf 131407143297191) (lf 131407143297191)) (node (lf 3318163) (lf 972878685319921696) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541666230281) (lf 136347495104523) (lf 122058542874686) (lf 22541666230281)) (node (lf 26940786663461) (lf 119852807929880) (lf 26940786663461) (lf 26940786663461)) (node (lf 981896882577490058) (lf 8456585268) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 135255098540210) (lf 7674737322161552801800) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5436088337) (lf 100064618266676) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 8265060165114212745244) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 9150593972437638709312) (lf 14698569923) (lf 14698569923)) (node (lf 3326217) (lf 7969669061156398088212) (lf 3326217) (lf 3326217))) (node (node (lf 87421711769747) (lf 1117004865827602443) (lf 87421711769747) (lf 87421711769747)) (node (lf 12013887643) (lf 981896874993221672) (lf 12013887643) (lf 12013887643)) (node (lf 12986944727638820388896) (lf 1026940570264436826) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3359031) (lf 972878684648833046) (lf 3359031) (lf 3359031))) (node (node (lf 87046201075363972919820304) (lf 136348770959466) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161600707) (lf 1035922479141011500) (lf 14161600707) (lf 14161600707)) (node (lf 8120999977) (lf 6124994647185017716744) (lf 8120999977) (lf 8120999977)) (node (lf 3506539) (lf 7305703376888051138596) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 936849888569327652) (lf 155653)) (node (lf 123708011454623) (lf 85764591550488) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 8412697176895033917484) (lf 1613893) (lf 1613893)) (node (lf 109412288176133265261609034) (lf 7305586267904576503816) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 9740061028098951421958) (lf 85764591550475) (lf 1071965575314260038) (lf 9740061028098951421958)) (node (lf 2751782921) (lf 8456421400) (lf 2751782921) (lf 2751782921)) (node (lf 44535388921869) (lf 864791191127326774) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523817079) (lf 999910177078067208) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940557) (lf 119856096297012) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 1116978477548617756) (lf 1450033) (lf 1450033)) (node (lf 14564237461) (lf 1026926276613275712) (lf 14564237461) (lf 14564237461)) (node (lf 3326221) (lf 6272586620770541846548) (lf 3326221) (lf 3326221))) (node (node (lf 14698127515) (lf 123151745466379) (lf 14698127515) (lf 14698127515)) (node (lf 104465551409306) (lf 1117004865827602472) (lf 104465551409306) (lf 104465551409306)) (node (lf 123710025113761) (lf 119855224012890) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375425) (lf 999903580947726358) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1204359) (lf 3391869) (lf 891813892429758502) (lf 1204359)) (node (lf 6644129827) (lf 119852807553048) (lf 6644129827) (lf 6644129827)) (node (lf 15369543813) (lf 1116987274044571692) (lf 15369543813) (lf 15369543813)) (node (lf 15906676909) (lf 6493974564656153624584) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017446539126980612) (lf 1026906486276390940) (lf 999913479773749318) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 1117019159478976536) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323533) (lf 8412697182392592056374) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303956299961) (lf 7969660049559096819724) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12013723795) (lf 918834384642424843) (lf 12013723795) (lf 12013723795)) (node (lf 105564995944592) (lf 1116978477951549468) (lf 105564995944592) (lf 105564995944592)) (node (lf 1549304248486510616) (lf 9150566957436944203852) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3408153) (lf 828753600833699860) (lf 3408153) (lf 3408153))) (node (node (lf 10478164982626875817996) (lf 1026940571136852058) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691372719) (lf 123152416636968) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181459491) (lf 1117018060370149476) (lf 7181459491) (lf 7181459491)) (node (lf 3342663) (lf 6493992588950267789338) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 136348502523915) (lf 999917875672842278) (lf 2483134469)) (node (lf 55528894308389) (lf 123151745187864) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564253893) (lf 1026932871938015284) (lf 14564253893) (lf 14564253893)) (node (lf 909421) (lf 7305658325498614562824) (lf 909421) (lf 909421))) (node (node (lf 385055) (lf 105562444922920) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 774704901304713244) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 1035927978309894198) (lf 16040730831) (lf 16040730831)) (node (lf 1941693) (lf 828750301761896460) (lf 1941693) (lf 1941693))) (node (node (lf 1237015) (lf 918839882200645643) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 5771788328) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245001371) (lf 1026940568519524438) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326241) (lf 6125039690877872898070) (lf 3326241) (lf 3326241))) (node (node (lf 2214846491) (lf 1035951068658057312) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744825) (lf 1008900880973856812) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892455) (lf 122056529059872) (lf 1892455) (lf 1892455)) (node (lf 3539287) (lf 999890387479085088) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1105927) (lf 119856096296984) (lf 7969849220534656024624) (lf 1105927)) (node (lf 56628540153895) (lf 105560230330392) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979623499) (lf 1026943867054456884) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007667) (lf 855785093397463048) (lf 1007667) (lf 1007667))) (node (node (lf 1695919) (lf 8456044555) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 8412535038512355262492) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556881) (lf 1116998268757917760) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326211) (lf 936849886958714892) (lf 3326211) (lf 3326211))) (node (node (lf 48930482233367) (lf 981896874993221643) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076653869361651826838) (lf 1116992771199516712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008928926708908190) (lf 136347495776342) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211569) (lf 7969759134248457289750) (lf 3211569) (lf 3211569))) (node (node (lf 1318945) (lf 126450951569419) (lf 1318945) (lf 1318945)) (node (lf 9445602263833815416992) (lf 9150449846254446313516) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1108012517094375590) (lf 5903624711100845686792) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3514795) (lf 8781587015776552484896) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155659) (lf 3424627) (lf 999917875538624548) (lf 155659)) (node (lf 864779649745649808) (lf 981870486713761816) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1459221259950268420) (lf 981879285223211052) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 1941613) (lf 999881589775319048) (lf 1941613) (lf 1941613))) (node (node (lf 221195) (lf 774704907143184412) (lf 122059750834256) (lf 221195)) (node (lf 3288670217) (lf 119853881704472) (lf 3288670217) (lf 3288670217)) (node (lf 44535388872717) (lf 8486421108292781178934) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800679) (lf 999917873659576328) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879587985) (lf 126452897726516) (lf 11879587985) (lf 11879587985)) (node (lf 3288703017) (lf 9150566931048665137180) (lf 3288703017) (lf 3288703017)) (node (lf 14094467220) (lf 105561572851776) (lf 14094467220) (lf 14094467220)) (node (lf 3260687) (lf 6051252713483388846100) (lf 3260687) (lf 3260687))) (node (node (lf 8043492070650799079562) (lf 126450683002891) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559213) (lf 125351037157416) (lf 12953559213) (lf 12953559213)) (node (lf 141302345441441) (lf 9150612004428334268512) (lf 141302345441441) (lf 141302345441441)) (node (lf 3506497) (lf 999907978994302998) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335435) (lf 3506557) (lf 122058140074022) (lf 1335435)) (node (lf 15235063971) (lf 7113867288) (lf 15235063971) (lf 15235063971)) (node (lf 15369543813) (lf 1026920777309929524) (lf 15369543813) (lf 15369543813)) (node (lf 7449960551) (lf 999887087333539848) (lf 7449960551) (lf 7449960551))) (node (node (lf 95118293049477) (lf 85771235967004) (lf 999913480042184778) (lf 95118293049477)) (node (lf 59926403915789) (lf 136347898544152) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062962225558880396) (lf 981884782781349942) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153058410315055288) (lf 7969669056758351577100) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7748434236364146507923) (lf 1008906381149601846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499315) (lf 918828887084204072) (lf 1499315) (lf 1499315)) (node (lf 2040025) (lf 9150593979034708475980) (lf 2040025) (lf 2040025)) (node (lf 3293467) (lf 972878684514615316) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397517) (lf 119855827992666) (lf 88521223397517) (lf 88521223397517)) (node (lf 864796144030826654) (lf 125351439925288) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 675614719150833672) (lf 15504007363) (lf 15504007363)) (node (lf 3293515) (lf 855785094605422618) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630814725) (lf 94560952975371) (lf 122058140106794) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 8456142872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564253833) (lf 112158642372660) (lf 14564253833) (lf 14564253833)) (node (lf 7449747505) (lf 999890385868472328) (lf 7449747505) (lf 7449747505))) (node (node (lf 1187975) (lf 119856096297000) (lf 1187975) (lf 1187975)) (node (lf 103915460010125) (lf 9150359765465805717532) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 918839882871832640) (lf 14966972615) (lf 14966972615)) (node (lf 1720444884832141374) (lf 6493992581253686394892) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 84022336846697872777953286) (lf 1008911876090232843) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957927) (lf 126450682724392) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410617757850) (lf 1026943867054456918) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227943) (lf 7969714098252183502870) (lf 3227943) (lf 3227943))) (node (node (lf 4228112411) (lf 123152416636939) (lf 4228112411) (lf 4228112411)) (node (lf 106115557171377) (lf 94566456131628) (lf 106115557171377) (lf 106115557171377)) (node (lf 6912794663) (lf 122060287156312) (lf 6912794663) (lf 6912794663)) (node (lf 3342681) (lf 7969786161343779700768) (lf 3342681) (lf 3342681)))) (node (node (node (lf 581639) (lf 125353654517784) (lf 999913478297354288) (lf 581639)) (node (lf 127005875298467) (lf 981896874993221656) (lf 127005875298467) (lf 127005875298467)) (node (lf 113813212455107) (lf 1035953265466703924) (lf 113813212455107) (lf 113813212455107)) (node (lf 111830139851395718072385586) (lf 936849886690279432) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731789) (lf 1008900880973791243) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 8265006121918684200988) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 8486484164185122619456) (lf 6107619411) (lf 6107619411)) (node (lf 3547567) (lf 999910177346502668) (lf 3547567) (lf 3547567))) (node (node (lf 48929945329673) (lf 1026932871938015239) (lf 48929945329673) (lf 48929945329673)) (node (lf 136352328261814) (lf 981890277923356712) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555800657) (lf 8486511200076538052698) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277107) (lf 999895884366217238) (lf 3277107) (lf 3277107))) (node (node (lf 53328528777241) (lf 1117019160754192486) (lf 53328528777241) (lf 53328528777241)) (node (lf 5033746499) (lf 8412634126500250615852) (lf 5033746499) (lf 5033746499)) (node (lf 8121016421) (lf 828743704423596040) (lf 8121016421) (lf 8121016421)) (node (lf 3457381) (lf 828753601907441700) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 828759099599880230) (lf 548899)) (node (lf 1008911880453079184) (lf 1116978477548142616) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13758931139) (lf 9150593961442522431532) (lf 13758931139) (lf 13758931139)) (node (lf 7315742765) (lf 828747002958528520) (lf 7315742765) (lf 7315742765))) (node (node (lf 1269899) (lf 918820095219302428) (lf 999907981678657598) (lf 1269899)) (node (lf 10994736874783114616842) (lf 1035951066443415576) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 100344827939109294114897932) (lf 981884780365398070) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986798647) (lf 5903624713299868942348) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 9329000500) (lf 1543675923) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 9150593952646429409308) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12618104419557713788950) (lf 1026932871938097228) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3227925) (lf 828750302298767380) (lf 3227925) (lf 3227925))) (node (node (lf 15944730714125) (lf 136348770959446) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956087) (lf 1008926169741606952) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153045214564909216) (lf 1035951068054077536) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3195205) (lf 999917874599100438) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597603) (lf 3408255) (lf 7453376409769309945894) (lf 1597603)) (node (lf 12013887651) (lf 864785690750451736) (lf 12013887651) (lf 12013887651)) (node (lf 12027664488512300269574) (lf 981890277923356724) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8523735087) (lf 7305649318299359805448) (lf 8523735087) (lf 8523735087))) (node (node (lf 6346382602072256233604) (lf 94560953106443) (lf 1071978771064406096) (lf 6346382602072256233604)) (node (lf 11068532857727317475340) (lf 864776894657396764) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465223) (lf 9150593966940080570422) (lf 5436465223) (lf 5436465223)) (node (lf 1007723) (lf 6272586616372495335436) (lf 1007723) (lf 1007723))) (node (node (lf 29139004497941) (lf 1035927979182309430) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466515) (lf 1026915279751708712) (lf 1466515) (lf 1466515)) (node (lf 50033349713947) (lf 9150611993433217990732) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473693) (lf 1071978767037874196) (lf 3473693) (lf 3473693))) (node (node (lf 103914654638221) (lf 1117012562409111563) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028256) (lf 1117019159478976552) (lf 175926223028256) (lf 175926223028256)) (node (lf 107598678076771388835266596) (lf 693631316683603980) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178833) (lf 8781559990880253329434) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221568645) (lf 105562176487448) (lf 8781559999676346351658) (lf 13221568645)) (node (lf 125355869642914) (lf 1035927976698888216) (lf 125355869642914) (lf 125355869642914)) (node (lf 14564335753) (lf 7114244148) (lf 14564335753) (lf 14564335753)) (node (lf 974965) (lf 7969759126551875895304) (lf 974965) (lf 974965))) (node (node (lf 1302667) (lf 125353654517800) (lf 1302667) (lf 1302667)) (node (lf 8707655931444491223180) (lf 1008892084880834588) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223439) (lf 8486421113790339317824) (lf 6510223439) (lf 6510223439)) (node (lf 17249018049) (lf 7305658327697637818380) (lf 17249018049) (lf 17249018049))) (node (node (lf 86871553228934) (lf 1035933476740448320) (lf 86871553228934) (lf 86871553228934)) (node (lf 101717107859607) (lf 864791188308672552) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321741) (lf 123153758814294) (lf 6510321741) (lf 6510321741)) (node (lf 3195179) (lf 828752501456273430) (lf 3195179) (lf 3195179))) (node (node (lf 12819112095) (lf 123153758814219) (lf 12819112095) (lf 12819112095)) (node (lf 141300197695665) (lf 819749697295401004) (lf 141300197695665) (lf 141300197695665)) (node (lf 127008828350631) (lf 5682227753418909384712) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473755) (lf 891813892027105312) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1630343) (lf 9060565016) (lf 891817192172601406) (lf 1630343)) (node (lf 1035927981061849222) (lf 112157300195352) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8043708269824413548682) (lf 126450951569460) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 999903580008202248) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 1116987273641295883) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 9150449837458353291292) (lf 12819243183) (lf 12819243183)) (node (lf 1794259) (lf 8412724209487914467392) (lf 1794259) (lf 1794259)) (node (lf 3227913) (lf 5903633724897170210836) (lf 3227913) (lf 3227913))) (node (node (lf 10404098780955983101962) (lf 1035940073810214988) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819259563) (lf 1116998268757737512) (lf 12819259563) (lf 12819259563)) (node (lf 1585320401323098144) (lf 8486529214475047567450) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3473717) (lf 891813891356016662) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293649) (lf 136347495776263) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161584323) (lf 981879282807259180) (lf 14161584323) (lf 14161584323)) (node (lf 8121016361) (lf 5682272789415183171592) (lf 8121016361) (lf 8121016361)) (node (lf 3391851) (lf 6494019616045590200356) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 7969786164642314584102) (lf 1204357)) (node (lf 2885984291) (lf 100059182333976) (lf 2885984291) (lf 2885984291)) (node (lf 15369609413) (lf 1026915281496997932) (lf 15369609413) (lf 15369609413)) (node (lf 7315693645) (lf 7969687068957837836296) (lf 7315693645) (lf 7315693645))) (node (node (lf 42334217707533) (lf 981870490002604060) (lf 8781623061066245931070) (lf 42334217707533)) (node (lf 11745452195) (lf 1035953265466703896) (lf 11745452195) (lf 11745452195)) (node (lf 112713566560397) (lf 100062672371766) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781943) (lf 6493920523659648335884) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 136348770959412) (lf 10403094675) (lf 10403094675)) (node (lf 105564995961004) (lf 1026906485403975708) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526426882073) (lf 8265123241897275113548) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227927) (lf 6125057704176870785044) (lf 3227927) (lf 3227927))) (node (node (lf 51129505521677) (lf 1008926169741606923) (lf 51129505521677) (lf 51129505521677)) (node (lf 11732696719620923834398) (lf 1117012562409111592) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6913040483) (lf 9150621013826612281444) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 6125039693076896153626) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 999910179091333158) (lf 1409359877)) (node (lf 55528357404707) (lf 1116987273641295896) (lf 55528357404707) (lf 55528357404707)) (node (lf 15503777987) (lf 1116998268757737524) (lf 15503777987) (lf 15503777987)) (node (lf 131407076245678) (lf 6272640657369000624136) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046286980775231620) (lf 9328558120) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577771) (lf 1026906483658653724) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 9150611981338590085174) (lf 7449731143) (lf 7449731143)) (node (lf 893021) (lf 8781343810401557757964) (lf 893021) (lf 893021))) (node (node (lf 10182836929063844724740) (lf 1116992771199516683) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1387172460461588500) (lf 94566456066088) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 104576584816600607743361050) (lf 1117004865827848268) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211553) (lf 828747003898052630) (lf 3211553) (lf 3211553))) (node (node (lf 846764701413228684) (lf 1026943867054456839) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691421881) (lf 136347898544168) (lf 106115691421881) (lf 106115691421881)) (node (lf 129757741858980) (lf 720660610626617370) (lf 129757741858980) (lf 129757741858980)) (node (lf 3359063) (lf 999889287967440928) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074183301) (lf 9060401176) (lf 972878686393663536) (lf 11074183301)) (node (lf 125355869642884) (lf 981890277923356696) (lf 125355869642884) (lf 125355869642884)) (node (lf 118760544960648) (lf 1026940568519524404) (lf 118760544960648) (lf 118760544960648)) (node (lf 974947) (lf 7305703361494888349704) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 9329000488) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 7084369465202851627036) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 981890277923536960) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195139) (lf 828759097855049740) (lf 3195139) (lf 3195139))) (node (node (lf 18143619768341) (lf 1116998270033264704) (lf 18143619768341) (lf 18143619768341)) (node (lf 7010591510958326464662) (lf 1008906378532012072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195679) (lf 125352782102614) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440941) (lf 6494001593950499291158) (lf 3440941) (lf 3440941))) (node (node (lf 14966579355) (lf 1117018059967332363) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595545776) (lf 8043645201829859950636) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805189808295) (lf 6493884492663606050824) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375457) (lf 122058140024864) (lf 3375457) (lf 3375457)))) (node (node (node (lf 79790579942186610048679940) (lf 136348770959384) (lf 1071961177267748926) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 123151745466392) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982089117834) (lf 136347898544180) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 991349) (lf 7969885227341442498568) (lf 991349) (lf 991349))) (node (node (lf 5436219409) (lf 105557411659787) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 8412634117704157593628) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 1008911878103760960) (lf 14698569875) (lf 14698569875)) (node (lf 3178765) (lf 999881590580625428) (lf 3178765) (lf 3178765))) (node (node (lf 10671595675) (lf 112158642372619) (lf 10671595675) (lf 10671595675)) (node (lf 104466222563498) (lf 1008918473160097832) (lf 104466222563498) (lf 104466222563498)) (node (lf 123710025179345) (lf 1035947768177016922) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424567) (lf 122058139942934) (lf 3424567) (lf 3424567))) (node (node (lf 87046201075363972919787536) (lf 8456585227) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235342531) (lf 94565114232876) (lf 15235342531) (lf 15235342531)) (node (lf 991273) (lf 6272568599774962565128) (lf 991273) (lf 991273)) (node (lf 3539307) (lf 7453277329477995986980) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 972878685588357156) (lf 286725)) (node (lf 106113677893777) (lf 85765396856856) (lf 106113677893777) (lf 106113677893777)) (node (lf 1459208065340948484) (lf 8486484153190006341676) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 109412288176133265261609002) (lf 7453160220494521352200) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 79174032212100) (lf 85771235426332) (lf 972888582535184458) (lf 79174032212100)) (node (lf 26940786647049) (lf 1008926169741606936) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 8043699250522946633782) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 7969930263337716285448) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715081) (lf 123154631229492) (lf 10805715081) (lf 10805715081)) (node (lf 3288719401) (lf 8265123215508996046876) (lf 3288719401) (lf 3288719401)) (node (lf 14497235140) (lf 1035933474525855808) (lf 14497235140) (lf 14497235140)) (node (lf 3162383) (lf 828747003763834900) (lf 3162383) (lf 3162383))) (node (node (lf 10671579283) (lf 125353386082390) (lf 10671579283) (lf 10671579283)) (node (lf 1581245) (lf 112158642372648) (lf 1581245) (lf 1581245)) (node (lf 141302345490593) (lf 1117012562812010586) (lf 141302345490593) (lf 141302345490593)) (node (lf 3408193) (lf 8781505945485701529622) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335431) (lf 3416479) (lf 909828290939273254) (lf 1335431)) (node (lf 11208532131) (lf 123151745089560) (lf 11208532131) (lf 11208532131)) (node (lf 15369609413) (lf 100061329932340) (lf 15369609413) (lf 15369609413)) (node (lf 15906480301) (lf 828750301493461000) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293082253) (lf 1035913683047514123) (lf 999917877820325958) (lf 95118293082253)) (node (lf 24741897609229) (lf 126452293746712) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027697860) (lf 8486484158687564480566) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141303956054201) (lf 8781316788803793485836) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161207443) (lf 100064618528822) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 94561490010152) (lf 1466419) (lf 1466419)) (node (lf 1549304248956297240) (lf 981896877409255500) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3162395) (lf 7453250299084138692628) (lf 3162395) (lf 3162395))) (node (node (lf 10478164980977407000588) (lf 1035947770123173978) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691372703) (lf 1117015860944044072) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504023779) (lf 1117019159479009382) (lf 15504023779) (lf 15504023779)) (node (lf 3162443) (lf 828753601236353050) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 9060024344) (lf 8781623047872106397734) (lf 4630618117)) (node (lf 55528894341157) (lf 125351036878872) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277897) (lf 1035940071326974004) (lf 13356277897) (lf 13356277897)) (node (lf 7449976913) (lf 7453232278088559411208) (lf 7449976913) (lf 7449976913))) (node (node (lf 647199) (lf 112155286634507) (lf 647199) (lf 647199)) (node (lf 130304007577765) (lf 8264916049926136627228) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 1116992771199942710) (lf 13893198023) (lf 13893198023)) (node (lf 17181802684) (lf 7453205258689818394636) (lf 17181802684) (lf 17181802684))) (node (node (lf 47830433718291) (lf 105562176667712) (lf 47830433718291) (lf 47830433718291)) (node (lf 11437512784544503578646) (lf 119852807651368) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489244874) (lf 119853881704534) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227941) (lf 6493974572352735019030) (lf 3227941) (lf 3227941))) (node (node (lf 2214846487) (lf 1035951066443415563) (lf 2214846487) (lf 2214846487)) (node (lf 106115691323553) (lf 1026915279751774252) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913024039) (lf 972867687720615972) (lf 6913024039) (lf 6913024039)) (node (lf 3178841) (lf 7453250305681208459296) (lf 3178841) (lf 3178841)))) (node (node (node (lf 73735) (lf 123151744958475) (lf 999907980739133488) (lf 73735)) (node (lf 88858040197222780681601030) (lf 1116998268757737496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979607107) (lf 123152416636980) (lf 58829979607107) (lf 58829979607107)) (node (lf 811091) (lf 882806691161735176) (lf 811091) (lf 811091))) (node (node (lf 7600842271574581133446) (lf 9329164328) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 9150404801462079504412) (lf 3154468903) (lf 3154468903)) (node (lf 15101206673) (lf 105561572687936) (lf 15101206673) (lf 15101206673)) (node (lf 3350935) (lf 122058139861004) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346057) (lf 981896878281670732) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653868811560468630) (lf 100064014286888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269275294) (lf 8456585302) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244337) (lf 828759098526138390) (lf 3244337) (lf 3244337))) (node (node (lf 53328528793625) (lf 126453166194790) (lf 53328528793625) (lf 53328528793625)) (node (lf 1597507) (lf 864785694911365164) (lf 1597507) (lf 1597507)) (node (lf 1108016365720617126) (lf 6051198663690790535176) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539297) (lf 999917875270189088) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548875) (lf 3506547) (lf 828755801064947750) (lf 548875)) (node (lf 1008894837821505680) (lf 1026906483658555416) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13758931139) (lf 8412724198492798189612) (lf 13758931139) (lf 13758931139)) (node (lf 893035) (lf 8781325793804024987656) (lf 893035) (lf 893035))) (node (node (lf 352267) (lf 819740903148535836) (lf 122060287705176) (lf 352267)) (node (lf 1400875) (lf 1117012562409111576) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 918834386655871030) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523800663) (lf 1071978766232567816) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027071633) (lf 126450682724363) (lf 14027071633) (lf 14027071633)) (node (lf 4362477613) (lf 8412724189696705167388) (lf 4362477613) (lf 4362477613)) (node (lf 14497120404) (lf 1116998269160849472) (lf 14497120404) (lf 14497120404)) (node (lf 3293455) (lf 6125039689778361270292) (lf 3293455) (lf 3293455))) (node (node (lf 1286173) (lf 7114244107) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 126450683002920) (lf 12953559197) (lf 12953559197)) (node (lf 141302345375905) (lf 1026943868799320160) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522881) (lf 7969930271034297679894) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597579) (lf 3539325) (lf 1071957877524906022) (lf 1597579)) (node (lf 11476983971) (lf 136347495235608) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 100062672109620) (lf 1630279) (lf 1630279)) (node (lf 8523735147) (lf 6125057697579801018376) (lf 8523735147) (lf 8523735147))) (node (node (lf 112710479093893) (lf 1116978477548142603) (lf 1071978770661752906) (lf 112710479093893)) (node (lf 11068262641749675245580) (lf 774704900767809564) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1062963875027648652) (lf 8412724203990356328502) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136905708208312) (lf 5903651734897633214476) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1220629) (lf 1008906378532012043) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 94563771711528) (lf 12282388643) (lf 12282388643)) (node (lf 16711950553) (lf 1008918475173527628) (lf 16711950553) (lf 16711950553)) (node (lf 3375389) (lf 999907978860085268) (lf 3375389) (lf 3375389))) (node (node (lf 86322065875085) (lf 119853881704459) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 1117018059967332392) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 747672312786239496) (lf 15504007331) (lf 15504007331)) (node (lf 3375437) (lf 936849887898239002) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9463472261) (lf 9060122648) (lf 7453367404769078444074) (lf 9463472261)) (node (lf 125905692565667) (lf 981884780365135896) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564335813) (lf 119852807929908) (lf 14564335813) (lf 14564335813)) (node (lf 893009) (lf 8781397851398063046664) (lf 893009) (lf 893009))) (node (node (lf 1302673) (lf 123154362794024) (lf 1302673) (lf 1302673)) (node (lf 130303739076749) (lf 864776894657495068) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 8043699256020504772672) (lf 16040714439) (lf 16040714439)) (node (lf 1720444884832075838) (lf 7453223273088327909388) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 84023517438318590189256710) (lf 1026926274868150283) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107957911) (lf 7113965608) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321755) (lf 1035951066443415638) (lf 6510321755) (lf 6510321755)) (node (lf 3260711) (lf 999887088273063958) (lf 3260711) (lf 3260711))) (node (node (lf 4228112407) (lf 123154631311456) (lf 4228112407) (lf 4228112407)) (node (lf 106115557171361) (lf 819749695953223724) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029808136231) (lf 130856782831726) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359067) (lf 999895885037305888) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122439) (lf 126452897726488) (lf 999917876343930928) (lf 1122439)) (node (lf 127005875364007) (lf 1008918473160097816) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416455883) (lf 125351439925300) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023651) (lf 972878683709308936) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 1035922479140667403) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 8412580074508629049372) (lf 7449600047) (lf 7449600047)) (node (lf 5839151171) (lf 981890278997311552) (lf 5839151171) (lf 5839151171)) (node (lf 3383707) (lf 8781559983183671934988) (lf 3383707) (lf 3383707))) (node (node (lf 48930482233353) (lf 1026932871938015243) (lf 48930482233353) (lf 48930482233353)) (node (lf 136352328261814) (lf 1008911876090232872) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555735073) (lf 1008926170412744794) (lf 53332555735073) (lf 53332555735073)) (node (lf 3375413) (lf 8781442895090918227990) (lf 3375413) (lf 3375413))) (node (node (lf 53330676293661) (lf 126452897923174) (lf 53330676293661) (lf 53330676293661)) (node (lf 6644392003) (lf 918828889097732140) (lf 6644392003) (lf 6644392003)) (node (lf 6913040425) (lf 7305577260705321746440) (lf 6913040425) (lf 6913040425)) (node (lf 3506533) (lf 7305658340891777351716) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 7010555472807673069606) (lf 77978150488493595035746308)) (node (lf 1008911880453062800) (lf 85770362912792) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125907840311491) (lf 1008900882987483180) (lf 125907840311491) (lf 125907840311491)) (node (lf 893029) (lf 7010456377123196321800) (lf 893029) (lf 893029))) (node (node (lf 1400971) (lf 85767678558219) (lf 8781541996272953114686) (lf 1400971)) (node (lf 10994736873683535806474) (lf 123152416636952) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912724082885) (lf 1008906378532274230) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986667575) (lf 6051198665889813790732) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 136347495333895) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 1008892086894460956) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 112157300277324) (lf 1777753) (lf 1777753)) (node (lf 3277077) (lf 7969714097152671875092) (lf 3277077) (lf 3277077))) (node (node (lf 51129237069837) (lf 9060728918) (lf 51129237069837) (lf 51129237069837)) (node (lf 69823350956079) (lf 1026940568519524392) (lf 69823350956079) (lf 69823350956079)) (node (lf 1153045214564843680) (lf 1117015860944126048) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3227973) (lf 8781623039076013375510) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7674737338654227218470) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 981879282806915096) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 1008911876090232884) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826438324327) (lf 7674584199774221926408) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7526974222789667537028) (lf 94567328481320) (lf 1071978771601277016) (lf 7526974222789667537028)) (node (lf 11068532859376786243596) (lf 918820090991149084) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449747535) (lf 1008906380545622070) (lf 7449747535) (lf 7449747535)) (node (lf 1007707) (lf 828747003226963980) (lf 1007707) (lf 1007707))) (node (node (lf 29138736029701) (lf 100064618692662) (lf 29138736029701) (lf 29138736029701)) (node (lf 1387172460461703204) (lf 1035922479140667432) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12765696388745191374922) (lf 1026932873683042380) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3490077) (lf 6125012669280108625942) (lf 3490077) (lf 3490077))) (node (node (lf 103914386137229) (lf 1117012563684425818) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441187619047604256) (lf 126452293746728) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 130307497681061) (lf 693636813839089686) (lf 130307497681061) (lf 130307497681061)) (node (lf 3211601) (lf 999917874867535898) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000375941) (lf 105557411430411) (lf 999913477894701098) (lf 10000375941)) (node (lf 1026915284114751620) (lf 1116992771199516696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118761216065732) (lf 136347495612468) (lf 118761216065732) (lf 118761216065732)) (node (lf 958563) (lf 999892584891760648) (lf 958563) (lf 958563))) (node (node (lf 1433739) (lf 126452897726504) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488486540) (lf 1026906483658752028) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223437) (lf 918839884214009920) (lf 6510223437) (lf 6510223437)) (node (lf 17248821441) (lf 999890386136907788) (lf 17248821441) (lf 17248821441))) (node (node (lf 100065692762246) (lf 105560230330379) (lf 100065692762246) (lf 100065692762246)) (node (lf 135802102669479) (lf 918834384642424872) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321693) (lf 1035953265466703958) (lf 6510321693) (lf 6510321693)) (node (lf 3309867) (lf 7674584207470803320854) (lf 3309867) (lf 3309867))) (node (node (lf 14966595743) (lf 1035953265466703883) (lf 14966595743) (lf 14966595743)) (node (lf 141300197695649) (lf 9150404810258172526636) (lf 141300197695649) (lf 141300197695649)) (node (lf 135805726941383) (lf 5903588682303826657288) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490139) (lf 909828290536620064) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122313) (lf 9329000472) (lf 936853188446388286) (lf 1122313)) (node (lf 1035927981531652230) (lf 1117004865827602456) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 927853687049044106) (lf 1117019159478976564) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859763) (lf 8781505937789120135176) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 1116987274916986924) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 864776898818342940) (lf 16040468655) (lf 16040468655)) (node (lf 1728707) (lf 8486511185782886891584) (lf 1728707) (lf 1728707)) (node (lf 3260681) (lf 6124994653782087483412) (lf 3260681) (lf 3260681))) (node (node (lf 85232590831888008332066826) (lf 112157300195339) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819259547) (lf 105561572507688) (lf 12819259547) (lf 12819259547)) (node (lf 1585320401323032608) (lf 1026940568922259546) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3506485) (lf 909828289865531414) (lf 3506485) (lf 3506485))) (node (node (lf 87045020344130017658339344) (lf 136348502524010) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235326147) (lf 1008900880974135340) (lf 15235326147) (lf 15235326147)) (node (lf 991333) (lf 5903633718300100444168) (lf 991333) (lf 991333)) (node (lf 3441003) (lf 828759099465662500) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 999895885439959078) (lf 1335429)) (node (lf 2886000675) (lf 105557411561496) (lf 2886000675) (lf 2886000675)) (node (lf 13758931077) (lf 9150620983040286703660) (lf 13758931077) (lf 13758931077)) (node (lf 7315693613) (lf 999883788798607368) (lf 7315693613) (lf 7315693613))) (node (node (lf 42334217805837) (lf 1008892084880637963) (lf 999913479639531588) (lf 42334217805837)) (node (lf 783720904639398026) (lf 125351439925272) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886871693) (lf 1116992771199778870) (lf 130305886871693) (lf 130305886871693)) (node (lf 136356019617974) (lf 828743704692031500) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 12013707411) (lf 9060728884) (lf 12013707411) (lf 12013707411)) (node (lf 97318457409680) (lf 9150620974244193681436) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769369) (lf 8412697194487219961932) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277079) (lf 6493992585651732906004) (lf 3277079) (lf 3277079))) (node (node (lf 51129237020685) (lf 1008926172627337306) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953575607) (lf 119855223881768) (lf 12953575607) (lf 12953575607)) (node (lf 7181475939) (lf 1035953267077333092) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 6272613645666841002010) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483101701) (lf 85771235328007) (lf 8781559997477323096102) (lf 2483101701)) (node (lf 55528894275619) (lf 94566456066072) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503843527) (lf 105561572507700) (lf 15503843527) (lf 15503843527)) (node (lf 16040706222) (lf 6494001586253917896712) (lf 16040706222) (lf 16040706222))) (node (node (lf 139275) (lf 100064618266664) (lf 139275) (lf 139275)) (node (lf 95119232770189) (lf 1035913683047612444) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 1026920779055136822) (lf 14027448523) (lf 14027448523)) (node (lf 1711434936395595868) (lf 6051252709085342334988) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10537312403) (lf 1116992772475125814) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 100059182432296) (lf 1499191) (lf 1499191)) (node (lf 12765696388194831515674) (lf 112158642618444) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244321) (lf 7010456384819777716246) (lf 3244321) (lf 3244321))) (node (node (lf 846763051944411276) (lf 1026943869403299936) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691421857) (lf 819749693805723692) (lf 106115691421857) (lf 106115691421857)) (node (lf 125909249589412) (lf 765696607303057434) (lf 125909249589412) (lf 125909249589412)) (node (lf 3408215) (lf 6494001599448057430048) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221666949) (lf 9328836632) (lf 122058140155952) (lf 13221666949)) (node (lf 1368103) (lf 1008911876090232856) (lf 1368103) (lf 1368103)) (node (lf 118761216065672) (lf 119853881704500) (lf 118761216065672) (lf 118761216065672)) (node (lf 974931) (lf 7674638242969750470664) (lf 974931) (lf 974931))) (node (node (lf 1695879) (lf 136348502523944) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 7527091322972686172188) (lf 3288719403) (lf 3288719403)) (node (lf 15101206735) (lf 1008911876090413120) (lf 15101206735) (lf 15101206735)) (node (lf 3260675) (lf 7453277316283856453644) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 105562176995392) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 1026920777309929512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269373646) (lf 126450951569494) (lf 123160269373646) (lf 123160269373646)) (node (lf 3457325) (lf 828753600967917590) (lf 3457325) (lf 3457325))) (node (node (lf 12819095703) (lf 1117018061242564708) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933595545760) (lf 8265006130714777223212) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1108016365720846534) (lf 7969624018563054534664) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408225) (lf 999907979665391648) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9739988966106397196292) (lf 9060728856) (lf 936856486981271620) (lf 9739988966106397196292)) (node (lf 2751782949) (lf 125351037157400) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 8043645207327418089526) (lf 1679437) (lf 1679437)) (node (lf 958565) (lf 999907978054778888) (lf 958565) (lf 958565))) (node (node (lf 9731940489) (lf 112159514787892) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 918820093004709916) (lf 12819226791) (lf 12819226791)) (node (lf 14564352197) (lf 8486529200181396406336) (lf 14564352197) (lf 14564352197)) (node (lf 3195149) (lf 5903651739295679725588) (lf 3195149) (lf 3195149))) (node (node (lf 120407194837147) (lf 119855827861590) (lf 120407194837147) (lf 120407194837147)) (node (lf 104466222563482) (lf 1026932871938015272) (lf 104466222563482) (lf 104466222563482)) (node (lf 141302345490649) (lf 9150621008329054142554) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522871) (lf 1071957876451164182) (lf 3522871) (lf 3522871))) (node (node (lf 87046201075363972785569808) (lf 136348502573176) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 14161633475) (lf 1116987273641639980) (lf 14161633475) (lf 14161633475)) (node (lf 61030076801099) (lf 6493929528659879837704) (lf 61030076801099) (lf 61030076801099)) (node (lf 3285391) (lf 7674638258362913259556) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p36087 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45f2916c053223d48ae17e86428a6714d429990dc8e1b13342f440c98e1a03228bfc04f00de45fa914c05321f1489e27690e2a44b04448cdc4c301cd459e8cd80a482a7054c00e91668e2f1ffc38b5223876207da910c79d0de1487e3c8878f077545be173916ea43b1e7c3d4c8210f51486e04b82f101cd11e604c8478a433040c90b447d813211f290bc07305e6039a8bec30122f9485606980e5063d484e2689211860218fa907c4c30ad100461a18010a41b00ec052520b81a60c8a904c4b300ce0fb421b520780ce10da902c4cb0c7d480e17e863e8e231c440645201819e47fe070831ea3fb1bd43dc51d382c6474a383c7070191202e413880b0cd947ee07180e10c7d47e637a8766a327058c079828105c200428bec5db0c851c86033804100fd004603387210fb61d441338011000e45f2390c0670df21c848c951f78e3a1caa8c1c0170192460c36e47578fb61d5a8fac11b23e5055e0388156a3e701c40f08154a3cf073404691e6a3db01c408d91ec8f2f20443cb51f184520b5a8b8c11b22e147be03891ed83a605523d2c7830f4947ae4088797081947a60d89116a3cf0e6c0ba87810fb61cb28cdd19b0191479602c82bf23c708a412947098e1203228c2c0c9230a05d28f0d1c50775477e8d381f6a3bb0d441f0517b844e45ea8d4c05d2351476e37a8700a3b3153c2768538a3a303848e84291811e0a428ebc30b0775475621085baa3a7019c07981c703ee053438e873ea3a3033c19151cf80de01448b3511d80de014488e51cd820647028e5c10d064547263dd87830e09471e1798322a343024c08182c52341471640b8788a3871f6c37051c1858a0c7a8dfc6bf102a209c41251bd884e17028ddc0cf01b6021a8dcc0710236055a892d1250ae946de41a87d1904e1f428dac3110765205e40c88168e1f1c3c06451b38f861f9441d46cd8d1e1b328c5c101231546c6262863e906320cc418915ea35f131407351ad89a215928ccc0ff233146ae181863ea353089c129516b819e03548b5517180e2077c8b84753903e1d4a3a6c8110e99469e39f86f590221bd20acc07102b11bfe41086fea1bb19b435f90dd1011469637786cca34719f4377915ea343016405a519f84160f928cec1c503260324051919b8e0e207c37e51998126013c05a46e78f4a032437387108e171c2c0645197819210dc38587a190221e828cac1b104191dae08c876aa32701f4002814ca323028418a86ff0ecb20843b2408780a2021a8c7c099097e039a3b5c76b01911c76408871ca31b18bc518476b8e1a44240a646e38dc61daa8c5c093036245aa38dc81f0e354626034803f01e6058c03e916d819245b4378517b85fe01cc1a8827096732ce459e8637166d1d268bd8748a30f207c3a4472990421ca23cec81f0f394616394918390421c228c0c73b03f145fe07f80868e9f046c0a9471f8e3e1ffc3a7517d829a01f438d917b903e1bc28bcc73d22ef208438951038132440a8bac6e30ea145ce41a87f5904e1fd28b8c35302a509763a880c90dc61c3a12ac255003e09728b7c21f04cd1d8e18a80c90ec645b640f8706a2d7015c05a480580e60bfc11382708dd71bac4025169804200d412946cb8d961bbe41886ef1047208c35f5167820e021a3bfc4210a0d1bb6376877e846708c4119867aa2cb14b435451638aae07b42ba5161815212ba8afc6850ee51dc64138770a2bb13d48adc41b0a0d45663c483b2a2af13d428451478d7e15dc8a38824a2ab1a6c36a83690d59454e1168036a2a31a44366514f8f0a45360f983b48ef720cc3bd514b8a9e0c44874514981ca159a8a3c8270fbd1dce35986cc8dd31dcc1da86e90f11451641888330edd450e19c91058d7e44143b946a38cfa1a8a8a0c14b068d2036406866c8f9f1f3c419872ea27f20cc3e7513d8416166289dc6e90efa0d1a3dec8330f7944e61bf838106660a7a89bc733226b20643b95133815208240de5131846e0bf414f512f8d2e146c896c14b0a2944ae17c829ea253188c21384a6a24f14ac36986a8a24b205c40c87e0845708ac1148382a2470dfc1c1809704520bec14f5121899a43f288fc06f223b0424043511b823e050a878c3f921e1446604c84c707f211f288bc11b0285445636986b0a227050c0188258a2230e241c1510f819e034c2b0510d871a1b1a885c009000a000425a8511086a053c3d191098ffe1c7a883c0d901be00da882c819105108b6115822d0cf5440e264847ca20301d43548699088143fe26880e69e5f3ccc77e85111e5d43f60eb8560a1f71a6435750f9820e085e03780868423085c0678210a1ef14bc35850f581c2084a879c2f70c8143c604c84c708e9163e2c786c6a1df160c36350eb8dae1b1a2b1c09907e643aa2afc56301c6157a876c1d70b0a130c2b250eb892e12fc23a50e98d7e0ecc41288270f0d439e1c886c6a1cb0e3c36350e38aa21adc232861321c314dc86fc6bf0f9e43764198822a1b71adc30984650c111fa641387e8a1b31adc2a8862105630ac486bc6bf0ebe201c41550d58c4e1b1a869c6b70aa2119429e50d18a9e14e2867c4df09ce039a866c813219720cc41850c98cfa1a2428e86a2a18f04ac0c650c58cfa1a2c35150c389ee13e401b50c1845e0be413c50bf8a9e42f635b84ed0a6d42ee30c8555091d42e6187861b0561) (ReplayFast.packedGroup 6 0x196c3515303870e1b1a980d11325e94bfe3d887d4a5fb08a414f52f58122022c97a52ef8122023c97752fb8c1a0244045808f0aaa25cc313862311de27944eb859f0c161ff43b092f9856a090c46c52f7a37e1a8a97ac4d709214bce046808b03de0692978d1d90fa6205c35152ef8b3e182a976c7b10e694bae049810101cd4ba600e8252a5cf1b1425352e580b602da971c05d04b14b8637f879ea5bf03dc07580f51dc1466e0eb810f23354b760cc80a0a5b703bc243804701494b660208437244201fa96bc04f016d4b56262863ca5a7189c25645438a86431a968c0d301a218fa967c2f5063d4a1e050928703f14b360788047091a029295dc10d25764652965c1d3078e0852964c111063d4b1e2988560a58b130c2b350ada15a12d485052c38066047c09084410ba317442eb867aa58313d42a652bba3160b2c95d52bf8882116a95ec52f06e50ff61fe83fb0cf50b268c581b105960b228c2c08f05d246123a4c5cd01061d24134458f80b6143a164c2c90b1e4aec10852b9a5724aee1ec83d10d8d4ae60da858f06460c9407280b309d1497e165925ea56f1fac3e98536a56b1d3413352b382220c8a958c07103be039a957c58504294ab640692ab8062050a954c3cd0d8d4a9e01d848d00fe4a968ed80a2a54707840ad52a1803a085a94fc3ad07164a5294ec2f7063548ce0389232a5370f1c17a91caa5330bac3855297896e1c1a94ac32d07054a4e17a8322a5230e8c073528f85ea078c912528d83c643fa945c57109b14a261f48434a50f1bfc39e528589a249ca941c4cd088143fe18190fea5031234051527f832a04ea93ec3370ee21e1c1d9471f8ae207e2135c71f04d549ee0a791090dbd0b3616782cd0d8d0f161e286c6a3031c1c8c052798b66093293bc22b04a549d60c78142a4e70c0c32051f7829e47dc0bb527187e21102937c02704a549b62ac9206a4d71b1c3118254a4d31bd404052678dca1dba932c053042d498e1f48436a4c31304220525f894a02e2906c78f0d7d0b5626780e685a30b5436282d08f87483439f466d8f8619b2389c71300fd49760ef8158a4b7041425180b8a48f1c04906c7150275481e35f83f78f1e0ed21fac3f707ea19ea8d2c3030759468e19b83450ef61dba8cec051042d464e41287e30ae54646170827b22cd462608d91bb02a9459e0778045055220ca8a8c48f22271ecc41250d18236055285dc2a110190d9602b81b1248d0d761ae867306c920ce0459190905f022c8b3482d8d664692415c0ed233920a60e39188904f03dc26c48218d66468a40fc05d222520660e39192902312d4903480f81164832406c05d04a5201e35991508103019c040407d80ce01f2041c067010501fe033807e810b019c04246098d6a1822305c6b50c15181e35a86068c0b1ad4302453f8d6e14fa29dc6b70a7514de35b85368b6b19fc2da4175811a05d2133c06b04cd029604580a4852f023c14b4293811e0a4a0bbc08d02ed10e60368438886f01b421b40a181160282235c09108d510d60368434887701b421d4179811a05e2135c06b04d509a6035826882a301a40a8414f80d2053a0a6c069029911a604884688147022c05147ff89ae42ea19dc68106750ce63408338867b1a0419e43378d020cda364c6b30d9114f635b853c8a731adc29c47f98d6e4342368c6b30da11b3e35986ce852b023c14a408780e2021a3f5c81910191f0640c87c08efb20643be47e590321faa3e4c827101d1d6e413875a8e63209c39847a790221f223a3c8110e8d1c5640887148e0f207c38346db903e1b6a3c8c81f0f4d1e3e3c8878e8ef31e443bc47618f221d8239cc7910e711f8e3f287e28faf1f943eb47c38fca1f0a3d9c7e50f651cde3f287368fe7201c3fc47b1900e1ec23f6c8070fd91b9641986e48f9b20cc3f947838f061f323ddc7830f751e6e3c1879a86571ffc19547cb8ffe1f2a3a0c7ff0e811b7641086dc8f2b20843ca46bf905e1afa412c82d0d7d203e41286be901320ac35f476d90521afa336c80f0cd91b96404866c86571db419540178dca005a370c6e1002d1b7e36f80168dbb1b7400b46db8db6005a8efc0f300ce477a8b7c06b22dd49460e29250a3b31adc8ec46cd8d661b328b2c69922c944c604b9130a257025c895525980ba446a23ac09908e902f604980bc8173024c05c427180e609c223bc09908ed11ee04c847a84f301cc13c427580e609d2139c07304e509de0398276853f025c14f415b80e2056a05bc093016d02d604980b48177024c05d415580e20552863c095218d063604a818ca18301cc86047138de62084389813aa4af188c363525582de07e2929c5a90805477e8ef807c8e9f01c43a75251811a045c0c88174a49f1dd43afc8070ebd4936252858ea48f040404980b7016a08349238627071a0b4a925c20f248a0832924c1d302b1491e0808093016e02d4107820d0c4e0b34875476585c603e41d8831482a701c40e981528eab1d943aa52458dae0e3486a524381a21902920c627094d48fe02b8142a47b075c2c0820e888301d4220523b83ae15a291cc5810fb7075c2b34781842a034c2b343e38fb61e021edc3e30d860f6a393c81f0e4d097612e826aa387022c07782a9008a02823a8c01723861d4291bc2d9246b040c191523383a6039a918c0cf245f034c2b4517d899e)) (q (ReplayFast.packedGroup 6 0x504e0ea9374a81b183ca0686670cbe5046302940fa2e61b22a06c60f266e501aa05c6c5037a06ec02b80b8a813169c2dd47ef8f661fba24ac621013e20243d884948b131b0425785890a0d501e2a78536a80b155488987fea80718b42d08604a8030e4431380b305ad4ffe2098425006d4ff61ca83b4a7f7016c05e53f9a01e409c300902ea7ef27b42f988e2a7eb18948eac5a723a94fce34c93f18daa1aaa9f7c12f06754fb689a8336a7d7108422e53e98f7a14529f3c099012a152a9f2c14b1ef94f8e0168270a7c34de42ba53df8bee26929eec4e10b313c1e30d87c89d3f3c5478381931d3d4f6e19c8779103a1a8a9ecc5590aa6259a9dcc093012e0b5c168862527714f5e2948506a7ab1fb43ba53d386524f4609a8338a79f0ca419c4f11812602540df4f05871e024c04a93ce9d2f3c340c98e969d87036406a8099012a159c2a54e9b812e3c1474d8193032a3c4274dcf050126025c74d81911d854f3e10581bca79b119429b53cb825e06fa748cef31d22064c77a51418d2e45029e4c9b7278f026404a92c0a78b119430553c3812602540de53c1803600b41294f9f89da434a03ec03b00f93c160498097012a3ad47cf81991e094efe3f98606a77b0b5c9ddc0d701960c8a9dcc01b005a09629dbd3090c0d4ed640486eb0ca525e6307861912f123ce307861b11e54ece30b860f13b544ee89d8836a763186441251db807601fc8ed880ea75f1fac41b53ad81ae032c18f4ec9832a3b229d5c2f9045e09ca9d4c05b01710ab634087710f920ab419e4237846a08dc33d53a78d860ccc9d2c67b046e0e0a9d1d0bf0a324e863e887df0ae94e7e04782df0e1d4e761138272a7374d3c1c880b6a733159c9cbc0cf09d14e5608884e8a727015c9c8c103057602e29c7c68d0da1126e24d86c6a71b04349c5c1d701cd4e26178831e906320c440953878b3e16d29c2c67d237f46fc8625383861e43a29c0c59d0b4232ea9bfd1b70a714df61b586aca6f700ec24280a282eb072c08c8174a6f31f8c4125377809604ea9bac09705f6039a9b9c2ff04e14dc625284e8a6df018401b536d843a0a9c148536b8b5a4da634e867a8eab0b7c18a875505214d9e25e85c9086d4d8e0ec812302b54d86303935987264d56147837ca66f1f5c41d87d50fe618bc30293358cba1b22987c377253d0c9608180b8863b0c94068831ca61b44d43c452fb873e3ed6196837c9b6702cc0e049f193d62d442fc8c7093d717f42fb8b4a938f271c1f249d7a1961b224e3d28f0b3125ce318902e92a718c4824490f8fc620ea46cc6d50d8d229e31786d090e3243c3fd8871121e1fec3fe8739011a022c46c88a712e6069c09787b312a521c64b9873701162364453808d034a36cc4e381ed10e126a61c986cc931b106c287497391b2229c98789eb0ab2155c2a98973138e26a4295915c921f27c4048808f26b1236648789c7261e27ac36988d913520234048898d09da14fc3ea87f326a924ce1c586c6921f024404689f111b226a42a7853b0faa1fcc89f89330d66243c3408fb513ae4be630b88229f6b4cd42108dc18a0e279633a85ba92a70244045850f267e101420d89d712e61874249493391b226a498789eb13e20234048851713ca254c1c786d51b66271c2a7853b0fa61f5c3e887c110761f7c2ba81e5131a21c427686cd225e0e4c499836907bd36ce987852b13d5279698789eb13ca14ac4e349e58a2e0234048854f0a761f443ef857503e621c246cd30f13d60e2c46c86c70da6271c36a895313ca0614353808d09ea15242a688710992159c0f981d71f41279698789eb0716236436386d3138e3ed498789eb0716236436386d3138e4d846e0808d011606146d989e49f6b15548ae897293cb27c43598091011e4c3499b48ef85f60eb246cc08b011e18344f289d70c4a4cd447787fd0ec223624f2c60d261e27ac4f8808d0122023c97c862713ca25cc999862f0ff61ecc9b192fb138e14ac27a8507030a10447da854926cb156c23b5363a61e27ac048808b25ea124c4e384050a5e4d5e27a8506a5f323bc33f860d13e24d84097930f13d61acc97c87610d7e4bec4e3852b09ea141c487840526ad4be6477860d25f14d8698789eb0a5a455a9afc52b22ad37064f886b3011a024404781af13ca183c999862f0ff61fcc3d992f512e63ed423786391b8220227dacfa91f6a0bf431d535d89a219029adc6250d8d4d6699989e4a6af187c045808f048e0ad43ae91350fca0cec33485b4a6ab0e2c99a86c6a5f3022c04792f8a6a71a0440453518ffa1d8485c534f820a02e29a6c3290ef20cda9a5c54f0ae94d2630892eea667183c999534789ea14329a2c08b011e4c4a99ac9f10122023c3069334a68702cc0c281bea68313d4213850c8c13185441187cd0c114cfe210850ea67b1b5c2c8434786520e541a3533b90121fcc30553398f9a1d6299bc8230f9a4cd64f293338c5e1822998c20b07bd4cbe1c9837ea65b1f343d7532b8fbe15ca994c1850a914c9e32486c8a64b1a14351532389ae186424853218282143298fc5ab0b5200da979c55725e54c7627a8546a637061498cc4f50a912366159830d11b14c5e35191c5a38a0ed298ac2090406039a989c30f05654c461c486c6a61f17f446c530d8c1e2792985c5290efd4c263f98808a60f0e4c1da53058d7e) (q (ReplayFast.packedGroup 6 0x82c2cb46098c1a231c3048091011e540c977933311f12786113827091f323e431289e0aa07183435a86812611182635a86810122023c30480910116023c86b82b30c9a20243d88490918f1a043068091011e231c31189770d6a4c24999897c9227435c15948c7918e1a0430689d90d6a4c24048808f26662782463d5031226189c2fc88c6aa071834047808b048e0ad43ae91350ec21a0419b86650d7d244e2fc88b492170cb41af48bb9176244c186890b11d1540634786c8a9ff141ca7ec6710d51244e48988bb121623a430680910116023c15987590f9a4ccc490490b8c4a17e448554fb85e609da898c37f070a0e2489854f9869a09d2a7bc22704e953d633b85e4a9e719e41b1522b820a02ea7d1c4cb24553b2630786190c2e34ca75dcebb1d923e8aa78c6930d121a3c6d454ef8d3a169c2ef50ff80de03fc87f54ed84360bb413352d781fe4b5aa75c22904ad53a62d78036a98b0fac2408468a90f0eb41c38382a25708bc8955195a90e0a04a624ac983a604048ca4ac5809a16cc2044aaf899215142b2463b8c762abc562824515912abe120824315ad18ee5578abd048e2ac231cc63901ca18eaa73c20f221a0832a72c4e908b1532e0cc94ca849b1c043a3824ca9c7037c06e863ea9c306b405b54df8a9211f2a6ec52b117d536e36490cd0d4553663a5826887ab0f541b95379a6f215eaa6bc54503190a461488757273d3aee0cc81911d75535645f8878a9a70a0446f54d18fc61e32a67c12f0a1d5336338867906cd158e8ab8562a9970aa405054c9861e0eea008c1cf0021531e0da86c6a98b09f47fd526f803249baa60c1992981530e047821f0db9530607680a2a4ff010c93f54bf8d5252f63388508a943010c07694a0a97716ec95dc6750a190d9695d918b05860d92a5cc34310314aa615480a487ab0f5495454b78c620e549c754b587160632a59c779067952c634486a2a95f05940e381fca95b0614196837ea957198419c54a9902a529e3b893ce8443088c11086e4a94b1e8c3d091090e1600340a754a38b4e16f2415c08d1055004617680108bcf1dc419e45e38bce19bc2f14fd3838e3e727b9cf7302c63f4aa50c199248d527e34286c8a93b189c05984ae9c230fb42344dd7902a37563b883369ba337546f28dd10326378a6eacdd51bae06547084dd5833206446ea547581b6033410a9474a48f491c051545587165152a4dc40929331e54379547580e201bca3a52e1a5c2028aa4bc61727c122fe29688bea92b01e48c154938d360da49f85491a6b60962a47c14b1f29523636a86a8917f22fc269807500de117a93ec32924f9522e18883baa91314447a852d987d24b62a43cfef050e4062a42d267066d520e13d827d1cc151fe1f48406a8fb0fa4a40547b87260d9aa33cf591c72058c7dd492d850205b478f48cb9bfe05846f548bfa8f651f4296807300e2232c4c1892d1f2a4114a338369050a22faa33c52d125a01c47ca90b11196260c06d80cd042a3f9c0b18073208a03744238281256641ba496c52d119601c4a338f91125a51faa40c6f30f2a101aa3fc98300e201cc7b180dd01b6033410a8f4f02de211c14092b31ed924b6039807128ce3d8c29688cb28fa1b541b4892d28df1a64354492da8a2146c49689c504ca233aa28c84728a22142a33c52d1196260ca3e807500e614440b3903928ce1b541b4884710a209948b2886ea8cf01d44658511214a14b44c18167108e01cc03a903901ba0a049599066930701d4038806f1d1a38342888e7e919714b4a3e806f130651fc4658e8d28ce251c42e80db019a01bc0f982151c59519e038806f1c1a0da442e892702ca51bc1e18e2c919714b4a3e947f00ea037c06e807329020da4465892704ca519c4c554819306251ca40885d01b6033403881f3042a3d3aa40c52d128e260c06d80cd042a21740f981671fcd51fe038807300de41147268f6302ce2172a3ec52d28f601c403a8073211e42348418f7d205a1444a3e86990d36262c4938265119551f68478075210601c47be851101ba1ab436a89472566232c188905ea8f7037c06d8566a8f339bc0b28e00a8eb3c54a3a8ded00e201bca3bc15d1c0151d60388f1500de389a78acf1502c605a477c4f159e2a057c7a4547382c63f72a38c07100de3834716815d1be551be038806f1c1a0d0c73a546da8d640e42e49048a8d717342e590aaa8d3275c3ee54678d3218fc2f3546580ea420aa31c32d06c5518631886c8a8bf0e54403945d8766516e3c7883ca8b30e4ca2bc32d06cd36ce1c88db2a8ab06140dd54538ee20ce2a20d441225d5146132886e9c630a0c718544f9c460a0c7124fbf850a0a347df544d870e0f8245fc8471196052c45f544b850209f47fb54498c4a170aa23c5a70bc951161409058a88700640138258a8831ef43ee543f803e09c2a1ec6750cf208e2a1dc32d28730e241bf543783b20552a1acb030a322c3a934c4d924d21ee2a19c4b3090211a420387970f5550c607180d3042950be15e831ea487034c921542d87e611d2a15c117032a05daa14c23304e1509e49980b482a3072c08c8150a84b100433d54238a8a43c2a10c50508bd507e40487f30c0950763f987d4a83705541b35419870e0dfa97dc38725f51f3e3e781a4a21b1b5c886526188ba498423054178d361aa2a0ac52d22b5) (ReplayFast.packedGroup 6 0x69ab1fcc1704822ea2a9dd5bd0eda1984a9d45e78cde1a0c8de86a30476179ab1ec24117414f569ea9386abeb1844afa5639904a027c39b87b32c7158ee04f96398926069c6dfc4051b7d58de19683a906f958c628b9630ac6b58d45808555162958d62ac85571a5958ce6cd95cd1b2558be1ca90c51026432c4034afdac5e15542ab8afcac6304bc8ab562f9a521564587562d9b1e155469b4ad195a2310c2ac8ad495a315542ab8ad0ac5713d4b14c06100ba1432b13c7d3106e53e4b12d15f265f05cc99756238d024d32b10c6372b9a45cc9c7561f865a1a6c33d561da26a574aaa6d54d053d586e33985e4ac3318148b9949eac2f0cb41c25615872a49f2b01d5cd22e6580ab09c6b725ed584630f87c8ac1f091493e4b2b848e0914595560d8ce609c42f4554d8b565532b05c2710bc9582630a8824ac0f05cc1478382ac0b20ecb01c6370d1a1b22b00c32726b157fe0728035053d57f6647945f19ad57ee5ec8c01029628faafcc173070157de08080b4abeb18545f055f3865a4bec1cf869b06d244ac1af55f1848a2cf2af7c3290d2a1b92ad1c7710fea568c19c55ed8cd21812af5c2b7033a0eea9ead3d5067957a635986852b79579ea2e9578abcb19dc89155e3865a1a741b151d78f1e475aaf0c3931059577e1238dd79bae4312aeed12b1215576e0f781eb14891fbe24987ef0b69576634286b32b7a575e28b8456abab091cae9c329066d541e1c59506a84b0ffca1255d1848e1acca59d4b30d7d573e1c388d897db18445f655cd8b4218dc302534da69a1afaae5c387065a0e7c1bf55c9ab92187c30e8beeab9330643108d3297db18543098becab8f016405b55c583de481aae1c395240d55ae1ca956a9e37184c3088d349e1708ec19b4ea79e163c6c0c98ea6ab8313f40c58548ab7f12fc23b55bd8d024bdaaddc32d26d555b6ab68c7aab730fe42638476ab6f115c02a845eab6b03941d643f787ee20f2ad9c32909da4372ad8c32d07560df26ebc3291bad507e35a859f0c22507aad7c497097e141c27b84f508f956b6069847cab5707bc0f58a92ab531a246b355a79ade14646a355a58bce1a8aad1c6690c15568604c90c30a0e14241f9959f827e00daacec09907e6141401b8181037d566e347882ca7474e8c58c5599921e15caacbc47d097e12baa98d53115dd565607183ac942707bc50953a39a024e8c6ac559388524c82ac8c38d11b1563e08e8142ab1b19f433f8c70ab17106c0a1850cab131a24a8e54d1a9a20eea995c7d12655561e0978338ab0b17e45b6558386520ceaac0c4e301cd55d60149574aaff1b4c36351e1a3c21a8aabec5fb177555ee3358336aacf559c63455798d220e54368557782fa06f2abac0df08f955ce200847caa1b543432b86590c1655c6a0e853caa1b208c99d913f2a1955063f983932a8155be20e940883b30764091818caadb0e54617556b8dd24f3aab4c5f71aed559e630940d18f955969e78cc6aac7169caaf54618d1a5182ab0d49304e2178aaafc6990bbd55763fb955ba26a0cf2aacc76f066d555e10b84588bcf179c40a5555a1965452aa9d13f0fb94e8e0f793a2aaa3008412c520da41a0edaaa7c0e1042920c641886a2aa9b08a42e0554b8c1e2092aa4c41f095d52a6a5490c4aa8f31ec3668c54aa8b4ccc31795438fe6550641c86d0a38b4714862553f84a21702a9ec6b32a6554ee89a8338aa7318c49c7553784760cf299dc6b5267554d630b86bea613500c35a9308aa674ccc984c60f261154c60f68a60aa5f19fca93552d83de068a503c1f3140d54ae1c983e0aa4f1ad43089526aa5319ac19c55278b3e4ceaa92c6b32a471a1497b55218c2e3682a8fc6b30d6a31eaa8ec51925ed546e30b860f18dd49a607b9268892b156424a528781da4a1a3a4c2850e9146160e69184906703bc41954cb81f2532aa19c3eb286549560799254a733130c9cc52c3899e4b0a898c677226143fe04990fea5970434965527f822e49fa954c0452551530e03594c2a81b18bca065371820a4dc299bc60f266d4a060789280a5bb010c96e551989da14faa7cc54f0a754bd630c92f4a6870e2c9a152a781e24a9a118c23129f1531625994c4955f0774557551783ba535aa60c04329814e1e3089386a86f048ca1b54038c1e500aa8ac395100d46960f191a4a73704149cd525f820a497a407c0eb101d43de36990f68a8707742a1550f8a9e15544b25345a68a543c05c551388f211dc27a951187e61432a87c01f00420a7c0728476aa1b199c29e5507830a152433c8382aa0b1b04977534581a2034c14f803508ed44de26882fd01cd23c689b83388c1322eca838608918f135c2b946098c12023404888f1118e1a04360860d01164bd424889cd09a614a42cc89fd03ca082c35988ab0d7e1ce40d24dbf825e1432478c8f12a1a182445595050c12231c34086c10c1a0234048808b0d7e202439c87b1034a4bcc24881e5139a134c6dac5290b3123c630488c70d0218340468091011623c46da880910461ec489f92f5092614ec4e684052a1e26ba6dac08d0116023c35b89af030a36fc1618db491e3543430486810c1a23c49a287612a0a1afaa87c52926ad54363048956aa171acc35b89baaa1302444c790bf135d541e3d886090d02183440495058d6627f2a81c24705694bbe294859091f3)))) (q (q (ReplayFast.packedGroup 6 0x11b4ac544b18aae56a2236d62b0b850276231846d013a12c423c847b097e00d4010825b183254ecb4895d9181235dcab48d22abb33064340961309da35645fe95691a2d54ee34095d91add12c620d846d013a12c4a9d850d2bd250546c1565583da4f82af4c12f1832118ca0a854f0d6e1a046108da1048e1db44119135227e595419d553b9832118c27584f708fa0394069953b1b0630246bb8d47048e57a41908cef061e095480155e9abe632a45468329225e0cdcad3c7710f7d54ee27586810a9e584a9d1c7d30f8244ba258c46d1b2e5054609846d013a362c1238d9709ee13e423e8d5101ca034c07184bf099612c4af98cb302b62a5c82bc14b04aa3d6a258cc1319f20c8418790730c9241b204ec09d084e0fcc23d409da232118ca9d93a308f211ec07284b1097e132c01a96910d0202746c18d851abe558cad3409d853e1a0404e8d5f8c32186c5f7409d8d6e208c865913f217e0274ab18d5f28c2359a04ec6b7104a1ecc411913f184227d469e8dab09ae501ca7c849120ae197c279809d013e461441653a3aa764e8c31186812bd230246c294090c36569e35995a71af957a69d195e90a1a141c097968f0c365a0ab47c52d18415a0e35b8681104644fc3b6913508c654a4a0356278f821f4aaf4c62313c94e8e31193a32d1d54ee34084631ade304c30d953b2bb334ac2a88d512baf13b4870c6b721c154ee609861b1ade188ca9d8b130aa650246c886b71b32569e3e4883528c154ee31193a3871654ea236d5d908d9142e0b995ca88db142c23693a2aad3091c26b900a9833186c30b8c18aa5b1a143458cc8a74757a49d195a72b514e8e9d195e9070e4464340846309d619e427b847d097e55a4b09952d2c4e205caeb56138d6e20943eb9406abd3153cab453a3a74657661f9841b08f54e8e9d18ec908f65a441ff95a98a1a141c09785170bcd4e8e9d1850d0a0e04bc28b95690a9e179cad3c5f70c3630629d1d1190d02118c27b847d01a612fc9d1860d2b4e5764af495a92c25576628c95d91acd584eb099568ab4f153cb478d852b4e5a0a9d1c4af2d2a02bc2fb93a2ad2b1a84b4a56998d1256f2b4bc30f284f091c93e446d8a1611b4a138623084e0e1ca9dd53b0b7659a6213850d0c4655d433b85ab08020bec23e811d01c612fcb34818caa77188c21389e488db142c236942788f65a449d3c3ff08020fcc32dc50d0a0e04bc28b85bb0c1a179ea9d865b0cca4f6a236c623084e5a6c2138623097e12bc23680d32aea0264b4b850d0a0e04bc02b85170bce509c05a813f035e4e9c01b5697884e188c25f84af01a61a8433a96970b81142e28596478bee362a285cc130c3635bc35b86812d32591c23c847b1a56039401a83ff07e6154414f876d25f644d465983290d160ce497b812f0a2e142ab23c6232c8e11f401a80210802094c8de56478c463664342842701ca034c25f954d095e5a7c33a850d2c8e5a8602b80b4ad3f109cb4ec6230b755a66609861b1ade1adcb4c847b1a560ffc1f9855129555a66b4c84270c4612fcb4dc47d080216eab4cc4270c46304c30d8d6f0d6e1a84257969908fa0ffc20094ab0b82154cb4b916116255a6621386230d42304c30d86b701ca034caa69697237a19d42d394ab1b22154c343964716255a5e02c96958db2509ab49c7d70c3a2092b48c5550a9e348a9d1d68f274635dab47c5570a9e2c2ab41c68509ee11f407184f90cf219c42a78cef1a8e58bc3518ca910265a0c4d4d0cb13515a363668d46ac6334fc2ac9630ad1707b40d156318cc634faa96cc230c3e368a3f7c5570d021fbc35988250e6e5a34a9696312d155a36b46813514c95a362ab81a303da2992b45c5570d021acc0f793e08fdf155c3408d0d1846368c12387ef2d1654b23f7c1351555198e3408c231b46027c123968d025e143420284930fde1ec43318808ad1b1a040d3968b8e661ce489a86bf0cca0ceab2fc6810e661ce489a86bf0cca0ce2b1ccd991a562c4c60986b32c7154b62ab952c95972c64565965f1641347e2aa854f1a3d5a261238245166555ae09a81eb2ad55a1eb4385510a9e34b2b43cd710aaa3492b42ccab19e20e546c3568387160df4b40d12b283559fe24e850eacfb59f42a78d9b2c42364ab3ecd7f2c42361ab3dc69d0b5e19eab3ccd790a9e3632b3bc247048a2ceab3ac4ed1ac159ceb398d710aa62c52b39c54f0aae2c32b38cc430aa2316ab37d12b06f959b633e8c73187230b43428395105959ae631854f18d555260579548acd30264ac9803707e612bc0d7850c85f70e0c1bf82fb053d599e62e854f18c92b4e5698ad50aa6316a569c54f0aae2b4aa9dc67d2a75599633e91bf197d5976b2e854f0aaa349ab31ccaf0a9e3292b30c67d25ed597e34282472b49597669785511ae5596e81482811cd95966b2b8cd10aa233a2b2bc54f0aaa333ab2ac66b280d594e69485511ad559461238b30ac9f1a246a5564d8cd636fab25c54f15712bb6575854f15d9568e35e85070a1a145c09786a32b462052acec38b2b3a5682b24c6a30a1a20540979452ac8f0e2c283850d0a2e04bc0d786a3070620541939452ac8b05ccb21c393070152ae33e876d226a141c2868517025e52acade55d78d0a575c3515125a24a1a8ab1cc5592c7159063b68dbfa26a1f9419d8dbf0b6923c6194813511e2) (ReplayFast.packedGroup 6 0x5446aba85550a9e57fc23d9687190e00d401083ff07e61a1419495a10a1a145c09793da9bab185498d911907161ad4340846322b23754b18839307524814ab195111012208c3f990cb227e584c6c0d4031b0242fc6b155119de2153c88c95630c2a118cb108ced0c5e52ae187831d20e537568ac832d0c2a0e2c35a868108c61b64363862308f211ec072803507fe10041f9829f2b7619ec1be86830726574440487f3105a52aca018da89a9f4c6c1c5809d08c6353c6018c171baa2fdc9f6c4ed266e14da6eacc030aa255345f54d4fa63602746a7915922320e2c35a868108c618546ea880910461fcc865913f27da2364311847908f6039426580352ac25444a018d94aa235444b0cc62f0d221b229f6c6810d6a1afc3bc93ed1b3632dc345832925ee0ce428b812f267d4fb635a8681104644fc86586bf0ef220243f9838b08c65444194961927d9561eac3850cac330ca4311842724fa3c2c2e05511aa22328a6eac09d2636353caba838b1baa2364311847b006a008429695a0ab47328c2a88c889bab4c6c1c58dd51de35534b2e4dd59baa027498d862f08c6586423c847b2d0e034c265802107fe0fcc34280b92b460a9c7784dd5a63602746a791591baa35c46518d4306520cdc3bc881d21922a1a6eac09d2636353c31791590716026423185511baa0e4cb0c84791a2603942769139266e05cc29f5619a63657fe1c5954c9bab1544aff968719121a141948dd4abff188c21394092bfd37563688dd5106957fe30a967d2d3e166cb0c5159a5f6456423c95ff08f55536b4f927d8cea59a28acc4270c464becaa680e52d35353e98d838b0d6a1a042318d4f18062f7c60b860f24fa11ec5f583ff08021544404882322b21fcc865913f2c3e58ca93ec60f182e188c21394092c0630426a7d31b07161ad434084630c2a353c40488230fe6432c89f927d19d233f4a88c62f2666584c302828f0726199c1c081730a7949f623186b50d0218546a788090fe64c6c411913f219644641c5927d22b25444b1f9633a666584c14783932bf258eaa88c463280658c41c983a92c264814ab18d94a2b31ad434086bf0ef21b648ac86c70652188c9f6c33908f604bc1ff9510a4fb118c98d8d4f0d6a1a0430a8823227e1afc3bc838b2ba6456493e8ca3217a325a93ec6b50d021854404875f21720a3c411913f21961afc3bc87f30716118c19693ed2c620e0c19d839302e619acb09853d1ae5456635a868110121fcc23186d90d8e188c23d83ff07e652acb1995bb1969353e30a931b0716118cae8927d061e45646a7963f2d020e54b1c8ca2ad030ecc3c387850fea432ca0196132cba55bc6ca4d4f861e4c6c88c8d4f2c631a6c19684b1871612c26a7c46307260ea41d992050f0e1e14ab187f52196500c6ca8d4f2b3b18bc34786d0a4fb596467e8623084e5024b018cf6a2b34c6caba8463061e456493e9631025e0504aad8393061e185498d838b08c61d743e987f721720adca01828f01360df41c0833302e65674b1d965d1b2a188ca04563b872a328ca8c8c96ac6318542319631226a574c6518cb72c7315446448623084e5024b018cb0ac630c3c3ae95dd056e19e4199809b0a1a10b4ace527d8c2a49f46518cb70aa258846448cb12adf188cab7515987160cb49f6915906fa0a3c85c953baab61d728acc3932ab60c3c8ac53ed865a18541c58463025e5774a9d837d051e42e43ac87cd0c1619a49f6553b861e185488c838b08c60e4c1d492052ac654ec1db87870f0a1fd486594031b2a584e31786050cba1b42a9dc12f061e18540f281c1013654ec15b55dd861e0e2c3ae878921720adc147809b06fa07041c981e5076d5746aba84630db21b1c311968708f211ecb2e96590d0a039406984cb006a00841ff83f30c5e0c3c05c83212b421434ad18ee30a2e04bc15395a4aad31acc35b8d84a7971a043b68809226a1d7c19d93cb056954ee3af878b07654f2e04d93ca96470904ae94aff8d1656f2565c7c914eb1e1c1dd47ef8c363082331c61b184512c61bf837d02fa0604b40446dacbe069a04ec09d263613d42a481730d02118c2368acb183212c43318405083618a4ab48a752c621acc41287b30ffe1fbc69e4a7595fe2c8c35994048fdf573c3f7466389622b2c60c809d263613d42a481730d02118c2868507025e54ecab48a750cc554ee04e84f50a1a04bc2588acb08da54eca0a855718321a046108dab2ba23682aecd2fb073e5772a9dc09d09ea11b498d953a896311b404e931b09ea15240b984b09597108404e931b09ea15242368acb02e61a04231850d0a0e04bcaec8a750a5a36aa53ad5691abe1acc41287370f661f8cb0981a303da29d4b1d8a3aac2755a428b88c715fd576604e84f508da5764a0a8daaabb3027427a931b0a9211b456595d90c36505461055d989ea141caec86b30c46145c286812f02e61a0441287370fc654ec0d3809b095e134c2b955e985520cf2aecc5572a7750545904acb82e613d4258c68108c6365ca0a953a88db027498d84f50a9205cc231846d1832591c2588405083655a456586b30cc734fc3318b229597306434094050bee34ca258cc190a1a141c2588517025e1a845658b2288db108404e931b2b8213d42a4817308da357c23186812a7656a4ab4c5570aaa2bfaa9dcd5f2c7111b627a84270c46)) (q (ReplayFast.packedGroup 6 0x1adc411913f217e4f842328cdb03e629e2410c8c71a7d027604e8623095a353c2a786b70d0220943f188209a9f02bc0498623071626e46cc4d238842348c6a7965d1af93c2e99590be9afb3c2c35a8d7d2c9e56f26becf0b0d6a0e2c7da8d1b08ca1a0440487b109ae4de424881e5013635f40e04fb58d6a5a626a7c623013a12b47da8d230d6a1a043b6881726aa1a246a75355932e02bc04994069f6b02bc04986230a9e26e49aa4f0b8a32147c5424d7d825e179a691cd850a9e55a4340876d102e2aac8648d668ed701a43b5456d884215b2667c68f135b18bc36448f3aa5214e232dc5a10c6e4d849c7456d8cb615b43f7860d2976050447988bf26a91fbe30787ee8adb26b432d86b31a561a041c58f0b1a4618bc6be868f0d9220d441c87c90dd61554b438ccf0d823ed4329856d0a5a459431c90b69f6b15545f4830d16f5333e5f488d92812333c31c94aa9afb1a04691862f0d6634445fa855509ae20243758653061a2e22691c6b31b065a446918823104a135c86587e328c215cc6be85170d32502436086a89e1702741c58623095a024c0578f0b117e3662785c09313664d526cccf0b297646f40d79276935b196c695809d0a9e1acc340838b1012208c41287f3219644fc3f18821135a18bc36486cf0cba2fbe32f83930c0e1fe414795f8935b153c35986811046432ca30913f0d7e1de41c58d990ff205cc5f784d71a7a34e44d68cd78daa45925f7c54f0d661a04411913f0d7e1de46cc87f902e620943f1838b228e15cc0f285170376141c097867906720dfc33095e0935b2fbc69c8cd70b4e0c3c2df95fd065a448a410c38b0c4644a425684d30ae6145c283850f0cea19e40d791232379196e695809d1042196c4d68d5f8c1e357a4d6c60d095a183c4d6465b8d7a183432d48219a563ed44109574ab0f1464acc949eaaeb1a1435986812aea18bca4f8835106e1f2440b85550d46146468855758d025a44546851f2a49558610383e09043153c359868107161afc41188210ef244fc1c9854f2b52366433c8d510ff13ed604e8d2b0c4612b40578fb5012617c42dd85a7134e3c2a4d6c0af012626b4a03cf0b2d3d3ed6311854f0cb70e2c3428d4f102a204c3b887d121961dcc1c98d990ff205cc1bf86790cee196a6ccc4eb0cd6561a695c4211a56366460b86150d6a35cc04e8681071635542768fb52cba34bc40486bf104611943f98779227e14f4a0181731b2a169c2df823b22460c9c19b4d5182e60dfa695cd2b1aa21084a03554d8ce213fc35454078c5e501c6b8954d19d255d4ab049d793ae208aabac6d52aea14b428355758ce2140435455618a5a143aaa6cc03061e54f46038ca2aa7b300c1878d432a3b1a3cb1883932a235174368541b873e0cb4a0d54078bfa2e529aac5bb1e1719d42d585a92b3e14326a8cf0b084e34ac6a8860f0d661a041c5862f26aa18bc21385512d0e2fac68991590d1e596436495f3106a568c3b8832916fa4e9e12083369e1734ac6a8809d1f6a183c3598681071618bc78593559012208c3f990cb227e4d54a808d12a6ab18bc23290db2c26181414783930cce0e040b990d29e1718bc35986810aa25a1c689868f09da1b2441a88370ee24564b2c95f319120ca43f5859b1e1616fa8accd130d1e1b2441e878f17d60c3c1d9945f072658c46444fb58c4612b41c58fb5035e3bc27dac5bb2bca170a778c6232975354630784211aa1370635984650aa254f44048823051e1fcc865837d0726584a6a8cd510d0a188c6a7881321963646317949e9aa31acc3408ef10aa217f45be4d2b813a35bc6e08d970842304c30d86b30d020e2c6a8868f09da3ed467c95f30daa32cc65383291a561544411882d21ba432c89f83930b36518436485391b2218ac0b986990bc244ac1c04fb59aa21a3c609861b0d660e2c7da8d2b0aa2208c8659515105a2f646594fb5861e186c3119129095a5024269809b1b2218c4329880310021d6c86582b32a7255e414783931f6a32ca6e0c4211826186c35986811b8234ac2a88ef18d7e5494ad487790a2e19d428785bf1bab04bca9b4dc18be255bc6c84d81865a4d526a7c6a30a2e370204ec38b013202742648aaf0aca348607081e32271329e3118932980f55e41ca945c97b30e4cb18409d813a118c98d91191a9e329c5ec95ff08f211ec07184bf09960ffc20083f32ac61434b0f874f180e57ec5f984d71f21301ea068c070c1e580a5eccca71a9e4c6caba838b08c634846128c0d0a9e36048ac8bd90d16553423d80350042568428b86a3102a1f4485f8c009b03309436c86c70c464e9c23d4d21994e353c98d838b013a3484317954d08f22fa425f84cb09ae42d2690c4632819329e6a7931b22320e2c04e86b50d02118c30a8dd51de257fc23c84cb2ac6329cb2e880910461fcc89f8d80994f1ad493e8d210aaa202441187f321965734b0c8ca69a43580c690527d8a9e501a778c09d1a9e375430a931b07161ad434084632a223bc435f88230ef244fc93e90bf1b0e32b4345951ca4fb4c6c93e847b07fe0fcc286812f279e328293ec38b0c46109c93e85c10476574c65055118c2a1ad434084632a22202435f87f30ef218bcaff860508f6166c33483ff07e61434097833b047616faa03c6b5104644fc40487f329f2501c0b986670cbe182c416828f2c85) (q (ReplayFast.packedGroup 6 0x55a44d6964f0a9e0c3c4d48d4714f618bc2b781f30d223254b1883930d9e516c1db49a9861e153c347856f18be2a3412381f323ae0eec6548785135258c22b7c38b0c5e1b2441a8839107a1fd4375878f187e194c147856f076e0e4c85b837cac9f55a4411913f0f9220d4a8a964f23b21fe432f882d0d920e4c31796311939593e18787c9106a1e1cb278a7b199e2a324d6c9ad0a9e56124d6c67f0f92208c41a913f2bfe4e843fc8ce30cbe26b2affccdd199e33ba9d0c68f09da47643e987d70f8220ec36686c9072618bcb188c85225e299251fcbfb0cfe05ccb719569147e57fc9d096e78a9e5b962fc8b9ea74355a4b724a3f980230345f38a3f0a36153c8ec81f327415b963e488230f0e44fca6481f31522476454255ff99e6339c2a796ceab9318bcad1c68f13ad555e34095472d465b9cb3155478d1e1a4464c55439a023384675868f0c5e153c4eb53cb848e4f2a8ebd515228b4514ae94c278d1e1a446134bfb97f642de33c941497f72feca0a4dcdaa8630fa3fbc62f0fee30fe2cf86068fef1fdc3f99135107257fc19c4bfbab465b8c1c582fb0a02140c097837f07260e0c14e828f2ad20274aab95c901a6038c26d82150642129c254860d0d82026c8b28bfb187e1a046e690b70a9e33ac6028a891a8a07cc187851b1f9942de340882d0cc2450a6e6cd05154630746bd91d7176130fe2af8a4718a630fc28d8dcc97f755a433f8c3f2a7642dc5fd88350fea551c604854f0f91551e2cf914b8c5e181a85bcb3d181a452c5f34c3f8c72157cab49547187e18bc85a8fe90ae242daae4d5a32dc60e2c17d80350a0219c4281837f0706009cae483ab2dc95b9e187945eaa8f55a462f95470a9e1bba5fdc6cd2a722feaa9dc2472a760ad261fcc3f179a59ac9c156e586d61abaaabc035003e446423e95af01a6555a9d2d3a505f55b8e27a96e1830a0e2c994854d1a4208aa60cc60f18315b7e329878f0ade0edab6ec4712955244e1878912adb7090c50d56d9ab261054a5556d783e62b2ab6ac6b70d6a3022b69c6b70d6a35da8ebc54f23ad5b4626984a8a77f20242cf93bea61b453498683388e4b1dc439256cfa1be4762b66c4cb284a11f2ac0c4db2b015b2ea0e860485ab01d416a55c988fa4dd405484e309514c1e0f99306a7470614960515188ca4542247c465091d2fb65f695c8986713b49d191d887fb0ff42204a4d98b229348978c32ad930c04a1456098d6a5822866c6a3219a1b42978c68925e15b1e0938156a88351042b956c5821e085407184e8ad87589c85f55258cfa5492b60c30f061a2db2b5fd619236644ba8ebc1f323ae1afab5ec4c908f15aee25f8478a76b0c3c9da56b9a27e14e2b5bc1f327c15ad61888b30ad6758fcb58c05b037d5abe9ff85baad5b18bcabc56aba2565aa61a8837cad4f08ac2a648ef870623bc1bf56058fae58125efd36117be0c445995361861e0c345b74801900620043fa90cb0d921b3c32e9360ad4b1a44b51c62f13ad5a6e1d69138ad2b1acc35a8daaad1f132423b56839046432ca4f5681aba609045ce567d8652450ab37c2291af959a62d385beac9f07cc1dd56438d6a2bfab1fc1bb037e040405c563b8d6e1ad46b753698b4e4da2ab4c6b52ad14bde7da8779066e199433092f6ac7317c45d1442b8c460084057842b1b3158ce34888a6abff198436855fd825e07940e055e586a25792afdc6cd100e327a690c0d51a4157e604a80232b3d5796039912b2bc352ac1be55d18db2329aae6c095005a0beaaddc6850d161a1c66255a982aa0d7204ec4210139559e62a8a49185e4fb6276912e9de3168431686069a57153c2b995530a7502761c58d2b013908ae2648566813b0274296822b1887141c36089e4948b316c6288c4318ce31acb38846527d9027604e8ef11abe559c5208a45188256a433e951f0f91291633e8c6b2ce25492520ca41148a14746284a418a3e146452055a9902a17f45a290c91435568e1c5932b06fe07540dd556798f2318462584652acd3bc61c586231de216ec2e186770b52448c0d78d98988315542a78c40ab3f0dfc1c080972955565e04a8097070155d606580d5042a4f0aa94c18105f5543e60591d917fd52ae1998335006d231e2aa88c6a80f0c44517538faa1e18228a1c6812285333635b8823227e476429e8ccd08ca338a9aac5550a9e29b2995c1bb037e040410a5305861e302a93ec6b70d6a360a7dac81d2609321e2aa854f190d3666acb84ac9afb0bc414f4d4facde0d9a69fc823227e434a04ec38b013a34ae27a93c7263606142a684c91a42159a691c4d70aaa464a53cc3f308ed266e8a2833890431a149ed409d8abe0272331c46524f915b6232940c845714b4a7f409d8ada02743078662813b15b469584211a460274b2e822b1a4e352c26b8a910a363614248c6b50d02464a115c6810716124428b850f0282208428b85070cea13ac35b8823227e29e468d89971336434c8618173045616fa53cc51b21c629e2410cd670a362aaa248c6b70d020e2c40488250fe61f8c41084911a7e346c2328d690daa500c8b28d629a7f1adc411913f0eda1f0485f84ed23b211940b995cb192644bc53c44918d6e1a0440486eb0fe61ec469f8d1b08ca35a46738c01061e135ca01865326f212446b1862b03ca026c2d386990b7e17848d481c09a7f) (ReplayFast.packedGroup 6 0x44fc61149a9acb226a2522c7e9076e5b8c2cf86110d6a19fc5488bf3148a300c5f58bf717a215441ca959a948b0edcb71867f0d6a18442cf87e915222fcc5228247061e18bc5fe8c010aa24562600c6110d6a19fcb11941f08ca32225f9cd731802305a548d65917e51fa61db96e30fd258c41c98c2718562a4462085f91665313e1da833d199a057428a4c41848e0c3c317875b0d9d2a465e28a91061e517261bc38b006254a2615c5f91751309e2fc8b6e984714f4b039526952331acace8c50935333f4acd8cde8fd3167c35a867f15221fa45e28c1718062fdc5e8862f09da55e452688368fd30c3c5fe8c010c5e308c123875b2af2540464b475b8b3e184441a88390fd21d6c3fa86eb270e0adc30289a90ca5308ea2f8c2a9803167c35a867f14b332dc6aa8a5918d52ff662d8ca31502509a548c6b519fa33a466f8c3719021a3c2768a9097e733f46748cdf186e320434795b297df350cace8d729503328c1ca8d7294b3091c19484ed14871a5c93395d2947f2df42a88b949477091c54043b7876e57cc36a809d14765b8cab48a3f14861a0452c8d771ab232ec2a784ed18021f243df912f153d29661c5809d076e57cc51d96e3147e290c2af95690daa30045f68a590a9e598c6a28c051512052c12a8b9704823d6a52cc6812a8e5a8a521cbf318b928feab48d5d1af6368c60e8c73197e13b42a786150d021f243df912f154528ee1db95f3013a0e2c5218a592dc6157c51d854f147e351c6548c09048e2fb482b8a8c947f0edc5218a592dc628ec2a78a3f0bf22e2251fca3b0a9e57cc51f85f916b528fe51d854f181a167c51d854f0d7a1acc5f48837147d2fa6194867f149a2aae2758dbe94771acc33f95f30daa4c0c306876d226a2fbc5558a3b17fa575464e4a3b8cfe1acc411913f0f9220d43df838b09da476485f8be902e614cc1478669279628ec8978bd497df1acc36a93030c1a0e2c5f786b30cfe1b54981860d0f9220d451f4c0d848a5942600c60d12652aae65495d51811296652183b72be61b54b7193030c1a5b9cab4867f0f9229643df8d851ace33249f68aaa94b3167c33f86d50f921db43df8c0d180213b46118a4d14b1308e89785eb22ca3312600cc0118463282606cc0d195a308e123961c949b0ca434b87ea94870edc04e8a4d2dc6157caf9838b1846153c5f68a42984757cc61386b30cfe30643e487bf106a1b24317956718bd198e3178662949b19fc1db95f32a3e316463d86112dc6318cb3584ed0f921efc5264bfb82e606ea548c32915212fce6298c6f185a291c27696be97db4d8c0ab8031066a0bea548d3af2c312a06af88bcc9487313c6148a430a5a146ca474a3fac3228fa331cc3f22e61b3a2b7d3350c0d0edeb71809d076e15bc68f8bed2ad22a045488bf317f6198c340856d18dd198e1c587c90cc620d46ac95152bfe1b325fdcbed1a2a31143478681105a0e4c1ca963119152fce69b8da31aba31cc276868121c52a466bd8d450d1e3174340882d07260e54b188ca4950334046828cd30ada33aa299c54f104644fc3e488350d1e1b348ec8533072605cc193837e8adf02741db8bed2dc655a42b78a8115212f662a7837d07060e4c0b9882d150b197c3fc4a818a9e19fc1c58a8515022fbc5fe868f105a0e4c1ca91d695032a142a7867f07160c3c5f787c9104620d489f951517b2135c8a381f31492091c86c828f15022fa68ec96450d992f6668b8c8f17b21b32542c67f150a2fcc611922718012a162a7867f07160c3c35f88230ec21de489f8be9150a31ec6b3824723b24364ae98173051e4a546644a85861e153c33f8823227e119485f96d715092fa66268d1b048e476485c95d302e60a3c94a8c9295230274b7183b70ade2fb4ab48a9119b61554b488c411a222fa42cf862f048e1a3c18786c9106a20e43f4875b0fea1bac9c382b70c0a2fec3294cdb8cfe336c5fa95c91811336e33f87c9106a336c3178c5f048e588c51f4cdb8f9220d4abc8a3e952319fcab4965d152115be5f6838b0add33360b5833c8adf595c33f956919b615bc33f8bef19c61a3c27687c9199a20b441a817307265184364837f0702341c31586730cee44ac2f04cdb99b6339c67992271a192a466a58a911a4e07cc28d93a189ae4de21dbc09d18320eda5f7c54f0cfe1f244118835227e1f342cf862f0d9e2fbc3644bfb808e50ca41dc7c910031e1ca6443b7876e0274b71956917f605cca349543100220ec9d08bf8907720042a7809d2ad220ec6ac8c530c5e1a04aab87c92c6220d45e7483b8a9e1a3c8ec87d71076209436486810c5e31ba400c09d2ad20e2c6028d771a8a3174187862f0d1e1a04aab86c9065a58c441a883d10020e4cb6f87c8aa8730e43409542abff0e4cb188cbaa8d335746bd91d90a9e1f5c412868118e542de20285b4947f28fc6a38c950c5e58c45e7c3930d9d28fe34786cd0d920e4c3179631195126a604d840508c65b422b7c6ef2bfd0ede5fd81732dc628fc1db89a9179e153c51b8bf5181207cc28d868f0c5e15bc364883b0fc619442bc4bcfa16e4e845fe862f179e20d43e887f909d650525e7d5150d9e2f645e753a18d1e47643eb883b2a2a1b3436483930c5e475eb188bd4a16f28dc5fa8c0903e626b628d868f0c5e51a42ba49a997b64e845ee43b7947e19fc5fd81732dc6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a742584bc790ea14cc04e838b2dc62f1c30a8c1d17f23014342851918452f1e43a867d0d6a14cc04e87c9106a273c6c88d5c9557147c53f4a5990ea14cc04e96e314b2598c2a78ceb1af632046a24a59adc621d435a8533013a0e2c52c861517a630745fc8c050a3213b45fd90c494b319f43e489cf106a357467095151931272e19683270cf2272cb338d1f2cc6153cac9868b134a26846a294ab0a32290e20a964893971ad44e589f7939e27dc64c49cb978e272c62949f78652343457f49cf8cfa56224e5c519180121d604e8533076e306c63886810c2a1ad46d288750cf20cb465e96e12cf25a9243ac533076e02746d28c1b18e21a0430a86b507165b8c6bc967919be356a3dfd359076514ce1db85330cf20ccc19a832d0f7e21d46338d97182632cc12389cf1396375c28b85091a0e141a43ac5f7076e1efc2998c690c2230541968cb50d6a366c3488aaa8f7f14cc19a83330cf20edc3df8a430a2e1424283814113ee147c208887510ee52aa4fbc9fb13ee339a521c7bf0a660cb45e48a4314b22f542a78ca92bbe30225eac5330f7e2f245218a59065a0c9c04e8c190cfe3ed43bc8337048e5b545ea4a59865a0c9c33c838b030a4ca42a684c914b204bca9693da94872f243df85330cf20edc6138c212d2a2fdc6c1854f14852f263df867f076e31e45e4861f18f6547c5fb8c5f0a9e548a686c51719f733ec2844d078282339e20880368f7f17dc3df4c818a3258ba62dc605283a14ea3dfc59f0d6a14cc19683270cf219fc1db96e118b62f5c5ff8c0b0d2e13b440587bf225e28f262dc3b70cfe14cc193832d0d6a167c33c96e11902184419a83330cee19cc1238dbf0eda091c2a79687136e26cc6a48cab2b261a5c01b84150a1a04bc19d8a8f0ede052c3bd83490bd6097c62d8d7e990330c462b869718c213b440587bf19012fde615853294b314340df849d2a2514ce2998d070bee2962555c2470b3e0ca4555961894b32fdc29983b7182a091cb718d712c76354c2768ce7196a1a5c52c4ce78a660edc6738c3725f6572c895817d28361a742f58d9294b3167c33f8a5899cf14cc6738d07876e365c04e96469a031ad42a88d3e99f704bc8a14ce78bee339a679c5ad29d1339e29983b72dc635c45fb8c15048e33ec33f8d5309da366c34790e31a5a338e317830f0eb61b2266fc4ed104a566c3eb83931aa214e266dc69d195b1ef486584ed0a2a1dcc0a2947a97ef32b42998bf6999b10542864cad8a660edc6344c9da3661452611c4ed18452f5657f8bd498471a8c5fdc81510261f4486596250a712fce5fd91d890631a144184bd9a7d2204a548c3950a3e07cc8e245338bee14ca521c67f048e1db4331c7e5226a0cf419b812f0cd242dc28645338cc6153c35b8531076e309c61b867f0a66290c97d95cb225605cc0be941b0ce21a745488bd9104a1f5ca8787f9048e199c335964097b331e462b8c772c0a4762548c54f0d6e3332521c6630a9e1adc1db8c270cfe0e2c5218c2302e62fcc5ec8d65193e2ffc2cf83290d22091c5484bf38a9e315c4d4839306fa0a3c5f94c238a9e1adc613867f06fe0e4c64e4bf398f230c42cf8c229487198c1db8a4297b3153c2988c2709da2fca521c6b70cfe35a463e8dab184a332c276859f048e0ca452145338cc6153c35b8531076e309c33f838b0a661db4411913f195a2f641478cdb02e6543c3fc824709d6199cb264cdb8cfe1adc3e4883507160dfc1c9959b0ee62ffc33093ca995b0edc331854f0d6e309c6568173076e153c35b8c27199b19fc411913f23b235a265bc4050a1d32b633f838b06fe343c1c986bf0f1e453455645338a9e1adc613867f18f22f2c62b859f2c121f5c85f853318f9327637795fa990344bc5254aab8cfe20d441b8aab1015198e33181851901198e64e83b7184e0e2c1bf83832dc60e4c14786631b0532761db96e31b0d325e28c92f099271a243458c948b6b10143f285b4991f055467289a90726353a640c3b718d717e45ce4c5b887a1792628d5cb1979313e19486910fd5310634e941a985719e4b704c278c3e18446104c238c5e58648b98606982f2bfc6294c018cfa1ad430a91bf185a5a6464c4bfda3921362148c2df05212fde2fd8b4897e749f433f8bf30b3e5b3c6c14bf38eda209452687d723b232aa3f4d56101cd0ede3f483b7013a2fcc63295f3195e0ca46078d8b1a9a1a5c6c7862f0d9220d43b893a717412fce1db809d0fd233d45f98caf0fd20edc04e8d8b1b1e18bc607830f2a3a35325f9c7e9076e027467a8c0f061e362c6c78bef872a18bcaf34beb8672569c28a47e9876e1fa42fc8ba497d313b429c4a918eda2aac86e4a59865252123f4c3b70fd229162fc8b8a8fd30edcb7187e92be61ad42cf8a45152219fc34784ed14b218bc3648837149a2f462fc8b5c94b30edc52c4a918b3e184435a8c5b1806350c651824717d220dcb0c4a598bf22d22522c67f1ae6296460b49a98d1e13b49bf87728fd35b8c308867f076e0e2c3f48a45065a58c41c989a915222f44b388bef0aa22fac68982470d1e13b43b98835106e20f43b887c10f1e313c5374bef8fd25b8c1c583b7148a0cb4b188393152219fc30889a9076e18bca9e4bd19522184435a867f1046432c5f7959b1b82344a548c6110d6a19fc6b98d552cba34bc276882308ca) (ReplayFast.packedGroup 6 0xe44053831905ad08f611e851706560272233c4cd08bd0cae8ae832a847b02741c5823d0dae1b1c23386288b6b1a5c27684650aa22fecb13853688cf33ec04e838b0dae1b1c10585990b2a12842528a430a0e06f427a846689bb19e4ac9818519b512c622f95b7042d0cae20d84e122b6143c27b832b0d8212bc25381b12206164a195c5990b2206c488184a8847b17dc11e425b830a153211ec4dd065a2fdc60c867f071608f41248bc709ba0cb411e824917ee5a5460c8cfb0cfe0e2c5e48cb304b6143c20293870fda1f944048c270aa22fc4aee8cd884b70e2c5fb8c192d2a08f426e832d049219fc5e48cb30c5230dc67d809d025e050419585b502e605f40aa84b1200e4f5412d8227080a0d8c2ffc6710a0d12c61968249186e0e2cae696950cfe0cf49ea876f0ef21dc420286bf0f0e141c275867109ee345c2588c2b2bca0e4c1d993050aa2323a2dac32d07160dfc0de83ab269e02e49178592865702741c586c7065a161c0d591232019092604e838b09ea061417d80351a0d08f626e832d17ee306467d838b047a308463c8d0b1b563594123868f0492091c19e8337025e19a428785b52bb909263ba876f0ebe432c85c93590ee508f667d898d0492027460c8bf72d2a137419f832d17aa1d6c11e8cfb025e0cac0be81af08ce456c27b85031b31119e36085ff18450cae1c5837f070606f41c9828f013654ec3fb8c24849330645fb969509ba0cfc1968bd50eb608f467d8373065a30dc04e820302aa08247bd824903562632124c32d067e0e2c0c7912306fe0bec1c18fb1200e0ea410c912b02ea0914190902b0e56417417092b4847b167c33f8c3d1796245c48d8c5718fa1a3c276862f19c61b244e594111496092411e883508ce051c195880a97ab02741c5818526360dfc17d83832266290c2ad802726e92f266308c4b1b8231f226ec38b19f630645fb84dd0c521b1c65696950cfe2fb433c832717f214242838d0d025e10145ea93d5228615445e44bed871633ec60c8bf709ba32b4b4a867f1a5e3434659836f17da401c891817d211e15a407284d109924bf464e44dd813a349c697836d1a96290c2b480e501a6137426883211a9f4174845864d2121352e1b6908e9a8f13dc69fc4150a0d34be1c581852636290c4774d278cf2456a5fbccfb013a1b4c5fb8673065a4df25fbccfb17ee0274369941697ef0274369838b2afe33ec3148bf7184606140be856909ba16640d594be9a4334ec2328d7e9a372a3c2a88a769a2f361c6808d409a271a346b04d0d98ae31849138c4a9a0f4c6c9b2854c99f714a404e4cad998e342c6d583951959339e06880cf0759337e60f824718ed336e33c93c72dba15325e3d6951b0636ac6b28bc71a7932ce33f8bc9048e2ffc6058bc7184932b66108c79198e5a5c6854bf7813a0e2c4778d2104062fda64ec36f1ef64244843904b0c02331c6b2814b1551308e61181ab0b292f265e48bf09927167c3024c8f9a3232063478cac985733646788d0f0aa2323a613ccf12bba302a3adc75b1b0d308e28784a10b21305e0a58f7a98270bd41d64c018d3a17825fdc4ed22592fde5fb81bc97f3027436b832d0cf20e2c0c293290a9a15742ad8587013211dc0de969b0042034405c4bf78d8e12942cb4bd599e2302c65596852d2d2f261218b84937f1a441ca89be978f154466f4a598ef255ea521c38b02fa34824fbd6b91045272e3478c9d0d911d6e613838b19e2302c6a4830f0d1e18bc63082470eb61b441c9837d051e4d4461f49bf8c5e0c3ca8848758d1e1a4464f46df8d32449a2ffc56909ba16622b7c1e5159514ce34784ed26fe1b22272c6d30a5e4f72195c32b0dbd0ede1c5809d0c5255fa1a0c4e509ba039a04ec09d076e14cc2b78d8d134214cc2b7809d10ea270c4df83410cf20edc6c6832d195e1a2c1938c6527b604bc28689cb1a5215442ff8d6a939719e4b6c45ff98560d0604e8533076e15bc6c68d8f0d0a5b8c6b5838b1a9a1a8c34288151026432c1a0932f0ee50d068658d8b181e18543fa865b1b121ef43e886850d6a19f427695190a2a1dcca4f85ff0726202c1be83412256336c657487590ea145c299809d0ade362c35a8c0f0c2a272c33c832719f631924e5c533013a15bc6c586b5181e18541db8d8d0cfa0e2cb718d6b1b1e337c6a649a1952614746a648758a6602742b78d8b0d6a303c30a83b71b1a3194b4c8d4c8adf14cc1db809d0ade36844d088750a9e5b8c6bb49a18a32356243ac09d0a6615bc6ac809d076e14cc2b78da10d1231bcb7196d3183256f22b7c56f0a9e272c19683270cf221d4299809d2dc2351468f9667134a268464985192b26290ca55456f813a272c60c832d064e19e443a85332dc22a4433e86b514b227dc5e486850d4613b435a881510261f443fa880b219642fc30185ff0add272e4e585332dc602745e3854f17aa3294ae5817d25f644ac61b887528361a742f88d7497ab21d45e38533013a5b8c345854f1a8a14643518813219636446bd4bc9982e3262548c5191555296635a8c050c2a329457f8c5c93ef1ad460e86152cc9272e43a8533013a2964615832d0cf2272c35e86b513ee57d430a8bd3183a2a4451c49f793ee59b252cc8750a6602741c58a59178e1af42a796e31af6351434285190d46205440987f52196196c3668d750726)) (q (ReplayFast.packedGroup 6 0x146c8228f9502c63f9c10a83d329a641ba2bcc07500e23df48478511210510ce012801924ea009400c81430d1e233c28c8073208a01c47ca8075214e144c219898312a6058c07981c710c21464347883105da15e24a9c68f119e1464039904500e23e5403a90a70a2610cc06d80cd1fce08540d583af1f6e072c08c895302ee1cb441883e305da0e6a4a9c5190d1e153c892407b81be036c2b384f5004a00649948142805322fc014807b06df40e4467402980520dbc06f80db0ace22fc4a988cf019a21e410a81f306e63f724a9c8bf12b11dae2aa87c88af31a8c40d87e310261ef440a87d10a9e13b464b90bf0ae6145404684b30ed507d640e878f10361f8c0fa857901fa0eea494c947072a249a1b7c02912a6033406d82150d42037c038806f0ace24a41b78f7d28e639c2494c92901b600a43508073004a20c41c98bc692a724a4014885510620e548eb8850925300a406680db042a233c06f807500e624a434e89ef12be159c43f81f31f8a17347ef49298052033406d82150d42233c06f836f12be159c43f81f31fb9211683e85cf20e9210e0c2814987160dfa014c8cf029200a44218997137221fc27690c9192e204c0b987bd225e572c4a04843908a00a406f80db0ace233c0a486a10d060194494884312fe21742a786a31062321440d82ef0fc615d42b981e703e212dc38887a512a61a74318898a92a71a7c2e2843b06e25192494c6a1075e1a0c4a990c91062321440982ef0f7a269c34e892917f6479a494c07117b224a24d3c831190a0bbc35083af0d061a7c19f91e70c62269a8f3d0c910361f8c8b188130f7a13b464b8515028e479a4a9c67312a621828ebc69d0be221ba4a9c831192e0e4c0b99418908b21140a488cf0a3219c428b915b12c600a44bf854f132e1acc4a9898b0d3a249c19494bd025e18648a150398a323e3628f885c9cff01cc038904506863e525ecc37127c900a606f80db0ace19c42a38029004a0064994958b08ed261e20d850c92a719c406f80cd00ea01bc28b915b29ca108445cc5ed130d213e194851f23ad211606f80db00ea01cc038806f0ace21147c68e7f2072213ca3281631fbe22e41e9828120cd21164678901123e037c06d8567029214640398071108a3d8c480891f0a32213c0a588fb190a1a742e4890c908b01d403985cd121a178c3158c84886720c41a18bd9296110c603883431ef9098e07981f704c3469c03f4149917e01ee06f80db086201ec2b3932e80f710c446f887900e201bc03d82851c0101ee4c8884501be036c03a806f00ca052c0a3814912761a744f4856704c2098c738807b210510c6218837101be037406d80730d3a27a42b389ff0c82254a218c8df26a2264442280df01ba036c03a806f00ca4d9449d869d13d221e42b389ff0c8218c41308263028e05248558e8f00f710c4219807b29294d9619f8370a6a30dc406f80dd01b601d403980710d3a27a42b38f631f1a173c3208f98a66b18c4849532f80e640b24e2ce410b9e39a2467c9c5119d4c1603a807300e21a7486c867706cd2716a7189c49857169c03a8073185527164e2807300ea178a4e2c5f313891d4610d875129d94bd602194caa5e302cc9694c938c22324a61fc611187d4ba600d95f891f31b5c47c51bd8c4646f287fc1e321fd4aa607792a8a5bb03b496e52b98aaa4bd2862c62521894ad6340958ca52b19fca4b4a75820a4ae2496c06929491ae613e892c855b014c8a942aba52a1ae415582ad14e94a563e4876d0f0e44d4af483baa52319fcb08490f8ae6243c3b9528186320c5c073527d8aa21db292dc5290b2948be08791aea3af04d49ed51c585ee4e32796c60f0c3234f2737cf2d1cde057c7bd51bf8126026425651b3812a02642a651738716025404b80d501ae4a7cafc515981fe02e28a2c5a9083216ea896c7290de5344e3428d128bb3176433d50dd871e082c0e050d98d3a1792866c555139d43162d5824f0b7942de068954ea0f707540dc5073806e0604acf49cba9e2272a82bc5551685412e0ea88ee9e2b3c5471394771bd9412621384aea03f153c7855007883213dc2864fb5812a025c1c14fb18d8607026e0c0991b812f260f1837e8307060c5e44e5980c216ea726c047250138ae01892e89b830fcc01b4d859b0a3c5c6f881631df536fe08a814e9b0b35d470581691e9935d60ae815f1c5511d61ff84748dd31ba419b4d13a9e2344a0bdc2ff04e504b60bd81bb03a604b240cd0731fd2412474788191f310d1e34883469ae711c42534d6389fa060c6b18d67ad1e15326b1c5470a9211dc0c191069aab1a74693867a9aa3188415b4cad995a38cca258fec9a970d8c697c1270cf5349e1978d2699c7016c92d4cad99c632b2693c331006d345e68b901f051a393268bc283050a398a686c6852199321634294da9907321431b8c829a0f3df4816905f1ce241eca5c8fdc99c70a1c13d8e4099b7430c01b813f0a1112ae05984aa996741e482e83b11fb532b680a944b1cb132763be8836991f1a6c6134c37823e048433d48758d0a21d2615c6990bc9309e198835e922f245c80a82851cb1308e8a2957897f30c44a2f4bf7974e09946c94bed8aa2566a5eac0a703792f2627e8548978f0dccad449cb8d0e358a48bc283051a39023fbcc3d06222d423f6c6d926211f961d092908eb7) (q (ReplayFast.packedGroup 6 0x7f40e4874f07823aa23a7c74f1e790326064958f1c310e760c7958f1df9032636b81e50b2a15ac06483c12b1e3852064c3af073a4ba406480db03ba567a1cece171c06048c0a140c98222130c90b81c903fa1cfc3a187410f4e0f8c06482dd05da48940388dfa819301b4064839d097212f43598f2f0a4e19f4b414f2f9c3a382c1df8e8284c3372c27f850500be063c5ec83af0ad6563c13049838a22148a130c1c7028a017c0c980ed1dfa09840fe873f0dea1e9c73f85230a22110c70c474f83c20ebc3a081fd03921d3c7d681e1074a260c9584efd8326063c0a1811b1ce20982754d1171e7d3a461f684b9086d39fe01d807e9ce305bc0b28df484c303b470e8f410076071c0b1826103f913fe27f8de38a52142227fc1e501da2f640cc8193031e026c36b83af0ad613fc27c85950a86378c784803b02de01fc37b8741295e07f474881c302a9374e25f8a789b97079436b8db499fb1b5c9814c97813e28f2640c1e102b1260e06c93c70ad11d56047808d1d690a8e10e82a30ea90b9e17389828f8704540e3815d0332010c3e181fc8ec7023c16f82a30ec52f660f286d717b12fee812834320e92f6622884530b312e0e029825904a62c4631285ba95e32c4450881f315e11c7e369859885f303ec38f422f845e0be41384b1793c2014c068821695ef09dc0708158958b04248e34a69a656074c0dd4a5b820e08524f7c4c707f211024dcd539062251724d9c9b303e607bc50549b394b607b457449a7934e33f453481ed15ed269e4d38b1703d62a6a4d3c1f303de285a4cdc4010a9a15242df898787e65a3a4c1d4c329b125fe31986c886030c0413b4963870e15242a684c907e61f94acf493797e217f4596492988421b04a0444018cea15242a684012d1d248e9d78772923f430c28349198aa61f22486c7df106a4c9c2b949018cfe4efa467c077122d2186307861917052106348913b100d20c630e8d3c90430e2c1c080971266189c89c47ad85320272149c60105ca12ec2428821054a0024003846b05261d5c3d64821890a0a9430082e501fa029437e875305291c4e01e8117032203cc0bb912d00fd1b362408ac48af308c422083fd006a0d5c13a4431896a144494443d789720fb421a43bf8246545a1b7c03d0e2509ae1e583bf0d8d09766e982851d51088626b9146829b058c7ac407ba0560d0c83c4065825e4d1a014c02900ea01cc038807b0a2e053413594b11026432c032891f0d9a32141c9862b044223ec1b386770bd25184486422180ca037c06d856700f60534135891f0a2e52c440990cb04420f5a032c02900f6053413580650d42036c039802506e6506c1b84221829a0cfc350837083eb1e5c20440658a2e52c440990cb01be036c2b3807100ca0f5c9f2887e80cb145c03280db00e600940fa941b128107d6a588813219601cc03886cd190a0e4c1ae862f126d019646794b110261a2433e80df01b6159c03a807300e201941b78431108225044918dcb190a20c47be9083205a07d417784bd0732144c2e6822104b910c6a58881321961a2419483d727b604bca3a887e87af01cc21886cc86df01cc038946284d7053403d8517005224041b7812f04d6265c06d8073004a4c9440a877128364f3c493426b932e233c28b807300e2251c42e8821264a09ac193881d06ce1e3c983436f80f605344cb80df01b6159c467851710ba0f5c99281e510361f8c2ba854f0aaa25fc4b184f5130d05360a6886084d7249c194894712524c320a6c8bf29aa05340a580df01b6159c03893651ef9053613594d501be036c2b3802900e601c403788bf12760dbc1eb814d0af238347b18f7d07a6237c1408f6c8af30f5c039806f02be39c41e98d1711bd05361eb807300e205341e1945687af01c4a3883d71e32058c77e43d782be05a47a7436f919e036c0668071042a2564a3881f31e32057c7a7426b80f6009400c94d5028604bc28b80df01b6159c01488cf117e27fc0a693651276036c0398071004a4c6ca0d832d136625641b38c810726453a0a6c071029a4f9449d414d923227fc039807106ba0d8c1c9832713361b3203dc0df01b6159c01488cf00e201bc03d814d04d60dbca6a851b1cdd0dbe4c8885d0d5a1b54a3a426b80e201bc135885d0a3e39ba135c519211d053603d80df01b6159c03a807300e20f5c35985790cfa1a141b793251026432c4d386cd1306429c8228f951e5e39fc17685130b9a04540e7815f029a088413549a78af20f5c1b7807b01be036c2b3807500e601c403790a7208a3e547468f33190a20c42e684bd087604540e7815f0f4644240a7436f86de15e6467857910c2146ca6a457980f6037c06d85670af2218645f89908af301d403888bf13063e54797815f10f10f5e03d8029132e233c06d80cd00e201bc43f851b1b0a079410a83d70d5227fca58881b0fc6455c9a589b880f7009400c807b132e15e443f814310c222fc4ff49538c325012430c99701be036c2b388cf00e252c440d931b0fc626e44c18f950a9e058c2ba4579919e146c43f4433830a19e41bf407b81be036c2b38029119e22fc03d8901132210cc493857910c110c6218902c90c304bc8af94a7106915e621989271f1a39fa219c07300e251647c6883080f701ec06f80db0ace10cc06f80db0ace260c45f88cf019a01cc038857910f2) (ReplayFast.packedGroup 6 0x40c05b4f2f8b56093c8de4f0f8c4a109c059949d25e256bc7878f17a28a3662787c427293a4bc425f80b307124c6c0c2923903793c2635a860f2cc13c0e2ab87c89dfb2a6426b8a769de7151487e4bc5969231941218bc4981f5a24b1e8c0e9dab0614ae547e9a5021fa2762d22107ad3ade10585949d67128c9724ea9839e36fa752c0f70e413a8e30b86191a293a86525824715413a7608280ff08bd3a66025947e9d2b1a741b34c5b98b6119486d86672ae1316e30984650aa2316a749c3ff0a8211f26a5c35f06c6077c6a5815486b319ec2f4823306b13a0e14d911086b30bfc1ac8270817b015c05e4e7d8c4a16f2738c107041d398621385069c3f13448e24bc983ba2f22149d037207640641498ed49c3b1b140de4e19806a00b4013801f0716578270bc22725c5385602791589c1f01649a74e0d80be141a703c4ed279937d602e92590286062c1bf474389a246aa24dcdf509361d0a702c6230b85380e08e81210a9137f604b82fd245d37d60cc87429be306640c88eb29bdf11c42014dcb80820fac243949b1b6f03ac0404711839203ec38846558d6a183c32a87f30c0a584c32b86ee8cab20e440486550da12f665ec828904fe40525eccff705063fb2542d0cb227e2a143644bd3a8b64ff25dfcbbf206a172481f4bbf8b9a172c851488991123a62484ce9d1d323a4c74a8ea11d4601ac8b781c501f212e48ba939e911b3a9478481931e2d222678181931e1d1d0e76281911d6d126e0ca8fa084c3126c1308baf0bd62ed2371cbaf16a2091c59d44a18482090c638449b8bfa17dc2f88baa873b0e74616824117a50e761228243177d09862fc85f31b39093602282a9049a4aa20ffd3e301cd032601f807e80f3079436b83af0ad6026c5ec80c904c214142ca890903fe36e41ce838f0f861b1c24d8079029a12841e08dcb10d112860768bd904c2141448481ff01920e740f286d7071e1b1c2ca809b0f86126c03c814d008a166425083af0ad60f8421086e30c520a8405087030e8207ec0e481c71c051b8e0b1888c80f3079436b838f0b7201e41f082c704a901e66dc81e50dae16642ca84c301da0ebc2b583c122f621a437182a100f207ec06281c723561d0c01d816f10660a047b047438c96383a03cc2c1054221a4076873d0dfe01e405082df05c200ec71e46e38b72128431440798e861b8c39e86ff0e7621a4076808b0542028418a800100f2110c6f78165050637ea1cecbd904c2141448481ff01920ebc2b5888905424434312839d103e05323b4c1fb0e821da21cec0ed008a028437e87030ea61d040fd80c5039207140e3839d26da36dc0b78f6506f23e0a6dbce0306f237f2444cbd904c2141448481ff111236dc0a64db9a8f205bc0b18f7a911315ac1d780ed17b20324130850503ca1b5c2cc8595121207fc6f8804511120a9c0888db902c605949c48e549b7322349c48dfc911b0ebc0b78f7b05160f040408f830dee07246dc488981da222444680a1251e1c0c3a081fb0392071c701816f1f0537c60ff890904c214140648bd9075e15ac4348db7029a372e1448dca9b6f098402f92ac90d321a40b781631ed521a66db8dfe829b21a40b7814c9b9703b48e191670e0603146dcc74103f536de0b28e6090d338e40b28df886af09dc139835704651e9e01d80a08a4f04640a741ff9b6e0ebc2b580c901da07fc39f86f51212079436b82610a0a16645ec809b011610842218e7f0ad60ebc0ff873f0f4e07943d0873b0dae16546dc87c303ba3c142b581e50dae16646e5886b10d2433c16e8def0a4e17f45144def9c1639f474181c709721c1a6e5c5f70bd6149c73e8e911d0536e650785f9140936de36b81e504c214143a78598986f30dc0a14db5845a4b8a505c11902ed24260f282610dae14148fa85948f870e3c0de426197b2079436b8a0b04c205ac3e185990b2a24246c247c3941609840768bd9019215ac1d787c31b6a36e42be84451b6e03b40f286d7075e15ac7048e051e2a12d46e581c9038a380c6fa83bd0936381c2428bfd2981126e24d8dd389921514a164dcb808603b40fd873d0e521bfc051847f090a381c264942d0a621514a158df49b73282c0768bd90ad60ebc3e18db51c1a282c07680c90ad60ebc6dc81c503f61cf439492509b732f64a1b8db51c3d09860768bd90192026c86e8a0b0ad60ebc3e18db503ca1b5c0ff873f0e2a49fc29485990b2a09844848df49b6b15ac1d780ed141603240b481ff0e7e1bd473f4a0b83ca1b5c5058db49b6f50dcae58c8094171b5c5ec80c9013643740f28a0b0076496c1d78db703ca1b5c2be890904c23bec779816f038a098a6dbc1c702c6098a505cdf30afa242450584431bdd282e6f88de102ca144450549098afa078428484f902a91d3e24b8dd28df314c40c644ffa3f20c521cece711c3a058c7a042618b2a150c28440c999fa1b143068dcb0dae079427f85050b2a130c02f8199033a064c0768bd9075e15ac130839d01920f841f281e322e21d3c6fa8f3b1e8236dc6dc8e7f0dee1be43a087cb0dc607f429380c50842139c14683150eda0a9415491351e7217dc19e890926e91d3e27f805f031e563a064c56b075e03b45ec84ff00be14141ce82611b9633f4362860d0dae07942ca84c3033a064c0c7808b0222104422180c91cfe1bdcac783af0e82)))) (q (q (ReplayFast.packedGroup 6 0x35c0498097012a0c8481c95cb064e19cc33b8393078e0b444828f11047618fc0ff89ab025e178412f872d067623fa396c6850ede1de43bd881d068a4c94429851f1261190e06a80cb013a083a301c60312d6153c4b346038aa215544cf42978cfa2b2a112c6a106e507fe01185f713c5065e5e99514804707fc9e481ff10fa065c4e980d50196024c04a86b70a9e190c4588023044a257410a81f3037236f4757812f123a36c4718422583fe190c458838f004614c40cb80d901aa02549e19039078615947d9402383fe065c32188b10d6e14c406c80d500460264049802f0036025c04a838b123a2efc7da959f2aea4f0c340893f064e0e4c1e383c314061594403884120be4224773904d106e05d41528535189e1cb411286030eae0a5a321c1ff032e21f44e981ed01aa032c0c7820f0a620364015801b123a050c09a85611e3114de23286132d9614da0ffc1ff01b200bc321844091c7024c04b86c10d860b62321ce790c86233e36191648c871a6406b8097005a02545df83830cee241a0cbc1ff01b200bc0cb86df08810c861c38fb4832f025c46792fb119e190c06c80d701aa032c0498097012a25744fd86b511c60e4c501863f253e18bc6d788b1123a23dc1908681061e3b8c7d58193032e4832484c67f283d238e47188ce91b7189c87348cf919e0354015899502b6236c48489b713920e4c81c49c99e0a22c42a98643123a280c340959a9213036406b802d236618fc3388675120f09c42f048db927e27ec06c80d701aa2574501863f075a18bc1ca8f87029621f2467c1ff01b200bc22046e78ce619dc2ef46438c1e27ea1a5c61b27050aae2ab95c484f300ec41941ff84f2035c06588cf03fe0d2c155832327710aae155864303fe032c06b831b05160a3403380990126022400d8097005a025412988db1fee3ff47d28ffb1d9a3fd4139835506a212e41f680eb0b8a3d4c7fc843703960ba4373434b8556190c34d81ff0d860d2c35548e783d604d478948b79d2e3c02443cebf1f360654786434b9b5e025c04a88db06a2585a155c643067e07fc06b80d501960264049802b00360254462890713920d441a588bd10961a047da838b1b5e221c0a1820d11ce0c6c45b81eb026a3a6c35989091dfe065c15549c98d361aac3618bbe920f190c471c095012e585a321c1ff06d6190a46dc0d70196006c016831b04a625d2321c0d501ae07fc04b8095075a190c35586730709190e011802f00360254361959e83ff008c06a80d90196035ca4981ff012600ac00d8097005a025481c8387290e19cc48393f107820f0c32193c30286238c129897511ba239c46d88bd1096221c31b81351d4d25d6142828d05163faa471c0930036025c01682d1120a0962467c27911c60a2c146828501ae032c00d8097005a02544ba88cf2c2e36bc18d82531fd60d447fb48cf84f2238c142828b12ea036406b80d50046032c0ff836d0646233a4bac91d012a572c81c893f0726280c1948691234524d6312910c852707bc5654279926a279c13c8e4727ee1a6c89389db2926036406b863d052625563118e3c852700b406b827301b2032c274829311b625544e489750622135c72f42938526384c7274e3d883a46fa5dfc32d1f690a4e04b8e3d01322efc04985cb0b920a4a71ece3d0b9617248084e3da0a217348094e138b9a3a024f3c93513ce09e26d8c391278536be04b8095065a44424f9c1951d81279e06b80cb0646524c9fb493584f2391c73c94ee84f33a1413c93ad04f2276c04b8095126a40dc88883c113ce19cc9f889ec926b4eec13cc9db04f1241604980970c4a395a13cc90504f2391c06c80d701aa024c04b8095075a521c93989e7070e19cc72889ed1c7a4fc41e188db27860a0c4548ddd1c26064c712490584f2035c016827101ae035404b8095120e521a13cce4713b624d413c80d7012e02541c089050d8a406213cce4713f61ad449f80d7012e00b404a89ed04f227cc1c28381206e247433c86770d8a0e2c47b91b30b7a22c430a89b70476154c9a649359c8e276c81c89351b5e279c4aa4daf81ae00b42d386992c1527ce6d885cd1b5d24d672389db214624d44f3c0d701b2190c016827920fa3f7a49ac0d701b2190c4f9893513ce18bc1ca8e76a147036406b863f2ac541f62e68e3ca0332784a514e858196008c06a80d901ae07fc31f85e29caf0e2416b49078ce653d2482c5e3012e02541c291312c3523fe48a8907120a15b447f4e479cae276e065801b042d26ae4d589db0bd625c24edc5eb13c6270c4ed856d134926ae4e489e713e626ac2b689749c630aac47b4e2f9c6238ba71ec0d701b2190406b802d04f2026472380971c7a393c2e489e69c7b38f43008e4e9caf4f1c80c80991cf241f47428e570c023a3a72bc0971cad41f646e85f913b540fe0c981f8a077036406a85669ccb0e547325039812e025481a5037812e02541c48380a06b0e1c1c0501981b203542b44fdf9d02172c7224e7981b2035c31f4e51812e394404c8e791d0218044fd956313cd3ede296898c9f5b109c95d91bc9f431ad430985590f913e3636c85670d3656d23f4c3910fd12bb657685570aa633a27a7d415083613dc6cc4f3f87123cf414d95e09e7b00dc0c5959e89bb105423892d284d7061426e87c304d60dfa79dc625085a54fa79cc2d91e67) (q (ReplayFast.packedGroup 6 0x15ce2b98fb3169d15ce62a8c850ae624a463d868f0c8e547c63a86390c6251846e786ee8ae73cd4633951f15b215cc61d8c6f252a07cc5244c858ae630ec2968f190d5131e646d809c985f1df41a24ad99e2631523f0c311159515ce79a8c6718aa32142b987c19e1a31e22b9cc7b1e6a319c3e08c490aaa135c2b987dd2196518466b8c748f83292462a891518be13b43f083690f8230ba3f0d3f318aa31ec347864718ea18e499a47c198aa1b5479a8c67225e1f043f0930322c6274c56c4fb3aa361864ab78c489f571d7c15b4113814e044a7d2c64d07753e6e230927108bd3c4e79a8c67190b146c52449158a5a4572488c0cf0acd191e79a8c550abe244448a86471f3631e427a915726ae457402f8421082231bcb47854d0bd6077408e8c750ace33cc26884cd2abd191e524852d18f23cd4633851b18f6432440d87e3190a18c43238c750aaa3c4c62446479e6a319c63d8c852a3e15cc32396609f373cd463385192962206c3f18fa50ae615547cd4fa59e6a319c26b8f9ba2ba31227ccc1ef032d3e1e2d394472426177a7b9c26d04713cd67868c791e6a3c348938c789e331a6c34c8c7b2ada3c6463a4f498a5614224e3c6d7071e271c6ee4f358d322d3e5a785f318e93c664dc8b4e9e2717dcab78c6e9e23189c9884f0d8bfa2d3a60bc51d182d3c2e31786311b4d3c066d4862d1b553bfe04f855921ae0ada77ac1b3079e084229dc5510a753bce08682149de3052c1a44171829605c2773c5572ca90d8e1b0836305fe08ca771cfc11ebe058c72042e78622487a10fc21f05cd3b4628c94b09d9b0e2c0e04569830a15a26efc16302ca377a761c1c703f13b060b181c723bd3afe0b593768e2705a43894ebb883a3812757c0f100764b849044ea7820202ea61fc62f187d25c615c89709d3f0a2c2d980832932102a74dc16b05f245e49bb436f822e0dba74bc0e3272d3a4e0de805703753a3e02e8059037d3a1606580d504253a0608e818c9cf30404392c057016d05c609a81710e4a4f3a480c611120139c634090e89cdf07ac9364e678ab21afa72bc391037539468958e949c9f52d41be4e47806600840a14e3f982a135c5f84e3d813213249c543dd8d821b141ee4e3389c212ba718cf791e56057c7364e2f83a239c26f6ce6f1bda3be40b68e009bdb059c0b08dec9c4719c433c83609c273e64747815f1e69377636b838f266136f6a1b83608a77119499b853a92f301cc4bc48a59b7222926d8c2af249e0cda697c60f1de108ae196822a9a0318942e04c4f8ce21dfa5e9c2a101392d068828b2284570e2c1154ab5823247da4f3c509089e1432115d32904b62f2411549e383c6159a4e9c6270139272608280b48957189c25549b78cee19bc1af49ab871e0f824d2c1db20f5265602d8dc0931312749d4495d8b0225724bcc22711910b5617b82d4846708cc139497580aa085a4b8c05323c525ae25a9262920f044448349678a8a15a24aec4c91de524fea1c829e8bbb17542ee867a8bb3174c2ec4931a87244ac1c2490785ee46ba482c0f302de01fa0adc1df02b523fe25983eb08d51b361f586cc91bb049469748d583920b8c38348cd811e0ba438548ad898a22b2464c3f526dd231696394c4917b03dc04048b189923a4a456c57d0acd1da62a291188ecb1d941d881c90ed122a62b88fbc8937126c74f48a59fb6389c0b38f489143059c0b6816f1de921f61c4887c913b3dcc733489981d6476a44ac4cf08812236446828504fe38ca446cfed0516390243ed11103b60df243bc8771bba0a0c6ed4877850a0a3476848739f7e513a42dc85f10b521964328fb9050a3882432c28b04fe388a42fc85f03e607b455a485f96de07ac55d485b944e287c0f78a049083159476180e6900f201c4ba8e2e903b2d045958b70900f0a24145827f1c7d15d60f994d10ae91d5e3098d008c071ad44e7425f8aaa4e820ffc099012e02541c286790a99008e01181ff04bd179e0f58321904a1cdc0d142979d7622320ffc1ff004617c44038321052e1d5c9e386030cfa00ac00d8143103a1adc2f38841026a208c43b8873227e55bc42f8e0710b5210645688a92ade190c44a88a108ca135c78588988bcf180c3ab85e6903b2274432872d826a179a301c093012a180c39688410aa6155c40e8eba8c07024c04a8e1d278e38f43018853884227949eb4841812600ac00d809502861cb42a98557111a20769e38529133d1cb6454956f112a15449e3889c8643201c01185f703fe21b49d9872d0642179a396c093012a04bc09a81b911490c869e3872d012602542a98551114a0c8470e841b237d201e01185f70056006c14b8143100e21b428e8988900f145c99f47578c1a38f44bc429783fe0e2c9e141ff83fe008c2fb85fd12aa23520ffc02304be035406581ff041a0a5c097838b1e211cb69ef80228643008c2fb8970852f008c9e382970eae1cb4011846506411d5e3ab8022852f4f1c01182970eaf17f4466429780460a5c396c5fd11910a5e35b81ff0046154414b83218bfa237214bc613004607942fe8321052e2312190c0230cfa192c40491430fe657b20ffc1ff04160c8400d802b0286190e294933e864307fc10593c7004617dc4bc886d114a26949ec81350d6e450c193832084bf17f445e41ff8c8603540658215041e0e3c9e3802301b2) (ReplayFast.packedGroup 6 0x64013831f04a632b2428c07300de0b1c44643c793d20f1c44780db041601c4037837110a214a445243c7878e0dc4509886b01b601cc037887925f60af44034879a21a036a435c019004a063c0a180270c8609621e3c3c71426009c00c80db126a09621e3c18f13d20f1c428818f00e201bc0128019028614a46f643c7928e01bc03980db00e2009400c835d078e050c78a88790bf6190c4354beb81ba033418f8806942701cc03780dd019a0c7c937880693ff3c8c6f5827d1e3d27a69b285290bfa21e445fc0db003201c40378ded004a22fc452499182960ca45f548bf8416050a45ccdfb04f637e218dce251e8e059c7e6422584fa3d7206dc0270032036c112807300de033406e831b04a6201a42ad1270a5652f20d9c07300de219206dc07300de089406e80cd064622e40d9885500e20c4445f837301b621cca6e886881b7036c066821511de083245fc22500e601bc06e80cd0646510c40348b9932222fc4c886df10de22e42f5886a917300a443f8855044a27a418880dd019a0c8c4c88c2b10de22e442e49e9a57a06ca4cbc38b2959257e08c853102ed0896014822512be14bc46f499186e606ca4afc95f01ba01d403985e301be18fa4afc8d712be262e2f588d292bf01d403793ea928340cc2e69096844b08940d9493b8d6e49f2493d0951f0923ee1c880b30c4e0b6a477c3910c4a55fa460c0c100fd22e606f80dd00ea01c4318864117f506ce03a806f005214a422e88c1036621e4210886b0bda21bc0d9802910ba14a4039807110fe22e4af1885087ef1604a2a41b391822154038806f036627fc3428db907ee24ec45c899087ef01cc038835d2bc60e4c1fb89e89173215406e80db067e0e541d6895e836701c403781b3114a1a1629480288367037406d80cd00e601c410a852903660cfc1d6868500f701ec7bd468581ba036c0d9833f075a215428e807100de265c732839502ce3dc20d9c0db019a0834038806f042a14a46f681ab036604bc45c88fb12821a14477832727b6147449348b981b6033403882150a520794039835d14260e4c28395e30842272c7b7851d1172262a7b7d31710a9257e038895f1ee2144483c495f80ea01cc038895e97f73dbc834851120e1257e5fd8f8092b3096465648c1a1ee00a242ac85501ba0334039806f11820c8c48b494780e601bc656485592be00a442a894706e525461438e4a928f037c06e807500e61b7c29789510c8218c485485cd208d215642a915312b121564a3851d10a9454e36f89510be623025eac20717a9453e02f96b0a29713d48634edd86f619ea373c6770ce619e42f296c90dcd3ae631184272975310e210852d18861aa2607c6710a5a1dfa5e2c5a922d210642e048b7981e2f12443c887116d3ac6324865120e1221e443819903223ac2077c0ef1dca03f476e40ef81de03c482d43858a8a0e122a0c08b01223ae223ac541099211d21c2c32d070919563178654a2770e241be46018c0223fa650c689194144e6259848509b247240524ed9811e022c0488ed8a26f14a42875131a1861432833c51120cd425684a8511213544be6c68da51b4250346bc4f6780da12f48cb4f459ef23d147b34f7f8096102a58bc4fd162d3d163268f7e962f13ec01b45d5a122193482e45d380a6085c068939d1e8a089c2ea85d3170517562ea8b1700a6085c068939d044e53bc12c45d580a6085c068939d1e8a089c2ea8b82a25b189c7194fd396760c3c5ba4f4580a6089c21082589223034c4884f378c92192c72f4e4f9c9e07140e58f449c9f3f4c79b401182ce00421c2ce4f0709449604b9136a1fb0e1c1be4bcd8d66588a51dca3b16a6090c1228bcca16742cc325906aa1b736a42f58da4a1af103c6b942df811e0b7c3854f019e163c02853ce11243a0f5a1fbc3f72a71428e98e84771c8e544a844c4cb285941f630c8822a0f713e40a150739cc219d48de42218c320882828c3112c1d41362cd84051a0140fe202823b1a0140669e79013aaaa1dba6f0c1651bc1404630c86171a6d3ff630791429ff34314b574fe581ea0a8a03ec0eb00f923ce2a981a30e661cbc89a913f11e53f467e88fcb0c963f927e8c6510c923f427fac61716fd33e605881429627185c3078a9e952f185c53842e985da0ba480746478c8e33e458981eb152d056e092815a99431a2c3428ca09fd721d434b8cca95e707145794713838a1c4a456c1e311593f7e1c795609fb7183c8a54e078aa2381a7dfc1d7255d32160188c84847b16c411e432b8a520caa708c4b91c2123fe24088fe9d6f1b5c75b4fb982224a727d9c093243139fe0758e7e9b6f00ec6db4f358996480a637c02f18dd272e35089ca9cf306c473c475581161d52759c1051d653c6635995c2855b01bc1564f138d6e5432786c38b20e537363088dcc9aeb1a0497b4d638c364ed266bc6990bc1321600e8d62949b1a045264c7b8c3e540a63ac1611ae931be00d917293971a144e54c678aaa4c8a62fc32f2cf5315608092e4989319f43408c6098770404a704b4f80ba454a579c0ed207d2b660a1805f26ad149e0e5852694cb166436084a68f4f0a943d34a4983b64dd217ec2fd25f9284e33894f2925314ac36985908f83050409f8cf28ddf0bfc13b46478c8e07b40f98af28c8f284c53245738f823cd463385730aaa153c624891518bd))) (q (ReplayFast.packedGroup 6 0xf122ddd1d51ef50f162d3869d288e178421f8e9486c7528c36096690b323e1c2cb42738bfa0f148e382730a3e58e2139c3c504e60d8c2e989cb235e16ea1b1c3c51ef6108413986a1208e16fc2e185170cea1b04362850d239e0d8c6868373223a54aa139c3c51ef609cc28b8421208e498401a918ea08f16fc33a850684e70f1482389cb04e646bc2fe85bb9ef60f142108d0d072647142dd86c50a1a19c433c91c986ce50dc1bf51c59ef6108495d51af8bfa46ba6dcc6251b7146be097823b078a5694701c5f1169909ce7bd83c5208e10849ce827301c203943118eb90bfa159c8cb85f1238a380c5d1854f173109ce113918f235e09ca898d69d06c63ae2823cf7b078a108435085bf0b8619d433b866f0d821b14312850d06c60dcc823913106ce046c8f6815524020f82823c5bf0b5219d4823835708b626de072844086c719bc33b867506c6046c0aa80e103be26da8e3c5f1145547164e585f1176e2e8c5c786b3121946be0728f43257d44c61c983c1100e34368988d0d0c5e17c45d94bbb8d6a2eea8c7c033004245a4312918ea26317c45db50479d7616fc2d582731e87034407284e8878b3dec34e85a7084216fc8238f7b1e86169c21085bf0d3a116c21f843d2262178474a867906620f12898cf7b08423d0c22d843d0b4e16fc8ea86250d8a1a74011826d2256433c00e83c50cf256c489851a38bfa288a74ac69d23f646ac0128e94a08f014c10b85d325a217827c3c4451f0d0f160119046877b0ef41e2426f84de18fa7a1cf7b27ea3dec8d185a72ade13a406892d11e8653bc22484430b7e46a499f51a389821314a77519f8aba165a8cdc01d085a45e68cb91789ccb046c08e8e64a32f451401185bb0cea19bc823518f804622fc60085ba936f16ac13989b6a2f72bc40f581ef152945e601185c30b7a45ce2168c0093cb109c4f28e60a2e30bcc1ab516f81a6038c1094e238ba611723b5c41112b117ee30e876a8beb17ec2fa42339c4608ca2facbb10bea367a2fdc5ed0bf62eda8acd12b22b1457e6068b469ca30cb41cf809d1ca14566ae581892835454e196839f1ca3572c97d81d91ca144c6891809d2295449627a867aa1eb10f4867c43319b50eae211846100a2143a1d4c3a90756039a861c0b11b3142a68bf845aa12b159c0ee854ca0e319d43e08508a0d33de40b18e6c92630cb44858dbd126138367068508a08f2d3c286503387260aaa7fec1e301cd3dee2fb8f7a9ff3134417b80e69fdf108c9904eff8c423bfa7e6c5990b2a15742b7493b8c3224ea7bdc5fd176217f45c68a292192204c8658f7a9f0b09b486c4f818726265a7bdcd911759243633e890c84bf186412f4f6f8a322e3279fc393051e44ea486c90d1e7e1f227aec6b30d953d4635986b51b453d1e4e78b8c9e871a742f090d9087e18fa79fc64f0c8a561a1d3c3a701cd3cf63f28bea9e474f3c2b9407580ea4c6a78fc3911e2b02cc0de4f0d8dae082c4d549c784163c144e38eb69ccb24c41b34e4b83b20d9a3e7c7cf0a7905c60f6851b02e138f621985089c4b380c56c4e2181a243d20a6c14d1c423eec0b38f429c4305347104e1fa59e0f7a4c8c6971321036e1c880da9bfb48dc1694a69a6c629a26f5c3291ff9377e1c98e70803300648984dc18032449258bc019162d2d3e00c8b4e9b7300647fc47c180321f02524c0191491271e00c89c69aab006471e4cf3803233ca69fc019231d265600c89949193006446449078032241a3f4c0190fd1349e00c8f3e99b700646aa4c2b80323cf2135c01904d5300600c931e90830064420491f8032247a5fdc0191bf92fae00c95e09427006494049638032258a4f4c0191c3d262e00c8f0c92e700646e047e580321f924acc01919b50d0600c8340928f006469348df8032560246ec0192955235e00c959e91a70064ad048bf80324ffa447c019282521fe00c921a90f300649c6486f80324dd2435c01925d5217600c931490a300648cd484780324a32342c019251d190600c922481cf0064073456f8032433a01bc019006d10ce00c90c287ef07bca45436983d60eea12ec465121106ce3b691352ba64f3c11d812f11f636cc182856e81bf189cac840dd848a167419495ef2ab1036e31380b305b103361c5843304b501d61fb915680e7192c1d940718032541c994829b162d01be0e881ab041900a600c8093006e430c69f402784da3002012c8dd02a900660148027019a036c039807100de03741b4801910ba211c36f9451004a01d42888f51051637ea03ac0db019a03741b4801900521b7ca2888470d0a009c039806f1c960a2c7f94025804e01d4039806f1fde0a2c7224019819a1a1406d86d50d521a643388029004e01cc038806f004a0064283850902860e3cabf820b0e3e313c06f88070366497c03c8ddf04b9037e4c588d681bb1a1406e88bf0051037606680db0daa1ab434c80dd01be19048aa807310fe21bca288972804f036c06686d5004d033606688df0d0a01d4037845d084217dc46943c78dae0e3c8cf40cd819a00a2013c019004e214412940cd80e601bc0138019019a094c5f540cd81b6443406d83c7019a189443583c1260a0982435c0db0dae2144039806f100d214606d838d0032009ca4840cd81b61b5c039806f0032009c066838d0d8e18944288958819b0374066807300de) (q (ReplayFast.packedGroup 6 0x1a2c32786a310261ef4350821b0a9e19f428a812f295227c228ac14b0d16143427585148cfb314c8fb8d448093193c02491db1525012634586a3102619f410d85551a2a34cc622896f12da012210dc68b0d46204c33e8c65137a27046c58d4d00930ca46eb94a9009204c410d464f952226822bdc3c50bee094c277868b0dba1a8cb308f091036193c7648c192a36362c3f1857b072202ccafe94a88dbb13bc1e285f714821b7464c89a10a3e2c4a36ec3c509de17dc764867d0f9220544f989cf155513be29483c50bfa17dc139841d0d4228a41b88c171719086e3bd814b22820d2410d82ed04d21d2c36e85a309de1b9235dc5ad087a103c27d8dee878b17f42f8886113d60f14210966904761cb435a86bb0c0615ca396c3c5084255bc2f885fd10c227ac396851714824d5c6458a3f0a3e4d52396c5f10bfa21844f583c5084259a411d956f1bae4e1482b8b48878b17c42fe886113d609cc5d183c51c06108469c8b1923ae1cb2430c60f176655bc43049eb804627ac2d385290842214c3218c4f27ea411c362805d235245a471191e30bc210fc8d58bea94cb2d0c2a88b4693d717f42f882730d4214a41b8841d1456305c5c749e58d821b0c169472da952375c097823b0a1a19d42df4325858a0c92322ccf3224910760ab91b909f21422129c41d1c0610741e282530d4227c42d385290c86313c1d58c36883b0f1412986a10a5227ac20e83c50a52094c1d5872d0bfa17dc3228c888e5b14a420d898d22ba118422b9119239e299220ec2730d4217c42fe841d04c22ecc5b084210d6a183c645441d8bee17f41e2852904a60eac1398645145227945c6872d0a3a1072396cae514a6328439649eb84c2214c32184212a0a391c941845693cb3b2467c8c188c8b14a432185a7189e30da20ecbbb15fd0f161e285730c1e1ad4129841d189a2b442fe8b49139e2d1220ec9eb078b17f42f8825304e6191420e8c4d238a0f146164645883a10842d385bf047655bc9fa8d5f0bfa2b7c301c4210bfa09cc3018b5d13ca2e92301cd750a32147c8d1441d84e617dc56b8d910c8a2b5c3019435083919162fb860f0c8a362a301c6031b46326428b915d2da5368e39686032c862a7a322c5f70c1e193c3228da29b2309cc2fb8ad70bfa3b245d68ba10d6a3d1a6acc46512a532ee31384af094e02c4055846f0fca349a626c4212ade188c89490a9095d2b7e21082732ade59a456f823b1bae145c9ab8c6295af2b5c57e4c2d88422c665b08bb313cb1ad4645484f8c46279220ecb192c862b9200bc0170f36102a129cc2d189a1074b4e85ab1d76188c4278252989b30b46268cbb0bfa318e62c8c63156d32fe2a78afa98c7154455c4c598ab2154c5bd4c4d909e357c6168cbb2ad2108433e8823219644fc65f8c8b0ae636446268c591c0e318a65fc5fd04e62d645ad8b571c0e2d8a645c67d191532ee21084f521464f5c9cc4c8b8d7e2bfc19487790a2e381419b4c2d909e134c1398c191ea217dc61684e119162b5e65d8ad70aae319265dccbb083632fc4c6915d025e52a49019434997f32ec28b91f929522a4c09a8b0e997732bc2ab8ae49917322c9098c9995fe145c90b967c991732fc6578cbb241a3262616c5f70bfa30b4644cabd0ab22dfa616c84f0bee3d4460c82730cfa208c8658c890ae630b4b0c8c729913322433e884f0bee30647a88823219617f426982731ab259f40978c8b226d356665f8d911975322642785f71ea230641398c88991710148cb4c898cfa208c86593992146322c57f8c891b1658646c74c8b997e32bc6458cbb0ada3292427cd592412213a5ddc6b31775356642784e10cfa17f42fb8bad157a2dfc5d88fa10c5e20d4a4f4ca199321474529490d823a2b62427c90d04e632849fa8e0304e617c42fe8b6117462afc4278a2a921b17dc2fe8f6f1219322628c8d591a2a35142b68d5c921b09cc486841b0bee17f42698c8923f22e82644c27319423d442fb8c891e1219146c58da39b46561c6ac490d8bee134c57e890d2425180e6578cbb0c063262486c5f715fa3b241398f5119422bfc65f8caf121a326290bc12f1319484e2b98c6518a631cc906c62f2b0d48263128852a407155c2a98d6aa3f3153c2ab8b0915ae2b948fbd347025e52a267cc41b0c4e456c4c6915d09ee13e467c8d98a1474c7425f90a2a15327bc85451e7883612ba8efc42300ba143a864c143006e104400c4f9d830200da6f8c1890a99061e1c48033003a2fac46b8299030e039a4f9cd4d21922a4a2f6c5ed14fd22264448df113e63e728edc55514e1475e28f855514e5466eadc874f08b9094e8cd825299135494b324adf95be155c2ac8c88a33f08148cf4f3d870e3cf256fcadf0aaa2b8a8e3c52922b93dbe7b78ba09ea31acc35a957d1ea1471655f85591701326e344868b1935223e1c88181131606fc88881bb014e16341e59431111d34e62138d38a35f48c42cb4ddd86e237728cbcb35175a2af45bf86b50929463e89e8ce321b93e1e105809c9d7310644ac4e239c46511a74ac05900ba0702701c5fd1c05381611d90469a73188c75c8e05027e465a686c5552b45272e36b90e4878b183c30c8d3884e73dec13983c510a6190c210852927ae1b042e9c4f724c216ee8e7859909ce46721e2cf7b04e616ec312864308424f5cb3486792352) (ReplayFast.packedGroup 6 0x15546a04c9d940a154c5124afb848e5b6a4e0c9c115f632724e7c5b1139d45ee3178572812f025c04982d6923f07744b3441f8162107c896490b873e242a3b5c76b123d41ee8ad907b13194566361932a9c67106c7194ec180823b0289ec6c107c110f601a9550880710f4201513989c2106c977852927ae44dc2cc88b1231612a2571cae30aae44e25accb590aae592a89cc54f15c144c6359876ca1cf0ca43599142906316c441849c1960e2702613c5af184d2bee2a78afa98871b5c8cf4c0f981e310a86dc4272261348e30c8d22a18f1adc95b47cf8aa61f3a014c057005109ae1c5826a9ccb0cd473250b3875e45ea854c6d7231d037634080dc921f1a3c4874e259c4a455a2ecc5d91fe9428e1868efe8a6f13b429b505781364372753c3791c39397636b8933073e397497d40bd9792159a05dd3fb24563a9c05e80bb268e3dca823d2fb2b96062c8ac5037861a0ada818c39302910c0e18183e0a03b091c59b50078c4a528a7fac32d23913fce078913897d72fac2cc4feb83162f02503c675140e14327e9c5091c1a563a62dc32d070e0e7c97d912b18b53dce36b91ae984f0cbc7b9498b984e47cc1ae4413884a104c4c5488f91ba256401b8505111d3f2635b86b517353efe0c284011782340275ccf3b1d713eae21096689f433eac3ba4f8d8ab2124a7bdc1dd01cd392e72594389edf4eacb544f518a36458a7a7c88d223e2f6271cce391fa53d1e2fc8a2e9e7345fc91682d69e372a3c2328a769cbb0af478645198a3228bc5c8851b174d39168ca8e4504f6397278bc4d7144138e61888e389e1334d46bc84651b41076e17d81db218d3ac61178f609d5f53ec4d54e9f8bf22e12740c5f9177119b634b866c864b01641924b7b8c3234a251fcb7b147d38e61868be49c4718647fa4e059c0a2c342a88b009c0b15642a98d249c07186c30b8b349bdf167c2d08baa944715bc2cc466d8cda4fb228fc51f193e1a4c661451f8d2a1a5c6b04019a682006228ccdef0a3e14645114def971614745134b7b8a9e15545bd4de98c3618645f84de79642155c6cb46e58b3e1b926ebc60f2a41374656685571829368e58d85571b1902d600f80b488cf119c7cd4d91963e156469d4d7588ca3c4a6b3c423268d27266cc8057139202d425380d32ae5357e01f88bc98b7316c1bf445988b2129a58ac1f303d62c526a8c61d0d7d2a065408ce890633c6c4184d33942a155c54c41db81c20a7c0ed4d2786fa0eb40edc37d03b60e0a68fcaa90c5e2ab268ec34b14cd33e69b18c812631336e0729594999b172c2e49030880719e42014c2f8d221b44617883693af1acc4eb4cc19e720b4a2fac5f521b532fe30c86171a69328636986ac952f186454b4c9d8aae3472531d17b14c5326e780909299335a9c2a44c8d87b21f0a645cf7920ee0d0c8144c8985e650a2642c09f1aa1221e4438dd0989f379c13d8de897b7313c5164889945e2f6c5b24887910e09f44444c5ba86e0d72627ca27144228942b68a30989b40ac0b38f5e986f30dc2e585cd210930de81285c9205d25464a894831c720a048004951a03a25447f94c2d81a2038410742b9857259ba615d1ff041d305e07981fc97d7130c2ca487390e601e443b44038cee100a5edc14b17212f5608784e8803300647d64593a462164a583c5550aa21564583401992aa109c31190071b32016400c8f2f016a034c082847d22512f0627a8ad795ae0fcc2a64afb8aa6154457d4b599576154c5ca4b45a6d633cc66d4b2b91f65004a4e84ab0452025c03083f313152c664f784a695c72b8c2a98ca29627025c04993bc961f06142004aff9f5a109c797825100312be636c8f1095df025c04982d880cb0c9c03246a389da1a8a572c6250db2439a22cc9ef08b121f61c4887c95bf183c3e4487d86660a6c1c1887d1d012b5e27a8d6726312b5602e94ea95a30914ae94aab884e4d5a548c30d17b52906787809c940f050409f8c0093e70a047e449eba93a25cc25549cf965620741218bc08be3576c2f8412d82ae0564092812c938332fc57c46038c0656aca988cf4937b24547a741878056061a4d0c6811f4101c69f3807092df0e345ea46898d123faa3d3c0eb0f4d1a8607d86a092db1b5c89e40278b5e009a4b1c10f1f7d15060198c8486b702342a0415b86b6056a491c4f719991d4635a93b680d701ac3a84901a366258a46ac6b31245218601f8e9e9037188c78b48158d6a2402409c4851d5d0dbe0b6836e8f7b03e446a476581f21d92396c1e31f1914de2a8853683ff07fc61546dd8aa2316a351c6812bdd1a8625a928a8cfb40dc693460395de283c0f98b0e8be3281c56a457b804202c402f8d988a2b347cb2944ef8a0619ea031c0af00c50f1675890b284a714a41b889c6843732744534065851e4442024c04900ca17f47bd85f110c209cc210852910a64d5c8238b3f143a188c5ac8b5b04762d5c28e85511ae901967bd80490be209cc1298d3900ca086c6588c8d1982326c2aa8f08843701947bd82531a7210842f885fd10c20124139966904762cfc5ae8b570aaa35d2032cf7b084217c42fe8861009209cc28b8a41208e4d5c11d8b5b16ba153c301404980920f147a8404989de0f142fe85f10bee15ec32780490836086c5498a470a9e52a40328a88843717dc2f885fd078a13bc2bd80490836)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ee36588431afe0ce41c6837f02e614ec6d443438d9605f481a91632182330c780904321320d0c7c981e121691d6e6d486cb1b2650346bf8843030a19e464c46cb8672458c661839307420e8c6d48691245e36743128da71e16183c45388350fea1b2c58f875b051e55147ed859b08c6369c4f691951a7611946bf85411b711d6e19c86251396364c3e8860f22c6330c34886b313da1d6c0738a4d0cce48dc12d8679222205cc0c287f91afd48de23184c9281a541c6bf425b867227b412d8d7f0ada48da526c7f522c6330c63b83290d020ce44f6880b0c0a13ac2318a4d246f34ec8cac8df09551b2e8b18cc30d221acc63b868106720e348ca86ca949b118c63b89a108ca2c7c12d8d7e8c2b13b4526433986722c7c60f91631986185469d809f18ee2ed4768c61b1da1185630a8339163e364c8b18cc31f42367492c8c770cfe307c30d85570eda44d48bcd3d3154940de3408c769f43109c31191791c563aea30ac6d7227218543148cfc9da32c8c12087750ebe40da30acc1f1b4e185435a8c770d021b5c19c916319860e1c92b8d91249d0ce663b8339013a1b5c7d043399a76458c6618329013a082c1c78c1f1b4e2a9491b87d324c604bc19c876f0ef635848b18cc3065245041c98ed102e6061492d5263837601d46b0817324b73e7c6bf5237a2c648dc66152598d6636a2927c76d246f44d45918bb4a45f17e45da522b8c1e369a5f9c54f104a4f843eb81e517e546562ab90eb1b25458e97d8da7051e31dc5da8aa522c63c043079195163e04d467e922b1b22188c2fc8d9ca4571a0435a87510cd2450a8cac39f2b964bec8b186d71b5205cc6d38ed513963c346bf82bd0a763e8469d5163954a35846c9851b1b5231dc3408da70d6a572c0b9860f199e3b9c41a8b1f0fa23b548ec8d7e8dc70e7c9d586e29f43329c11e8d9c981b3c3410586d7071e3a4c0de8103181a0e0405c82f110413b46786820b071e06ec09781bd0206026c74983050dae303460f80b90c36329c6ce82471f420cf2606cf0d04160e3c0de86d705961b1a40bc51b18191f765d08b8d102e2af47688a290fba458a768cba1245e2e3240bcb8d102e1f763ee90cb2455205e5c6919524562ebc5c68ba1106e205c768519597422e348ca8b7f118e48be28d8a28a32b2e848ca8b8ca457333c5d65195922a2e5c514851b066142ce0799180844b08944a84bf1970a312c1208bf0a0df5664a805067809e497c87784e127353ff62618ffca02f007c9554ffb811e4a62779c0491e013006600969c921714c42af4597920e13442cb46e39de6242a250c4a10dc53f0e0a0843291e707b447944a19f861284b3b8bca9f872ebc2508c1a88570a6414d842b068227aa7b6c329072a4c32779c38719af0cb47b78ff48907194c241860484371a4410d834497c3339c9494b35966a2dc41868be092f33db427c86790cea19c48939431042214b4354850f0d821b0c0df817d042a3bcc068863f013a335c4bc82da9edb19c489380d5019608527a9c251049e00da794c36b0d360dca77bc0f30109390e721828d050a405a721ce5b0506390a722c06d012212e43854e358d8212ba707cb7103e62e824b5c5f90c0510264b585eb0811273e45b81f3103b273c40e8c3904822f824d5c6d513552bc657890b303da33da6fdc681048252ca6fcc6d724ad37de663862f1995379634094b29bc314a44c64d8580b24e6c70782cf21dd095e02c82cd04ad31d62598481104d2a6e020807f1d4a03cc7e14a5f82ae056400e80cf042d09ee13d906e946b0c341888a3484f7419c7b64225844a297c54d827b1c8a14446fd4a9b9c6a14446fc4a5fa32a0a1c14094888d7305b435c81671ded22866c288a114be31d40b58df694bf22846f08de494a32a6c528839514bd37fe806906f04f64112112cffb0a223d4c1128dfe936726cc53e4e55ad8e1422597cf291caa057c7b24a9195222cbc1878b6a95230c44548520b81ca482a90cc1c1243206fa912cef301c2472a897c22f29f60b42825d04b28712e2e5ae814b17153fee7228ffa96ab2d540a58b6a99431a6c6504fb18d863ec40df81d114b5018e0a080629d433a8451e4d4b8ce2352a64dc6390abe326a386c4d10e192cd6188830f16693c26784912ea44328641878a1ea43f487490d93d6984f0a6c613417ba75605ec1be48198abe3c0440c521d8c4a16ac12785c0a43719d479d8432a33f08b48cf521983a23bca90bc6b7228d484e4f7931ca38f154c2ac8d79238e34d26b9c4711ae545ce8b98a069b7b0cb46de837ea41b1a045a54d7389f635cc9628546a2bf28bc5d38ac31ea22e4280fc5f9158517ee33f85fa981b4764aa9934a9787047401b435d974e155c56143318836527497884d3203d090e8af8c0d04862f0a197c679065e0cc470685090ed6050a119c69b04660d7257dc6b327c128ce57d8a19048a28ca904ce471245480ea12847aa3ff305451e81ed159947e636086c507c91dce6898772a3ef05048a7850c991f323cad451dba86e32628ebcd930aaa34ea6b3c1411acd472634789d69a9719d433c8d4aa38b18bc4eb50c789da431a8d9cd4712b210a40a0850ea35f1acc8c951a98d2618c44eb501f88c6407a8d1d43d0a0d467e11b8cc0960f0ea40c349c1960e2702454c8a92015465e27a8c9880c710a4031518f9b36) (ReplayFast.packedGroup 6 0x1f4814848d15aa405408681091c821dcc324902f21e6408c03e9029091a40b407485d11162409c25984d919bf15ac48847739f821ee43db86f50dfe337c3b94d7f8dea330a6b0d1ed1ebd357e0848d08954b01dc0f280cf0dea2a9269dce41195a357c7f64d219da6344e0818d0995aa405266fc077019e39fc8688ee299870a346db4c7780fa40a407484d9090a307e7698103181b194480a4ad580fa19448144a6385420aa41528fed25fa403a4f6c0691ebd042e79280a5976a409a03ec111020a042c80a8ed31c82298c052828d00f902960878fc113da1bdc3a086f30dfe1bc43938a63021639040878fc1020a3b4c088901501d20294792819903ee1e9c1d8900f20420de43c4d2511f4d02963c486f30dfe298c052902f021639040828ed30222405456a8af108fe466a5dac18f03263e9c08e94d6963f545c7d34af191324aa415082a505fa3fb256ac6f30dfe042c72081051da6044480a902715e2409422189172046121c96d8dcb25520a8415285b11fda2b548074af18de21e74052902f0216390403381051da6022c0878fc10222405425c8e910f7a1714810928520590bf617e900e915b072481088ad2059298e0858e41021e3f040678a62814b042c72081051da600ec0878fc101d240b4052807f149b3b8c0b491f51e4902965269025097a40b4088901505ca042c7208067020a3b4c045810f1f8203a437880a50e0e07147d34a4d949a11248154aa59cfe298e771816912c5293681680e90222042c0828ed3021e3f0452690231c8200ec4828a630de61bfc80a80d1014a3e9c0c987a70142403c15092fc814b1bcc37f86f1149a408c088901505ca042c7208067020a3b4c01d808b021e3f040748aa50f7a1c1c81081c71ebe02942439027077e063c3d38af0814b02941528af186f2403a552c0cf01a2032c25e84bb204a409ca1185450682443a531c6f30dfe40547f692f52552470c7928487031e064c8138fa7023a545c8164a4d82224054172810b1c82019c0828ed30076022c0878fc101d2110c81284bd0f1240ac48286f10e0e27b60e281c713d73e9ca1b8f5e92c7434479247ff8a0a3c923c4d02d0afa24423b9d4c11e491d6e33f92f88d2b1a541ca86312a2112ae6aa885109551b2e0f092c48d7b0c3cb0a4663a31a0d0a29ccaf114c50d0e30787508617432c667425b82e650ea03ac26106160e2403a90d504b61b6403a830b13da3cbc90d842727ad01d681b8da71a7636a435980751b2241f48658da90c5e344c364430b80ea2c7c18585531afe13d435e8c1f04b634241878c770686367466f86630eba1e24af5434398ee0d0c03a8b1f0616364460f825b1a12188c2138aa503d653243c387712a6e170a1a1c075163e2a9409a8c7686172ed412d8d0900ea2c7c60f830b06860da45524343983e31dc34087870ee24e9c3328f0680eb01d404e825b00ea0d0c215c6d911b50d0e6d380751b2634ec29c84050856367433f83428a731b2c29c43438d6a0d0c4a946cba93a134c97880751b260e2c12d8da72b5e145c365854f1afe061498d89631e291b2e2158d9d0d6a096c30b867f00ea364c684937903e62a9229cc42b1b3a19fc12d80751b26342469d8d61154a07cc28d925904bd10ae03a8d93085634ec26b875b0d96027429c828f206e369c30787731f7e35fa3b9c6b5104a1ecc232848f209a4cea3adc075013a3c3c8eb46cb84b6342403a809d176a0c4463b823b0a720a3c81b8da70c1e1ad473887c90d7e208c1c987870ef21f341dd95d3067a0cdc0f28cc3025e19a44cb8db31a42182a29cc075013a3c3c12d807518ee1b2c6d3860f0d6a34248eb8ddf0a711b2e12d86cb1a1114e603a91d71a76027481b8da70c1e1ad46c9838b06fa0e0463b8677065a06149d886bf198635fc3d987792ba6119481f87fe885701d412d95d08687118c23293a31afd01d663b838b04b634244f6807507260d0c6bf8da9072a330c196837f06fa060421585511a7614e46ce86550a5246ca32ac29b047914e64f691732d3d10ae1c580750726096c6848da9072a330c196837f02fa06041be834313da14e430c861b0c2e34ec60f842b1b3914e603a83930716096c6848da9072a330c196837f02e60d0c6bf86b70d02208c89f96750a710d0e1c9825b1a12265c66183951b5101d612d8d090d0201d432a8d7f24b20d0c69d8619240e0794a2a812f22861984340882d1b51195635b80750686195469d46cb86222ed232acda71b5214ee2328654868701d4340825b1a120d2c60f922b06731a049038e710d7e079418287791b66375447d407580ea307c6d4825b1a120c3c1d983390f0901d603a8d3b0c4e02cc71940758d7a15446bf8075274635840978da908c653c46d38f0b0ee6504441a866928a50ce6865877284b7496463b825b163e458c6618681067227b41a1853b1b26155c91586bf0ef24f3c5da812f0bf22bfc6ce453b8686491419c4343a4b231dc12d86811a76364430c910504b62c7c63b916322f2330a12dc6cb0672096c18b8f0d1b260a64a008d3b071a0e040c28d7f1b5215b46d3425b8d960ce41c6863904b6033c071817d040230346c98f151a7613a426b834284b71b2c6d391631bba14ec33c8da91b261d6c231825a8a771b2c19c838d13da0df41bf829b03021fe429d8d3a8ff3189c46f954913d5)) (q (ReplayFast.packedGroup 6 0x1f47e083d107b20a8496686fd204203fc0ad82e9057a1b1a0add02101e2022c38381cf039a27aa094c07d1f824a6c81080ff1c82019c078808b000204a40c78e4d0dfa1e4418f920105ba0bc417b8707201e40bc0e781cd205a18047af8fa7204e048c1c29362825301f47e0929b204203fc7208067091a03c4045800102521edc3da87a9063e0b7417882f70e0e403c81781cf039a40b43008f5f1f4e0efc8134129904e15ac615401b802a390480a8ed300361234380880f2552193415082a51fda0bf4817401ba02a35fc72040159da61234023810b0036014c0288fed1e4a16cc094901517b24aa41268701002a07d2094c48d008e01f47e080ff23d61234078807d1f821c043dc8e4d09b2063c0ca856b1c5e3e9a07fc4b7205e27a4816407d800201f472080ff1ebe05748ce8f248217000410b4017a45a4e447f6900f009a16cc10e801681ff01f47208001254202a68f9902c80fb079403b88b12059011609291ee800b12345fe8e4c800340b4002807d205203a443c8fc1132a000481180a91c82298c54d80410de21bcc37b87270dfe1d040858fa7008a393413181f91da615ac081910f202a14c41d881772042046411a404581fe3b4c43c8fc102163e9c0c88f2500ae001408f80450285042e000902300fa21e40548a631c822a6c3788791008a001481480cf02520634a8b889881ff0004811807d10f202a45318e4115361bc43c880451f82001481480cf03261dcc7d390270252063429894c48153011443c8fc1000a03fc76980a903323c94028911a81530004811807d205203fc769800510f23f044ca8e4d0dfa1c9c054815b06ee48c47af895f1f4d02a603e902901fe3b4c00090231c9a1c0c3a08109202a011400288791f82265433b867301d2033c81083db07622ba40fb802513163d7c0a58adc808b0004811800510f23f044ca807d205203a40c780451f4e02a408480ff202a3b4c70e8047091a39348b087030e821934817874320420f6c1d882e3128607ec4158571096a40ac2269024815301147d3818f0002408c00288791f82265403e902901d239045318a9b00824a9c37886f704c63b4c3938741020607e480a856b0762443c810853102b605dc08c8f5e808b063c0009023000a21e47e089950cee19cc33c807d205203a40228e4114c6019c54d92a70dea3b4c0818a4d0152405476e9423201e409c25982de808b063c0009023000a21e47e089950cee19cc03e902901d2033c08480ff202a3b4c023848d1c9a1ffc38187410c9a40bc3a1902107620b8c0fd84d5004a27b44174001821639040008453205500060858e4101fe3b4c0849015000a21e47e0899500fa40a407480cf0ae201140c987731f4e409c3ff84b31fe60dec00080070522403a022c1790216390407f8ed3000a21e47e0899500fa40a417c87450f76258c02283f107e6409481384850d41258e03e902902f221e47e08005132a0be439e86ff0ae2042c72080ff1da6042480a80e9250e028c4b1848507e6409a4cac1c9038e408411ac15b1ebd011607f8ed3000a19cc33c80cb008a010c7f68f25023e0ab20bcc8791f82001433b8673019e05940128f5e821721e47e080050ce601f481480cf00ee298c56a8f5f038e05e481585710d5e042c37b86fb0e821eec92a8235204e1dcc7698103122e1ef60248a2e8ee706643b9423580fa40a42598c7682f321e47e08ad51ebe071c03b8a6300ce001403e902901d2111481284b502f2040c80a8bb50dea0b7c80782350f7a024404690271f4e04a44ca47bd800a01dc43c8fc1088a40940bc8103202a019c56a8f5f038e01f481484b501d2298c5da86f505be403c3de837520412ed603b810a8f7b01dc43c8fc1088a40940bc8103202a01f481484b515aa3d7c0e38a6300ce0ec43de873b19be305a56ac005024a47ca531c879000a19dc33980cf004a3b8a052c0a5189921e606580d301a221e46844963800a032c1548fed00c2237244cc53111311ffe00286770ce619e415287fe9133531481347ff9dba403a085ce411cfe3bdc7698103122d02960af87fe800b34846af8e41000a40ac06789630216032c069902d01a202947e08879202a357c7208a6311312a96259902692c731340b68962821711fc816807d20521214813848d130e408a052cd5f1c8200ec002902b205a01f48148571120a05bc37986f70df61bfc3a087bb15e63e9c0859023014a11fc2428d90814b01f481480e9019e530405184d91e4a12cc052410b9abe3904002902b0076241437d87bb0de61bfc03e90290ae240b4067848d1c9a31d4a60810a8ee72ed47924005a05a1dcc8128d131da62a9456a902300fa40a4246800495ab114c5524005820e3f0403e9029096a03a40678911246215ac29884d90f6e1ca43d486ff183e3844a608005204e3c942a28bb523ea3e9c7278176954b344c3b99025205a034c0bc92391f8105e67698e41007601f481484b501d2079455288b10e021cac39f87ab0f722b54811817909b22bcc23f84851b273e9c6c8cdd3204d05e603e90290ad6443c2988c1f090a409c2a28fa7032607140bc4c1f81d2033ca6080a31c22042a56ace7f0de61e5401d848d28fd2936081901501fe390403e9029204a12d407480d301a24b642e2864d0c7a40ba458cfc1149a39023b9c07d2052307c06984452046) (q (ReplayFast.packedGroup 6 0x8160518f5f031e081423f848d090e40a4813902d0a8a5aea102c047002a00040fd80c7810e3902051c047031e005c2b58015018e1444812902d040a06ac7e08ec30e7a1bfc051847f090e508c81342059f4e04640e584cd002e011c0c7856b002a081405186fd0e061c9c3a081771d8614c491d8fc0840b026c24690290b0a160c70e8932818f005c28b89c7008e063c00a82050f461c0c06380a3204a11fc243902721e214c41078fa703962ad2107d423205908160c780170ad6005488487410a4e3b0c7d381ab1f81031e1f480470ad600542188439086a0f5c814902d0b8a031c25e90270b0a40bc7e0928705423ee480a82a51f46403a0fdce7f01d64a920fac4c3004601a400a800101e6071c39086f10e4e1c1c16e80e703ba05d47d3414f9c8200540418e7f122e22348d08ed280271e7438d84350026053a0e6c0fb002a00ec73f86f30dee1bfc3a080a326f62bcc23f8d928387133455781dd118a409a004c42f1c8200543d086f51cfe01fc0428ed30012245c4468811186e0bdc8e6415b800211fc24687251da504a68e6888c802f04a48158017205200540e181cd0842056c22381f503f610fc10285711f821f6c8164205952617dc54c41fb88ce40b20fad0fb0036119c909415b825240ac00b9029002a40940ad81cf8a2240b48fa8f5e839b40ac814801520464d5c22b90f1204e120453785711f82448481641c3825240ac00b9029002a456c20d884f075619c481184610d5e0294a4e81c31fda48b460641c38b66193c7504129802e40a400085050a02408c094847f0386467472041c3802a010475286f30f2a51fc203840d204a0f9c1f59027013227bc32485b3205e3fb496185d7169d04a60948017205200540adca6b09ae29f2094c5052046005c8148015025240941f4815b02be390402094811d49057e000919c82b714148118129204a0004244848d0902122c7698e7900ae1c947e0818f035e3e9c0ad82171c81056e0e280151b923a943788727205a47d47af851321c2282a094c52d0a0a408c00a844d1c82010475286f30f2a04a424095b9204d04a600a8a770bee103207acea509020faca404017802e0004816807d898613a200bc01701ea4094221807c81eb005c815801501ea4d5c81684db0ac2070c0ee81e11f4e3d7c08c8511029e1c8c3c180490a4903d607a86cb205903d624b9027002e40ac23f8f5f0a2200541eb90a7205a1e8c29884c30aca44240ee85271f4d03067628e7e802f11fc00a84550a0a39048118041002e1124812947f0f361bec73f807f1da603d41649014802f408c22a8e41002e3f0203ed357003501162f68a828037157c816401781e6010400a844900fe51f4812401580fa3f0400d8e41025201f47e08001008a0054814844f2046112481283e9031e01f47e0858b002e3b4c00d8e4102be330c80a815b1f4e06ac060415f802e3b4c00d8e41007603ac00a902900021bc4379879d0dfe4d9c051902f08fe1314274415b8046409400b8ed300363904075808b002a40a403e8fc1244a4a6c1009021120e07348178c3705de3d9a00dc0152052115400d40c5a39e3f0200dc07d1f82006c8e78f24814b050c0908506803700548148451299d005e00a902900fa3f0405281b1002e006c72084551319006e00d807d1f8202940d880c19e4a057c0fd8f5e802f01f47e080a503623c9400b8e4102be3d7c00d81fa802f006c03e8fc1014a06b47d3808d03623c9408b80152052000402784510896408c812806d07d2005c80a84e9098a192c817401b80fa3f0405281b11e4a0054814858b205605b400d40a5802a40a403e8fc1000245fc72081cf041e162c8158c4d02da0294792401ba2fe390200ac15b002a01f47e08001039e093472081f50002056c03e8fc1046a073c106801b0182031436b83af002a093415094e7059a0b2c80a8cad09fe34ea0e7c07d039e3f0200dc23502b6005403e8fc1000208141268e41003607d68c595f71e4a00740af81551ebd006e000807d1f8200540ad8235040a093472080f70dae0ebc00d9025096a01b416694e71fda0b0c16581f4849b4b5c9259198846b01f47e0800102b6083c0e7c1d72059056e00a807d1f8206c4792815b1c82057c7af81cf00fa3f040fdc1d3205a47cc09391db0abd07d680a8cad0ec6403a0e7c01500fa3f040d88f2502b639040b6818d2055056e8bf8014803700548bf801a814b015c8f4401b802a01f47e0801b1e4a462c0d88e79000202940e98ac9248a083a052c01500fa3f0400d8f25036239040008c4d008b48f4816401b9c8201f47e0815f1ebe47bc019801b112a05e200dc07d1f8239040af8f5f03a605640228d4b0ba205e200ac15b00363d7c00a9023014a39020adc015204600044ba401b82b6006c720418d8b0240b20bcc649205d056e03e8fc103a6055400e810a803705e4812807d1f8247b47928ed3286e3e9c0ca8c0d03a6055401580ff02b20004139801b204e056c61b85e300ea43dc9658c8e8037121440985f3003505e603e8fc123da3c9400a9023088a111c815816d1c81056e17b84cb246504a68158c4d02da47b4792401b807622f437986ff01e2028c934818f0ad6083a00aced300fa3f0400a801b0252035c94d9039239504a603e8fc101fe3904033848d253604a415092cd0e0a1eec413856b244a) (ReplayFast.packedGroup 6 0x3f0407f80051e4a1da42268fa71c821c4c29880f0808303247e08041093240a423f80051e4a02a4811815b1f4e02340e2815f032640b4094809900020b7407381e320420ba41719015057602d414f4193800a03240ad838b0375057e25a83e900da03ec02587070e161e4c3d0840882b704a448f902c80830104094c4c92059010681680c91f8203fc0028f250082409487894230a6211347d387131c81010681680c9000a010472092d71c2a395c2a296bc808304a481480a9204640b40648fc1000a3c9400a8ea50de21c9c020856b155e1e22020c015025240a405490231d4a1bdc3a084b500da40b40648fc101f602640028f250002010407382dd02b6259c7d3415b811a07140c890b28253021c07f40c981fe40b42649238815303fc0028f2501923b4c05480c7033206547e08fa712ba40b2090c12323dd02a605480fe819303fc0028f25002a000424e805b016e063c0908e41007a113c81480f700fe1bcc8bb80c88243114c07fd02d000a03fc769967f08ea0014284410b8b0a13a207fc00501fe158c28740ff800a3c94063818f032a3e9c81685452a2e00cc88140f1899a0fe423e40c7800a3c9406380ff021603c423f8987205903c681480f1000a3c940218015248d042e81480f1000a3c940218015204e121492340ffa05200147928043002a408c72687010e2a032609d80051e4a031e08a811713d502a624b8087897e000408584e8809b03e49114045804600043288649202a0b548174041800a3c9400a81e103ae07747af8fc11f4e064476140179d4a47f463a4005808a408c00280170ad600540008087023a3e9c0af8e4100820134814814f0dee1d0481684e10b0a1c947e08af31da501360af8e41010e02a481280452046013425b92c3205d021e00280c71f4e03240438e4100a2050a043cfc1008a408c043902b000a005c2b5801501821bdc3a08af3247e3b4a064c0452046021c0028017000240b42c381d70b0a40a40ad91cf1c8203fc0268ed3096e5a84392902f059a37048d18028818f40b40228087000a150c28340c180822412054c045010e40ac00280170ad60054283812101523d7c28889830f8e1e7438d83d70a4e40b458f9026808b021c8158005002a031c812804520523acc76980c9204e04a472081cf018104a602280a28193011481484511c8200147598ed3018e409400a8e7f0dee1d043e580872056001400b856b002a260c7af811b23da40b4a8b80c8808b031c02240c99f4e2bcc7e04045a04a021c81584b5002e15ac00a81cf0a4643dc21087c70f3a011421d40c7840a031c2219028818f032476980c7002e03fc23f8485204e026426390f102f2134c0008651202a0bdc0738c4323a103fe00a8e7f0df61eec37b87410de61bfc0758005002e15ac26c84b7096640b481790272a2e02645788fa7202a2bcc07f8fc08193001400a8eb32052111c72080f703261ee437a80c9010a3fb48d08916818f001400b856b0002046c08e8f5f1f4e01a404681cb018e3b4c3928eb3025240a20c9c0051d6640a40008725002e15ac07b80c48253127481384b3002a111c72080f7018a1ee43da86f50e0e021416e8129122d031e08d8f5f023a3e9c0e5808d00d200ac00a8001088e110c720902901d639fc06386f103263f0481681d7099a4b0c073902f05ba4a5a085c57d2059021e2948016809b001400b856b002a056c75291fd104d001600b856b002a063c0028ed300ae06c40d78fc11f4e07140439023009a40a407d81f90e7e1bd4752810b1c8101360028ed3036e005c02684a5039901360439023000a3b4c0d88fc1035e3e9c0e281b700ae063c00b80010172013492f81cda1de40b2026c2a10ad6005480a80f903f21cfc3a3902d1b0a43bc7f682c3009a403c5ec821d24f1021e0028ed303623f040d78fa7038a063c00b8087039a08d62288e40839b15ac00a80f303f21cfc37a81cd01923fb20e6c4a31b0a40b2043c0051da606c47e081af1f4e0714046818f002e15ac00a902901f607e439f87450dea1eec0e6902500da12d48c080871c823bdc06480c5060e3fb41929014810f40a40e69025096a001476981b11f82005c2b58015031e03ec0008453010e40aa0e6c1cd040b111c72041cd800a3b4c0d88fc1035e3e9c0e280170ad600540c7902901f607e43a287bb0e7e1bd403b8ef701923fb40628325122d031623f849d154a1362002c017031e15ac0029023018a39041028fc1046a40a40e6902c846b08d47d382051f8203147208017012a03ac0c7856b002a000473f86f30dee1bfc3a081f9039240b481084c314921a1480787a7202908d61028fc1018a390400b856b002a2bcc39f820f8dea39fa102c0c5000a408c0c7801703563e9c6b082050b0a40b2102ce41018e40a20bac72702e9031e0e5803b002a07ec73f847f090a1bc48138727141614c48448178818b03141029029002e001481180c70002114c815818f0ad600542239025096a021e00980871ebd004e0e38ec30a22004c39d4205800a114481140c781e2028e2289028800b001407580ed018a3902002c18f002e15ac051902b01523d7c0638455089a40a481284b50009031e0c7856b002a390495390290b163f04761873f0dea1c82054c11b0151028e00080a31ebe08140638fa7002e15ac00a8e7f0dee1d0457991ed1f81)))) (q (q (ReplayFast.packedGroup 6 0xdcc7fb40158d8a1b0470f91f880271acc85140098c6218bc5d9400594320d2c50f4001a05a00247e080012046004c221902903ae0112000c0051e4a005c720803d002600247e08041204e00541f580f5205213044308fed00021bcc73f8083029e3b4c48b81b514ea0c949269370800300147928015002e3904020902707d600f44308fed00123f04000879522ee101c23f84871da6571c0c781ad01e24dda00bc013088e005c002850e802f1134009c0091f82004c0e9801b23de0484093818d002d006e0048fc10026074c00281591a96142200bcc990035004e81280091f8200047af801700261444816902b247a063c8bf8ed308aa031a009c041204e40947af801307ae00147928041204e0fb425c801500021e7c3d187a9221211ac2938ea9205a3e9c8108095108e0de49fc40179ebe40940209027000a3c9400a8e41007a010c00b83d68087010c72080131ebe4094288902d205600247e0858103ae0014792803d0082409c81283ed09720054025902901ee01fc378879d0f223a44708804d08d5012e81280091f820104813801521da012c29884a31c223b4c10787aa808700147928e411ebe01048139025097200247e080152046010c816851103ae40ac2c0805b258a40a202dc0091f82075c02090270972005475280f70de24b643c888ff298a01363168531235a40ba025c0091f821604000807c80273d7c0048fc1000211fc0099029205a130c085404380964a2400bc7a30f4a442437d88c11b7d004e23f80051e4a04540209027204a0fb403680091f82024400a8001090a1204769902300b631549d48c3b031e3e9c0e5801301ee03f4720901508a60aec162902b201e3fb4288910b043a49ea009c1cb204a00247e08041204e004c38e8e4505ba40b40eb886b09a240bc17282eb202a0aec8074013839600147929025002a36fc288902b08a6390401e807f02ea1bc2005c03d120a469c92a40098082409c00484b90966409481480c10886408a004c043205e02a481081c9001240ac8168041204e02440028f250002002c720803d01e603141748dc103ba3e9c0c8836e8017010c81780a920420024815902d0082409c0028f2500020134005801705c60ba480a8dc112e207747f68fa7022e06440098451204616cc1f58ebf1efe013e3cd871880270014792902d008640bc00080a920420134005801705d237040ee8fa70322045c0f08f5f039200248158015205215c474d80132046111c812400b8082409c034800b00da3d7c812804f2052111c81184810191013e036844b2049013681684d10012001407d80ed01f240a4769901520ce26349ca4017a05a010c81784d1015240840e48009205601048138091000a3c9400a80010e161c2438387970dfe1cec00b8ed30126013c026818f032202dc7d3847f03ba039c17b9015076207f42b89029089611448128e99204501360e48041204e024438486ff0e0e1cec00b8ed30e161e5c00a804d05f240548148451016a408a00bc1c9000a3c9400a8199002e4b7402681f7054240541d78fb8808702a481081c9001240ac02090270122001479282ef0182408c0518ed3008603b400b8235018b019c06240a38152408417781c9001240ac02090270122001479280a31c82019c01e80f3018b45b448240a38182408c054902105de00248158447204a01b405181c90082409c0488015000203ec2b8871123021eec0c780c525c90326020902707d60014792804b002a101c3c987990f221c5c234813b0a62063c0c881d91f4d03060048005196d02d6020902707d60014792804b1efe101c2d9847f064a3fb2054c009205640b40209027000a3c9400081e30152130c437900f016a408c02583eb0192390403380f301821bcc37a8795080e121c7698093108e40bc7fd81c5038e3e9c7af812307524a8a064c0051e4a02d4811902d0082409c00a8001019240bc87f88471da6025424394a101e3045c7d340c9800a3c9405a9023009640b40f180010152130c437900f03ca010481382eb01921a1404a80931f4e06e424d8ed3107e121c41540c98c96405205ac0a9046a03cc0028f25007a40b40f180010152130c437900f001240ac48286f30dfe02d4769819901421e9c150901505ea4b2205ac6f10ea6078c00084c310de403c020809319c6211c7fe82a127f20b7414a40a9a052000481680171da6024c4238178801300248164017800a3c940cc80c6801302a40209027002e40941f684b900da001479280150002113c22990291c8203ec01e807f00460024378872b0f3a10dc61b884720420724466900f1b8207743c440a98082409c00b9025097201b404880051e4a005400090230152130c22a8e4101e64b643908023186e1bc4456870705ba039c0ee81e11f4e3d7c0c881f48153005c8119029204a02a47d381dd004600043288649202a3fe481740a980460104813902901f60014792804b07da12e403680910002045c0c880c71da6194432480a9202a40bc7f682f7108e1b348108793230a1b6c807821905760a7a054c0010ca2192480a902f05ee470200bc041204e00147928015088a408c2249029089a390400b8ea50ad61bc4393879103861e22043d0950abd01060208ed301923f040028f250332031c0549023009603fc00a808708fe11540fd8e40808340b402090250192) (ReplayFast.packedGroup 6 0x9e613c8eac890f0b3ca63448185c6063c0ce91671d5a45fc0d894c70586382c7f28b2e88d749240f2818f033a09542358f591f063dac17191671d5a06c49d4850e88d709541f5814b17162d5c05a8dc704bd11a636a843b18f1115e12a8efb1e42052c05a44398872303c5c686d522ca17ac5c74453ada629c45498a891ab22a7a222c6d528dd0f4645083d307a108c686082310dde43f21e8c3d112a110ee10584e4887317cc36a86a90d3217e46078d56886f1bbc757443185b63a9c168440da2fe499416d44098fba2ec2203c61b00790fe61868c8487e71b54358432589da0c921f6c51b121d0fae33f920c87cf114428342bb986604b429a82ba87b7382c7b084470b9a3e2a1ecc5f700e90f5e1888a6087a30f5c35c83d102c222e21ebc9ff189e0a1c1408f1c87a31ae446543bf81b233cc38643b19ffe09fc80d43a990b63f421cecb2d061e2da21c2d36116650dbe6078bd1195d0d3e31380b31a8e366219cc04d15550b5609782d4866307b44d643258a36510218fc52f0da60bf63548f290d61042e2138019021641ca17cc04d0ed50bd6052850e85e317e40ce42ef96ce2d5c5ad8b6127022d8c31b853685d71b7c1758b81181e17ac5bf42eb85d615445cf8a6517122e6c317868f0aa21b2441a8771224e215434d812f279e2d6a175c52b09ea4d5c56b818502b106763de800505d628a40ce8a210aaa17ac51386df1455067600282ef06561ef40028a270a9e2454512400585e2145c09082eb1452001450287bd0bd628ac34c91270d5228c436a819d0d660be450f400585d628a417a82eb05e2145c51480051442187433f884b0bd628ac34c9071063e287c5188307143a449c17e431f85d628a42f58a2b0d320bc428b948c85fb0cbc8928bda85e31ef41758a29000a288430e867f14620bf417843078d661f2441a951485fb0bac51486990bd628aa178d12705e2289a17ac5f7145d0bc678b91ae833b289c50286d510b60672002c7bd000a289c3698f1114620014513812105d628a450c801b0c3e2f340e68a1c800b0bc450f812105d628a451886b3000a281417a82f98322286217ac2f10ad6001442d8a05033b28c43598a1f05d628a433f861705563c641c98a1d065a44ec516828f0b3e198a002c2eb1452185c51886b305e2287c09082eb145219fc3b68809104644d43af838b000a067419c8a1d0726265ca1d8a2502e628b48c68a84800b287c09082eb145219fc50c801b000a42e4b00833685e328c43598049145e04841758a290cfe0bc450c861f0d7e1de4a4995d514390bc631380492b9e28ba177c04d140a156464e915d14410bae60787bc85d353dc89742e58842487a148c551052103f609280fc85bf16bc7c240ed8d0e03b216ec1cb14150b564aa8afe859356ec28f42bb8d6e19b2152d56f21b5076e33c81da852b1acc68642918c26123a131c34d1edd093630d9312846b15549d8421d84163b541cf92fb1cba3c346be829d25923dcc18f420f826a155cb45420587163ed47ce82fa83fb0e2c1be41fb871e23620fbc2412ab507d60978854839f06143e141cd8d36449a0e4ccb11b2a0e5467b41c597ee32d20e1d3371c0d06e67e181be836f184c9e241b3969217e463281b3181e31a20d9c5fd1691067e30b8b7a833b1a040d941938d02186c41241918322187c123830f056e1a040c9833d0332067c41d41938ef21dc435f8787033a53220c8c2470c3e1a043ae87610ebe44d43c5833d066e5324332819b0d7d0636b558ff482f3106c27093d70a5244e471a84f52d42462c2c94175861a0c3c5bb415f946a48820adc96d1396497c7864159a6be14ac486414f809201d209dc62f20dd04b6b6193ec824f1a0454780fb2bad0136024852d009a29dc294851702423bf454c8aa90c321554248404d809a012429681271a722a82093c52d0a52013420d812100922a6454185170b6219fc30b8127151e1adc276854f06623a848c990e10d7e134c231877925ce0cf40978bf2824f2aa42cf8617155a347c347941108c64e8a026c0490a5a14a45418d33009a2a8430b867f155a347c8e4404d809214b42948d3315322a0c28b8127151e1adc27681210d02348c53b804d0253183c554404d8d6e43840269192824f012429685291a66049c3f181210d022aa435a954a824f10849a384f5009214b42948d331532145c093962b0242050c340811d118e153453b84632ade01d49848aa8824f1084024852d0a5259a403a8aa91a662a0c090860f0d0246a4556412389ea15249a3962b2b1d04860908a4b0bfa286a090c121181e291a090c5f91435045e21086430a52042e02e80a481ff428425d90aa81fb0d3c0ab40fb9e362aa207bce590b7903d613f8dda81e30cb472540ed8d1a1a4c6b440c98b521702063c5590c421db2062ca77192e2852060c3a3289902d61ce8b3f1652091c5af40a994762ec460e824118e5006e519801a81470e2416d89e501620a6c01b4083a3725b1c286407fa3725b1c096407d8d023b9a036c41d1d5901a60f1856880b70e1c14c83a10701013626984632251012e02b811d035e050a022ccc50c5a3322021ce7305024182020c9c51ce500f63408b40803728e452382411451005e00b827306da09cc18e85fd0bee2dc45af8b350d1628a45c6851d20ba47842948e0e802f0c7412a8e390942)) (q (ReplayFast.packedGroup 6 0x1aa4aa6869904ea405c28440f9a8de03e20acc055100e001a02ac12d000e10e436a915514be111c228805512ea51bcaa690f901a204249218277289a0e4c284812f02b20a2413d4159800e1b543548683025a01b421c91551bfe22a40d9836f2b060ca43b7877b22820d14a358a94828f22dc00d81ed0c7504de287813180a20bd2096c06d025a13d42af412d81ea00fc2838bc100da157a07ac5431fa501e63f2837e80db1b5409885950b32303c0368255071a564416383e103c6483c36f915529ee00fc6c28147000e21cc9ab406d828e04dc09686d502621664273843922aa0fcc03686df007e001c35492610ce2142421180f5044a01e41e0815b0e4903d621b901704e901e6432807901ea37641428eca81eb0a2c07a41478daa16ec42a41378822008436a81310b32139c10b845d025b1b540988599025a110c1fd93d68263303c0988854825b1b7c36a812c8263082c1f983d322aa1b5436f80070b76405c40f8275100d04b602e844109be4cf207cc27701ca15e2036d24919021652034c22f29f60b4a02ec4cd220100fe36a94fd22b5001e21c86d522aa0674003803f0a36303c8b283eb00ba01a48ae80df227206cc07c8b5c80d301a436a9165169a303c2f58b4a80d3455421c86d5033a459402e8c0f07d6001c034832900da04c409a93cf0ede04b45d58b9917661adc27686e4825b10e460786d522ca17ac5cb8bad1bde04b2098cc6306522af455f8ab715722b042ce8465218d04b635b86a281f30ca455d8b9517462e8409a93cf0d6e13b42ce926680db04dc8ab40698872067401f851b000e45545ae806902b213d456b935680d3455421c86d522ca303c177403f80d21b540038e47202e10e48aa91b9033a459413a803f167e2d340a581311ec100fe0348c0f0daa4594096803f071a435409b8c59087245540978e231f9259f41774069a2aa39548ab803f071a04b4003819d08721b548aa8069029601b477d813521aa2d1c07c81951d5a315428740f982963d0461981d10366452c7a4403f825a067421c9155007e395407c8b3f026a303c22b40f9a2aa0fcc21c8007025a00fc72a819d0daa052c07c8efb026a01b41e983cf1ed6051c756858f2bed051e04f82a9168649ac7ac406d9df63d34450819922fe01b207cc19d02962c9c09a80f8807f001c21c86d522aa01a480b880d237206740a58f59181e45940a3803f1699051e8dc819d0296405c8b282751ec2391c098c5cd0b963e2c44a8f9680d3455436a8c0f16be4594034412d800e067421c91551566052c09691b9202e04c44068f59181e18ea098c007087206748aa8ab3025a04bc55886d5071a435409b8131157104de0038ad91fd64d5a098c4ed132104b60038ab10d0245545598329087206748ab8ab9028e04dc098812d10aa2aea096c14b0d2e221444193ed057604b43e283ef0dda45041a482ed04461b848ba85c704d1051e0ce8ab3029603e620e8efa800f1b54a5f8439033a001c36a9165181e146c07c85bb174217ac5d140f9825e03e48aa8439071e01fc0ce80070daa459428d90e50c1a051c5a68b6117460ca421d820b05d605748a14147887204bc0ce8007181e146c0a385eb174105766dd816f1b59051e0a386d521ca1834607843b05d617ac5a590e71761051e6079155020b17ac5af40f98872067436a9165181e45540a58b5f00d317ac5b04007981e001a02ec6930d2e2d82003c469000e2dfc36a85eb0d521a645c040478daa53fa01fd01d1755001e8aa841d00ba081c0c783f322aa0ebc7a6803f07823dac07c8069000e3d6408281fb05860a8c7b24007875e45541f9805d0782081c7a68f6b01f2001c150818f100a49947b08e0b03f60b841678278800f0a847b5818f01a2029c75681051eb227847b082e110660c54003804700761d9c7c4874d07b609a2082cead1ed608ec8c88eb105a101a602e810509a609547ac803f0726067421c8069116e15541f680a880d311a431489ca807f0174103838f135600fc082811100d245fc8ce81c080d3017410389ab007e48041c793c3020a241c7cb8469242a4e5436f811104aa3d640ce88a103f601a459c410584aa3d644b68f8f09ae22da034c87f28163d940d782a71d5900fe10389ab06320f0c02e820713560c6401f82a11e9a063c70580f303f60b2c75680a10e021bd46db403f8072085c705803f00763d641628eac80bb0e3c10393c308d2067421c86d522aa052c5ab810504aa017406880cf01a61fa41718b5d1d6e01a44b7405d820a10f412a846922aa10e40ce814b16ae05141c7820727861b5493288a125c6017411490e5058e0f84171836f17d63cf2082c439033a052c1c78207278611a436a9155028e2fac082815d08d626ac18b8fcd0dbe0bba235c38f27861f92082c6d517d625b475b838f022204141f080690379051e2349155087206740a58b57028a081c5c582e31356051c0848319016a519a0a3c20707d610e40ce814b22aa11a45ab8b8b028e0ebc26b846b1b86097a235c18f23a60f0c74384e909863a321e1c975233a143a0aec14b028a02d4a338fbb233a057422b42e3872615548aa843909ae243c5b3420787e60fac234819d08721b548aa83af03ca0f0c1e99249040e082c23582e302962e2c5ab8b630d6a097a171c2a1031e3e0c7b582e309023d649148e0b090e) (q (ReplayFast.packedGroup 6 0x1f3400580de80e3002c03888f5019a089c4ad407180160234045808f0446061450089f900e23ad41ad8f350c5e3af2038c00b019a088c4fc82250fe620e405f8a010712256c04480ad014e01c42ad855d2a2a039c49e82992c6d088e00589b504461f543f9822513f108c6294876a844b002c048808f0449088e005808d012254644c940bf801627e4005891b13a202fc4da854f0d6e1a045e988f504461f5c41286110c262774787897a844702348ec8992817f002c048808f13f2280405f87870fea4cca05fc00b017e24f44cb8393019a256c4e8914d10f507ee045808f046102fe005891b0016274404480bf11ea07ec2aa854f12f626d4059934309ba06140a0813f025907ee00586810122023c4fc86b52a5e2774787897b0c264c0205fc00b019a256c045808f044607ec3ba400b819a002c05f4239861e1a52118c61b1225082634d8cd6817f02fc04e41af8c16195c35f40c38c6218b44fe40bf835e02fc4e989bc817f02fc0d782090122022c2af8eec817f08240d78391046206f410480bf018508c6a188478841306bc0c2839103f306f498c81d7232d06be0598209035e27540fc897c835f08240598231012206bc4b2940d12ed08261048239015a02cc0448541080204b427d961f04d225144ab819512c109a6134897d0c3227f4490855525721ad4340911284d30244047826912ee249434883952a8909a695c81950f5e555449c4239841202b40598091011e25344ea92c100e210044e684750c5e4cccb0f87f3125e20e4abc4209830a0822118c08d04610826059808d041208c64b489cd13aa267431785510a662612104c0b3017f02fc0d781f9811a024404589bb1332319c97f91d8835f02440458c67032a1ebc89f950881870244047894d139a275499987f310725ab449781850d360cb490140bf812225f44bb940d030a2592005c18f017e0034061808d0122023c2b586d304620e44abf8209058608e47d481af035a3c9c7e3852b20a616640b5800b03f2394c39f84510e2a3afc82742398da6236c11c96bd2d7614bc2c842398da6236c11c8475130e4f5a11cc3912afe08e4101836526bd08e6369852f0b29082636988db0116023c10487551db208e42a28eda847308e476c42098a5609a4048808b072255fc15e8edf0da608242ca859104062fec3258eee8413022c048826906b60e44abf82c11d9e0af476f82a10ad6063c0ee83791dd20a243b28ec7041216146e08eeb0c9a3bba134c39104d206f410482030532355469f892884d31b4c46d818504735af4b5d8928846308e41188c0f0c5108e6369913884630e2cabf42278116023c12641fb8ebe0932066c0cd03f6081e295800683f7033467e89f903f622bc06686d70d8a246c304855912f6435492b88f5040e27720fdc9f903f60e4c048808f073e280449e86912a8908969998a00840f022c0479349267231ea0fdc91b019a07ec49a88e10bf227720fdc0cd1e1a0c1404680910116023c47a88e104820abc6d887590cd60c9c89f88430a7e26d206fc08f1402024499989f8819b033406f81fb1402033406f81fb136a023404894f9040e27e2111cb2311c1081e048933683f707ec2a786092b9d07ee4c0890310c61b54a49892b02e2226c8728c79271d037e06689d12926219c4ce80df071e07ec2a9889e81bf267449788d10366022c46c86090aa225a406f8ed111d903360e080cc83f7023404581b3125e23c444f41c18a5a001a0aec5570aaa224a066c9f902ba22bc1c789d11402027476a893d0d220614500808d0122022c047862f032a55144bd8393016603341c08f351d790656048808b011e319c996933282bb246c4e885570d0228043598091011e54cc4fc415b874a0e9a0acca13005904c6313857a805b47c416d402b805a00ac06e412d806e237474140fdac52096207cd5751d09037601b9575028501b60d981210be207b456740619bae3cb478787ee80ab47741f2404790ea1a246b4403f8be617e454e4007808e018402a838f0daa4554354954d0ce619bc34c86c70a123834003917f12ea44748e7841101963f7c70e843712b20de411c4007a2aa0fcc003805500c21b5435486992a9a142409f8e0d0822037401f8231100d00fe02a86d52a9a38341c786a90d8e19bc339806100da00fc1f9915507a6056c08893c309d248544ac82bd0471037602a86d5071e1aa436386990cde19cc030800707e645547cd845f01ca034c88380f9047250bc403406180aa0e3c36a806101ba141c2dc86c681bb1b54a7e40618daa53fc36a803f00c251bc12c822700aa09541c7806d000e1b1c16380dd1a2e4e6423340dd8daa015412a843d007e0184a378639071e1b1c16382cd04b2089c8aa843900fe01b4003922924ca111c22880d3122211dc13d946d05063f1476b8f63208a40f48208165090a29ca02ac055008e1b54aa68509202e207c40685b92b21015636a80550a1e391c098946f24c101561f98159079a0f0421180550286047c08e837e80ab01548aa86d507e600fc0ac815b07a6001c2118f33087204b47128445181e01b41e683c101fa0f4409080dd110e05cc20289c102ba1f4c5f48a890bde2a2a0aed13502ba294c2f78a5482bb04843408ad108a503765078a17141a284450486b309da037207ed36301fa0dfa0add46f29f505660ac86d522aa) (ReplayFast.packedGroup 6 0x18bc0618a77000a28542ac81210c261a048e48a82800b030c0488005011e13d40c2899a811f030c04740058186001420293d709ea023a002c005030a001427a80c317824f5a002caa9000a299c105838f018629dc3098a8f1a3603ec06281bd0136124c3d7913f217a2a0a062c0c301f62a3c5508a77155205cc06287d50f621fcc1488649192503160618a8f14ee037c55440c3800a299c36b8f11000a299c36b91388123030c04886270279024604887f10ef2001453380c30476048488682c125f6574c52b409181222a84554823b270e10140269357011d030e12a80918476001453380c3025e031489a8387025237e451e809120ae0332048ca77147a2aa435a81210d020242062c121025208ec0028a67070e37e409e85b90b6e0cdcae9832714ae0e7c97d8c5b2d560ae41148f0d17061ef48f280c510ed04f60028cfd14cd030e11d81212ab6001453380c3071a189400290eb14cd04a6002893514cd030e3e9823b155200145338a3d070e37e453b80c31396082c066809b1c3a05cc0c28a8f01bf3e7c54140cd800a299c41b875d1552183c15a82b7051e0c1497d8f0d14ae2ab41c99632818729dc0908aa90c1e1a0450a855922622ab2002c019000a2a3c35b8121018603347878a150aa62aa430782d52286198419386690d0220243f987c9106a2ab47ed8f3f114d033606186251552001454786b702421a0453b8d1b01f641f43e69403018f475403a40c3947a0c3c554860f000a2a3c35b8121075e1a040668a770186037c35f8d1d1bca0ac43c787610ef20e4c14794c9056e0cdc0cc80c681bf001454785531a722852061c0c30241033651e8121018604841d78681000a2a3c35b85511a3a0e4c554860f0d7e1d8449d9135061e0cdc85c8eff051e031e50a832703f90016556800500333d1c5504005a80e0014541868f1552347c5f78a57001f3e04a884005875e031c0028af9018e001431283890d8e13d42138e61003216242bf804b263100160638389142a04a43598121075e1a0453b800f0ab22aa486587cd0d7e5ab43c78a57065a196c03a869d000a0dcc8da83931b79031e50a86b302421a0451e830f067229dc77f80c3848228ba053cf03100102460638a14811f2a0c5548aad14ee2a3c07d81c2811b312c56d809f1795022e616885080e35574302404f8d6a2b7a006c34d2d55002e90d93688007012400580cd0122023c00187590f9a258499989568007033400588c3000623ac045808f0c360c34159400b80060034474800d0016000c046808b109a07ac09a81a10e6e1e34a4588b4801b002c045808f061e09343af878b077607ac424804f001a0482027c24102410036340830f0116023c126875f0f160eec3ae91351b620cf4332819b03f5002e00588b3019a2244001888b0122022c047824d0eb21f3406f40038006002c45980cd12c200344dd808d0122022c4cc84ed0f9e07ac4404003809e0034046809100062674038872f227e54644c24071809e000c06180cd129a0234045800d133a154c0d281eb10cd000e05386d301860034a85808d0122023c09e87fb0fae057400181950aa601c20cac00d0122023c4d1952f0ab23c444b24003801a030c05386d32a1604f43fd87d702ba1ecc3fe87390fe603340ca894b000625941c49256832b0034061950b027a1fec3eb815d0f9a023404885530a7a19643078822827b0034048808f027a4ccc0aec08d012226bca8c898e827b0244047913f027a4ccc00689af13b2154c3ad413d814e1b4c31293108187002c048808f01861f543f980dfa66622aa061c00d0016226c04680912a32225a027c00b009e22cc455800b001a030c44d404f8aae0034a85808d0122013c979872f0e7244fca7c89030d021afc30789ae809f0034066808d012223f44a594f90fb21ce402740c381225032006c0df001a029c066896101861b4c4ea92f303de1cdc3c6948b11c9030e0068389001604f406189d4827b00341c480df014e55fc78886090ab225f206fc00d001622ca061c6c721aa057430440bf8cfe3542044c67f2a69013e1078856801f156483e400d814e002c1c48089017e030c00688ab12ee27342ac86092afd00361c486b3014e002c048808f26661ff43fd87f30e721ecc06f8003113e1b4c9ad88a30bf22212001c60f001e0034001808d0122022c04785591f1a4d4ca9781a7034a07ac205804f0279037e1c480a700160234045889312d255fc42c81eb117604d40d040c38d66057406f860f032a030c44940df915625dc97992ed2571030e048808f25e61cd439c87f3035d02fe0448389019a255c4a280cd0c26029c048862f032a2534369935b1292253c347859f282102261c486b3014e002c0668091011e189cabf8089129a22444ab85570c1e4ccc3f9935311f9022627a80df0112029c1c486272afe0cd40c58bc91931022606f80a71e220e24313957f019a0224048808f044a02fc096867d0a8a0de43a1872d20aa088c0618870844b11c420a8df11ae5037e053800b0712189cabf8547044a037c45589cd03de155c979872f0e721cdc86587e70f1a1b247d28576844b029cae0854708e20224341868d10e2088e05f88dd0c89037e23880a70122023caa283930cfa02fe05886271379029e048808f1402264c34789f9266618bca0740718c1e3c4a005c0710eb2))))) (q (q (q (ReplayFast.packedGroup 6 0x23ea0cbc00503e60e4435983af0a36065c7f38ca5216e4a5464391b306660a6c69341cd800a03c41d781af072255d4093813903e6037c3598681065a07345c486170a365adc1598a3f0166189c01691b2839b17e409c41af81e204ac0938c051806157c5fa851b034a090c12a900c834b14b4062412781be049c0628005034a16c411e83b6834b2a340938a37027226fc5274127800a0a840d28a6d1e1e049a0d2ca37000a2a3453d861301be1a04062862f052a2a1c0d288ef1511069654686810c2618bc14a8a87034a031423f85f905d5069630980c5055207345274139827206460e680c4827304ac06f96d3027206443078d7683231a0441190cb1aee333c6a24139800a04e460285150166189c4de80c4827303c4099c2a1013a0012095cc0f018903c606283af063d031e7f78230818b01241628b9d018a18942f980c6818b302c00280df1b0618bc06280f1025233c418795110d1e3522078c0c501be360c6558691114e20d43b880f118150316002809d072603146ee8129843a0272062c3932d0a00141c5832d06fa44ac09480c500e904a634e837306bd03c6b408c6081130e2c1009576800b03c40248089000a04a46078a88825303c42d8812785c60672078c04901e20ae418f808881e302240788127083e14a483d412781e205e404440f198c2037c15c8cf1161a04d40f5956b195631243598e051a4a0a9c30c878f1cde179ca64839304b6302a044c089024e03c45ca81b3057233a40948d6b15024142094c1b30252574c591823b1806401c2f98d6c82530ae467487710f0e2a048da40f181be1acc0788557024e0ae40948f9916da17e42038ceb17ba04ac2f98cec82570ae4803823b19ba574c677830b0edd04a615c8c3517f22d1a093c0f101120ae46148c7f15c6328c5ad868107ee1e1c0278ca881e3022415c8aeb15720c445708b0b17de037a044c27301122c3455c85f9181e2c22044c0df057209cc0c882ef0d0202246788aed17ba03c41c98cef0d020ae4307862f1eba1a3c66e40f1865a0ae489d80f119de0a3c675860f0c5e167c3a8408984e6064406f832d0572022460181271ad604ac89d8d6f051e30fc3fe812905ce2e52095c08905de037c1c98d6f0d0218bc09582bb106a1b3a095c62f1a861a3ca88831116b1049e13981910112300c4cf8d7105de1a0406f832d01e20e4c6b7860f0c5e049c6b6800b835e002a093c68d13722d647ae408985de1a04139819101be1acc15c832d0aae07bc04482f505560e4c1cc8397287244ec0b9828f01e226c46c1860f0c5e013c3a88321024e20d432e85a30b4a04e4099831312fe0692078c32d22760a6ca1c81d90c4a36bc1c4869b01e20d8413194a326d2502409588c8855707bc35983b505561e1430790cb2d190bd60f7855705ea0eec3c3804f18110bd615c80fa8113022460285f9166102260f785570d02037c359832d05ea185c3ad8089240e1f3439c8393287244ec0b9828f041e30fc54642f58aae1a046bb804f0f0e0fdc5cb42ef857230d40d981ef15a6037c35985730c1e18bc17787c90f0e522c5a342ef8572157c6e28dcf1c4245bc31f419181be1acc15c819118c206cc61a80a70cfe0b366078c5c83231acc15c868105ea0b3457685570322303c6b542cd85721acc34082f5059a0bba17accf1014e35c2177c61b0d021f243c382b9025253246078cea859b0ae42fc819116d90aee0278d6e85730ae4166827305750b8e2fc8a88859b524c15c42bb81be0b3416782b9073e360c307832d22760a3c624862f0686205432e8d79126a0aea167ce05248a59ca166cb9d057217cc8a980748573070402482b9058b31ac6bc42bbace6275a15cc1c1009231846558b0d0572302c5ce80c51da201d404f956f1a490ae606f81c100920ae469286191c0a18946308cab065231248989135173a0cdc11d85f3294601d215cc2d501be1acc0e08049126a59cc6558c611bd6360a0bcc1791bc101ce3b7877121961e1c03986d0840b281c2d485ab085a08120f4c5cd029d06860f481a0856f17ac1ec42b58c4e02cc238840f09590ace9059225017a3f9a158c1732061058e71d8fbd02c63d6a157c09f1da10aa63408306854f186473342a389921f6a149c32d0bb109ee35b89f684f31adc48c426f85ee0c0a134c41b0951093e3f2818906fd09364938223044f33344a0422593e6389a111c2250446355a112cc0f029d088e2fc8b8e8337066c1cd41fd883203220fdc4f724a500962f091fb004906ee34e9046831b0634aec41af849e309a0d3c679064e4fbc286418d865a0e7c1c3818c83370f8c0cd406b8c464122001c00300d5069600191828343000c383419b80061c3a0ccc003105105d60ba8be706222cf20cac69d21b209bc2ef415d90d20c6a034d4f700d104f612083f8825304a40f681eb19d104a652e81ef150d049e6b8829319e1042e30c90cc81f75b04b5a8bdc81bf01246c396e5181e35ea053c61b03de029a066c395176103162f98b9c8187173484140c189863dea048c38f01c20e8c0be80c1037606f441093932069023e590862f1649006604784f50032118c98e854d009a4e8c07a4019800a2a6400c8a7715521ad40908681011e254c202804d26ad023e55480051532006453b85550c2604840938a82803300640028a41009a042a002caad1552) (ReplayFast.packedGroup 6 0xa3c6d085f300ea1a74045878706d22a82045c7f51fb6166c892400f9ab636843478bef0c5e003c65e4083963604d4550406b9b421e1486588a70d1e356a027c0250106013c6398c53188a18bc26b855520de146c090404f804a020c03594930d6a1a040458d5d1a6e58b4682907d009e44fc3c3809309ea08ac58e83f70811024e703800481171a04307862f0116001428a856d23923452045c62f29261a6c30786b5065a13d4892822b0b362bf41a189d7051e1a3c89d8ce120662c0a041c60f1a5235346c7862f0d1e06cc3409227000a13d41158afd13ad01ae35a806b1b4a35740858d3680d7012469a8f091ab613d4667822b106a2c6c4d08c7080c710a4447400b9b5e0cb4005405996e217ac5b94029805233842fc8b6a8053303c0248ce4804b00a42968007004a0dac014852d282a19c435740578d2e3bc2017c049094100a6017802900ae016420d89d31246018a02cc02900ae0164014841b00ae274c8df802f00d6050409f8c791036027404187f901121b62041c7ad04b2036a035c41b13a600d4031cd9900b302cc04e4057865600a6017841b00ae14a46f0817927ae44b443e84f90051015e0128059009200bc00c80570836020c2af83711efa17e44444059809255bc017802506e2326a02bcc71197a36346ad8171163500be02b956f00b23064017915d0a52013428b80492d2a018c33f806b011617e41ae408ba5221f7c2fc915e80ff20d43ef95011ea2023a035d1ff1ba2305457d8c2480c736846c68d5b1636368c1988da480b300bc02b86bb22ba14a420d9347278e009431387ed071a435465d901709c6136c22480630fca061c6fa80a305b20c5c50986e7031224fa017d15d0a52106c02c949d005e10aa02cccfb22b9015e27a841b268e015c8bf806308b627bc02c406389ea106c9a3849900b3012c2a64057a2ba14a4026802519f24f1c20d837104c2188c0358ebb1a72049c06f94f702460004045889d009207a40e28e691faa3dd403f81ed03e63b02019c04917210096019805900ae009448a8016804b015c019802500b2138c20d8063002e48247db852d2d42024ca3786c11b31024e20d806300ae016401980170a5a04dc904926080c701640318c0f06e60a92031c033004a016427084e3002e3edca0a867900c606ac10a81d50291018e019802509c2016427180171f6e14b42af814d0282085c12a80631f7a38ec0b7900c80c70c7445b89cf1fce3f3c28d8a9080b3524c02b8033004a138402c8e5104c1016601981bb2926098402bc41b1d76015cb1580591035015e4aa8033083638ac6004033804a138401980570a5a2be202bc41b131a45741a7813120f500ce1c6841b0c4e46fc01284db09c60cb4ae58b0725f60a6414d88df049e05f490490c3219100be059838d0c4e106c8df84e109b64d1c15a8d6703f204fc0bf8159006d009620d80250c4e479c8bf802f08b2049c22d402f805e009431391e7083649048bf8194805f009431391e7015602c420d91bf248213d486b846f18be2c1c01b4025804a2454017956f0376005a017c02f0836009407d84f5268e4f1c019862303fa01ac89491bd009611bc50394df22d6159a019c025122a0982017cfa104a90096017819102be009407d841b006655bc311806b225211f407280e301e2015c9ce80630a1a352ca6683bd06e5018e23e9215067e462c139881880af188c4aa841b237a3eb450389c88067064420d81950066106c1348093005e129c36092e70322057c01280fb004e118412b804d015e143402b918b00c6445c1398132815f009c0498433015e076a019c15f04c100be0178623178900be0c8841b005e0654253402f832e13dc0af841b093e09840108033005e100c5a241978322106c2548195a232116a0c8c15f22fe01ac0c8841b22fe12a4ab9911900d60654130419181ca034c10b801f053e4bec00b415f88363edca0a84f702be01448bf82172b5a12a20afc52d083611820a6c255063a006c0af90028273095418e814d02ba02a445b89cf1522153c28d8afa804b106c01294150a5a1a6c33c96cd094e1b04a3786388267157c12a84a102c50096012841b0266116c88c9129002d04ce8bf806b002d0096012813300a24b4410b4133804a106c230845b0a02446426784a704d24b9c360809300ae462c961826f0c7a33cc62f90f4804b106c28689230ce219d433c96cd04d245fc22d8895087e176c8d58025299904ae62b81351609049e20d8449163103ee195817880c7018c3e090ce81e343440aa84f90a19037e8f384ad08aa56ba062c69b0d5501fe1428e68800b031460780c5000a14bc00380df01e22db4062852f000e037c36f85ef19d9001606281c101f6157c06f80c5000a33746748c7f14ba146c0a5838b0a5a01fc7ca40fb81e2037cac29493018903c606f80c5038233aa06fc0f101be0b3406240f18bf22d1c06fc0df0ad604cc07840df818a03ec06f8c0f024d037e07880df018a04ac09c901303ea4f3a09cc2391ad904ae06f80f102560c3c5f78d6e82571b7c06240fb832e03c412385b105420ebc0c8825501f60c741b58ff6824f04e465240f1834a03c409581271ad6065e2fc8b94824f037c078855f075e00140d783912aea04ac359812703e607340cb8c951a8a0ca41ca8f6d229a1ba40978787047617ec68880b32432)) (q (ReplayFast.packedGroup 6 0xbdc27a81ef00ae0cb49b48049001d015e01281930ab2068c01281930ab209cc14f832904de069c17b801919f20dc49e9956b026a052c3b782691df21dec1c38e47202e450402b83931bea07fc7aa805104fa38020c9c02505ee13d40c9930b060e003a107c5f9001d07be01282f709ea064c9858260834f06942ac81da832700941624191902a003a0c1c22d01f902fe0ac815b055207da030c0bf0306189403093110db208740c182e5017d05e698d8004817f02fc123802504d607bc0308239061e0b342b9868102f23bfa05fc0bf001e06440c98061047207bc18783b30f0a432ca9c814f0f0e1dc4012826b058e10847d58573041e08ec3408bed034e092400240bf8322064c030823903de0c3c1d98785219654e40a787870ee21e3c012826b059a08742fd80bf0456154400284f5018e378c62f812f1e4608c20c9c02504d6018411c8191072a08c41968393108600142a8838b06fe05cc0f782cd0ae6064c10787d717d105e612081788093012474f400f8092003a095c04902550236024808c811f0124047401980920062023c049008d0c2e0248bf0860f012480f43038092463a17bc0491c090bd60248b1485df012441842eb809237a2173c049197d0b8e0248e3885ab012471f42cf80921fda166c0492d290b1e02487ee858b0124b1a42bb8092375a15cc04912390ad60248a028567012429042ab8092327a153c0491aa50a960248c56853f012464842738092312a137c0491a3109ae0248d3c84d3012466c4263809234b212dc0491585095e0248b00849f0124566424780922c82121c049187908f60248c308473012468542318092331a115c0491b2d087602489fa841f01246b241f980922e9a0fbc049177907d60248c1483e301245f241ef809230820f6c049184907a602488f683cf012468741db809235020ecc0491ad1073e0248d9a839b012466541c5809231f20ddc04917ad06be0248af4834b012459241a380922e120cdc04917fd065e0248bca832b012459d4191809236aa0c3c04915b505fe0248b5082b701245ba415980922d92041c049160901fe0248ae680eb012449a8dd680c301240128d3d00c200140ad807f00aa365c2a780750032135c1928d6480ff012403a8b2100fe020c6cb833f02b102be0248f2c810701240ad92451e5a15cc03082cf00ea0ca40c3407f80922c842b98135003101d6024857300c200140ad8cc725f6572c1cf8173003201d4590807f1b2e1b5c04181e5289a0af488640838092331c0ad8061000a15ccae58173003201d4590807f1b2e49147968135059e597c0d1407f826a23ca03ac049198e0064ae5817302b601546cb804900c200142a783af1b5627d46b28083102e14cc0f881e70c6618d40cd4061809205fc024815b13f601fc0308b0f0a822c440c2896f071a453c48084fb025901860ad807500160124b4a806102b601d42b9838d0c4a43ac6cb807f1a7a1554340876d226a169c663967d2ba604bc11d80af1e7607f466083790cf901d60248bb90be601d203fc04902b615cc16a969500c23c3c590838d0c4a43ac6f386810eda44d403f956480c301240308b21009215cc0ad838d0c1a43ac6cb807f02b30124663857302b2006203fc04902b60e348758d972b9605cc00c8049031e36ac107873100fe35920c3d6952285056e024815b1b2e0e1c61096950ae61a040bc8241030637e469e90a316423e1c0948cc7080e3b442a8809b039e00120c1c04902ff3a04007417980922ee20afc049047a329c007415b8092056cae581730ad602745908c21003215cc09a820f177207dc399415b8ae601246638bb9009215ac04e8de718425a54203415982e235920a6c681014d04de0248df682670124610862f184904c6024917b18f9032631184170191049e0c18004824713d40024113861a0c445f1410b8c5e119486986670c0903fe1c58e8f24ed03ee9a3800481e3447406fd17f05b5018e20a806281b7151c00240c1a6320012057cbc1268d02ae85684b901fd015649a8054810736ac4d48d6480ab1b5c02a917f21ba14a42dd405581063c3405782070e860f1c782826100aa030427380aa8183081c041820b015e3c343a1826100aa0f1c7828113015501561058207078e1b5c1c7843f0bc601541b840af8106081c78683c71e0a23e427384df0157056c1b8408ba362177a041c31706323c14105838f221a0b2c0de852912da030475b400f9ab63684007800509da4ad487180aa801f022c0418da31b1a003c6818da50d662c6c63880191bae04d4b3e965f197a142cb4540ab804a34d2041cda5001e340c638808301162c6c6eb86b3238e14a4b3e8e2501ea3142007c00f1b49020e041808b9b4a022c0078d02811702bc1d7808b015502be04e808b8116189c059826a811700640578d8d1a6a15546ad851b011502ae681838f18e2306c00c80ab0dae082c65e8329175e0dc459183df0ede0e4c3bd91411ab502be10586d7262202446d08da50c5e0ebc0558ddd197a31c41948393043602bc1b883c6815f1b5c4ef8a1307820b1c2cb8baf04fe4022055cd031cba04a468140938d02208a045cd3509ae36946d0813b1ab501ae31786b30766544473887870f1619743fa86eb0905003e5d783af002e01ac1c98395001e32f2035c06b2369003e1968baf0622003c58d838906fa) (q (ReplayFast.packedGroup 6 0xf240568430822f02ec02a818500b625bc81d838b01ce01e43f287db011219e433b833506660e0474982bf061a25cc680410580aa242c9fa8105022e3bcc31c83712125045e97d800b0dc504161c586730cde3ed49fa869f2b9606046dc410389ae073a066c2690622068a05dc1850716027c0938005013219d41ff8625025a3d4c8a785c0813f0614189408d80ae1adc33f846521be0662045c2610c4a0e340458aef05c9022e1308055022d00567a98e7c801b00540068cfd0c1a001cae582cd030a015c12d824f1bf6061a00ac00d059a005402b825b049e061c203807e802b0e1c1058185002a06f2009c5f303ed003667e83870026316cae5800d03160624045838718b600341cf862902aa5334985408bab9606240c583871bf231041304013804a063c009808d002608f4009818f0032027c1b880c126c6022a04fcc81031e00641b8808b854a052c05d8eaa8027063c02b8cfd0c1a0e1c00c80070dae1a041b88013279e0ca43b787770ef61cdc023809f035207941ef83930115027e0c78057013d004e3408159053e06ec0e68241002502fe066809f85d61a049e79135017e027cb3e86b303d903360dd809f053d02fe89881da811720b48a081d8802b0e3c10586d706e20f94363810305960052043c62f03b5001e09786d7226e14a43218249010e001c2cc40878416081c09780190256015c012864305ce4ad4033868f13ae01ce317806080cf071409a81a480931084033804900e6001c21180230822110c16f852d12b101ce221800700e6019c01180870f82279a043c04900e6019c34c85df2d921792039c06700921a6433a84430bbe17942629210800f01240338699224e00942218f43000e19d4045400780ce0124211844f088643ec34c9127004a3d0c01189e7000e1314aaf85e30b5e33cc13883511cc9001e03380490d32449c0128e97089e01cca3789e721a24e545ea812f0d861b040038eb308a2101440f874f1d920b6c06d806d1f7a021c00d83eb027101b60a3860300da4f5432340879f7a0a2c71640738d32449c01293988093108c210874f001e19fc043806709a6008c20285f9004a113c208844300e601240fb81950d661254066825a80e7003c2218067010e104422782bb004604144ac805505be011c07b80250bf201240fb815b017e05641ca80730aa203cc9e7410580ce110c2278451004600640d08e3d05be0cc408241a1801e00942818143023a0c3403085f9009207dc0e18032819b256416f8201002d021e210800f0bf2113c22180cd004a13a474e8bd51d2e021c09184f90a063b3437c83070a320a5a043c0cd084210140d0874f010e036a0d0c00f004a0b9c2698061004a0c8402486b70cfe4542066c421001e019c2698405097e130c26084c5019a1a742ef867500c2009406d8049052211943d7913f033317e40fc90bf0065033625f84c3019a140c06d850500321144210800f004a0124030846506e20c92082c3711bd9033603384c1098a178c07282710b5e177c33889e6805f003c12280f7005d019e033842104c1019e08280670a5a001c066867f0bf217ac30b802516c21a6c5b98bb717022e8c0ce86a90d6615540f986c3240e0e4c12340cd8a5a04140128421019a17cc0128ba11c462dfc5d883eb0c620a545c640cd800e134c6988d891b3e33fc30c85550d662a7463681f30d02451a033c105088611442278421019a17e42f58067176d03ce097808582461422033c5eb0bf2001c19f80251d2e3d0c1d68023044e18cc325863516e60e54a8a8837107a1df43c7823f06120ee4033961503320d1a033c06701e605bc04286f1034206ca184d0650c82426a11fce750c82396a113c5eb0bf2001c19f8e971e860eb496a822716e655e441a86b3036617ec62342278d22185c2f5867f0652089c1ca8c23180e01cc617909d212e39dc11f824b06124f3c0b68748844f001c66a8cf7052a00a2066c007067e009474b8f43075a0d0c96a833f256609dc0668d9f17560e5472140cd8be6033411341058842041419b833906790d0e67f85f316e10cf663685f316950ce62fc85eb16990cde13091270d060cdc42a812f040e0ce419e876f279d0cf62f9820721962ec4a5b8b70867333fc80c8d9e866f215409782070bf217ac19b410588420984893869b020a2d842fc8cb8820b17cc0824337969a2dcc5db8337279d0c7e103831e866f0e54039410f8b0a043c03780c0866300c416f815686571a741b141d783ae4b1a192d0871cd605bc0b38fd723da3dda190c54f0aa2098a18dc12301b50c662988478862b14c423d40058a920012189c54b00090c362a6800485ef11bc002418983120012167c47300090b1623880048573156c002418b831600120c2c185000909f627d800484d713f40024079870e01e2129c5510a750806103825281230804048424980aa42a20fdc41903f5091e66b8dbc845b153c90b417f8712412a07bc9f1038a00940bf813101ee002c11e40f78b4e0e241398625045a03da0e1c465038508b603090eb04860b3c5f740f7854a189407b90c5057206cc2aa822d09ae41bc0028517162e1dfa0bfc17f029d08e626b827282ff17cc0bf42319d72141a116c0610ada0094139422b8aa235d210ecfdb26b2229a0ffc13d02b507be0ed81a7999e01820c9c03d0345015e01281930ab2) (ReplayFast.packedGroup 6 0x2f3c89d406781fe0aec03340ff81ee03fc01886810d66015c1c480610216019c3e48823065a002c41a87cd0cb6053a085c60f00c103fe07b80610c1e0b3401881a503ce015c340935300ce1fcc196800b029e34bc147913b0726481c0f5801880cf00c407b805701fe0b340858067003103fe07b803100ae1a04359876d226a208c3e687c9106a03fc1c4806101b24f4400c410bacfa073207fc057034a01fc15481ae81cb59f40ac40d98cd20c9c3308329043a073206bc1d10df102ce0729429077d027e11c81b281275a3c00240638062027c0318093047616f433b8204812702cc30d809313960222066c6b70d021afc52c827a8127024c059838b004a03342a8826904e6076c35e829f065a032c41e81a704dd033604986b701660e2c06681c503ce1a04b1186bf039a0cb406540cd812603343408273054a03560e1806081970c3c3c787610195033649986d901261adc059838b0d7e1d8406a812f1bca090c1a590b90726360406640d59266024c35b88230f9a44fc0318031013e0e2c06a963f02e60184085809681ab007421691730a1e17042c68e9481330264186406380c60222066c23d072a090a05cc0cf040605f4a05406380c602e4018862881971efc85c40639396018a063c12301820c3428382b914f102e6360803102bd02ce01880b3126e024400b956f00620e2c04881ed03e20b8c0ca814f13721a541c981bb065a0dfc1be817d03024eac5e340b38062065404881f10c320c7405981bb032e0db405c81850aa20aa40f640b9871603fc05c833317b244ac9b9838081730e0c1178bd881670cb4018809103e20654188819703da0184035c619071601ac1c9837f06fa05cc0c2828f04550246048808912da145c01886d702be24dc03081290376006400685b50335024601881e901121b5c04880b3074215ba059c4d30062022436b815f126e01844e5860d04160e2c1f083050222502c0f6813302e6061432988030fa21fd40854093830a024a04fcc6f13960272049c0930132032c06a80d701b231bc04f89cb1081024e018838b012619d433b866f2749024e044838b0062024c1868679224600c44e585bd002d024e044809313960e2c3638031016600145218587037a3a4c05d8383020a237406882c5017102ee1c5934522660b1443788d6816702240498031071619e413e838322460bec23b829d0caa44cc42e800f037a26242e04093857205e2044c0310139018e018801680b70a7c30a826e806301840448031030a016c02a806303ce070c043c02504d1018e0188185011213b403180bb001e016c1c981730cfe1d5c012805503b6021c34780cd2a2102260318393006206140ec8253004a09ba031c031030a05f40b9805b00aa31bc05d800f00c613b430b806101120cb489d828f018e08ac137408980b60154018818500c613b40ec80610c5e02ec007802909e213cc335865f05560e542fc85eb1b9a086c07b821f0496308a031c05b00aa00c40c2817318de02ec007838b01260df470c8679064e0cb4023806300c21adc33f859f0fd61f4c41b90d30111018e0598f1100c61622049c05b00aa00c40c2817d02e631bc05d800f051e018415d859f018e024c3fd87f30fae20e4869826f199e076a063c29b0532189c0598f110682018c257409784de076c04385328113076c04382692af20a7a018c05b00aa31bc1c5808923ee00c40968035018d00c601880c68127181c0db8086811319e402d805518de0e2c888829b037202b4219406587fe0c5202dc38b00ca061402d8627016631e436c8c8d012e051a02dc0bb001e01842cf8065030a024c33f80892b9621d4095839300b60c34275867911aa44441478dcd01ee0ca409b405b82560e4c03281850112016c4b795cb0176003c17780610126118c04c95b9240a58843f2814f059e13240aa81270ce219d4096943f0bd104ae04480bb001e0bbc0308065030a024c1c5837f0cf20c340aa84632c06053a044c065030a0e2c36c931101120e041bf82c30cf206f418682a30009022605d800f05de01940c2809307160e4c04482c306ea06f40bf81d502561e0404f412b80c2118cb10814f0d3a5094a18847681130e4c030818507160e0c33c86730cee0cb4186800508c656e408291a52c420bfc2f4814e80cb04ac1c580650c4e02cc63c86d9191a025c0444065812604ac05d800f06420184317806504ba098a032c0610176003c2cf867f0ada09bc2b686b309da1a3c0f788350fea202c0328fda825704ac0fc80bb041d04ae05d800f029604ac04986b30a9e19fcb49412b8296153c0b9812b00c1052e2a78173004a09bc0f791b717d104ae23294f9217a0a9a049c09302561b641c586c70296048c18680050992278c3ed8381058606f2095c09302960094095812302ab016c1c595cb061a0014adc92052d1e132401a85ad2c1a02f2049c0250606073c03081db08ca02ec00780f70d6e076c30e8093227e42fc0ec414b830a05cc01281db00c211940818019039e076428d8d2a811302cc0448c791e3e016c64683cb11be2caa0a3c0b30112061478f805b12de12ac07382f7013d04e618684632a5d04ae2fa80bb81762b9405d8c6f05c9045e8b9921b046104161c583830702078c98740bb87160154082818501764d6c81d811709920c3433c827d04d60dfc7a9812d0796)))) (q (q (ReplayFast.packedGroup 6 0x2c00e8057004a0064019827280330094166801900c2007434080210d1e00ba00cc01d0032066a010c01d03da073c05381a4803b003c01280178246001c031838b011205e40c280b923ee031c15c8581061a502c70e80bb01a20412009c0950131003e1638025001e1a0400b400f804a003c0398013054a09cc347855113ad003e01286b703b2076c2a88823227e003a009c02500260c3c039801d00ae15441c5826f180e540414f883d065a0c2c065401d8d6e01cc00588230552358c865950104de0aac26b8061054e0084362885280330a94153814d0105005e152807104e5004e0cd8197126e13b43408078801f381c030400d800e019a005c00700ce005c003c00700321b5c1c3800b21aa015409185291bc63834063818b0285002e00c800d000f0064003806101ee007436b8f11001624d4007859f02161adc66781c300b620da003c01d0032001c0cb81ed0d021a3c0488cfd00ae183409989d6800f001c0948074800f004c023802500ae00c435b8019000e0bac1398257053e039405f8ed080eb080400c4031803a00c4038c0d5038900c600c80070c42154401886b71bf60392018c0470025007600e8019002600c4023c69d031900c60cd861b054a0aac19482a50d6e1b5c003914300ae15440af826e803b0a9434086b70032001c1c6805500ea018402b808304f24d4c8a188350fe6002c06c4019804a02bc1668061003a03dc1c3807d00321a040448057008e471200cc6810112015c41187cd227e1f2441a82b503b2076c03880d91c0e022402b86810d7e1de400c8030805f0bac02b91c4803b0b1c012808900ae01f4017801d0d024ad404f80338366071415280610276070c28b81230efd007602b802f011600740e281f7039a0abc0d2401d8116007415281b302620a5200ec0570d661f2441a86bf0ec2007409e81a7006500be01786b303b5022e0cd81f503da04cc14a407d80261a74005818c80f3438c030407183b2073c0d281710399004e047801300fa022c0128f4325aa4e640a780ed1de601c403c95bf063501c6047801304c201f4012862503f607f425f831900e1023e130807d0c4a451403e808b1de618e44f78025029e03b403c92830635004e31c826100fa022c012838d029e3bcc047935b00e2238c009407184c201f4210812301f600940578ef300c2487411d825100e2024c04a8bc280e304bc0a785a104c201f407b81fb08c601c2047c0af00c203b448590b500f207ec231960300ff040c0ed4079815e01e2017c02f04e501f6130842100fa1b5c29486430ba64c2a03ec14f04c210847798639004a0bac03e85bf0b8619dc33785ab0b521b1403f817b031a0dc461b408d89ee141a03fd5b9029e03b49418079063501f60a78e2b278245a401282eb04c210840768079024603ecb148b4f23c64bec34f407980c20c544858321215e373c4eb846503b500f6070914880630cec11d8012803b093c00e825a805f24dc0c9829e80430cb431786b30d7e1f244048d630f1e032c41a87f309a6532411d865b03ca0cac0a7401d80ae00f403f4019825e0134042401584220ea2005d4930542024400e8389177e004c00a869d073e4becae589310016399402580d7005e44f416d400b873e005434e89310712572ca1b94930542024400e8bbf0026002c15d800f01ee4bec0b9802122960a4c0178de300c2015c485801905b6189c04680968033006402b809b22fe384c047813508d90086a1b80f7054202441c480cf03ba47ec0e88021005f0af41ea402180320aec03086b507c21b0436b840d1142384c0b18517011e00bc03e81f8803b524c00a800b05760a8404880f725f60a6cae5817300ae08ec07e80cd024500560188021003a524c1cf92fb1de60a840488061051e015c1c48bbf048e19bc00a81908063524c97d8ef305420244030828f2b9605cc02b80310dba009404b4031a9264bec15080910536572c1c48bbf03164322009c06700260e8c1c4818907020184071828f019e01e433b86790062015c18684631cfa54bc007401380ce0e24009831707420a6497d82d306e20f72009c03100ce03dc07f86730cee02c4051832d002602bc0938679285202cc0648101016e039a064c0af0cee19cc33c8a13191202cc05bc68100ae036c386812c8167003c030805708c64814adc85e91de62422049c093061902c605b80b3016202ba05bc02101fe19e401880130162040407380b7059e04ac16840b1819202c2080c06725a2018433b86730cf20e240578127001e04dc4f282d102020f841bb830d08c656e4b018359029d04de33c803100ae0a3c1bd81388167008403380ff01ee0cb400983350ce619e40188a13059e1a0402b80db016604b61648ef313ad02c607f8335065a19cc33c80670712189c0518021058a0c3406d837b05a6284c059826081473c4431383350cf20e2446e80a30162284c16c82f702570dec18641278cee39f207fc0f70026018407f9007001e167c307862f0d66019c340803100ae0e249a985f90f9220543f98835051e087497d869102b103fe0308031029e0adc00786250d1a18bc1c490c51d76512421288bf1982062c147837f2a8234ba009c0130216401c00740138026053a033c0ff001e019c085c5f903ed019e07f800f00c20aec1668067065a18bc33f803100ae208c40a90cb051e) (q (ReplayFast.packedGroup 6 0x41e01793ba820b00bc85b40f9805e03e2081c02f07ad0406017838481ff00bc1ce40fd805e072207dc02f1825001e003802f12f103de0178f2881eb00bc59a40ed805e5b12075c02f2449039e017923481cb00bc90540e1805e294206ec02f23a1036e01789b281b308cc00340d7805e2c4a06ac02f19b5033e017860280df00bc03740cd9252001a065c02f10b50326017881c818f00bc52d40c58e3e001a060c02f19cd02fe0179430817700bc64140b98dbe001a05bc02f2ae902ceabf8006816300bc8e540afa2ca001a054d115000d029e87d800681471ac400340a18d52001a04fc6d3000d0276352800681371a6c00340998d32001a04bc02f19a102560178b68812700bc6694091805e084a047c02f19e9022e0178322811300bc10a4087805e0832041c02f042102060178a6080ff00bc61c407d805e0c7203cc02f16dd01de0178b7280eb1abc00340738d5a001a038c02f1a0901a6353800680bf39241418e5e802b017403b8069002a017c017800700063ca402b80751b69019e281846080bf00cc1428ff08057000c017846100be482c9dd8f9b05f2140c62f836a802b001c00a805d007214b4003802f0d36449c03b846108be017c28183f12776482c01589470cf61f041fe403b805e2f8200ac039000e0054034901b050a0174001869b224e0674038803b06a6019a038c02f033a084442f8fca8077406c83182ed033a0cfc0c7807325be3b84038803b0de21bcc8c386ff29da099c0508fff043242ea039c00703623f2c296816f20d501c696f8ee100760202034c007002a000c034807100720d54033c52d00cd01c6017800306d601dc02e8003069a01c403985030bba5082039c00700ee01ca038c079000d01a6003801500ee0174001806900e201e68b880758a0601ca038c071119e001a038c05d0072000c03b800706a20d3403880738a5a1182038c007005e09b434d912700be0fd473280dc80d3001c0ce828b1ffe303c70b4067a0d6059c7b44015851a0c1400a402b805e067442d911704223f840b38f4a802b001c017852d00ee0174230845f0756104428180390d36449c354819d0d8600ac197867b00ce17443e0801480cf00bc938889528620f140b78fd080c700bc1b54061805e25ac42d405d800e14b4042885512163cc201cc02f007100a6017802880730dac001403785063fc200bc02f002d00ce13f828b0512392488e83b08007000c0ce802f00664014144828b04fe416c7368ac5000100ce00380330a5a43ea019c0070066001c01790f729ee000401b905b23a2482c2b3908c806f000c141819c800b001418684c913c500ce34d801f800e14b43574003800e000c73680331fb205bc00f4033800e00bc01981d3000639b4a1b91ed1e5605b4845852f0422001c01780031cda3cac0b6908b0a5e00dc8ac80c48067001c0018e6d1ef2059c00fc52d2115000e0018fd900b6422c0b2816b1ef246247954003800e000c019802f000e473c8bf82111f620312001c007005e041c8bf91cf02a648a410b89751e563de4802801f007241fc0b08115211614bc2268211216e296c8408271134a0fa40009077191609fc0014037805e01dc0318fd9006e019c77290b7244a416c030805c80cf00bc10881b1036a29a4718406380ee05a483491b91e55017602e92491ef101760178211007603ac03b81451c6206ac02e8fae80c301dcb2d828713c2401202ec02f244a416c108818f28622d5418780a10dfa1c9c16e81d7211900de00380338a56001c8458ca100663cac8dc8f7902ca059c73691cf1fb100ce0b5816d02c23f6473681531ef1004e11b8b4f05a1002e003812300b638342838085004a002c22891cf042e1c7c069891114f20c6a005c02f000e048c02b805b0a0e10440128e0d010a004c02780330016110c38f89a700ba1b0436180610d32467c40f803710ca047c2ee4061a506018202ec0070246141c208946f00ba01864f7831a806700bc0918507082200940428211006603d4049400b800e048c02d85070016048c02d85071c1a02140128143023a03049cc942080b714b40034057981e001a02ac0070a5a001c01782fd0246004c09f8055008e0e440a0805711a606141864057800e00bc360804f006a012c34c869b1e5201a420e8f4f04523ce448b920b244a43cc22088a5186e2a9a025c6c10246060c0254055a18a045a025c237005e37f416c803d00960012027cbbb17262d4c3408047175200945c38d230a360672026c17323b20612024c02f04aa02a40ba831d2001011e18f80068067001c01786d30b22043c2ca40318cf20c32017c1c1000d00860c28148801f001c122823b06d6003c1c58209013a401c0278d8a801f0914120823b06d60cb418886810042003c80386031b16522c35a860f0f1e1afc0128afc801f084411d831d116e2b1c00788e68043001c120836b04120e242f98c10803b3804734804100331444111401783560842007c0070d32169c2779668801b3f3c3258fe88017012438f4007801a001c00580870016001c23f81f1001e06bc00c8551002d0066030800b000e07c401481e70d1e188412186812389003e00381e70d661884121855926a61d7c0ff400b8016003c091930b003a015c012800f0246002c1758019013e0b5403f86810d66108435f85070f1e013417a94c88033) (ReplayFast.packedGroup 6 0x3e1788000800b0004005800505e1002e2fc804e800b000404f8a4500521acc000867f03e617e45bc85550441000602b809f000200a453f8d151aba314c6a68ea3171a1554359868103e61f82000c09f002a00045518121033a2a5c538886d01022a4c08186b30d0215548748235159601841c987d7065e01340a44001813e0054002851b0366270c0478ba1033e363c340832f06221acc0088acb1ce205ac1c980011bc9001604f8015000a34dc6c7807118e6012480884d703e61a04116808500aa002a002c09f0d660014047807f01261a046914005813e00145a581b3188a0c442aa8574800b1acc04f8681000a2e840cf8d2906220cb40088acb001e033a008cd2915fa003e0358d8a800b1a04359809f03e6097c5bf832d062215d42a78afd024606140028020800f1b0c04f8015000e2f5404180370022117a000c00f0001005e04e8000802b01a40004011a2fe473c06381d1037d001e02d80068013154401a40078002018c003809901421b0c36080d7013e020c83880bf020a009419780ed0cf60eac00b8432800f0264050809f0d8603e404190710006009419780ed000e19ec8e78066800f143c28496b3035a001a001c0630003016c0548003014601d43618673003210bc00480010022130c05e4011803a029c00880c30036417a004c009002a006428880750136029c13b8af7007a3df200cc01d0032029c00184c1006d002603a809b003a029c00180110082088c085801f20b200bc2258639122e0024830401f803a029c2e685c900020c04830401d802201f200dc113166e0c3c03b4003814e02a4001804300ae004403e804104aa006c02c83eb1c06009400e8ff728be02d200ec10b020203fc32682948037004412a807d008217e407a8ff7016a2fe40644019804a00e2008c043003200449b18157024a50e200cd25d0023006c019801101aa03041c4803b122e011c022819d10de021c0448ded0356027c1c1867300e5004600880a70c7100460538011006e004400d803301a6038c07284cd003202246834019899a13040664011803600cc00080a700560044847802d0039004600f80e301a600ac01980a70002006400d84c309920044485803f00420614018403f80020244022803f044900461c4809f00e619cc89d80b3000600cc000804105820b0c65680ef001217547a280111ce5007e054802b0066029c1c480010036005400e802d017a19cc00f403f807e043a016c0510502417a015c033014e0e24acb80010032006c06e80e5005600b2028c0410012424a015c0e501ba03440868111114a000c015809f144500ae00a85670056038200dc01b01ba039408480fb005b21fc89d867300e900667b8884520ea006483c402b8ae23f7200dc01b01461b0436180de803701d433883e7014e028c36193b900a2111c054801500ea19cc3608053006612c452f917f2452490c0608911049a00b461b801b04b2088c209851b005501462ff80748067029c028804300ba08bca7b803280bb03740728fb280a3010c05382e8808f07540ef8045914a0672020c0a70082013c2fc80571b3d010e04d8074808317cc027403f8002010c02085cf288900e682c80390006029c7a192d50c96421201cc65120b100d65be8311012d0056053908f122200f400a808b2122353c488803d011640ec9628ffd10a2078465980d904ee01ec05d804480672794051402f84ea09dc01a89b680573df47ee90830a22036a00dc3930d8603f41be90c1186d005601e935c8027004c02d805d002a473c062801b033a467448890b102ca3f8a009c00300ba00548ce917f01a6016c8e780c5003606744ed918900a246ec88e80571e96032c09f876b01ee00d401582ad002604547ab402b82464b1c7c840178c7e009a00ac01500ba005c01c8e08802f005400d805d008e005c015917d1d163a24488803d01163cda015c05b08bd005e02d8e87002e38a40b2819c802f3924023814500b6000c0418ef5002e02fc0c78141016e386c03180f70ed604640e5833f065e03ac10c83671cbe075417082670e961ca40bb92c71d11006e00a805d0036016c0178e491d0e00e4704802b0ad602e406680c5006639ec26680368067144415982230f8e173c38d8e8b04ca054470d924300dd00ae01c8e09006600ac7144039823647cc744402b80b63a1c0b28e4900b6015c02f827f1c6e00ac40f4037888249c4046403381d6017a017c05b004a006c02e80570006473c8ce911d237645fc8c489db00c603dc06280d301d20cbc1b3802f25c6207c12a8db504520e4416b81230a06019436092c7015e49cc1fe80ab1fc600cc858906d214a3e44820909f05c214441f48435038e24b2019d0b102ca3e42017c01b00ba44741d88033006d006e001805d005e46748bf80d301a246ec88e91cf00ae385c02d80c5007200fc9d5835705a2048c9638fe32016045400d403f80ba473c02d80c5233a276c0288e17015e09b436086c30ed6244407880a5080a01b47f1402f80ba005402b8e171c6e00bc1448e5e805f016c74380570006385c71b82f3005e0d547048107016238a4062816502420914067814105f209b401f402f85e653ec11780af0d821b0c03e80e705b1003e017800e822f00bc5ef406d805e01b202cc02f00b1044e0178112822b00bc4e7410f805e14e2085c02f1521))) (q (ReplayFast.packedGroup 3 0x14005800f0032146c00e8013013e001c34786170cfe1b0c36082db05a645fc00f8311006a0084006864b1e6a275c2a8831a804345fc150851b0046027c3618017002a032c0f5816f02d61d940568df317da012c3b5401f9f9e05bc731401d813e06cc03e8255022e5a24801401b813e001400780190a3600042f585f91745006600280070026002c00780010c2e19fc02b809f002e00547f380230bf201842f581f3065e2df45d190710cf613ac091855117da0ac413d4007813e02fc003401380161acc0078005000219fc04f8013012a01e428d8d22802717e40004011813e00549cc890b01e6004a005c00b0001) (q (ReplayFast.packedGroup 2 0x242c4888011010a467404591f50ca20572000c0050016003c000809f002a006428d800901ca4e541d5911f0bf2117c5be95b9174a070c18d400980ae0004002800b001e006428d801d0036027c003868f0c2e19fc36180170d820054006818323be09641148123004e3ce4315801f0012275a006c0570002) (ReplayFast.packedGroup 0 0x5b0006000404d80a08003000c012809f002a003c0038001007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36087 : (runProg 6 (evenMask 217) (s36087,get4 s36087 0) p36087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [57] 0 0 (by decide))
  have Z6171 := (m.poolC false [10, 12] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h47 h52 h56 h64 h76 h84 h90 h93 h100 h106 h107 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s36087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,Z7518,(R u1 Z3 1)⟩,⟨Z787,(R Z4731 u127 127),Z787,Z787⟩,⟨(R u65 Z1704 65),(R (R Z5284 u107 107) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,(R Z6754 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z4047 u76 76) u127 127),(R Z7749 u28 28),(R Z164 u36 36)⟩,⟨Z976,(R (R (R Z4872 u76 76) u107 107) u117 117),Z976,Z976⟩,⟨Z1925,Z5436,Z1925,Z1925⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6868,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4278 u90 90) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),Z5010,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u106 Z2166 106),(R Z5639 u117 117),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3375,Z7054,Z3375,Z3375⟩⟩,⟨⟨(R u93 Z631 93),(R Z4591 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5143 u84 84),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2487,(R Z5831 u127 127),Z2487,Z2487⟩,⟨Z3611,Z7258,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3868,(R Z7588 u28 28),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),(R (R Z4757 u76 76) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z5308 u117 117),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u62 Z2792 62),Z6779,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z268,Z4096,(R Z7820 u47 47),Z268⟩,⟨Z1076,(R Z4892 u76 76),Z1076,Z1076⟩,⟨Z1962,(R (R Z5480 u107 107) u127 127),Z1962,Z1962⟩,⟨Z3071,Z6894,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4311 u90 90) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1232 u120 120),(R Z5052 u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2263 u36 36) u42 42),Z5727,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3428,Z7091,Z3428,Z3428⟩⟩,⟨⟨(R Z673 u30 30),Z4626,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u93 Z1581 93),(R Z5172 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2518 57),(R Z5858 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,(R Z7297 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3915,(R Z7624 u47 47),(R u1 Z39 1)⟩,⟨Z875,(R (R (R Z4790 u76 76) u90 90) u107 107),Z875,Z875⟩,⟨(R Z1817 u107 107),(R Z5365 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6808 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4138 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1109,(R (R Z4917 u84 84) u117 117),Z1109,Z1109⟩,⟨(R u71 Z2010 71),(R Z5499 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3201 126),Z6933,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4366 u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1353,(R (R Z5075 u84 84) u90 90),Z1353,Z1353⟩,⟨Z2332,(R Z5752 u127 127),Z2332,Z2332⟩,⟨Z3472,Z7184,Z3472,Z3472⟩⟩,⟨⟨(R Z704 u110 110),Z4651,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1637,(R Z5195 u90 90),Z1637,Z1637⟩,⟨(R Z2611 u122 122),Z6289,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3719,(R Z7413 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4018 u76 76),(R Z7696 u28 28),(R u65 Z71 65)⟩,⟨Z921,(R Z4832 u76 76),Z921,Z921⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z5395 u90 90),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u57 Z2941 57),Z6835,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4183 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),Z4958,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2067 100),(R Z5619 u107 107),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3325,Z6987,Z3325,Z3325⟩⟩,⟨⟨Z550,(R Z4467 u127 127),Z550,Z550⟩,⟨Z1390,(R Z5097 u84 84),Z1390,Z1390⟩,⟨(R Z2449 u107 107),(R Z5809 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3534,Z7223,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z749 71),(R Z4691 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1656,Z5241,Z1656,Z1656⟩,⟨(R Z2661 u116 116),Z6731,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3760,Z7479,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R Z7530 u28 28),(R u1 Z7 1)⟩,⟨Z799,(R Z4736 u76 76),Z799,Z799⟩,⟨(R Z1735 u36 36),(R Z5288 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2743,Z6759,Z2743,Z2743⟩⟩,⟨⟨Z194,Z4054,(R (R Z7756 u28 28) u47 47),Z194⟩,⟨(R u52 Z983 52),(R Z4877 u76 76),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1935,Z5457,Z1935,Z1935⟩,⟨(R u57 Z3021 57),(R Z6875 u47 47),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4290 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u56 Z1191 56),Z5030,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z5645,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3384,Z7064,Z3384,Z3384⟩⟩,⟨⟨(R u93 Z641 93),(R Z4600 u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5157 u84 84) u107 107),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2497,Z5838,Z2497,Z2497⟩,⟨Z3616,Z7268,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,(R Z7592 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R (R Z4762 u76 76) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1756 106),(R Z5319 u90 90),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6788,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z288,Z4104,Z7829,Z288⟩,⟨Z1088,(R (R Z4899 u76 76) u117 117),Z1088,Z1088⟩,⟨(R Z1972 u110 110),(R Z5484 u117 117),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z3118 u116 116) u122 122),Z6904,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z430 65),Z4338,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z5058 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 (R u100 Z2279 100) 106),Z5732,(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,⟨Z3443,Z7114,Z3443,Z3443⟩⟩,⟨⟨(R Z678 u30 30),Z4631,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u93 Z1590 93),(R (R Z5177 u84 84) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2541 121),(R Z5868 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,Z7337,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3979 u76 76) u84 84),(R Z7631 u47 47),(R u1 Z43 1)⟩,⟨Z883,(R (R (R Z4795 u76 76) u90 90) u117 117),Z883,Z883⟩,⟨(R u100 Z1849 100),(R (R Z5369 u90 90) u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u56 (R u52 Z2884 52) 56),Z6813,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4148 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1116,Z4931,Z1116,Z1116⟩,⟨(R u71 Z2018 71),(R (R Z5505 u117 117) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6942,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z500,(R Z4435 u107 107),Z500,Z500⟩,⟨(R Z1365 u28 28),(R (R Z5081 u84 84) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5794 u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3498,(R Z7192 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z713 7),Z4656,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1641,(R (R Z5204 u90 90) u117 117),Z1641,Z1641⟩,⟨(R u52 Z2619 52),(R Z6409 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3727,(R Z7434 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4025 u76 76),Z7717,(R u7 (R u1 Z99 1) 7)⟩,⟨Z940,(R (R Z4837 u76 76) u127 127),Z940,Z940⟩,⟨Z1893,(R Z5401 u90 90),Z1893,Z1893⟩,⟨(R u57 Z2946 57),(R Z6841 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,(R Z4191 u90 90),Z334,Z334⟩,⟨(R u7 Z1143 7),(R Z4982 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2080 u120 120),Z5625,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3333,Z7003,Z3333,Z3333⟩⟩,⟨⟨Z557,Z4527,Z557,Z557⟩,⟨Z1427,(R Z5116 u84 84),Z1427,Z1427⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z5816 u107 107) u127 127),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3548,Z7243,Z3548,Z3548⟩⟩,⟨⟨Z768,Z4702,Z768,Z768⟩,⟨(R u1 Z1663 1),Z5260,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,Z6735,Z2665,Z2665⟩,⟨Z3776,(R Z7487 u47 47),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,Z7571,(R u1 Z15 1)⟩,⟨(R Z807 u76 76),(R Z4746 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u106 (R u100 Z1740 100) 106),Z5293,(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,⟨(R u62 Z2777 62),Z6764,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4071,(R Z7765 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1044 u29 29),(R (R Z4882 u76 76) u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1948,Z5462,Z1948,Z1948⟩,⟨(R u57 Z3031 57),Z6884,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4298 u90 90) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u56 Z1200 56),Z5037,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2198,(R Z5717 u107 107),Z2198,Z2198⟩,⟨Z3390,Z7070,Z3390,Z3390⟩⟩,⟨⟨Z653,(R Z4614 u107 107),Z653,Z653⟩,⟨(R u126 Z1546 126),(R (R Z5163 u84 84) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2501 u110 110),(R Z5843 u117 117),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3620,(R Z7284 u47 47),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,Z7598,(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R (R (R Z4767 u76 76) u84 84) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1779,(R Z5325 u90 90),Z1779,Z1779⟩,⟨(R u56 Z2830 56),Z6795,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z292,Z4116,(R Z7843 u47 47),Z292⟩,⟨(R Z1098 u30 30),(R (R Z4905 u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1977,Z5489,Z1977,Z1977⟩,⟨(R (R Z3123 u116 116) u122 122),Z6918,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z443,Z4344,Z443,Z443⟩,⟨(R u121 Z1277 121),(R Z5065 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,Z5738,Z2295,Z2295⟩,⟨Z3452,(R Z7164 u47 47),Z3452,Z3452⟩⟩,⟨⟨Z689,Z4641,Z689,Z689⟩,⟨Z1614,(R (R Z5182 u84 84) u127 127),Z1614,Z1614⟩,⟨Z2560,Z6001,Z2560,Z2560⟩,⟨Z3675,(R Z7358 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3990 u76 76),Z7672,(R u65 Z63 65)⟩,⟨Z909,(R Z4806 u76 76),Z909,Z909⟩,⟨(R u100 Z1857 100),(R (R Z5383 u90 90) u107 107),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u56 (R u52 Z2897 52) 56),Z6822,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4163 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1123,(R Z4941 u90 90),Z1123,Z1123⟩,⟨(R u71 Z2023 71),Z5601,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3237 u47 47),Z6960,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z519,Z4450,Z519,Z519⟩,⟨Z1372,(R (R Z5086 u84 84) u90 90),Z1372,Z1372⟩,⟨(R u62 Z2356 62),(R (R Z5798 u107 107) u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3505,Z7202,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z733 71),Z4667,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1646,Z5215,Z1646,Z1646⟩,⟨Z2651,Z6713,Z2651,Z2651⟩,⟨Z3735,Z7443,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4031 u76 76),Z7729,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z964 u84 84),(R Z4853 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1902,(R Z5406 u90 90),Z1902,Z1902⟩,⟨(R u121 Z2956 121),(R (R Z6845 u28 28) u47 47),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4239 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),Z4986,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2100 57),Z5630,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3351,(R Z7035 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R Z569 u28 28),Z4532,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5121 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2472,Z5821,Z2472,Z2472⟩,⟨Z3564,(R Z7248 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z776,(R Z4707 u127 127),Z776,Z776⟩,⟨(R u65 Z1689 65),Z5266,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6744,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,⟨Z3783,Z7496,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,Z7581,(R u65 Z19 65)⟩,⟨Z811,(R (R Z4751 u76 76) u84 84),Z811,Z811⟩,⟨(R u106 Z1746 106),(R Z5299 u117 117),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6772,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4088 u107 107),Z7790,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1051 93),(R Z4887 u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1954,(R Z5475 u107 107),Z1954,Z1954⟩,⟨(R u121 Z3046 121),Z6888,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4306 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,(R Z5043 u117 117),Z1222,Z1222⟩,⟨Z2248,(R Z5723 u107 107),Z2248,Z2248⟩,⟨Z3420,(R Z7079 u47 47),Z3420,Z3420⟩⟩,⟨⟨Z663,(R (R Z4619 u107 107) u127 127),Z663,Z663⟩,⟨Z1563,(R Z5167 u84 84),Z1563,Z1563⟩,⟨(R Z2506 u110 110),(R (R Z5849 u117 117) u127 127),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3637,(R Z7291 u47 47),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z35,Z3884,(R Z7615 u47 47),Z35⟩,⟨Z859,(R Z4778 u76 76),Z859,Z859⟩,⟨(R Z1789 u36 36),(R Z5346 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6802,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z296,(R (R Z4126 u84 84) u90 90),Z296,Z296⟩,⟨Z1103,(R Z4913 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z5494,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z3181 62),Z6926,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z457,(R Z4355 u117 117),Z457,Z457⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5069 u84 84) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2318 u47 47),(R Z5743 u117 117),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3458,Z7176,Z3458,Z3458⟩⟩,⟨⟨(R Z700 u110 110),(R Z4646 u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5188 u84 84) u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2605,Z6171,Z2605,Z2605⟩,⟨Z3691,Z7398,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4007 u76 76),(R Z7690 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4812 u76 76) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1866 100),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u57 Z2936 57),(R Z6829 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4171 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1127,(R (R Z4948 u90 90) u117 117),Z1127,Z1127⟩,⟨(R Z2052 u36 36),Z5606,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6976,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4462,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1378,(R (R Z5093 u84 84) u107 107),Z1378,Z1378⟩,⟨(R u62 Z2368 62),(R (R Z5803 u107 107) u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3527,Z7211,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z742 71),(R Z4679 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1652,(R Z5221 u127 127),Z1652,Z1652⟩,⟨Z2657,Z6717,Z2657,Z2657⟩,⟨Z3741,(R Z7448 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z155,(R Z4042 u76 76),(R Z7737 u28 28),Z155⟩,⟨Z969,(R (R Z4858 u76 76) u127 127),Z969,Z969⟩,⟨(R Z1921 u117 117),(R (R Z5413 u90 90) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2963 121),Z6863,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4251 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),Z5004,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5634 u117 117),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3357,(R Z7043 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z623 u29 29),(R Z4540 u117 117),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u93 Z1487 93),(R (R Z5139 u84 84) u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2479 u47 47) u64 64),Z5826,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3570,(R Z7252 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z780,(R Z4715 u117 117),Z780,Z780⟩,⟨(R u65 Z1698 65),(R Z5279 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u52 Z2679 52) 56),Z6750,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,⟨Z3806,Z7513,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R Z7519 u47 47),(R u1 Z4 1)⟩,⟨Z788,(R Z4732 u127 127),Z788,Z788⟩,⟨Z1706,Z5285,Z1706,Z1706⟩,⟨Z2738,Z6755,Z2738,Z2738⟩⟩,⟨⟨(R Z165 u36 36),(R Z4049 u84 84),(R (R Z7751 u28 28) u47 47),(R Z165 u36 36)⟩,⟨(R u52 Z977 52),(R (R Z4874 u76 76) u107 107),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1926,Z5438,Z1926,Z1926⟩,⟨Z3018,Z6870,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),(R Z4283 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R Z5023 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u106 Z2171 106),Z5641,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3376,Z7055,Z3376,Z3376⟩⟩,⟨⟨Z632,(R Z4594 u107 107),Z632,Z632⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5144 u84 84) u117 117),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2488,(R Z5833 u117 117),Z2488,Z2488⟩,⟨Z3613,Z7261,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3873,(R Z7589 u28 28),(R u65 Z24 65)⟩,⟨(R u1 Z827 1),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R (R Z5309 u117 117) u127 127),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u126 Z2815 126),Z6780,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z269,Z4099,Z7822,Z269⟩,⟨Z1077,(R (R Z4893 u76 76) u127 127),Z1077,Z1077⟩,⟨Z1963,Z5481,Z1963,Z1963⟩,⟨(R (R Z3094 u28 28) u64 64),Z6895,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4318,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5053 u117 117) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5728 u117 117),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3430,Z7096,Z3430,Z3430⟩⟩,⟨⟨(R Z675 u30 30),Z4627,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u93 Z1582 93),(R Z5173 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2524 57),(R (R Z5859 u117 117) u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3647,Z7303,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3939 u107 107),Z7626,(R u1 Z40 1)⟩,⟨Z877,(R (R Z4791 u76 76) u90 90),Z877,Z877⟩,⟨(R u100 Z1845 100),(R Z5366 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6809,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4139 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1112,(R Z4919 u84 84),Z1112,Z1112⟩,⟨(R u71 Z2012 71),Z5501,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3203 126),Z6934,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4425,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1358,(R (R Z5077 u84 84) u90 90),Z1358,Z1358⟩,⟨Z2334,(R Z5789 u107 107),Z2334,Z2334⟩,⟨Z3473,Z7188,Z3473,Z3473⟩⟩,⟨⟨Z705,Z4652,Z705,Z705⟩,⟨Z1638,(R Z5200 u90 90),Z1638,Z1638⟩,⟨(R (R Z2612 u116 116) u122 122),Z6335,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3722,Z7418,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z87,(R Z4019 u76 76),Z7700,Z87⟩,⟨Z924,(R Z4833 u76 76),Z924,Z924⟩,⟨Z1871,(R (R Z5396 u90 90) u127 127),Z1871,Z1871⟩,⟨(R u57 Z2942 57),(R Z6836 u47 47),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4184 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),Z4959,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2069 100),(R (R Z5621 u107 107) u117 117),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3326,Z6991,Z3326,Z3326⟩⟩,⟨⟨Z551,(R Z4518 u107 107),Z551,Z551⟩,⟨Z1391,(R (R Z5098 u84 84) u117 117),Z1391,Z1391⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z5810 u107 107) u127 127),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3545,(R Z7224 u47 47),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z751 71),(R Z4692 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1657,Z5242,Z1657,Z1657⟩,⟨(R Z2662 u116 116),Z6732,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3762,(R Z7480 u47 47),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3835,(R Z7558 u47 47),(R u1 Z9 1)⟩,⟨Z800,(R (R Z4742 u76 76) u107 107),Z800,Z800⟩,⟨(R (R Z1736 u36 36) u42 42),Z5290,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2744,Z6760,Z2744,Z2744⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4055,(R Z7759 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u52 Z986 52),(R Z4878 u76 76),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1936,Z5458,Z1936,Z1936⟩,⟨(R u57 Z3022 57),Z6877,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4291 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1193,(R Z5032 u117 117),Z1193,Z1193⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z5648 u117 117),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3385,Z7067,Z3385,Z3385⟩⟩,⟨⟨(R u93 Z644 93),(R Z4602 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5158 u84 84) u107 107),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2498,(R Z5839 u117 117),Z2498,Z2498⟩,⟨Z3617,Z7274,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,(R Z7593 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R (R Z4763 u76 76) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,(R Z5320 u90 90),Z1757,Z1757⟩,⟨Z2825,Z6789,Z2825,Z2825⟩⟩,⟨⟨Z289,(R Z4107 u117 117),(R Z7831 u47 47),Z289⟩,⟨Z1092,(R (R (R Z4900 u76 76) u117 117) u127 127),Z1092,Z1092⟩,⟨(R Z1974 u110 110),Z5486,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6907 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z431 65),Z4339,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1256 u29 29),(R Z5060 u84 84),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R u106 Z2280 106),(R Z5734 u117 117),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3445,(R Z7132 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z679,Z4632,Z679,Z679⟩,⟨(R u93 Z1591 93),(R Z5178 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2542 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,Z7352,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3980 u76 76) u84 84),(R Z7648 u28 28),(R u1 Z44 1)⟩,⟨Z884,(R (R Z4797 u76 76) u90 90),Z884,Z884⟩,⟨(R u100 Z1851 100),(R Z5371 u90 90),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u56 (R u52 Z2885 52) 56),Z6814,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4154 u84 84) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1118,(R Z4933 u117 117),Z1118,Z1118⟩,⟨(R u71 Z2019 71),(R Z5508 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3233 u64 64),Z6946,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z503,Z4439,Z503,Z503⟩,⟨Z1368,(R (R Z5082 u84 84) u90 90),Z1368,Z1368⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5795 u107 107) u127 127),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3500,Z7197,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z716 7),(R Z4658 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1642,(R Z5206 u90 90),Z1642,Z1642⟩,⟨(R u52 Z2620 52),(R (R Z6559 u28 28) u47 47),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3729,Z7439,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4026 u76 76),Z7723,(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,(R (R Z4850 u76 76) u107 107),Z943,Z943⟩,⟨Z1894,(R (R Z5402 u90 90) u127 127),Z1894,Z1894⟩,⟨(R u57 Z2947 57),(R Z6842 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4203,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),Z4983,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z5626,Z2083,Z2083⟩,⟨Z3335,Z7022,Z3335,Z3335⟩⟩,⟨⟨Z559,Z4528,Z559,Z559⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5118 u84 84) u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2454,Z5817,Z2454,Z2454⟩,⟨Z3550,Z7244,Z3550,Z3550⟩⟩,⟨⟨Z770,Z4703,Z770,Z770⟩,⟨(R u1 Z1666 1),Z5261,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6737,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,⟨Z3778,Z7490,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,Z7577,(R u1 Z16 1)⟩,⟨Z808,(R (R Z4747 u76 76) u117 117),Z808,Z808⟩,⟨(R u100 Z1741 100),(R Z5294 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u62 Z2780 62),Z6768,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4079,(R (R Z7767 u28 28) u47 47),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,(R Z4883 u76 76),Z1046,Z1046⟩,⟨Z1949,(R Z5463 u127 127),Z1949,Z1949⟩,⟨(R u57 Z3032 57),Z6885,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z386,(R (R Z4299 u90 90) u117 117),Z386,Z386⟩,⟨(R u56 Z1202 56),(R Z5038 u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2204,(R Z5718 u107 107),Z2204,Z2204⟩,⟨Z3413,Z7071,Z3413,Z3413⟩⟩,⟨⟨Z654,(R Z4615 u107 107),Z654,Z654⟩,⟨Z1553,(R (R (R Z5164 u84 84) u107 107) u127 127),Z1553,Z1553⟩,⟨(R Z2502 u110 110),Z5845,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3632,Z7286,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,Z7604,(R u65 Z32 65)⟩,⟨(R u65 Z853 65),(R (R Z4768 u76 76) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1782,(R (R Z5326 u90 90) u127 127),Z1782,Z1782⟩,⟨(R u56 Z2833 56),(R Z6796 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z293,(R Z4119 u127 127),Z7845,Z293⟩,⟨(R Z1100 u30 30),(R Z4906 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1981 7),(R Z5490 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6919,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z446,Z4351,Z446,Z446⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5066 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2304,(R Z5739 u117 117),Z2304,Z2304⟩,⟨Z3454,(R Z7167 u47 47),Z3454,Z3454⟩⟩,⟨⟨Z690,Z4642,Z690,Z690⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5183 u84 84) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2576 52),Z6037,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3677,(R (R Z7359 u28 28) u47 47),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3992 u76 76),Z7674,(R u65 Z64 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4807 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1859 100),(R (R Z5384 u90 90) u107 107),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6823,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4166 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1124,(R Z4944 u90 90),Z1124,Z1124⟩,⟨Z2030,Z5602,Z2030,Z2030⟩,⟨(R u126 Z3302 126),(R Z6961 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4451,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1373,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1373,Z1373⟩,⟨(R u62 Z2358 62),(R Z5800 u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3517,Z7204,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z736 71),Z4668,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1649,Z5216,Z1649,Z1649⟩,⟨Z2652,Z6714,Z2652,Z2652⟩,⟨Z3737,(R Z7445 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4032 u76 76),(R Z7731 u47 47),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z966 u84 84),(R Z4854 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1908,(R (R Z5407 u90 90) u127 127),Z1908,Z1908⟩,⟨(R u121 Z2957 121),(R Z6847 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4240 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R Z4987 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2102 57),(R Z5631 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3352,Z7037,Z3352,Z3352⟩⟩,⟨⟨Z599,Z4535,Z599,Z599⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5122 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z5822 u127 127),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3566,(R Z7249 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z777,(R Z4708 u127 127),Z777,Z777⟩,⟨(R u65 Z1692 65),(R Z5267 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 (R u52 Z2673 52) 56),(R Z6745 u47 47),(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,⟨Z3801,Z7497,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,Z7583,(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 (R u100 Z1749 100) 106),Z5301,(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6774,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z247,Z4091,(R Z7791 u47 47),Z247⟩,⟨(R u93 Z1054 93),(R (R Z4888 u76 76) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1956,(R Z5476 u107 107),Z1956,Z1956⟩,⟨(R u121 Z3048 121),Z6889,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4307 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1229 u84 84),Z5045,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2249,(R (R Z5724 u107 107) u127 127),Z2249,Z2249⟩,⟨Z3422,Z7081,Z3422,Z3422⟩⟩,⟨⟨Z665,(R (R Z4620 u107 107) u127 127),Z665,Z665⟩,⟨(R Z1574 u29 29),(R (R Z5168 u84 84) u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2507,(R Z5852 u127 127),Z2507,Z2507⟩,⟨Z3641,Z7293,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,Z7617,(R u1 Z36 1)⟩,⟨Z864,(R (R Z4780 u76 76) u117 117),Z864,Z864⟩,⟨(R Z1790 u36 36),(R (R Z5348 u90 90) u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6803 u47 47),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z297,(R (R Z4127 u84 84) u90 90),Z297,Z297⟩,⟨Z1105,(R Z4914 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1993 7),(R Z5495 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3182 62),Z6928,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z462 u42 42),Z4362,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1312 u28 28),(R Z5071 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2319 u47 47),Z5745,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3469,Z7177,Z3469,Z3469⟩⟩,⟨⟨(R Z701 u110 110),(R Z4647 u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5189 u84 84) u117 117) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6175,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3696,Z7407,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4008 u76 76),(R Z7692 u28 28),(R u65 Z68 65)⟩,⟨(R Z915 u90 90),(R (R Z4829 u76 76) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5390 u90 90),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u57 Z2938 57),Z6830,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4172 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1128,(R Z4950 u90 90),Z1128,Z1128⟩,⟨(R u100 Z2057 100),(R Z5607 u127 127),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3317,(R Z6979 u47 47),Z3317,Z3317⟩⟩,⟨⟨(R Z545 u107 107),Z4463,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1379,(R Z5094 u84 84),Z1379,Z1379⟩,⟨Z2429,(R Z5805 u107 107),Z2429,Z2429⟩,⟨Z3528,(R Z7212 u47 47),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z745 71),(R Z4680 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1653,(R Z5238 u107 107),Z1653,Z1653⟩,⟨Z2658,Z6718,Z2658,Z2658⟩,⟨Z3756,(R Z7449 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z158,(R Z4043 u76 76),(R (R Z7738 u28 28) u47 47),Z158⟩,⟨Z971,(R (R Z4868 u76 76) u107 107),Z971,Z971⟩,⟨(R Z1922 u117 117),(R (R (R Z5414 u90 90) u117 117) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6864,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4254 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),Z5005,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z5636,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3359,Z7049,Z3359,Z3359⟩⟩,⟨⟨Z626,Z4547,Z626,Z626⟩,⟨(R u93 Z1490 93),(R Z5140 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2480 u64 64),(R Z5827 u127 127),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3572,(R Z7253 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z782,(R Z4716 u117 117),Z782,Z782⟩,⟨(R u65 Z1700 65),(R Z5280 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2681 52),Z6751,(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3808,Z7515,Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R Z7526 u28 28),(R u1 Z5 1)⟩,⟨Z794,(R (R Z4733 u76 76) u84 84),Z794,Z794⟩,⟨Z1712,Z5286,Z1712,Z1712⟩,⟨Z2740,Z6757,Z2740,Z2740⟩⟩,⟨⟨(R Z166 u36 36),(R Z4051 u84 84),(R Z7753 u28 28),(R Z166 u36 36)⟩,⟨(R u52 Z980 52),(R (R (R Z4875 u76 76) u107 107) u127 127),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1928,(R Z5439 u117 117),Z1928,Z1928⟩,⟨(R u57 Z3019 57),(R Z6871 u47 47),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4284 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,(R Z5027 u107 107),Z1182,Z1182⟩,⟨(R u106 Z2177 106),(R Z5642 u127 127),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3380,Z7056,Z3380,Z3380⟩⟩,⟨⟨(R u93 Z635 93),(R Z4595 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5146 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2489,(R (R Z5834 u117 117) u127 127),Z2489,Z2489⟩,⟨Z3614,(R Z7262 u47 47),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3874,(R Z7590 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z830 1),(R (R Z4760 u76 76) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1754 100),(R Z5312 u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u126 Z2816 126),Z6782,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z270,Z4100,(R Z7824 u47 47),Z270⟩,⟨Z1079,(R Z4896 u76 76),Z1079,Z1079⟩,⟨Z1966,Z5482,Z1966,Z1966⟩,⟨Z3104,Z6897,Z3104,Z3104⟩⟩,⟨⟨(R u65 Z427 65),Z4327,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5056 u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2266 u36 36) u42 42),Z5730,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3433,(R Z7097 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R Z676 u30 30),Z4628,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1584,(R (R Z5174 u84 84) u117 117),Z1584,Z1584⟩,⟨(R u57 Z2525 57),(R Z5862 u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3651,Z7309,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3967,(R Z7627 u47 47),(R u1 Z41 1)⟩,⟨Z879,(R (R Z4792 u76 76) u90 90),Z879,Z879⟩,⟨(R u100 Z1846 100),(R Z5367 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u56 (R u52 Z2879 52) 56),Z6811,(R u56 (R u52 Z2879 52) 56),(R u56 (R u52 Z2879 52) 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4140 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,(R Z4921 u90 90),Z1114,Z1114⟩,⟨(R u71 Z2013 71),(R Z5502 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3208 126),(R Z6936 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z493,Z4427,Z493,Z493⟩,⟨(R Z1363 u28 28),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2336,(R Z5790 u107 107),Z2336,Z2336⟩,⟨Z3475,Z7189,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z707 7),Z4654,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1639,(R Z5201 u90 90),Z1639,Z1639⟩,⟨Z2613,(R Z6337 u47 47),Z2613,Z2613⟩,⟨Z3724,(R Z7420 u47 47),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z88,(R Z4020 u76 76),Z7701,Z88⟩,⟨Z926,(R (R Z4834 u76 76) u117 117),Z926,Z926⟩,⟨Z1879,(R Z5397 u90 90),Z1879,Z1879⟩,⟨(R u57 Z2944 57),(R Z6839 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4187 u84 84) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),Z4960,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2071,(R Z5623 u107 107),Z2071,Z2071⟩,⟨Z3327,(R Z6996 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z553,Z4523,Z553,Z553⟩,⟨Z1392,(R Z5100 u84 84),Z1392,Z1392⟩,⟨(R Z2451 u127 127),(R (R Z5812 u107 107) u117 117),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3546,Z7234,Z3546,Z3546⟩⟩,⟨⟨Z758,(R Z4695 u117 117),Z758,Z758⟩,⟨Z1658,Z5245,Z1658,Z1658⟩,⟨(R Z2663 u116 116),Z6733,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3763,Z7482,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,(R Z7561 u47 47),(R u1 Z12 1)⟩,⟨(R Z805 u76 76),(R Z4743 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1738 u36 36) u42 42),(R Z5291 u127 127),(R (R Z1738 u36 36) u42 42),(R (R Z1738 u36 36) u42 42)⟩,⟨Z2772,(R Z6761 u47 47),Z2772,Z2772⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4056,(R (R Z7760 u28 28) u47 47),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u52 Z989 52),(R (R Z4879 u76 76) u117 117),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1937,Z5459,Z1937,Z1937⟩,⟨(R u57 Z3029 57),(R Z6878 u47 47),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4294 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1195 56),Z5034,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z5649 u117 117) u127 127),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3386,Z7068,Z3386,Z3386⟩⟩,⟨⟨Z647,(R Z4603 u107 107),Z647,Z647⟩,⟨(R u126 Z1541 126),(R (R Z5159 u84 84) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2499,Z5841,Z2499,Z2499⟩,⟨Z3618,(R Z7275 u47 47),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,(R (R Z7594 u28 28) u47 47),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 Z1758 106),(R Z5321 u90 90),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u56 Z2826 56),(R Z6790 u47 47),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z290,(R Z4108 u117 117),(R Z7834 u47 47),Z290⟩,⟨Z1095,(R (R Z4903 u76 76) u127 127),Z1095,Z1095⟩,⟨(R Z1975 u110 110),(R Z5487 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3120 u122 122),Z6913,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z436,Z4342,Z436,Z436⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5062 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u106 (R u100 Z2282 100) 106),Z5736,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨Z3447,(R Z7133 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z680,(R Z4634 u117 117),Z680,Z680⟩,⟨(R Z1604 u127 127),(R (R Z5179 u84 84) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2547 121),Z5963,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3668,(R Z7353 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3983 u76 76),(R (R Z7649 u28 28) u47 47),(R u1 Z45 1)⟩,⟨Z887,(R (R (R Z4798 u76 76) u90 90) u127 127),Z887,Z887⟩,⟨(R u100 Z1853 100),(R (R Z5372 u90 90) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u56 Z2888 56),(R Z6815 u47 47),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4160 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1119,Z4935,Z1119,Z1119⟩,⟨(R u71 Z2021 71),(R Z5599 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6948,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z514,Z4443,Z514,Z514⟩,⟨Z1369,(R (R Z5083 u84 84) u90 90),Z1369,Z1369⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5796 u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3501,Z7198,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z719 7),(R Z4659 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1643,(R (R Z5207 u90 90) u127 127),Z1643,Z1643⟩,⟨(R u52 Z2623 52),(R Z6689 u47 47),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3732,Z7440,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4028 u76 76),(R Z7724 u47 47),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,(R Z4851 u76 76),Z958,Z958⟩,⟨Z1898,(R Z5403 u90 90),Z1898,Z1898⟩,⟨(R u57 Z2948 57),(R Z6843 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4227,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),Z4984,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z5627,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3339,(R Z7024 u47 47),Z3339,Z3339⟩⟩,⟨⟨Z561,Z4529,Z561,Z561⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5119 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2465,Z5818,Z2465,Z2465⟩,⟨Z3559,(R Z7245 u47 47),Z3559,Z3559⟩⟩,⟨⟨Z771,Z4704,Z771,Z771⟩,⟨(R u1 Z1672 1),Z5262,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2668 52),(R Z6738 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3780,(R Z7491 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R Z7578 u28 28),(R u1 Z17 1)⟩,⟨(R Z809 u76 76),(R Z4749 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u106 Z1743 106),Z5296,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u62 Z2781 62),(R Z6769 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4080,(R Z7779 u47 47),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1047 u29 29),(R Z4884 u76 76),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1950,(R Z5473 u107 107),Z1950,Z1950⟩,⟨(R u57 Z3033 57),Z6886,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4300 u90 90) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1203,Z5040,Z1203,Z1203⟩,⟨(R Z2212 u47 47),(R Z5719 u107 107),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3415,(R Z7072 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z657,(R Z4616 u107 107),Z657,Z657⟩,⟨Z1560,(R Z5165 u84 84),Z1560,Z1560⟩,⟨(R Z2503 u110 110),(R Z5846 u127 127),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3633,(R Z7287 u47 47),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,Z7612,(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R Z4771 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u36 36),(R Z5344 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 Z2834 56),Z6799,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z294,(R Z4123 u84 84),(R Z7847 u47 47),Z294⟩,⟨(R Z1101 u30 30),(R Z4908 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1984 7),Z5492,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6920,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z452,Z4352,Z452,Z452⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5067 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2313,Z5741,Z2313,Z2313⟩,⟨Z3455,(R Z7171 u47 47),Z3455,Z3455⟩⟩,⟨⟨Z692,Z4643,Z692,Z692⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5185 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2585,Z6039,Z2585,Z2585⟩,⟨Z3689,Z7387,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3998 u76 76),Z7677,(R u65 Z65 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4808 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1862 100),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u57 Z2933 57),Z6825,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4168 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1125,(R Z4945 u90 90),Z1125,Z1125⟩,⟨(R u56 Z2038 56),Z5603,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3303 126),Z6964,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4452,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1375,(R Z5089 u84 84),Z1375,Z1375⟩,⟨(R u62 Z2362 62),(R (R Z5801 u107 107) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3519,(R Z7205 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z739 71),(R Z4671 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1650,(R Z5218 u117 117),Z1650,Z1650⟩,⟨Z2655,Z6715,Z2655,Z2655⟩,⟨Z3738,(R Z7446 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4034 u76 76) u117 117),(R Z7734 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z967 u84 84),(R (R Z4855 u76 76) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1919,(R (R Z5408 u90 90) u117 117),Z1919,Z1919⟩,⟨(R u121 Z2961 121),(R Z6853 u47 47),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4247,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),Z4989,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5632,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3353,Z7038,Z3353,Z3353⟩⟩,⟨⟨(R Z620 u29 29),Z4536,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1484 93),(R Z5125 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2477 u47 47) u64 64),Z5823,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3568,(R Z7250 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z778,(R Z4713 u117 117),Z778,Z778⟩,⟨(R u65 Z1694 65),(R Z5277 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2675 52),Z6748,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3803,Z7501,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,Z7584,(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R (R Z4753 u76 76) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1750 100),(R Z5302 u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u62 Z2789 62),Z6775,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z263,Z4092,Z7793,Z263⟩,⟨(R u93 Z1060 93),(R Z4889 u76 76),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1957,(R (R Z5477 u107 107) u117 117),Z1957,Z1957⟩,⟨(R u121 Z3059 121),Z6890,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4308 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5046 u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2252,Z5725,Z2252,Z2252⟩,⟨Z3425,Z7082,Z3425,Z3425⟩⟩,⟨⟨Z667,Z4623,Z667,Z667⟩,⟨(R Z1577 u29 29),(R Z5170 u84 84),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u57 Z2509 57),Z5855,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,Z7294,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R Z7620 u47 47),(R u1 Z37 1)⟩,⟨Z871,(R Z4782 u76 76),Z871,Z871⟩,⟨(R u100 Z1794 100),(R Z5350 u90 90),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6806,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z298,(R (R Z4128 u84 84) u90 90),Z298,Z298⟩,⟨Z1106,(R Z4915 u84 84),Z1106,Z1106⟩,⟨(R u7 Z1996 7),Z5497,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3191 62),Z6931,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z464 u42 42),Z4363,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5072 u84 84) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2320,(R Z5748 u117 117),Z2320,Z2320⟩,⟨Z3470,(R Z7178 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z702 u110 110),Z4649,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1633,(R (R Z5192 u84 84) u127 127),Z1633,Z1633⟩,⟨(R (R Z2608 u116 116) u122 122),Z6233,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3716,(R Z7408 u47 47),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4014 u76 76) u107 107),(R Z7693 u28 28),(R u65 Z69 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4830 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5391 u90 90),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u57 Z2939 57),Z6832,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4176 u84 84) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,Z4953,Z1129,Z1129⟩,⟨Z2058,(R Z5617 u107 107),Z2058,Z2058⟩,⟨Z3319,(R Z6982 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z547,Z4464,Z547,Z547⟩,⟨Z1388,(R Z5095 u84 84),Z1388,Z1388⟩,⟨Z2431,(R (R Z5806 u107 107) u127 127),Z2431,Z2431⟩,⟨Z3530,Z7216,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z746 71),Z4687,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1654,Z5239,Z1654,Z1654⟩,⟨Z2659,Z6720,Z2659,Z2659⟩,⟨Z3758,(R (R Z7450 u28 28) u47 47),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z162,(R Z4044 u76 76),(R Z7740 u28 28),Z162⟩,⟨Z973,(R (R Z4869 u76 76) u107 107),Z973,Z973⟩,⟨(R Z1923 u117 117),(R (R Z5417 u90 90) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6865,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4263 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),Z5006,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),(R Z5637 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3372,(R Z7050 u47 47),Z3372,Z3372⟩⟩,⟨⟨(R u93 Z628 93),(R Z4551 u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5141 u84 84),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2485,(R Z5828 u117 117),Z2485,Z2485⟩,⟨Z3575,(R (R Z7254 u28 28) u47 47),Z3575,Z3575⟩⟩,⟨⟨Z783,(R (R Z4719 u117 117) u127 127),Z783,Z783⟩,⟨(R u65 Z1701 65),(R (R Z5281 u107 107) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 (R u52 Z2684 52) 56),Z6752,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,⟨Z3809,Z7516,Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R Z7527 u28 28),(R u1 Z6 1)⟩,⟨Z798,(R (R Z4735 u76 76) u90 90),Z798,Z798⟩,⟨(R (R Z1734 u36 36) u42 42),Z5287,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2741,Z6758,Z2741,Z2741⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4052 u84 84),(R Z7755 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z982,(R Z4876 u76 76),Z982,Z982⟩,⟨Z1931,Z5456,Z1931,Z1931⟩,⟨(R u57 Z3020 57),Z6874,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4288 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u56 Z1189 56),Z5029,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z5643 u117 117),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3382,(R Z7058 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u93 Z637 93),(R Z4598 u107 107),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5147 u84 84) u127 127),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2490,(R Z5837 u127 127),Z2490,Z2490⟩,⟨Z3615,Z7264,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,(R Z7591 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R (R Z4761 u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1755 106),(R (R Z5318 u90 90) u107 107),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u126 Z2818 126),(R Z6783 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z287,Z4103,(R Z7827 u47 47),Z287⟩,⟨Z1082,(R (R Z4897 u76 76) u127 127),Z1082,Z1082⟩,⟨(R Z1971 u110 110),Z5483,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3116,Z6900,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z428 65),(R Z4334 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R (R Z5057 u84 84) u90 90),Z1235,Z1235⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5731 u127 127),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3441,Z7112,Z3441,Z3441⟩⟩,⟨⟨(R Z677 u30 30),Z4630,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1585,(R Z5176 u84 84),Z1585,Z1585⟩,⟨(R u121 Z2535 121),(R Z5864 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3661,(R Z7322 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3978 u76 76) u84 84),Z7629,(R u1 Z42 1)⟩,⟨Z882,(R (R Z4793 u76 76) u90 90),Z882,Z882⟩,⟨(R u100 Z1848 100),(R Z5368 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u56 Z2881 56),Z6812,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4147 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1115,Z4930,Z1115,Z1115⟩,⟨(R u71 Z2016 71),(R Z5504 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z6940,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z497,(R Z4434 u107 107),Z497,Z497⟩,⟨(R Z1364 u28 28),(R (R Z5080 u84 84) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5792 u107 107) u117 117),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3491,Z7191,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z710 7),Z4655,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1640,(R Z5202 u90 90),Z1640,Z1640⟩,⟨(R u52 Z2617 52),Z6387,(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3725,Z7428,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4023 u76 76),(R Z7715 u47 47),(R u7 (R u1 Z89 1) 7)⟩,⟨Z938,(R Z4836 u76 76),Z938,Z938⟩,⟨Z1888,(R (R Z5399 u90 90) u117 117),Z1888,Z1888⟩,⟨(R u57 Z2945 57),(R Z6840 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4188 u84 84) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),Z4964,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2074 100),(R (R Z5624 u107 107) u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3328,(R (R Z6998 u28 28) u47 47),Z3328,Z3328⟩⟩,⟨⟨Z555,Z4524,Z555,Z555⟩,⟨Z1393,(R (R Z5101 u84 84) u127 127),Z1393,Z1393⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R (R Z5813 u107 107) u117 117) u127 127),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3547,(R Z7238 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z765,(R Z4696 u117 117),Z765,Z765⟩,⟨Z1659,(R Z5246 u127 127),Z1659,Z1659⟩,⟨(R Z2664 u116 116),Z6734,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3764,(R Z7483 u47 47),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3840,(R Z7568 u28 28),(R u1 Z14 1)⟩,⟨(R Z806 u76 76),(R Z4745 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1739 100),Z5292,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6763,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4062,(R (R Z7763 u28 28) u47 47),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z4881 u76 76),Z1023,Z1023⟩,⟨Z1945,(R Z5460 u117 117),Z1945,Z1945⟩,⟨(R u57 Z3030 57),(R Z6882 u47 47),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4295 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u56 Z1197 56),Z5036,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z5652 u127 127),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3388,Z7069,Z3388,Z3388⟩⟩,⟨⟨Z652,(R (R Z4607 u107 107) u117 117),Z652,Z652⟩,⟨(R u126 Z1542 126),(R (R Z5160 u84 84) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2500,(R Z5842 u127 127),Z2500,Z2500⟩,⟨Z3619,Z7283,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R Z7596 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R (R Z4766 u76 76) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R (R Z5323 u90 90) u117 117),Z1765,Z1765⟩,⟨(R u56 Z2827 56),Z6793,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨Z291,Z4115,(R Z7841 u47 47),Z291⟩,⟨(R Z1097 u30 30),(R Z4904 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1976 u110 110),Z5488,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z3121 u116 116) u122 122),Z6917,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z440,Z4343,Z440,Z440⟩,⟨(R u121 Z1276 121),(R (R Z5064 u84 84) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 Z2285 100),(R Z5737 u127 127),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3451,(R Z7155 u47 47),Z3451,Z3451⟩⟩,⟨⟨Z683,(R Z4635 u117 117),Z683,Z683⟩,⟨Z1606,(R Z5181 u84 84),Z1606,Z1606⟩,⟨(R u121 Z2548 121),Z5977,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3671,(R Z7357 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3986 u76 76) u90 90),Z7661,(R u65 Z62 65)⟩,⟨Z897,(R Z4805 u76 76),Z897,Z897⟩,⟨(R u100 Z1855 100),(R (R Z5382 u90 90) u107 107),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u56 (R u52 Z2890 52) 56),Z6817,(R u56 (R u52 Z2890 52) 56),(R u56 (R u52 Z2890 52) 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4162 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1121,(R Z4939 u90 90),Z1121,Z1121⟩,⟨(R u71 Z2022 71),Z5600,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6953,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z515,Z4447,Z515,Z515⟩,⟨Z1370,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1370,Z1370⟩,⟨(R u62 Z2351 62),(R Z5797 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3503,(R Z7199 u47 47),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z722 7),(R Z4660 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1644,(R Z5213 u107 107),Z1644,Z1644⟩,⟨Z2632,(R Z6705 u47 47),Z2632,Z2632⟩,⟨Z3733,(R Z7441 u47 47),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4030 u76 76),(R Z7727 u47 47),(R u71 (R u65 Z115 65) 71)⟩,⟨Z961,(R Z4852 u76 76),Z961,Z961⟩,⟨Z1899,(R (R Z5404 u90 90) u117 117),Z1899,Z1899⟩,⟨(R u121 Z2955 121),(R Z6844 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4235,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),Z4985,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2097 57),(R Z5628 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3341,Z7026,Z3341,Z3341⟩⟩,⟨⟨Z564,Z4531,Z564,Z564⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5120 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2469,(R Z5819 u117 117),Z2469,Z2469⟩,⟨Z3563,Z7247,Z3563,Z3563⟩⟩,⟨⟨Z774,(R Z4706 u127 127),Z774,Z774⟩,⟨(R u1 Z1678 1),(R Z5264 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u52 Z2670 52),Z6741,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3782,Z7494,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,Z7579,(R u1 Z18 1)⟩,⟨(R Z810 u76 76),(R (R Z4750 u76 76) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1744,(R Z5297 u127 127),Z1744,Z1744⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6770,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4087 u107 107),Z7781,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1048 u29 29),(R (R Z4885 u76 76) u117 117),(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨Z1951,(R Z5474 u107 107),Z1951,Z1951⟩,⟨(R u57 Z3034 57),Z6887,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4305 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,(R Z5041 u127 127),Z1210,Z1210⟩,⟨Z2242,(R (R Z5721 u107 107) u117 117),Z2242,Z2242⟩,⟨Z3417,Z7078,Z3417,Z3417⟩⟩,⟨⟨Z661,(R (R Z4618 u107 107) u127 127),Z661,Z661⟩,⟨Z1562,(R Z5166 u84 84),Z1562,Z1562⟩,⟨(R Z2504 u110 110),(R Z5848 u117 117),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3635,Z7289,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,Z7613,(R u65 Z34 65)⟩,⟨(R u65 Z856 65),(R Z4776 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1788 u36 36),(R Z5345 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2836,Z6801,Z2836,Z2836⟩⟩,⟨⟨Z295,(R Z4124 u84 84),(R Z7850 u47 47),Z295⟩,⟨(R Z1102 u30 30),(R Z4910 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1987 7),(R Z5493 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6922 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z454,(R Z4354 u117 117),Z454,Z454⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5068 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2316 u47 47),(R Z5742 u127 127),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3456,Z7175,Z3456,Z3456⟩⟩,⟨⟨Z695,Z4644,Z695,Z695⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5186 u84 84) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2593,Z6169,Z2593,Z2593⟩,⟨Z3690,(R Z7392 u47 47),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3999 u76 76),(R Z7679 u47 47),(R u65 Z66 65)⟩,⟨(R Z913 u84 84),(R Z4811 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R u100 Z1865 100) u116 116),(R (R Z5388 u90 90) u107 107),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u57 Z2935 57),(R Z6826 u47 47),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4170 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1126,(R Z4946 u90 90),Z1126,Z1126⟩,⟨(R u56 Z2044 56),(R Z5604 u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3306 126),(R Z6968 u47 47),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4455 u117 117),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1376,(R Z5091 u84 84),Z1376,Z1376⟩,⟨(R u62 Z2364 62),(R Z5802 u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3524,Z7210,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z740 71),Z4675,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1651,Z5220,Z1651,Z1651⟩,⟨Z2656,Z6716,Z2656,Z2656⟩,⟨Z3739,(R Z7447 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4036 u76 76) u117 117),(R Z7736 u28 28),Z141⟩,⟨(R Z968 u84 84),(R Z4857 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1920 u117 117),(R Z5410 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2962 121),Z6855,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4248,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),(R Z4990 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5633,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3355,Z7040,Z3355,Z3355⟩⟩,⟨⟨Z621,(R Z4539 u117 117),Z621,Z621⟩,⟨(R u93 Z1485 93),(R (R Z5126 u84 84) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z5824 u117 117),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3569,(R Z7251 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z779,(R Z4714 u117 117),Z779,Z779⟩,⟨(R u65 Z1695 65),(R Z5278 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 (R u52 Z2677 52) 56),Z6749,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,⟨Z3805,(R Z7512 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R Z7585 u47 47),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R (R Z4755 u76 76) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1751 100),Z5305,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u62 Z2790 62),(R Z6776 u47 47),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z267,Z4095,(R Z7809 u47 47),Z267⟩,⟨(R Z1072 u117 117),(R (R Z4890 u76 76) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1960,(R Z5479 u107 107),Z1960,Z1960⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6891 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4310 u90 90) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5049,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2261,Z5726,Z2261,Z2261⟩,⟨Z3427,Z7084,Z3427,Z3427⟩⟩,⟨⟨Z670,Z4624,Z670,Z670⟩,⟨(R u93 Z1580 93),(R (R Z5171 u84 84) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u57 Z2512 57),(R Z5856 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,Z7295,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3898,Z7622,(R u1 Z38 1)⟩,⟨Z873,(R (R Z4783 u76 76) u127 127),Z873,Z873⟩,⟨(R u100 Z1797 100),(R (R Z5351 u90 90) u127 127),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6807,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4130 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1108,(R Z4916 u84 84),Z1108,Z1108⟩,⟨(R u71 Z2007 71),(R Z5498 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6932,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u106 Z473 106),Z4364,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1341,(R (R Z5073 u84 84) u90 90),Z1341,Z1341⟩,⟨(R Z2321 u47 47),(R (R Z5749 u117 117) u127 127),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3471,Z7179,Z3471,Z3471⟩⟩,⟨⟨(R Z703 u110 110),Z4650,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1635,(R Z5193 u90 90),Z1635,Z1635⟩,⟨(R (R Z2610 u116 116) u122 122),Z6247,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3718,Z7412,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4016 u76 76) u107 107),(R (R Z7694 u28 28) u47 47),(R u65 Z70 65)⟩,⟨Z917,(R Z4831 u76 76),Z917,Z917⟩,⟨(R (R u100 Z1869 100) u116 116),(R (R Z5393 u90 90) u117 117),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u57 Z2940 57),Z6834,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4182 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),Z4955,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2061 100),(R Z5618 u107 107),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3323,Z6986,Z3323,Z3323⟩⟩,⟨⟨Z548,(R Z4466 u127 127),Z548,Z548⟩,⟨Z1389,(R Z5096 u84 84),Z1389,Z1389⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z5807 u107 107) u117 117),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3531,(R Z7217 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z748 71),Z4688,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1655,Z5240,Z1655,Z1655⟩,⟨(R Z2660 u116 116),Z6727,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3759,(R Z7471 u47 47),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4046 u76 76) u127 127),(R Z7743 u28 28),(R Z163 u36 36)⟩,⟨(R u52 Z974 52),(R (R Z4870 u76 76) u107 107),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1924,Z5435,Z1924,Z1924⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6866 u47 47),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4272 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R Z5008 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u106 Z2164 106),Z5638,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3373,Z7053,Z3373,Z3373⟩⟩,⟨⟨Z629,(R Z4590 u107 107),Z629,Z629⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5142 u84 84),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2486,Z5830,Z2486,Z2486⟩,⟨Z3579,(R Z7256 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z784,(R Z4730 u127 127),Z784,Z784⟩,⟨(R u65 Z1703 65),(R Z5283 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2731,Z6753,Z2731,Z2731⟩,⟨Z3823,Z7517,Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36087 ok36087)
