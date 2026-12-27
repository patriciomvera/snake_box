import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s35226 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539313) (lf 90117) (lf 90117)) (node (lf 94569074278532) (lf 9150593952646429409308) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027399365) (lf 8043699260418551283784) (lf 14027399365) (lf 14027399365)) (node (lf 974931) (lf 972862191839690772) (lf 974931) (lf 974931))) (node (node (lf 7527046280383705464964) (lf 94567328809004) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 9371927868729675431980) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 8486511200076538052698) (lf 16040845519) (lf 16040845519)) (node (lf 2007261) (lf 7453250302382673575962) (lf 2007261) (lf 2007261))) (node (node (lf 1237141) (lf 1035930178205564986) (lf 1237141) (lf 1237141)) (node (lf 11585104749883086422042) (lf 1117015860944044084) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 999920078253801626) (lf 127555160989744) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293463) (lf 127555698196516) (lf 3293463) (lf 3293463))) (node (node (lf 6375612447) (lf 1035951066443415563) (lf 6375612447) (lf 6375612447)) (node (lf 141300197630113) (lf 7527172404258653405242) (lf 141300197630113) (lf 141300197630113)) (node (lf 195719646969892) (lf 828750301761896460) (lf 195719646969892) (lf 195719646969892)) (node (lf 3457347) (lf 127556101013566) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 25841543503907) (lf 837764092583657516) (lf 25841543503907) (lf 25841543503907)) (node (lf 13758980291) (lf 8265123239698251857992) (lf 13758980291) (lf 13758980291)) (node (lf 1859795) (lf 999900282278887444) (lf 1859795) (lf 1859795))) (node (node (lf 1433759) (lf 105557411659783) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 900822184887795764) (lf 1450033) (lf 1450033)) (node (lf 114912724066449) (lf 792710508485935116) (lf 114912724066449) (lf 114912724066449)) (node (lf 140204310388927) (lf 1044946174559731738) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1777849) (lf 109960491597896) (lf 1777849) (lf 1777849)) (node (lf 12685107357) (lf 918839882200645686) (lf 12685107357) (lf 12685107357)) (node (lf 69825364451407) (lf 134705745264708) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277089) (lf 891813892429758502) (lf 3277089) (lf 3277089))) (node (node (lf 8191210140627843104918) (lf 9150359765465805717532) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235326147) (lf 1144016568389894202) (lf 15235326147) (lf 15235326147)) (node (lf 9076843046387410583718) (lf 7305676342096147333132) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211601) (lf 999913478834339920) (lf 3211601) (lf 3211601)))) (node (node (node (lf 188423) (lf 85765531074567) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 7379562415175108132908) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 1008918473160179788) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114800375) (lf 828753600967917590) (lf 17114800375) (lf 17114800375))) (node (node (lf 1450129) (lf 126450682724363) (lf 1450129) (lf 1450129)) (node (lf 864788446912544912) (lf 1116998268757737524) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119860928987282) (lf 909811795379175450) (lf 119860928987282) (lf 119860928987282)) (node (lf 3187075) (lf 909828290536620064) (lf 3187075) (lf 3187075))) (node (node (lf 120409073868947) (lf 1008918476045942860) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251522628260181950494) (lf 112155823800374) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1843297) (lf 127558247997534) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 909828291207708714) (lf 3457325) (lf 3457325))) (node (node (lf 123708011454621) (lf 900805692213346332) (lf 123708011454621) (lf 123708011454621)) (node (lf 112713432342661) (lf 900825484362317888) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040681643) (lf 936849886958714892) (lf 16040681643) (lf 16040681643)) (node (lf 3440987) (lf 1044949475913236548) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1155085) (lf 1008892087766876188) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 9371846803936382615596) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465223) (lf 1144034160575987796) (lf 5436465223) (lf 5436465223)) (node (lf 141303956054201) (lf 6272613645666841002010) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7748434236364146507923) (lf 123151745204235) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347742228) (lf 5772050484) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232909905995) (lf 134705745002532) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260685) (lf 6494001601647080685604) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 119856096297046) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028272) (lf 1008926169741606966) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746397716005191888) (lf 8781325796003048243212) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3440955) (lf 999900284157935664) (lf 3440955) (lf 3440955))) (node (node (lf 11476983971) (lf 900805693018800156) (lf 11476983971) (lf 11476983971)) (node (lf 113263121064130) (lf 1116998268757901376) (lf 113263121064130) (lf 113263121064130)) (node (lf 13503584176538181550126) (lf 1044946173620207628) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3506533) (lf 127558248759390) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506547) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 94561624293420) (lf 1368103) (lf 1368103)) (node (lf 128107668971721) (lf 9371864833728054919240) (lf 128107668971721) (lf 128107668971721)) (node (lf 1007667) (lf 7453205263087864905748) (lf 1007667) (lf 1007667))) (node (node (lf 385041) (lf 981879286095626284) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 102258474139700) (lf 7449468967) (lf 7449468967)) (node (lf 6510223439) (lf 9372063002007264231514) (lf 6510223439) (lf 6510223439)) (node (lf 1810621) (lf 8781415875692177211418) (lf 1810621) (lf 1810621))) (node (node (lf 14563942551) (lf 900825483422728203) (lf 14563942551) (lf 14563942551)) (node (lf 103916399583387) (lf 1144050653250650164) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853197) (lf 14497022075) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 972886382169604132) (lf 3244315) (lf 3244315))) (node (node (lf 4228112407) (lf 1144037459983581280) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595480224) (lf 8265042167208377647162) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 65428391780423) (lf 972865489837752332) (lf 65428391780423) (lf 65428391780423)) (node (lf 3293511) (lf 118760410644548) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 10994520702000933650442) (lf 94563771793452) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698504387) (lf 8486511190180933402696) (lf 14698504387) (lf 14698504387)) (node (lf 2040053) (lf 7453367392674450538516) (lf 2040053) (lf 2040053))) (node (node (lf 1187857) (lf 109960491499572) (lf 1187857) (lf 1187857)) (node (lf 4362477613) (lf 981886979388424244) (lf 4362477613) (lf 4362477613)) (node (lf 8265082710607389065360) (lf 1071933685383413772) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153061708850118846) (lf 1044949473094664218) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 85231410240267290920763402) (lf 981894679258415176) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 1008911876090232886) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 127556637384774) (lf 140202833862875) (lf 140202833862875)) (node (lf 3424553) (lf 999900283486847014) (lf 3424553) (lf 3424553))) (node (node (lf 10625756950164884652048) (lf 864776894657495068) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 1144016568389910586) (lf 14161633475) (lf 14161633475)) (node (lf 136355080093896) (lf 8191120057635816423436) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375445) (lf 130856380727406) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1646725) (lf 837755301926486044) (lf 1646725) (lf 1646725)) (node (lf 11068262641749675245580) (lf 8043645201829859950636) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130305886871693) (lf 9150566957436944203852) (lf 130305886871693) (lf 130305886871693)) (node (lf 2039929) (lf 8191120063133374562326) (lf 2039929) (lf 2039929))) (node (node (lf 14027202705) (lf 136348770959412) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 109956934729780) (lf 3691421747) (lf 3691421747)) (node (lf 1531270608053633044) (lf 792721503602212896) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3252619) (lf 7305766425083811184672) (lf 3252619) (lf 3252619))) (node (node (lf 8043618172539877081226) (lf 1144026463994478603) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200686117039) (lf 1144026463994478646) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585320401457250336) (lf 6051198665889813790732) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391797) (lf 1071957877793341482) (lf 3391797) (lf 3391797))) (node (node (lf 123708011454609) (lf 1144000075715231772) (lf 123708011454609) (lf 123708011454609)) (node (lf 112163408068740) (lf 9150485886046581620800) (lf 112163408068740) (lf 112163408068740)) (node (lf 130857723052202) (lf 7305766414088694906892) (lf 130857723052202) (lf 130857723052202)) (node (lf 3162463) (lf 8781560015069509140550) (lf 3162463) (lf 3162463)))) (node (node (node (lf 81000834017453136398098442) (lf 1144000075715018763) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739076749) (lf 8265060173910305767468) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 1117019159478976596) (lf 6375989323) (lf 6375989323)) (node (lf 9445854497302812229816) (lf 7674566195271317061658) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 46732801122309) (lf 136348770959414) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512784544503578662) (lf 136347495596084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765696389844702937114) (lf 909818392448942118) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211535) (lf 828759099465662500) (lf 3211535) (lf 3211535))) (node (node (lf 121506840682637) (lf 126453166162006) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691421881) (lf 1144037459110920246) (lf 106115691421881) (lf 106115691421881)) (node (lf 9445746397715736690848) (lf 6493947545257412608012) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3162431) (lf 972885283463266352) (lf 3162431) (lf 3162431))) (node (node (lf 15235113123) (lf 8486403079600620503068) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 1144019866924793920) (lf 1646665) (lf 1646665)) (node (lf 17114718415) (lf 1071975467966119948) (lf 17114718415) (lf 17114718415)) (lf 3424615)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 126455515504802) (lf 918828887084269612) (lf 126455515504802) (lf 126455515504802)) (node (lf 8560262142083443769540) (lf 1035937872303784008) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13651140118577370775602) (lf 828753600833699860) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 81605370723245044590002182) (lf 1116987273641295883) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 5637586996) (lf 12819243183) (lf 12819243183)) (node (lf 5436448785) (lf 9372063008604333998182) (lf 5436448785) (lf 5436448785)) (node (lf 14093884496544902529118) (lf 936849887898239002) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416458901) (lf 981890277923356683) (lf 12416458901) (lf 12416458901)) (node (lf 102816351084699) (lf 102260219002934) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832738461) (lf 15570763899) (lf 14832738461) (lf 14832738461)) (node (lf 3391773) (lf 828755801064947750) (lf 3391773) (lf 3391773))) (node (node (lf 12819112095) (lf 1144040757645852683) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 918836584202731578) (lf 4765294659) (lf 4765294659)) (node (lf 135805726957799) (lf 1044925282898968588) (lf 135805726957799) (lf 135805726957799)) (node (lf 3195211) (lf 118760544862278) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1351813) (lf 3408255) (lf 1351813) (lf 1351813)) (node (lf 11611234467) (lf 7084387488397454164012) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921869) (lf 9371981927318366765128) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147479) (lf 8191291198819703324692) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288604689) (lf 5637570567) (lf 3288604689) (lf 3288604689)) (node (lf 4362477585) (lf 1144016568389681204) (lf 4362477585) (lf 4362477585)) (node (lf 1008921229187940496) (lf 101165137092630) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249067257) (lf 1044925284241145888) (lf 17249067257) (lf 17249067257))) (node (node (lf 102815008792731) (lf 1144024265844047944) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356211743) (lf 918844280247222326) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202699612367) (lf 134705745363024) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195179) (lf 972891879862042662) (lf 3195179) (lf 3195179))) (node (node (lf 123705863954589) (lf 85767678754844) (lf 123705863954589) (lf 123705863954589)) (node (lf 5704818755) (lf 8486511182484352008250) (lf 5704818755) (lf 5704818755)) (node (lf 136355080093896) (lf 7453277316283856453644) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490133) (lf 972888582937722942) (lf 3490133) (lf 3490133)))) (node (node (node (lf 106507) (lf 918820090991050763) (lf 106507) (lf 106507)) (node (lf 1351104630041640972) (lf 9371810775139363586092) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854109071898132676) (lf 9372062994310682837068) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3080313) (lf 909828289865531414) (lf 3080313) (lf 3080313))) (node (node (lf 10134659219) (lf 105557411676171) (lf 10134659219) (lf 10134659219)) (node (lf 3691405347) (lf 1117002666804314164) (lf 3691405347) (lf 3691405347)) (node (lf 12618104422856248672326) (lf 134704671227936) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3449251) (lf 8191237162221244547104) (lf 3449251) (lf 3449251))) (node (node (lf 15944730714125) (lf 119856096297044) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299262110) (lf 126450682986550) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025212065) (lf 972858892767887372) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522869) (lf 7674755355251759988778) (lf 3522869) (lf 3522869))) (node (node (lf 2885984291) (lf 8264979100320919928860) (lf 2885984291) (lf 2885984291)) (node (lf 47834057990211) (lf 8043699256020504772672) (lf 47834057990211) (lf 47834057990211)) (node (lf 1941677) (lf 7674728317161321299980) (lf 1941677) (lf 1941677)) (node (lf 3440993) (lf 8191291228506517274698) (lf 3440993) (lf 3440993)))) (node (node (node (lf 112710479126669) (lf 94561624227851) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486540) (lf 981879282807242796) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448519) (lf 1035947767908483158) (lf 14027448519) (lf 14027448519)) (node (lf 1007707) (lf 6272640667264605274138) (lf 1007707) (lf 1007707))) (node (node (lf 10537312389) (lf 900822184887795723) (lf 10537312389) (lf 10537312389)) (node (lf 16644571321) (lf 126450683002932) (lf 16644571321) (lf 16644571321)) (node (lf 122610379350171) (lf 127554489901094) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326223) (lf 1044931881579446308) (lf 3326223) (lf 3326223))) (node (node (lf 8117414157133615939732) (lf 139647305891926) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691389089) (lf 7379562422871689527354) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913024067) (lf 7453178237092054122508) (lf 6913024067) (lf 6913024067)) (node (lf 3350935) (lf 8191264192615101841456) (lf 3350935) (lf 3350935))) (node (node (lf 29140078338083) (lf 9150503880653881835548) (lf 29140078338083) (lf 29140078338083)) (node (lf 128106595147973) (lf 8486511185782886891584) (lf 128106595147973) (lf 128106595147973)) (node (lf 1144045712428351662) (lf 5682272796012252938260) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 3288653861) (lf 1008900880973856812) (lf 3288653861) (lf 3288653861)) (node (lf 12175202411205714526218) (lf 1008916274136924232) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2007219) (lf 7453277320681902964756) (lf 2007219) (lf 2007219))) (node (node (lf 1695889) (lf 9328574516) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 126450682740788) (lf 16040452267) (lf 16040452267)) (node (lf 114912858317001) (lf 134703731400778) (lf 114912858317001) (lf 114912858317001)) (node (lf 141304358887647) (lf 7674701303260138422298) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14564139157) (lf 1144019866924613643) (lf 14564139157) (lf 14564139157)) (node (lf 846779546229620890) (lf 1035930175722176566) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825498701915) (lf 134705745215550) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522845) (lf 7453277330577507614758) (lf 3522845) (lf 3522845))) (node (node (lf 14966579355) (lf 774704901438930972) (lf 14966579355) (lf 14966579355)) (node (lf 97322144410151951708749891) (lf 981886979388637242) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407143297191) (lf 8191102043237306908684) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457357) (lf 999910180299456586) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (node (lf 12550791339) (lf 8264979109117012951084) (lf 12550791339) (lf 12550791339)) (node (lf 12248998395249496195084) (lf 1035940071327039564) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523800631) (lf 7453205264187376533526) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715085) (lf 119852807651339) (lf 10805715085) (lf 10805715085)) (node (lf 106114751766673) (lf 105558888153140) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933443) (lf 1103475377529241626) (lf 5704933443) (lf 5704933443)) (node (lf 17249018049) (lf 7453250305681208459296) (lf 17249018049) (lf 17249018049))) (node (node (lf 120409073885339) (lf 112159514869836) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823216672799) (lf 1008916274136809526) (lf 69823216672799) (lf 69823216672799)) (node (lf 1144037465621479582) (lf 15571026043) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3326251) (lf 828759099868315690) (lf 3326251) (lf 3326251))) (node (node (lf 12953329821) (lf 1116978477548339228) (lf 12953329821) (lf 12953329821)) (node (lf 5704884293) (lf 9371981919621785370682) (lf 5704884293) (lf 5704884293)) (node (lf 16040960171) (lf 1044931879968833548) (lf 16040960171) (lf 16040960171)) (node (lf 3424599) (lf 127557845893182) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1155211) (lf 85767678558219) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 8043681230626878980140) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 139646433149012) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905775456473) (lf 8781559988681230073878) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403111059) (lf 5771804683) (lf 10403111059) (lf 10403111059)) (node (lf 102266595197074) (lf 1008918473160097844) (lf 102266595197074) (lf 102266595197074)) (node (lf 16711950553) (lf 101166076616740) (lf 16711950553) (lf 16711950553)) (node (lf 3383707) (lf 972891879459389472) (lf 3383707) (lf 3383707))) (node (node (lf 1279039888305586188) (lf 136347495596043) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1144019871287591070) (lf 123151745466422) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 141302345490641) (lf 828744804203675660) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473719) (lf 855785096081817648) (lf 3473719) (lf 3473719))) (node (node (lf 11208532131) (lf 8043645193033766928412) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 105558888316992) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449927759) (lf 8781541968785162420236) (lf 7449927759) (lf 7449927759)) (node (lf 3375461) (lf 999917878491463760) (lf 3375461) (lf 3375461)))) (node (node (node (lf 112711552835717) (lf 864785690750451723) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 1144008871808499756) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 1144037459110920278) (lf 14966972619) (lf 14966972619)) (node (lf 2105581) (lf 828755800259641370) (lf 2105581) (lf 2105581))) (node (node (lf 10256777031044682629126) (lf 102260353220619) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 32439015923739) (lf 1035947767908483124) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245001371) (lf 101166881923120) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 909828290805055524) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 1117012562409111563) (lf 1302559) (lf 1302559)) (node (lf 141300197744801) (lf 8043645209526441345082) (lf 141300197744801) (lf 141300197744801)) (node (lf 1859747) (lf 1044919785340747788) (lf 1859747) (lf 1859747)) (node (lf 3473729) (lf 909831590682116158) (lf 3473729) (lf 3473729))) (node (node (lf 434213) (lf 1116978477548617756) (lf 434213) (lf 434213)) (node (lf 128107668906183) (lf 9371981922920320254016) (lf 128107668906183) (lf 128107668906183)) (node (lf 202317522141232) (lf 6125012668180596998164) (lf 202317522141232) (lf 202317522141232)) (lf 3408241))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (node (lf 11074289796) (lf 9150620974244193681436) (lf 11074289796) (lf 11074289796)) (node (lf 128107668906181) (lf 8265060189303468556360) (lf 128107668906181) (lf 128107668906181)) (node (lf 974899) (lf 6051252713483388846100) (lf 974899) (lf 974899))) (node (node (lf 7527046286980976582794) (lf 94563771711499) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 9150593961442522431532) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 9150593986731289870426) (lf 1712209) (lf 1712209)) (node (lf 2007229) (lf 7674611231267590848538) (lf 2007229) (lf 2007229))) (node (node (lf 12416376981) (lf 1116994970222805003) (lf 12416376981) (lf 12416376981)) (node (lf 105016045559979) (lf 1144037459110920244) (lf 105016045559979) (lf 105016045559979)) (node (lf 990912328639266970) (lf 108864000188486) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326231) (lf 1071957877390688292) (lf 3326231) (lf 3326231))) (node (node (lf 2080595991) (lf 1117015860944044043) (lf 2080595991) (lf 2080595991)) (node (lf 7121298999747529801888) (lf 900822185693216826) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 23891312676) (lf 7010483400919983849484) (lf 23891312676) (lf 23891312676)) (node (lf 3342661) (lf 1071961177267748926) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 864785690750533676) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698520779) (lf 8486484168583169130568) (lf 14698520779) (lf 14698520779)) (node (lf 1859763) (lf 127555698065428) (lf 1859763) (lf 1859763))) (node (node (lf 1695903) (lf 105557411659787) (lf 1695903) (lf 1695903)) (node (lf 35737416622125) (lf 918836583665713204) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085556881) (lf 882782501033508876) (lf 123709085556881) (lf 123709085556881)) (node (lf 140204310257855) (lf 8781559990880253329434) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 972878685320429716) (lf 109960491614280) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953559213) (lf 105558753935414) (lf 12953559213) (lf 12953559213)) (node (lf 105784551419033653416149022) (lf 134704671539270) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326241) (lf 909828290939273254) (lf 3326241) (lf 3326241))) (node (node (lf 1318945) (lf 9371720694350722990108) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 1008908577555529786) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266164902) (lf 7453250294686092181516) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244369) (lf 127557308973136) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 85765531074571) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 7527136367765052981292) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 1035940071327055948) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130791) (lf 7453232285785140805654) (lf 16712130791) (lf 16712130791))) (node (node (lf 1712273) (lf 126453166161972) (lf 1712273) (lf 1712273)) (node (lf 105564995960976) (lf 1144019866924613684) (lf 105564995960976) (lf 105564995960976)) (node (lf 46734814781461) (lf 134704671178778) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195139) (lf 936849888300892192) (lf 3195139) (lf 3195139))) (node (node (lf 6862900449933387776138) (lf 1035940071326973963) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405487) (lf 1008918473160097846) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332689952801) (lf 134706148212846) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506477) (lf 118759605223466) (lf 3506477) (lf 3506477))) (node (node (lf 12953329809) (lf 981870486713974812) (lf 12953329809) (lf 12953329809)) (node (lf 112163609419970) (lf 8043681241621995257920) (lf 112163609419970) (lf 112163609419970)) (node (lf 15235375275) (lf 999900281742016524) (lf 15235375275) (lf 15235375275)) (node (lf 3473755) (lf 127557845942340) (lf 3473755) (lf 3473755)))) (node (node (node (lf 42334217805837) (lf 1035913683047514123) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511117) (lf 918828887621337132) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 1035951066443415636) (lf 6376005711) (lf 6376005711)) (node (lf 136904835801273) (lf 828750302701420570) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1220629) (lf 123154631229494) (lf 1220629) (lf 1220629)) (node (lf 34638307680279) (lf 119852807913524) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909840411) (lf 127554355683364) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 7453232293481722200100) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186381) (lf 123151745466379) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028256) (lf 1117012562409111606) (lf 175926223028256) (lf 175926223028256)) (node (lf 8302034753247350751392) (lf 6051225687487578062860) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3473723) (lf 127555698294832) (lf 3473723) (lf 3473723))) (node (node (lf 12013854883) (lf 900805693153017884) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177416278210) (lf 1144019866924777536) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 17114718439) (lf 8781559983183671934988) (lf 17114718439) (lf 17114718439)) (node (lf 3539301) (lf 130857454731374) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 6912663591) (lf 837764092583641132) (lf 6912663591) (lf 6912663591)) (node (lf 14564335817) (lf 109956934828104) (lf 14564335817) (lf 14564335817)) (node (lf 811091) (lf 972865490374623252) (lf 811091) (lf 811091))) (node (node (lf 90119) (lf 1008900880973791243) (lf 90119) (lf 90119)) (node (lf 7449600047) (lf 105557411676212) (lf 7449600047) (lf 7449600047)) (node (lf 53331750395977) (lf 9150621011627589025888) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153055660864929980) (lf 7453277323980437848090) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1515671) (lf 918839882200645643) (lf 1515671) (lf 1515671)) (node (lf 105015911276715) (lf 864793387331960886) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853149) (lf 134705074077790) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 1044946175230820388) (lf 3277083) (lf 3277083))) (node (node (lf 6375596055) (lf 1117019159478976519) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933327044768) (lf 8486403096093294919738) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029808136231) (lf 8191075021639542636556) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 127556503666756) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 102816082665643) (lf 981879282806997036) (lf 102816082665643) (lf 102816082665643)) (node (lf 8043708269824413548682) (lf 9150593976835685220424) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023543) (lf 7674755343157132083220) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 112155286732807) (lf 2214731789) (lf 2214731789)) (node (lf 401453) (lf 1008908577555300404) (lf 401453) (lf 401453)) (node (lf 941365585509941392) (lf 1103475377126588436) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153061708849987774) (lf 8781650062872800903194) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 85232590831888008332066826) (lf 1008916274136809483) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 1035933474257109046) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195679) (lf 134705745313866) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457321) (lf 127555698212902) (lf 3457321) (lf 3457321))) (node (node (lf 10625756967207516225552) (lf 900805692213329948) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235375299) (lf 8265123232001670463546) (lf 15235375299) (lf 15235375299)) (node (lf 16644907238) (lf 1044928581433901068) (lf 16644907238) (lf 16644907238)) (node (lf 3391829) (lf 127558248497246) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1646737) (lf 864776894657298443) (lf 1646737) (lf 1646737)) (node (lf 1351106279510458404) (lf 8265006130714777223212) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724033677) (lf 9371927886321861476428) (lf 114912724033677) (lf 114912724033677)) (node (lf 25233924214) (lf 828759098526138390) (lf 25233924214) (lf 25233924214))) (node (node (lf 1543675923) (lf 139646432870411) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 981894675969933364) (lf 3959857203) (lf 3959857203)) (node (lf 186922681532436) (lf 101165808181280) (lf 186922681532436) (lf 186922681532436)) (node (lf 3260675) (lf 7453340377673756033056) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 5772050443) (lf 1286173) (lf 1286173)) (node (lf 140200686117023) (lf 5772050486) (lf 140200686117023) (lf 140200686117023)) (node (lf 193520556703776) (lf 828743704692031500) (lf 193520556703776) (lf 193520556703776)) (node (lf 3424565) (lf 7453340383171314171946) (lf 3424565) (lf 3424565))) (node (node (lf 8265006124671624773776) (lf 7084387479601361141788) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 112163609419908) (lf 9371846814931498893376) (lf 112163609419908) (lf 112163609419908)) (node (lf 129757540335786) (lf 7453340366678639755276) (lf 129757540335786) (lf 129757540335786)) (node (lf 3318163) (lf 972891882009526342) (lf 3318163) (lf 3318163)))) (node (node (node (lf 95117487743109) (lf 1144000076588236828) (lf 95117487743109) (lf 95117487743109)) (node (lf 6936768500368374268044) (lf 9150503889449974857772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989319) (lf 1144040757645852756) (lf 6375989319) (lf 6375989319)) (node (lf 9187586568371679461560) (lf 972865490777276442) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10182836931262867980292) (lf 139646432886795) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11437512784544503578646) (lf 139646433132596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765696388194831515674) (lf 134704671277094) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244303) (lf 7674638258362913259556) (lf 3244303) (lf 3244303))) (node (node (lf 121506572181645) (lf 136347495612427) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691421873) (lf 1117019159478976566) (lf 106115691421873) (lf 106115691421873)) (node (lf 9445746396616225063072) (lf 828747003226963980) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3211583) (lf 7453376415266868084784) (lf 3211583) (lf 3211583))) (node (node (lf 8338730055520019054755) (lf 9150485866255372320796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 8265123235300205346880) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718383) (lf 1044957168736649228) (lf 17114718383) (lf 17114718383)) (lf 3457383)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 15436406946) (lf 94563637559340) (lf 15436406946) (lf 15436406946)) (node (lf 1663051) (lf 1117002666804412488) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 7453232284685629177876) (lf 2023669) (lf 2023669))) (node (node (lf 1187979) (lf 1116987274916986924) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 5771804724) (lf 16040468655) (lf 16040468655)) (node (lf 6510223433) (lf 134701181263908) (lf 6510223433) (lf 6510223433)) (node (lf 14093884496544902529086) (lf 999900282681540634) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14563942549) (lf 1008911876090232843) (lf 14563942549) (lf 14563942549)) (node (lf 855787295844221098) (lf 102260353220662) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1826911) (lf 130854232744046) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 7453250308979743342630) (lf 3440925) (lf 3440925))) (node (node (lf 14966595743) (lf 1144050653250650123) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 8043699252721969889338) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777095) (lf 6272640659568023879692) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375437) (lf 127556637884486) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1613957) (lf 3441023) (lf 1613957) (lf 1613957)) (node (lf 12550774955) (lf 7379535393577343860780) (lf 12550774955) (lf 12550774955)) (node (lf 42336231399437) (lf 9372062992111659581512) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 5903651740395191353366) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436088337) (lf 5637570571) (lf 5436088337) (lf 5436088337)) (node (lf 532529) (lf 900825483422728244) (lf 532529) (lf 532529)) (node (lf 1728595) (lf 134704671146006) (lf 1728595) (lf 1728595)) (node (lf 17249067233) (lf 828753601639006240) (lf 17249067233) (lf 17249067233))) (node (node (lf 120407194837147) (lf 112155823800331) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956087) (lf 109956800512054) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699612319) (lf 134705074339934) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244331) (lf 8191291208715307974694) (lf 3244331) (lf 3244331))) (node (node (lf 15100813471) (lf 981870486713958428) (lf 15100813471) (lf 15100813471)) (node (lf 46734412161093) (lf 9150593969139103825978) (lf 46734412161093) (lf 46734412161093)) (node (lf 16644907208) (lf 7674638245168773726220) (lf 16644907208) (lf 16644907208)) (node (lf 3539285) (lf 972891881472655422) (lf 3539285) (lf 3539285)))) (node (node (node (lf 221195) (lf 918820095219302428) (lf 221195) (lf 221195)) (node (lf 1351106279510409228) (lf 7527172396562072010796) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8117504253868195217548) (lf 119852807929940) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 141303956300009) (lf 936849887629803542) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10403094675) (lf 112159514787894) (lf 10403094675) (lf 10403094675)) (node (lf 3691405331) (lf 1144024264971190324) (lf 3691405331) (lf 3691405331)) (node (lf 12618104422856248672278) (lf 1071944680499691552) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3482023) (lf 7453376406470775062560) (lf 3482023) (lf 3482023))) (node (node (lf 18143888187405) (lf 123151745449995) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019871287689390) (lf 136347495596086) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 123710025179345) (lf 5682272791614206427148) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359031) (lf 972888581595545642) (lf 3359031) (lf 3359031))) (node (node (lf 6644080675) (lf 9150422815860589019164) (lf 6644080675) (lf 6644080675)) (node (lf 56630151012419) (lf 8265060184905422045248) (lf 56630151012419) (lf 56630151012419)) (node (lf 15906480301) (lf 7453376395475658784780) (lf 15906480301) (lf 15906480301)) (node (lf 3490145) (lf 999917878088810570) (lf 3490145) (lf 3490145)))) (node (node (node (lf 112711552868493) (lf 94567328563244) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 1008900880974118956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966989007) (lf 1117012562409111638) (lf 14966989007) (lf 14966989007)) (node (lf 1007675) (lf 828753601236353050) (lf 1007675) (lf 1007675))) (node (node (lf 85771907383428) (lf 900822189384204346) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 136347495612468) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 101166479269930) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178773) (lf 855785095276511268) (lf 3178773) (lf 3178773))) (node (node (lf 8117414157133615939724) (lf 1008926169741606923) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197744825) (lf 7527136375461634375738) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892579) (lf 7674539165976971395084) (lf 1892579) (lf 1892579)) (node (lf 3375425) (lf 8781560002974881234992) (lf 3375425) (lf 3375425))) (node (node (lf 3557072931) (lf 1035913683047972892) (lf 3557072931) (lf 3557072931)) (node (lf 13490512069) (lf 9150593972437638709312) (lf 13490512069) (lf 13490512069)) (node (lf 7449747505) (lf 5903633724897170210836) (lf 7449747505) (lf 7449747505)) (lf 3309935)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 162730942447652) (lf 1035922479140732972) (lf 162730942447652) (lf 162730942447652)) (node (lf 120410416455883) (lf 1035937872303800392) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023651) (lf 855785094202769428) (lf 2023651) (lf 2023651))) (node (node (lf 1302667) (lf 102258474123271) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 136347495350324) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573325) (lf 16443572347) (lf 123709085573325) (lf 123709085573325)) (node (lf 141304358887615) (lf 1044942876024799258) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1515681) (lf 918844280247222283) (lf 1515681) (lf 1515681)) (node (lf 855786745484361882) (lf 1116994970222805046) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701911) (lf 936856482887630916) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178785) (lf 972874287675736102) (lf 3178785) (lf 3178785))) (node (node (lf 12819095703) (lf 7379472334386467536924) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 1008908577555513402) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 1044926382410612748) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490125) (lf 127556906319946) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074183301) (lf 774704900767711243) (lf 11074183301) (lf 11074183301)) (node (lf 12550758563) (lf 8486340038001930223660) (lf 12550758563) (lf 12550758563)) (node (lf 1495239061920104460) (lf 1117004865827668044) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7986798679) (lf 7674566193072293806102) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 123151745187847) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 981890277923356724) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107619411) (lf 765696607303057434) (lf 6107619411) (lf 6107619411)) (node (lf 17248821441) (lf 7453277327278972731424) (lf 17248821441) (lf 17248821441))) (node (node (lf 102815008776339) (lf 981896874993221643) (lf 102815008776339) (lf 102815008776339)) (node (lf 96111964126363120197550110) (lf 1035937872303685686) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9371954918371161129118) (lf 134706148081774) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375405) (lf 7453277332776530870314) (lf 3375405) (lf 3375405))) (node (node (lf 15100813469) (lf 1144000075715215388) (lf 15100813469) (lf 15100813469)) (node (lf 5704818693) (lf 9372062984415078187066) (lf 5704818693) (lf 5704818693)) (node (lf 15906463915) (lf 855785093665898508) (lf 15906463915) (lf 15906463915)) (node (lf 3490135) (lf 1044943978355015748) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1269899) (lf 85771235803164) (lf 1269899) (lf 1269899)) (node (lf 103915460059277) (lf 8265042159511796252716) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898083468) (lf 1008926169741606996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905775456441) (lf 8191291199919214952470) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013723795) (lf 9328836662) (lf 12013723795) (lf 12013723795)) (node (lf 169328347856932) (lf 1035940071326974004) (lf 169328347856932) (lf 169328347856932)) (node (lf 16711885001) (lf 1103489671851704356) (lf 16711885001) (lf 16711885001)) (node (lf 3178765) (lf 1044949473497317408) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397517) (lf 136348770959444) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019321196232862) (lf 126450683002934) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123710025113761) (lf 7010438364923710062604) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522871) (lf 909828291610361904) (lf 3522871) (lf 3522871))) (node (node (lf 11476967587) (lf 9150449837458353291292) (lf 11476967587) (lf 11476967587)) (node (lf 113812943986883) (lf 981890277923520576) (lf 113812943986883) (lf 113812943986883)) (node (lf 7449927727) (lf 7674755338759085572108) (lf 7449927727) (lf 7449927727)) (node (lf 3391845) (lf 127557846040656) (lf 3391845) (lf 3391845)))) (node (node (node (lf 112711552966797) (lf 918828887084204043) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 1035922479141011500) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 1117019159478976598) (lf 16040714443) (lf 16040714443)) (node (lf 2105565) (lf 7010528444612839030810) (lf 2105565) (lf 2105565))) (node (node (lf 10256777044238822162438) (lf 981886979388424203) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11585104751532957909034) (lf 1117012562409111604) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 120410684874907) (lf 936845487771353136) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 936849888569327652) (lf 3211543) (lf 3211543))) (node (node (lf 2214846491) (lf 1117012563684425818) (lf 2214846491) (lf 2214846491)) (node (lf 106115557105825) (lf 8265006138411358617658) (lf 106115557105825) (lf 106115557105825)) (node (lf 6644342821) (lf 8781343810401557757964) (lf 6644342821) (lf 6644342821)) (node (lf 3506497) (lf 936853188446388286) (lf 3506497) (lf 3506497))) (node (node (lf 3557138469) (lf 8265123215508996046876) (lf 3557138469) (lf 3557138469)) (node (lf 14564270279) (lf 9372062987713613070400) (lf 14564270279) (lf 14564270279)) (node (lf 24696717360) (lf 828747003763834900) (lf 24696717360) (lf 24696717360)) (lf 3441009))))) (node (node (node (node (node (lf 548871) (lf 3391859) (lf 548871) (lf 548871)) (node (lf 94569074278532) (lf 9371981903129110954012) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564270277) (lf 8486421118188385828936) (lf 14564270277) (lf 14564270277)) (node (lf 1007715) (lf 828750302298767380) (lf 1007715) (lf 1007715))) (node (node (lf 7527046286980775231620) (lf 94567328825388) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 9150620983040286703660) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412365) (lf 9150621008329054142554) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941725) (lf 972870988335497242) (lf 1941725) (lf 1941725))) (node (node (lf 1319063) (lf 1116994971498381370) (lf 1319063) (lf 1319063)) (node (lf 105016045559963) (lf 1117019159478976564) (lf 105016045559963) (lf 105016045559963)) (node (lf 999919527894007962) (lf 114361558327376) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162395) (lf 972885282657959972) (lf 3162395) (lf 3162395))) (node (node (lf 4228112411) (lf 1117015862219309152) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545776) (lf 900822185827434554) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 7453205258689818394636) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 909834889216999492) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (node (lf 10994466657705893576714) (lf 918828887084285996) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198019) (lf 9150566955237920948296) (lf 13893198019) (lf 13893198019)) (node (lf 1728691) (lf 1071957876316946452) (lf 1728691) (lf 1728691))) (node (node (lf 1695919) (lf 109955995041799) (lf 1695919) (lf 1695919)) (node (lf 401455) (lf 102260219002932) (lf 401455) (lf 401455)) (node (lf 123709085524113) (lf 909804098797781004) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203773386943) (lf 972891879056736282) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1269787) (lf 981894675969933319) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 105558888153142) (lf 12953559197) (lf 12953559197)) (node (lf 105785658228184424664121374) (lf 118760544362566) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309863) (lf 936849888703545382) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293661) (lf 85765531271196) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 1035930175722405946) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 7674611223571009454092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260753) (lf 122060287705182) (lf 3260753) (lf 3260753)))) (node (node (node (lf 581639) (lf 85771235541020) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 864785692092792876) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1117004865827684428) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114783975) (lf 972868789043773462) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879587985) (lf 136347495333895) (lf 11879587985) (lf 11879587985)) (node (lf 105564995944592) (lf 918844280247222324) (lf 105564995944592) (lf 105564995944592)) (node (lf 186922681647172) (lf 134705744920602) (lf 186922681647172) (lf 186922681647172)) (node (lf 3219847) (lf 118759605141536) (lf 3219847) (lf 3219847))) (node (node (lf 8043492070650799079562) (lf 1117004865827602443) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405471) (lf 1035940071326974006) (lf 106115691405471) (lf 106115691405471)) (node (lf 193520556818512) (lf 130857453969518) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522861) (lf 999900283755282474) (lf 3522861) (lf 3522861))) (node (node (lf 15100813457) (lf 1035913683047727132) (lf 15100813457) (lf 15100813457)) (node (lf 918844288368394372) (lf 8265042170506912530496) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 130857723248842) (lf 127555697999884) (lf 130857723248842) (lf 130857723248842)) (node (lf 3490139) (lf 1044957172494745668) (lf 3490139) (lf 3490139)))) (node (node (node (lf 80999653353768227677749252) (lf 1116978477548142603) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 918828887755554860) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 1117015860944044116) (lf 7449747535) (lf 7449747535)) (node (lf 9445854497302812360920) (lf 7010483408616565243930) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 46731190509587) (lf 126450682740747) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638307581975) (lf 123151745450036) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002698) (lf 134702523793446) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326221) (lf 972870989006585892) (lf 3326221) (lf 3326221))) (node (node (lf 121506572230797) (lf 123154631229526) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441187619047604256) (lf 1144034160575987766) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9445746397716005191840) (lf 6125012663782550487052) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3506491) (lf 7453340386469849055280) (lf 3506491) (lf 3506491))) (node (node (lf 15235080355) (lf 8043681221830785957916) (lf 15235080355) (lf 15235080355)) (node (lf 126457663258823) (lf 981890277923536960) (lf 126457663258823) (lf 126457663258823)) (node (lf 16040911055) (lf 8191291194421656813580) (lf 16040911055) (lf 16040911055)) (node (lf 3359079) (lf 1071984269562069086) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 864785690750517292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638077641) (lf 981894675970031688) (lf 15638077641) (lf 15638077641)) (node (lf 811059) (lf 828752501322055700) (lf 811059) (lf 811059))) (node (node (lf 253963) (lf 1008900883859898412) (lf 253963) (lf 253963)) (node (lf 11879702699) (lf 109955995058228) (lf 11879702699) (lf 11879702699)) (node (lf 5436448841) (lf 9371981940512506298464) (lf 5436448841) (lf 5436448841)) (node (lf 2089087) (lf 8191147086930162090010) (lf 2089087) (lf 2089087))) (node (node (lf 1777815) (lf 105558753935371) (lf 1777815) (lf 1777815)) (node (lf 105015911276699) (lf 900822184887795766) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305037) (lf 122058139721822) (lf 15101305037) (lf 15101305037)) (node (lf 3293467) (lf 972891879727824932) (lf 3293467) (lf 3293467))) (node (node (lf 6375858207) (lf 1117019159478976523) (lf 6375858207) (lf 6375858207)) (node (lf 9445602263833815416992) (lf 9150485882748046737466) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13208400242012121219110) (lf 8781370831999322030092) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490121) (lf 909835988728627270) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1155205) (lf 3359103) (lf 1155205) (lf 1155205)) (node (lf 11745468587) (lf 1116987273641377836) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 9371954905720602493000) (lf 1679437) (lf 1679437)) (node (lf 8523817079) (lf 8191264177221939052564) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473613) (lf 112155286732811) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605713) (lf 1035930175722176564) (lf 35737416605713) (lf 35737416605713)) (node (lf 1008921229322190992) (lf 101165002874900) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153061708313116862) (lf 828752502127362080) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 85232590957989897410068490) (lf 1008916277022687304) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956091) (lf 1116998268757737526) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202833862863) (lf 134704671621200) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522857) (lf 1071957877524906022) (lf 3522857) (lf 3522857))) (node (node (lf 10805829789) (lf 918820090991247388) (lf 10805829789) (lf 10805829789)) (node (lf 1613893) (lf 9150566947541339553850) (lf 1613893) (lf 1613893)) (node (lf 15638249672) (lf 8781415867995595816972) (lf 15638249672) (lf 15638249672)) (node (lf 3424597) (lf 130857454469230) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13422952580) (lf 900805692213133323) (lf 13422952580) (lf 13422952580)) (node (lf 11068262641749675245580) (lf 8486367059599694495788) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130306155323533) (lf 9150593979034708475980) (lf 130306155323533) (lf 130306155323533)) (node (lf 25233924214) (lf 7453277321781414592534) (lf 25233924214) (lf 25233924214))) (node (node (lf 1812111379) (lf 102258474139659) (lf 1812111379) (lf 1812111379)) (node (lf 3557187619) (lf 1008916274136809524) (lf 3557187619) (lf 3557187619)) (node (lf 47834326425623) (lf 891800695404544032) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293443) (lf 972881983854592032) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236565) (lf 9328836692) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551866543) (lf 119852807913526) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025212121) (lf 7010429357724455305228) (lf 123710025212121) (lf 123710025212121)) (node (lf 3473717) (lf 8191210146121038413866) (lf 3473717) (lf 3473717))) (node (node (lf 1335331) (lf 7379535384781250838556) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 918839882737614912) (lf 1630279) (lf 1630279)) (node (lf 130857051963562) (lf 7674701295563557027852) (lf 130857051963562) (lf 130857051963562)) (node (lf 3342687) (lf 127557845958726) (lf 3342687) (lf 3342687)))) (node (node (node (lf 112709673787525) (lf 94561490010123) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488486564) (lf 9371864818334892130348) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449862223) (lf 1144050653250650196) (lf 7449862223) (lf 7449862223)) (node (lf 9445854496202495295672) (lf 828752501724708890) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10182981046450943836164) (lf 139647305891894) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730988573316399126) (lf 119852807929908) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825607806998102042) (lf 118758396878886) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260687) (lf 972874287541518372) (lf 3260687) (lf 3260687))) (node (node (lf 6936696433977169445004) (lf 136348770959446) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691421857) (lf 1144040757645852726) (lf 106115691421857) (lf 106115691421857)) (node (lf 1859683) (lf 7010456379322219577356) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 7674755358550294872112) (lf 3277119) (lf 3277119))) (node (node (lf 1351717) (lf 9371846795140289593372) (lf 1351717) (lf 1351717)) (node (lf 1477224663142154308) (lf 8486484164185122619456) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 140203773452495) (lf 8781650055176219508748) (lf 140203773452495) (lf 140203773452495)) (lf 3211631)))) (node (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 15436464295) (lf 94563771777068) (lf 15436464295) (lf 15436464295)) (node (lf 50033081294923) (lf 1144024264971288648) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007267) (lf 972868788909555732) (lf 2007267) (lf 2007267))) (node (node (lf 1302673) (lf 1144008871808172043) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 119852807667764) (lf 11745452199) (lf 11745452199)) (node (lf 6510223377) (lf 134701583917098) (lf 6510223377) (lf 6510223377)) (node (lf 14093884496544902398014) (lf 127555698114586) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1515669) (lf 1035933474257109003) (lf 1515669) (lf 1515669)) (node (lf 855787295844221082) (lf 981886979388424246) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690034775) (lf 134704671473726) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473693) (lf 972870989140803622) (lf 3473693) (lf 3473693))) (node (node (lf 10671579287) (lf 1144050654123114616) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 9150503897146556252218) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777063) (lf 828753600296828940) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391821) (lf 936859785516154954) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000375941) (lf 3473791) (lf 10000375941) (lf 10000375941)) (node (lf 102816082649251) (lf 837764094328520748) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388872717) (lf 981896874993287244) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800679) (lf 6272586621870053474326) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436219409) (lf 5771788299) (lf 5436219409) (lf 5436219409)) (node (lf 401425) (lf 918839882200645684) (lf 401425) (lf 401425)) (node (lf 5839167571) (lf 118757323137046) (lf 5839167571) (lf 5839167571)) (node (lf 17249067201) (lf 7453232291282698944544) (lf 17249067201) (lf 17249067201))) (node (node (lf 102814874558611) (lf 112159514853452) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823350956063) (lf 109956934729782) (lf 69823350956063) (lf 69823350956063)) (node (lf 1144037465621479630) (lf 122060287205470) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3260715) (lf 127557845696550) (lf 3260715) (lf 3260715))) (node (node (lf 123708011454623) (lf 1008892084880834588) (lf 123708011454623) (lf 123708011454623)) (node (lf 5167980613) (lf 9371954898024021098554) (lf 5167980613) (lf 5167980613)) (node (lf 16040960227) (lf 972874285930905612) (lf 16040960227) (lf 16040960227)) (node (lf 3359063) (lf 1044949475510583358) (lf 3359063) (lf 3359063)))) (node (node (node (lf 352267) (lf 85767544340491) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 900814489111822380) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 126450683002964) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303956299993) (lf 118759605059606) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12013707411) (lf 5637586955) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 112155823800372) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930377) (lf 1103478676735262756) (lf 136904298930377) (lf 136904298930377)) (node (lf 3514795) (lf 7674755349754201849888) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305635340) (lf 123154631229524) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1144019871287689374) (lf 139646433132598) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 141302345490649) (lf 5903633720499123699724) (lf 141302345490649) (lf 141302345490649)) (node (lf 3408183) (lf 1044946175633473578) (lf 3408183) (lf 3408183))) (node (node (lf 2886000675) (lf 9371783744745506291740) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 9150503900445091135552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 8191246158425383026700) (lf 1957999) (lf 1957999)) (node (lf 3514795) (lf 127557845991498) (lf 3514795) (lf 3514795)))) (node (node (node (lf 95118293049477) (lf 837764092583575563) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 1035922479140995116) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040730831) (lf 1035951066443415638) (lf 16040730831) (lf 16040730831)) (node (lf 3113082) (lf 7453232287984164061210) (lf 3113082) (lf 3113082))) (node (node (lf 47832447049751) (lf 918836583665713163) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638576115739) (lf 139646433148980) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245066955) (lf 909820591472197674) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195157) (lf 882806693040783396) (lf 3195157) (lf 3195157))) (node (node (lf 8117414155484147122316) (lf 1008926172627337306) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691323553) (lf 864793388674187322) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 972862191302819852) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 972891880533131312) (lf 3408193) (lf 3408193))) (node (node (lf 3557138469) (lf 1116978477548601372) (lf 3557138469) (lf 3557138469)) (node (lf 128107132035271) (lf 9371954901322555981888) (lf 128107132035271) (lf 128107132035271)) (node (lf 24696963152) (lf 7453160227091591118868) (lf 24696963152) (lf 24696963152)) (lf 3342703)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 19864616996) (lf 1116987273641361452) (lf 19864616996) (lf 19864616996)) (node (lf 13893214411) (lf 1117002666804428872) (lf 13893214411) (lf 13893214411)) (node (lf 2023635) (lf 909828289731313684) (lf 2023635) (lf 2023635))) (node (node (lf 1433739) (lf 102258474123275) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 139646432886836) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573321) (lf 1103466580496564236) (lf 123709085573321) (lf 123709085573321)) (node (lf 141304358756543) (lf 7453376403172240179226) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1777825) (lf 918844284475113544) (lf 1777825) (lf 1777825)) (node (lf 12953559227) (lf 1144016568389681206) (lf 12953559227) (lf 12953559227)) (node (lf 52232909938767) (lf 134704671522884) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211553) (lf 855785095410728998) (lf 3211553) (lf 3211553))) (node (node (lf 14966579351) (lf 8043555121041219354652) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 1035930175722389562) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 6494019602851450667020) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539277) (lf 1071967774337515594) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13221666949) (lf 774704907143184412) (lf 13221666949) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 9150422824656682041388) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495237412451287052) (lf 1144026463994544204) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7986798647) (lf 1044923084546768918) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940557) (lf 123151745187851) (lf 14026940557) (lf 14026940557)) (node (lf 105564995961004) (lf 1008911876090232884) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698569923) (lf 134702523695130) (lf 14698569923) (lf 14698569923)) (node (lf 1157564758855778496) (lf 972874287273082912) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 120407194820755) (lf 981896878281670732) (lf 120407194820755) (lf 120407194820755)) (node (lf 96114251527134608856825886) (lf 1117002666804314166) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1144037465621381278) (lf 130856380227694) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3391789) (lf 972874287944171562) (lf 3391789) (lf 3391789))) (node (node (lf 106113677893777) (lf 837755296490635292) (lf 106113677893777) (lf 106113677893777)) (node (lf 97926090784102505085681668) (lf 7527172407557188288576) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040878283) (lf 882806691430170636) (lf 16040878283) (lf 16040878283)) (node (lf 3359067) (lf 1044946177378304068) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1400971) (lf 981870486713761803) (lf 1400971) (lf 1400971)) (node (lf 130303739125901) (lf 8486403088396713525292) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 1035947767908483156) (lf 1695823) (lf 1695823)) (node (lf 141303956185305) (lf 6051252716781923729434) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12013756563) (lf 119852807667723) (lf 12013756563) (lf 12013756563)) (node (lf 169328347856916) (lf 1117004865827602484) (lf 169328347856916) (lf 169328347856916)) (node (lf 136354476007624) (lf 882795695173042212) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195149) (lf 1071975469308297248) (lf 3195149) (lf 3195149))) (node (node (lf 103914654638235) (lf 139646433132555) (lf 103914654638235) (lf 103914654638235)) (node (lf 1581121) (lf 136347495612470) (lf 1581121) (lf 1581121)) (node (lf 141302345490593) (lf 7453160222693544607756) (lf 141302345490593) (lf 141302345490593)) (node (lf 3359035) (lf 936849889374634032) (lf 3359035) (lf 3359035))) (node (node (lf 12013838499) (lf 9371810766343270563868) (lf 12013838499) (lf 12013838499)) (node (lf 127007083520195) (lf 1008911876090396736) (lf 127007083520195) (lf 127007083520195)) (node (lf 8523735119) (lf 972888579582279692) (lf 8523735119) (lf 8523735119)) (node (lf 3424613) (lf 1071975472529522768) (lf 3424613) (lf 3424613)))) (node (node (node (lf 6346382602072256233604) (lf 918828891312324652) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 1116987273641639980) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 1144040757645852758) (lf 14966972615) (lf 14966972615)) (node (lf 2105533) (lf 7231889373497756303386) (lf 2105533) (lf 2105533))) (node (node (lf 84023517546408279781031942) (lf 1008908580441292858) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11585104751532957909018) (lf 1144034160575987764) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 999920078253867210) (lf 134704671359024) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227927) (lf 118759605174308) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 1144034160575987723) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 8486367067296275890234) (lf 106115288670369) (lf 106115288670369)) (node (lf 23891558468) (lf 6051252709085342334988) (lf 23891558468) (lf 23891558468)) (node (lf 3522881) (lf 118760007991358) (lf 3522881) (lf 3522881))) (node (node (lf 94569074278532) (lf 9150566931048665137180) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638012103) (lf 918844280784126024) (lf 15638012103) (lf 15638012103)) (node (lf 1007735) (lf 7010456383720266088468) (lf 1007735) (lf 1007735)) (lf 3457393))))) (node (node (node (node (node (lf 548883) (lf 3424627) (lf 548883) (lf 548883)) (node (lf 11544076420) (lf 9372062967922403770396) (lf 11544076420) (lf 11544076420)) (node (lf 15638012101) (lf 9150503904843137646664) (lf 15638012101) (lf 15638012101)) (node (lf 1007699) (lf 7010483405318030360596) (lf 1007699) (lf 1007699))) (node (node (lf 139275) (lf 981879282806915083) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 9372062976718496792620) (lf 4228243495) (lf 4228243495)) (node (lf 5436465229) (lf 9371981937213971415130) (lf 5436465229) (lf 5436465229)) (node (lf 1941693) (lf 8191120065332397817882) (lf 1941693) (lf 1941693))) (node (node (lf 12416458903) (lf 1144016568389681163) (lf 12416458903) (lf 12416458903)) (node (lf 103916399648923) (lf 1144040757645852724) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305051) (lf 16443441336) (lf 15101305051) (lf 15101305051)) (node (lf 3195163) (lf 1044942876695887908) (lf 3195163) (lf 3195163))) (node (node (lf 6375596059) (lf 1144037459110920203) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595545760) (lf 8043681238323460374586) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61029808365639) (lf 7674566187574735667212) (lf 61029808365639) (lf 61029808365639)) (node (lf 3227975) (lf 936856486981271620) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 3473789) (lf 4630618117) (lf 4630618117)) (node (lf 10994520702001000833034) (lf 94563637575724) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14698537163) (lf 9371927884122838220872) (lf 14698537163) (lf 14698537163)) (node (lf 1108019663920054450) (lf 7453340371076686266388) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 927837191354318986) (lf 109955995041803) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 4362477615) (lf 102260353220660) (lf 4362477615) (lf 4362477615)) (node (lf 1008921229322191048) (lf 936825696562053132) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153061708850118878) (lf 8191291202118238208026) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 50031738724379) (lf 981894675969933323) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 981890277923356726) (lf 12684992669) (lf 12684992669)) (node (lf 123710025195727) (lf 134705745281094) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408169) (lf 118759605190694) (lf 3408169) (lf 3408169))) (node (node (lf 10625612834976808796176) (lf 837755296490618908) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235342531) (lf 1116994970223034426) (lf 15235342531) (lf 15235342531)) (node (lf 136904835915977) (lf 972870987395973132) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342673) (lf 15571026104) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1187973) (lf 837755296490422283) (lf 1187973) (lf 1187973)) (node (lf 26941055082509) (lf 864785692227010604) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 8265123241897275113548) (lf 121509793849485) (lf 121509793849485)) (node (lf 139654621749478) (lf 7453250300183650320406) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 14027071633) (lf 136347495333899) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 109956800512052) (lf 1466419) (lf 1466419)) (node (lf 186922681647124) (lf 747685507328426016) (lf 186922681647124) (lf 186922681647124)) (node (lf 3227907) (lf 127555698163744) (lf 3227907) (lf 3227907))) (node (node (lf 8043618172539944263818) (lf 1117004867103031372) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140200686117051) (lf 1117004865827602486) (lf 140200686117051) (lf 140200686117051)) (node (lf 193520556818464) (lf 5534689831825006821388) (lf 193520556818464) (lf 193520556818464)) (node (lf 3375413) (lf 127555698245674) (lf 3375413) (lf 3375413))) (node (node (lf 15101075617) (lf 1116978477548355612) (lf 15101075617) (lf 15101075617)) (node (lf 109964384813188) (lf 8486403099391829803072) (lf 109964384813188) (lf 109964384813188)) (node (lf 130857723248810) (lf 7231979437793722482700) (lf 130857723248810) (lf 130857723248810)) (node (lf 3539291) (lf 1071984267817238596) (lf 3539291) (lf 3539291)))) (node (node (node (lf 81000833945388945089052676) (lf 1116978478823964700) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 8043699245025388494892) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 1144037459110920276) (lf 5302214727) (lf 5302214727)) (node (lf 9445854497302812360888) (lf 7453205266386399789082) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46732801187861) (lf 136347495350283) (lf 46732801187861) (lf 46732801187861)) (node (lf 65425170161687) (lf 126450682986548) (lf 65425170161687) (lf 65425170161687)) (node (lf 12765696389844703002650) (lf 101166210834470) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162383) (lf 1044928583044513828) (lf 3162383) (lf 3162383))) (node (node (lf 103914654638221) (lf 126450683002891) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926222913568) (lf 1117015860944044086) (lf 175926222913568) (lf 175926222913568)) (node (lf 9445746397716005126304) (lf 6272586616372495335436) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522875) (lf 972881984928333872) (lf 3522875) (lf 3522875))) (node (node (lf 12013887651) (lf 8265042150715703230492) (lf 12013887651) (lf 12013887651)) (node (lf 126457663250626) (lf 1035933474257289280) (lf 126457663250626) (lf 126457663250626)) (node (lf 16040911023) (lf 8781587004781436207116) (lf 16040911023) (lf 16040911023)) (lf 3408231)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 11678310562) (lf 900814488306352172) (lf 11678310562) (lf 11678310562)) (node (lf 15638143177) (lf 1008916274136907848) (lf 15638143177) (lf 15638143177)) (node (lf 679987) (lf 1044925283435839508) (lf 679987) (lf 679987))) (node (node (lf 385035) (lf 1035922479140667403) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 112155286749236) (lf 11879702695) (lf 11879702695)) (node (lf 6510223437) (lf 9372063005305799114848) (lf 6510223437) (lf 6510223437)) (node (lf 69826438225983) (lf 909828290133966874) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1319061) (lf 105558888153099) (lf 1319061) (lf 1319061)) (node (lf 105015911211163) (lf 918836583665713206) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101304989) (lf 16443572408) (lf 15101304989) (lf 15101304989)) (node (lf 3375389) (lf 127557845680164) (lf 3375389) (lf 3375389))) (node (node (lf 10805829787) (lf 1117019160754192486) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 9371846811632964010042) (lf 1597507) (lf 1597507)) (node (lf 128108608643271) (lf 972867688861040652) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162443) (lf 936857586492899398) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 102815948431523) (lf 1144008871808253996) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 9150620998433449492552) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147495) (lf 8781559987581718446100) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957261) (lf 112159514787892) (lf 5435957261) (lf 5435957261)) (node (lf 4362477613) (lf 1116994970222805044) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322158224) (lf 134704671129620) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1148553160883421374) (lf 7453223284083444187168) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 87421711769747) (lf 1117002668079775816) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356211759) (lf 1144019866924613686) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202833862815) (lf 118761215451216) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162411) (lf 972888581327110182) (lf 3162411) (lf 3162411))) (node (node (lf 106113677910173) (lf 85767544537116) (lf 106113677910173) (lf 106113677910173)) (node (lf 46734412128323) (lf 9371927876426256826426) (lf 46734412128323) (lf 46734412128323)) (node (lf 136355080093896) (lf 828759097855049740) (lf 136355080093896) (lf 136355080093896)) (node (lf 3473749) (lf 1044942878440718398) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1138699) (lf 900805696709787676) (lf 1138699) (lf 1138699)) (node (lf 1351106279510458380) (lf 9150449846254446313516) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886822541) (lf 9150621000632472748108) (lf 130305886822541) (lf 130305886822541)) (node (lf 25233924214) (lf 8191147084731138834454) (lf 25233924214) (lf 25233924214))) (node (node (lf 1812127763) (lf 102263909990454) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 1035937872303685684) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 936836691678330912) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 7453367399271520305184) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236557) (lf 119852807913483) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551866527) (lf 123151745450038) (lf 140200551866527) (lf 140200551866527)) (node (lf 123710025212113) (lf 7453151215494289850380) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506485) (lf 1044942877098541098) (lf 3506485) (lf 3506485))) (node (node (lf 2617548835) (lf 8043618171436002656284) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 918839882871832640) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941709) (lf 8191210129628363997196) (lf 1941709) (lf 1941709)) (node (lf 3408225) (lf 1044957172628963398) (lf 3408225) (lf 3408225)))) (node (node (node (lf 95118293082253) (lf 94567328546860) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 94563772039212) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448523) (lf 1008926169741606998) (lf 14027448523) (lf 14027448523)) (node (lf 1040507) (lf 7453223280784909303834) (lf 1040507) (lf 1040507))) (node (node (lf 10537312403) (lf 864793387331960843) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 123151745466420) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350219) (lf 134705745018918) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293455) (lf 8191147092427720228900) (lf 3293455) (lf 3293455))) (node (node (lf 8117288054694580748428) (lf 139646433148939) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691389105) (lf 1144050653250650166) (lf 106115691389105) (lf 106115691389105)) (node (lf 843875) (lf 7305604284502109274124) (lf 843875) (lf 843875)) (node (lf 3309887) (lf 972888581998198832) (lf 3309887) (lf 3309887))) (node (node (lf 303139) (lf 8486421093999130017820) (lf 303139) (lf 303139)) (node (lf 119310502125765) (lf 9150566950839874437184) (lf 119310502125765) (lf 119310502125765)) (node (lf 140203773452463) (lf 1071984264059142156) (lf 140203773452463) (lf 140203773452463)) (lf 3244399)))) (node (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 126455515504802) (lf 981879282806980652) (lf 126455515504802) (lf 126455515504802)) (node (lf 99739700883462732043010058) (lf 981894675970048072) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007251) (lf 8191120062033862934548) (lf 2007251) (lf 2007251))) (node (node (lf 1433745) (lf 3624304651) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 123151745204276) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 16443179131) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 14093884496544365527102) (lf 7453340374375221149722) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1777813) (lf 1116998268757737483) (lf 1777813) (lf 1777813)) (node (lf 855787295844155546) (lf 1008908577555300406) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690034767) (lf 118760007491646) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490077) (lf 828759099599880230) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 774704901304713244) (lf 12819095707) (lf 12819095707)) (node (lf 6644392003) (lf 9371864826031473524794) (lf 6644392003) (lf 6644392003)) (node (lf 135805324288199) (lf 7453232280287582666764) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440973) (lf 118760813297738) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (node (lf 11745452195) (lf 8043618180232095678508) (lf 11745452195) (lf 11745452195)) (node (lf 1495239061920104516) (lf 1008918473160163404) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8523800663) (lf 7453178242589612261398) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187981) (lf 119852807651335) (lf 1187981) (lf 1187981)) (node (lf 106114751783085) (lf 105558753935412) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 134705744887830) (lf 6107603027) (lf 6107603027)) (node (lf 17249018081) (lf 972868789714862112) (lf 17249018081) (lf 17249018081))) (node (node (lf 120407060603027) (lf 112155958018059) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216705591) (lf 981894675969933366) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926708908190) (lf 16443572440) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309867) (lf 1044957170481479718) (lf 3309867) (lf 3309867))) (node (node (lf 10805813393) (lf 1035913683047710748) (lf 10805813393) (lf 10805813393)) (node (lf 5704851525) (lf 9150620990736868098106) (lf 5704851525) (lf 5704851525)) (node (lf 16040960203) (lf 8191147079233580695564) (lf 16040960203) (lf 16040960203)) (node (lf 3408215) (lf 999917877283504190) (lf 3408215) (lf 3408215)))) (node (node (node (lf 614411) (lf 85771235786780) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 900814489246040108) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 136347495612500) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 141303956299961) (lf 127555698081814) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14161191059) (lf 9328820278) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 981896874993221684) (lf 12550824083) (lf 12550824083)) (node (lf 15101272265) (lf 792723702625468452) (lf 15101272265) (lf 15101272265)) (node (lf 3547567) (lf 1044946174962384928) (lf 3547567) (lf 3547567))) (node (node (lf 1279038238836817932) (lf 126450682986507) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9371810785588751483038) (lf 119852807929910) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123710025179297) (lf 6272568601973985820684) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424567) (lf 8191291210914331230250) (lf 3424567) (lf 3424567))) (node (node (lf 3422904355) (lf 7379562406379015110684) (lf 3422904355) (lf 3422904355)) (node (lf 98531217785703672605851654) (lf 9371864829330008408128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523735143) (lf 1044943974596919308) (lf 8523735143) (lf 8523735143)) (node (lf 3539297) (lf 1071975472126869578) (lf 3539297) (lf 3539297)))) (node (node (node (lf 112710479093893) (lf 837764098019508268) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 1116987273641623596) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 1117015860944044118) (lf 13893198023) (lf 13893198023)) (node (lf 2105589) (lf 6494019610548032061466) (lf 2105589) (lf 2105589))) (node (node (lf 10256632915856606773254) (lf 102260219002891) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 1008926169741606964) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 134705745051690) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227925) (lf 891813892295540772) (lf 3227925) (lf 3227925))) (node (node (lf 8117414157133615890572) (lf 1035947767908483083) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197744817) (lf 864793388808405050) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859779) (lf 8191048000041778364428) (lf 1859779) (lf 1859779)) (node (lf 3440961) (lf 127557845778480) (lf 3440961) (lf 3440961))) (node (node (lf 368677) (lf 1035913683047989276) (lf 368677) (lf 368677)) (node (lf 14027399367) (lf 9150620994035402981440) (lf 14027399367) (lf 14027399367)) (node (lf 24696963120) (lf 6051225691885624573972) (lf 24696963120) (lf 24696963120)) (lf 3375473)))) (node (node (node (node (lf 873787397950750852) (lf 3375485) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1400875) (lf 1144008871808237612) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 1144024264971305032) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023603) (lf 936849887495585812) (lf 2023603) (lf 2023603))) (node (node (lf 1695883) (lf 102263909990452) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 864793387331960884) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556937) (lf 1103475376589717516) (lf 123709085556937) (lf 123709085556937)) (node (lf 140204310388959) (lf 7674755346455666966554) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14564139169) (lf 109956800512011) (lf 14564139169) (lf 14564139169)) (node (lf 12685107373) (lf 900825483422728246) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451415) (lf 118760410144836) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244321) (lf 882806693175001126) (lf 3244321) (lf 3244321))) (node (node (lf 14966841503) (lf 8486276978811053899804) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 1116994970223018042) (lf 14161584323) (lf 14161584323)) (node (lf 8781695141208057757862) (lf 7010528436916257636364) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178833) (lf 118761215950928) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221798021) (lf 85765396856843) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 9371783753541599313964) (lf 1417261) (lf 1417261)) (node (lf 1495239061920055308) (lf 981896874993303628) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7986667575) (lf 828752501456273430) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319057) (lf 123154631229492) (lf 1319057) (lf 1319057)) (node (lf 97318457409680) (lf 1035933474257109044) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569875) (lf 101165405528090) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 1044931881311010848) (lf 3162371) (lf 3162371))) (node (node (lf 120409073901723) (lf 1008918473160097803) (lf 120409073901723) (lf 120409073901723)) (node (lf 96114251527134608588390430) (lf 1144024264971190326) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1144036915530023070) (lf 134705745477726) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3440941) (lf 1044931881982099498) (lf 3440941) (lf 3440941))) (node (node (lf 123705863938193) (lf 864776894657511452) (lf 123705863938193) (lf 123705863938193)) (node (lf 112713432342723) (lf 900825484228100160) (lf 112713432342723) (lf 112713432342723)) (node (lf 16040878251) (lf 909828289194442764) (lf 16040878251) (lf 16040878251)) (node (lf 3391835) (lf 972891881875308612) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1663115) (lf 1008892084880637963) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 9150485875051465343020) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 1117012562409111636) (lf 5436465227) (lf 5436465227)) (node (lf 141303956185273) (lf 6125039693076896153626) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161240211) (lf 119856096297014) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 1144026463994478644) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 134704671260708) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 1071984265401319456) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682651) (lf 119852807929867) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738356162593) (lf 139646433148982) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345375905) (lf 8191029985643268849676) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391803) (lf 118759605272624) (lf 3391803) (lf 3391803))) (node (node (lf 15235063971) (lf 7527172387765978988572) (lf 15235063971) (lf 15235063971)) (node (lf 127007486189767) (lf 1035933474257272896) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523735087) (lf 8191264172823892541452) (lf 8523735087) (lf 8523735087)) (node (lf 3457381) (lf 1071984268622544976) (lf 3457381) (lf 3457381)))) (node (node (node (lf 7526974222789667537028) (lf 94563637493771) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 9150566939844758159404) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 1144050653250650198) (lf 16040714439) (lf 16040714439)) (node (lf 2007277) (lf 7305676349792728727578) (lf 2007277) (lf 2007277))) (node (node (lf 10604437650) (lf 1035930175722176523) (lf 10604437650) (lf 10604437650)) (node (lf 11585104751532957843482) (lf 1035951066443415604) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 999920078253867162) (lf 118759067967536) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277079) (lf 999900283352629284) (lf 3277079) (lf 3277079))) (node (node (lf 4228128799) (lf 1144034161448697946) (lf 4228128799) (lf 4228128799)) (node (lf 141300197695665) (lf 9150449853951027707962) (lf 141300197695665) (lf 141300197695665)) (node (lf 23891558436) (lf 6493974566855176880140) (lf 23891558436) (lf 23891558436)) (node (lf 3547567) (lf 999903583229689918) (lf 3547567) (lf 3547567))) (node (node (lf 11544076450) (lf 8486511165991677591580) (lf 11544076450) (lf 11544076450)) (node (lf 119311039013061) (lf 918844280918343752) (lf 119311039013061) (lf 119311039013061)) (node (lf 974947) (lf 7453178241490100633620) (lf 974947) (lf 974947)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p35226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe2e8b3838b0a022c9c5b2832d162a0c5c18d86870c46172a1c5c6850d12172c18b86210a0a2c54593832d16c90e0e1c5867d0705459e79182e51ca11c1640d870481ef032c07b516584e6458e05d82c2a2c3006c1e4515f80b606648a8515d83f2401a8adc095013214fa874d0e904514566018804ca2af11f42d251558dda024289ac0432269454e26b856aa2a3032423980a6939726f419989caa29f0a4c161514d85220d6a8a5c35f034d2006400877f0efa0d9a3c8c81d0f21452602e828d014d432604890c901f1451e05d828f014d03f60c2805301f9451604c80a5057d450e1af89d681fb033c17280fca283026416146f18de2024289fc23f057d44f604a80a1057d44ee19581a68dcf1b9c0485139a2720242402c823100a184219dc2f7067544e6376876d8fe21db289bc35d047e0aea89ac0cf0306015417b82e502524484899d0cb0e1142e61c884610d87002404890b90d8544c63e58736a25f0294257512d83b609c23c5c7710f1544ae1b782c2a25300dc12c912783b607f2892c6e9012142ee17b8091217604a2891c0bb0575448606780f6a23f12ec28a84e6a2270284889422380aa088a88ec2a906cd446e1968360a23320c43afc8230ebd445e865871ea22b1fc439a5113812a0b0a888c0c50585443e3d387710dc94436238839b07c1442e39b87cb0dc5442614782c2a20f016405d825f21b544160dc8170a207071c2b5510190221dda87fc28f041d193632690fd8cea203c4118820a1f71d34395c7ff0e551b5636a87b0a1670a3c85950f98c5a193287bc8310f7f208c3df509785660d823aed0970eb9204640988108ddf1bbc04847ab90461eaa87ac2cb05b9427e1b0909f0eb943ce0e083888d2b18dc28d8694a1e30b2c16d50ad859e0cdc17e482d905e20b485650ef88ea029a876c0b721a5439616590e4a1d70894874c09121721cc2397c81b0e5d439e05180a506b503f60208091219203f2872c2db210e0bf2871c82f0eb91b7640e86dca017184433a900b1005438636c8694a1bf3fe43ec50dd8afe1b3e30886cf0fb1436e01b807ca1b3207439850d783820e3286ac17b029e024403386e710361b6a869c059005a01f2375c6eb01211e1e4058786a1a300c481b50cf80be433623780a6a18f431c04850cb90161bf2864c6fd10161baa863c6ed20aa03da862c81b0df11b0602086c0a1870a6c10750c18fe21c2a85fc18301ed42f623c853e8f0b206c3c250bb8e0e42e640e86e8a16f1c6c0d446c981621b2285ac35d08ba1b260d38091216a1c6a0a3c05b028d1b1604a82ba8d83033c04886e70dd21bac36086c50d921c6c38386fd035204ac28a80f88e4b1c7437ac81d0de91b3e4178802840f1b3c39241ff83fe003c103414980b603640a450b590361b9a859c1d9041d1ff62fb86d38da61ff2812c033204942c634986d9905a1b6440fc81f0ce93fee06082be8eb7016c0a443558c5a3fea1a9c35501420d4a36bc6d70eb5421e843875c83cb078c0f28626a0e30c9428890708dab1b5440b50af80e2116a856c62d211542ae407874990461d22368c8110da21ddc1b050a985420d82853c4b5098d429631d83cf09a14236052853c8a9319d42a4908d1041428e3e986d50ef60d8a850d049003d427e36c8772a13b12d43e8909b8f5a131a84cc6390d29425e36c877306c542563b98753905e1d4a849c2b3203542462a2908f8f56423641187cea11719bc34a474b8e960d8c3688776a11320b4843c82f0e8d421616e904b8cea412c3a5508389261512840c8070c2141fe38987ad90261eb283ec6410d5141ee3e287d50ec91ea63d487bd905e1ef283cc1c10ad541de27386110f82204c40347b5905e1ed283ac8130e9541ce2888071037e05ca838c1bd00e205ca809c615202541be192868aa0db0a5c11e506b8b9e14242118450a0d319bc34885f5105a20bc3fb50678c961514258c81110261f42253c4a7013212c2832c6b10ccd418e31c833305d1418625a84c4a0bf07740ed8318a0bb0d1c18a502187464082336c6b70cd9416e18f83188ed3206c3b450598d6a415e191868aa0ab1fc437f458f8b1e165c3135053833a03fa828c09f003d413e2c1904d8cea1f74825c813104941260ee81df0c4d411e23b83e0a08b190429a50438902029a820c50d08ad40fe0c98536a07b190c335503b8a3215223e4c81b0f9140e6286845aa06f103402650358c5219b2819c6290c8219a2818c473095d40be16180a1039540b6060804ca057101c02650298c8219142d45027852617c2810c05f08ee10aa2acc5590a9e1a2a29cc05f073a408229ac539014614d280ec4712039409606184010099408e23883f707c54086220846f0855407e23883f707c140761fb84aea03719d41b0882110461dd280cc5d30c2e405e28883270d15405630b9013864a4046288868aa01f1394806c6750f7a402e417881ea013078411e50078c9a15fc802c80f0fb7208c3ed50038496400633a87410ffe209a7ffc0770cfa19ec33c84a3037e116c01e817681af035c06f81709ffb127425280a69ff71934349880d1ff320bc4164ff78c62193a7fac0df02893fce310861d0b42166c14e820e9fe318cc3274fef855e17ea7f6c673059e0cac17d421783c20a5410b4feb8ce2145425d84e49fd30abc1254fe78416086a1f6c3cf07d9) (ReplayFast.packedGroup 6 0x7f2716c19f0a6d145e0bd8e2d029a03340d4812b09be145c717819f1fa538be2a0845d014e0a7c71784651fad38be29b8fd09c5b1174715846308ca38b4717819f208d3abe86a83509c133cbc0ea82791c123abc6c28ec1048602b411291310dc604541374eaf83aa043c7574ecf87360f9a757c279023636fc70e8243015a0544011902a9c1308640ea804304f201548858eaf1d823b5c05b802d009a0454085876b1c8e0ff47048e391daa3b3c76980cd03064392885c11b017208640ea804304f2015477c8f9b005a043c082804d0ed6391c70e8e5107fa3e547c280cd03063e34872c0b5005642e2870c70b05e60d42385c1290e1608a286ac29f0d4d434e1c883d6a1a31744136426f9b0a1cdc1378e08a17f1df433a426f80460192135c26f0d0e09aa856c1fd03be172a84cc79f092d42062e7868aa0db1a9414f8358a0cb41342c05047853e029a797cf2f1e4540f6067817b0db61b8438287210252069c179903386ba0d42817c5d104e1074601281d12057019488582249e5f0484797501d8cea1df41b143a187420e7c3135009853e1a6c1ac482f8d6240ca415c6d90d21208e0a8882290532084413c7d30a8920963cd88209047033437e481b831645b2360c18d22e1061e0c386c0902719bc870480b8156435237ec2830df903f614380fc9013031481740f782fa03da3ffc67321c91fd633990ac86ab19bc1aa47f38cde4262276c67109d913a633884e889cb19c4272412980a604a2112c055044904ae029812a825b014c09643d7808a0f5a032c05100c9106602b841887ab01141ea43d9808a0f62106c043041903e602080f881f7010407d441780ae105a033c05100cd01a602880688fe3123c21b422980aa08a2348c66f0d210bee33982fa89d719c427544e78ce2139a180c67306010bfe33982fe85fb19cc17e46938cde1a4a34bc66f0d2d1fa640990808fbb204c3f447b990261ee23abc8130ead1ca640987288fab204c3ee4795904620223c7c8230f291cf6411873c8e23208c38846c790161b1a37bc80b0ded1b9e40d86e68d7f206c35f477f90361e3a3bec77f0ef91d9e3bf87668ea31dfc3a847458efe1d12396c77f0e591c663bf87188fa71f543e947c58faa1f123ddc7d50f751ec63ea87b08f371f543cd478d8faa1e3238bc7d50e2d0e663ff83988fd71ffc3f547998ffe1e623efc7ff0fbd1b3641786cc8fcb20bc3f247718ee21fd23e6c7710f991e9e3b887a68f071dc43c147cb8f961fca390c7f10e4119d64158674904320a433a4809904219d2401c8270ce91e0641286748c23202430846cd900618421ccc7810731002636680088d971b2c00446c78d8e002235fc6bf00113fd60678041217d3d56338911e8d2b19bc34a4f1380ba41b2771c62920c919b6314866c9d6b18a481e4e47807e40aa721c0c3203910ae02f842a810b0164042408180b2020211ec05d0479384e02e90088ccb18a4332407f80b201fa03ec05900f9020e02c80828ccf18a4333466b8c5219aa334c6290cd133a602d8ff4828b016c0a2414380b6050a40ec3a3208d201e018902c8ed7030c868416f8d661a2a001c00302de042c7bc47418aee007a384c74d0df31ffc3a0416f800605bc0858f5a82df000c37c87090ed505b60b7868902d91dae0858f408e13041438447378e6e053c0a68d4e8e6f36140a88e088e131c24398c10b1d1d1c260ea827d0e121bf4066870d8216040470e47098216040437fcec1029a387237ec055030a0bdc8b481288df3042c791400380060622113ce27022a3de20c4cf7902423ec2048c11b1ef1000e0018e8b1e323cec726805305ee0a1c0ea86f88007024411380031d02391c6d180ad0e623ae41af814f030a1ba488b81a6800709f402a81d5031238dc6ae818505ee02b412182290e6e1f2c371870d1ca2046c71c814f00ca000c094418983aa015413e818905ca1bf46b88243044a1c2439946fd83aa015413e82f70df308a4173c7330563202c37e86e8844f09f47898e751c86365c02a818505ee033c12182270e6e1f2c3868129029e054475a810f1c25024617382b11d02024472346ed8ba61142048c18500a6010c01680b704fa1ba437c86ff10361fc438d86ed0e623ae4058835f012206ac244804d1eaa10347a8473182363d02158c2b11c6e0cec39880b11ccd1cc6172818903aa09f419d8e6706be1cc4384c80b0e123a3a398c055016e1c7c39981a7044a052c11f90d28e13010c37e80f70e0f04546ff433b82363a3a158c1d500aa09f40c282f704521ccc398880b103a1bf438e876b0e0e02c438482e505620cea384ce51023638e2383c1850dd2394408d8e3906be069c0a681151be91ba60c2804305ca4482173ce7505ce02c475a811d1e5d0b9e72180cf0082061478982f700aa33a401680b700b209f4383814b21a601fc77185d30e661cc439b880b103a1f2c37e86e90e1a448407c8091025a0b9c17184bb0a3a13943e08813100e18442b685ca8e0f390c0678041030a0bdc02a81290e121c1c405881d0dfa1c7489091670236452c75a50db80a645aa771c05500b208a411381d1047e436c771516d8e661cc4405881d0dfa1ba48b680f8a2e3147c28e9139a2720d028b7c0cd1be945b628e8090a2d704b48b4c70b045144560c9853c962b0c7c18b470ba22a1c2a3b7c7cb0edd)) (q (ReplayFast.packedGroup 6 0xbcc77c8ec103fa08fc11287350e423cea1e9c39905220a040ea80550086029c22e912521b208a417984b884df053c760406980c20a4402a836f022a0aec39b823f044a1cd486c91310e424494371826f00ca01a40d48023004e121471490251c550ebe1938174840f05440878e1c83130a040ea8207075e06246c2817b02021cdc6a780cd0e160bcc6df819b05220dbc1a8418983360a4414081d500aa010c02c810b014e1174760817b03121bbc8aa814b22621c840d3913704490ebe14081d500860e641e98d5d1b7e033c148805506de0aec11f8225022a1cdc38583af05e63f5c6ef43d387323dcc1e98e5100b20a4414081d500aa010c067870b05e612e40cf8f99075e15c689f822489730a0402a804309723b021e9cf7307a512e605390b506a10f4e760814d1f2e045c70e43af8e6a4304067881b02550e660bd81831c71081e08282070296083408d8e50841b06441ba8291050207540c180cf21c1081e0c882910236394414081d50086060c6df818980aa016487680a7047e1174875409180060304797800301223a5c39881891ae20cec733817f19820a040ea805500860b9407e8dff0046054c07b80cb0df61c0482a86cb0dba1bd4103915500ce03b410683af097215c41e9839910050626398833b1cce0624737825f03fd062617282e702960624411c28103aa010c07b802901961bec37a90d901d607d411242e785020754876823f044a1ccc86582e70e631cc471b42e780860b9407b81899bfe03f608a8e8e81233cbc07e80910eda06240ea8823226a0b9a3b6c061050207540a787371d960bdc114873321961ba40808e3881231c34048433d85260aea048c33d01211ce614982be867b0754411913506791c360a886c181220a040ea82f704521ccc86586e9067b04140878df481fb03f4797833d03110e2e2078122867b075437e9135019a0b9e3868df5022a3942113cf7903aa1bf40668e1c81fb000c79780fd0d820a040ea82e70716052c14081d500aa010c876823f044a436489282c303aa0a040a590ed047e089439a876d0e66432c132838b06ba0cf4765814d044d0cf622e828105ee1ba419e868d1ed6177472c810b1f391b060a58f2f0502157e0ea855f1b960bdc114873321961ba40828d5c8abf0a040ea90ed047e089439990cb020a046c7bc86e91ca103f60a58f2f000603f414081d50abe0b9e1738dca8abf0a4c0a590e521d90e2e0c2817b1d950b9e39b82f7020208a41738d5c81fb000c14081d50086435439c8003052602840e5855f0ab61ab414080550086041408d8ddb1b96378c6ef8d5d05ee459c1c5846d0d8203f26edc02d009a127c03f47398142072c00182931bb642e42a0829321da00b411f8265009a01fc11283e9085a143439c84510f4e0fcc24b846508c23f226edc0031bb6410c872c2650b91435615b837d21da36fa85cc0551b96378c17b818508ca43a2821d0ed1bb540ce06484aaa0570a441ba82c29faf067c1a84f7386de3dc614882c284c30d1405341df84c2172c0ef82029edf0a440cf91509edb067c7234f6b8be23d6e2b985ca9e7740cc0d34f1987220f521e8c5d104e5000e00183d11eb5034606880fe9da706a40338ebb8dba1c721e8c00307a23d0275cc3a1078d1c1e24087069c9b11f41f34e47853e410a70cc47d07c9382637b86de87a3000c7478f2f03aa09ec1e88243044a44c437187350e4202b402a8043000638240bd814f21aa06a43778069004e150422e842d090a3e147ca80c3080212a21e8c0031d1e000c1e88dbe8a2f11f41f043d180060f4428b81171f2d1c1e3528ed48a2f00b405b80030a2e00ac0268f9b080e3e121e8c0030e0e14747048f2f00060f4411f824103fe3be2383c02d016e38240bd80b11e5e075402a827b0086000c28b8219019a013477c8f9b081a391c1fe8f951f0a42e47c6451d820239421e8c043016201540bd827b03aa089486c912508ba1ccc86580cf01f21b1c1e8838f1f1a407c76983e08a2f3874001c0030a2e1c1c79d8eb9022a36c478c82811d163aec0a780ab03a238640118f19050205ec0ea80cd0e160be4029804306523f5c86287050d7e1b9c095851d01f2042c726451d89be11741c783d10a3a3dac7b8901f033e14fc7b686a508ca3dca0e8c24503a13ae608f8f6e8e0f145c7978eb921ca09ec7408d7103aa1c1c0588153004640aa890c2cb05f543968728f0aa23f10d40335117812e02541a8510b818640da872c27b03aa05ec05890e50486053c11287350e420acc0d350e58242377286ac0b1029e40ae121902a9d733ae408d8e669d73382408d8eb8a15b0074101504788e20f827ebc6f30e3603ac0d3826985b61d243ba836084cf09a4133868a86e70dcc3454fd5859e0bf47e9d0e3103d3f462e790ac8a2f145c01680b7009a04847a9c40d1fa9145e28b81211edd145e28b8f0b82423d4a76bc6e7216d145e01680b70a2e39d474f804303aa013408d810b1cce38dc0be8ed7047e09040ff8e6e9daf02d413c8055044a43648928ea108c20ff474e451784f2015401680b700b2000c7978e09008607540d180b10432013408a81210a2e089411f807d010214440b8868708a207fc2038f0a8a2f05ec39a90d921821c8428b91249dab0a7c2f84ed3816209e402a822521b244947ca84611f1a0ff47cd4e2fa0be) (q (ReplayFast.packedGroup 6 0x18c440d8943084614042e585c5053217a464a87131a9e218c09980a700e2115c6ee84a109b9325639786b10e6a263240dc72f0d66260402b8051091e206c3cb843a8e6f1cbc35989810d6a245433d805700a213f427f84231286123c21d879d0f321c644018d4f0ce63cba397c737130232544bb85070e5d3e5e338900c992b19c48068c949f1b0c7c3454f79a2020d8a7b9c1bf0362029a797c8ff0272218a747c05100aa0c9419389151c73223c71bc2af049d361637c8762992b1cdc4c08d851c5225dc397c5291d1e250c64a850109fa185c30e86210d561a9c0cb829f0e6e2604027805700a201542f480a71c6e16e46d180bd0e5e159a71bc3290e6e26042e5868b060623fc3398e38992b3a3c4a189570e6e26042948f2f0d561a9c19485b70b8232544c686290d1638dc71c4f5381ce055a71bc05300aa19cc71b8cba9c73014c02b8051104219d438b879b0ece10ec71c848310c6159c0d18154992b32547a0c80f1e77192c3188966992b0ca402980550ebe1e5417f8c95197623fc182868a9e5f015c028862b0c822634327880f0f1e3aee1dc843c9d1f1cdc4c085291d1e3a8621184fc9d1f108c39b89810a52013c280861d0d56065c353829f0c2e173c2f4868b014e0c1425182e7037e159a71bc30511fd38a602980571d1d361602980570a0e3a3c4bb4cc386520d8a65ec1571182039c4ab4cb9a1c61c3a64ec2330b8d1cde714805300a2015471b8ea112ee1cdc48a8ebb11fe361434586170c5218644c68ef91a9e218c09c8c9d09fe32e418a8cbd198614cc29882970e5e3c2e08c81709df31c4c38c88111d9719d42fe864e9b0b014402a8d85063e1c5444788c10df23b060fa82509d7719cc02980551d751cde02980550e6e23fc3398ebb9182326640f82cb21c60c0239bce291c6e3a844bb873700ae0c741a3868b0d5618a430c898d20ba259c27c863119321932750c67100a6015c8068e8f8e62255a72cc233062538e6029805506420bfc47f4e379c6e39644314e379c7224546a787150e321e6471b89770ce219d271cc73700a6015c71c88ff068e1aac2898e8f12ee142427884ef1286330474bc8251c4d3a3e02980570ce240342744e5980a6015c285851112ae25dc4a187311c4e39463cc87c29c7319cc39b805300ae01547e982ff06521aac401881f0a261e643de84e912ee38de7138509128538ae16583009c53387471385cf1285389e02b80511bfd38763ce874500a201542e8888f1beb07dc12847378c822634315873711fe2396339864c8e6f19044c6862b0e6e1cd438947378e6e1a1c34289670c822634315861f00a6015c02888e5122a0d1c82e882312ee04e4431864f101e1cf43c78df5111e174c4a18dff891e10ea6fac68700a6014402a824f02aa0a840d1838891cb259c320898d11ca187c30e80571fe2203c3df8feb12ee353c431813909fe376e35183149a9f014c0288ce88e6f259c320898d11ca184c029805700a2015439b89151fe2203c388875f0f7e3fb47f588ff12ee3614345850b1a9d361602980510642353e4318ce9834a055239bc9670c822634315861f00a61cdc4bb88239eaa1cd43e0473791ca259c39b88ff063a417409c886312ae12d4327880f0f56131c07388c090371eb43b6c3b909891cde0298055059e1cdc180474183460e1a39bc7610e6b20443274731896e13aa397c0590172029a386c5090a051c2e1cd83ef07c11bfe0d38ebb00c91bf601d820281ef008c02080ab0dc603dc86286da8dc7054c03246c18ae617122b4c50f02ed158e6f1858b1ba5157e016807e8a3b016c29680a68973174c22c43a789ee33a21c0c4d706f715a433d856286770a4415f42e78286051c06f84fc8563032415f42278af21d02103c4df0a6d0626239853c81fb0e9c1d286268113015414190ba8007000c25c406987020dec345400380d202a47978003011203f474b82071ae202ac0c44207805a02a419d8e6701663a7c81b8ea081fb03f4103420d88e6102c2574207840e35c4055833b1ccd081e6ff80a90676399c173814b0dfa39bc39882e5104502260348f2f000602241588227040e36fc0558ec0840f089c0828dbf040e083472842b1815200b481582271d82013405982b11ea63b040598f948563102c7ca4227852202a489540898112089c79781151ef244d428e40899e5e01a411381150112038c360876d0296040415842279e5e01a4044855f0dc6089a37ec02d220e097c040851102e20c9416246e3821604847d881d5226a45bc37e455f83aa157c37182f704521ccc86586e90e16042c37f455f82961c342af42b183aa36fc876823f044a1ccc7bc82b11ca11c2e71c814d1be91b8e713814d1d9515c625b84e480d301a425ccf0b1e810f4e06482c28733118c373426fa0960b7a0efc19b014d061e2e785ca812342541b040699e5e000c0488069030d07462f486a6830f03041488187058506268158e66830f0dbc747406981820a440c4902b00d2042c0c381d102f63b020e8c28103a2075477c80311d8209bc38d81a706ba077c15d426f8e5e15c20c3c10b04dd01a6815828103aa010c1cc806904de07441e9819f1ca23be44038ec11f2e0a0402a83fb1f323e342358186890b431485b43d3a056010c0ea8281073201a413781d107a63944005801505220a040ea80cf0e16) (ReplayFast.packedGroup 6 0x351c150837f06de483c339864d0f2a18ac31687f911da17dc2ea86a89a8f016402e8e0704d5227e2bf88498fbe1d32395d21710ee47c472f82ef23fe233c44f8849064618cc04e805900ba005402d820f0c9e2054395921d03da174413882a106de0df410d8d4d1aa60b946a3814d02a2355290ec32300b201741e851f185de47fc467921710ee227c8f84df985920b7244fcdf903da4874071889f05920b7c3a888191fe14876191805900ba016c0b6817506fa1a14138521785de47fc90b921d119d482e192805900b6482a90ec633113e07d490dc2c923b60b6a377c7cb0ddd3526701814f1a91486619b8354a2e345c433a4d5380b2016c6a98d4ca42f0bbc8ff86730f2a203c7f88673113248560fa9213a09643c2908c80f0e9243c2907c63311c9483602f805b0a521402905c50f038205ca6f9d0f50ea219cc33a4df1896e131a6a3cdf11a8e053c6f952098e9e1ec426351ff920a47fc43388e9059e25b44ad88c901ce0b74902c74f0f62429a8ffc05900b647fc288850b12b6251c4bd92052412038c0dc816ca41312dc903c3b9099148163399166a407131c16e92018ea21eca8ffc32500b2016c719c1b902e537e6192805900ba016c135827306fa1a140b94d539bf20b946f88e3302a6354a72fc09b002603fa6fcc05900b6397c6fc81531ac947f640186d30be947ee19180590016017400a91f9840609ca3fec7fd100547de40187df0af939964bf833711bd381e0058015040537f640186d30bf1360e33987949a9b016402d8dfd1a9a381c0a88d829bfb37f473251db8ea2476a8fac05900b6398c6b581531bf547ce1659084a3e3004c00580f2a3df146427351ed83720e1a8f5c05900b6143c8f4c1bb02e51b5636a84c6a3cf027404982bea3cb1b4c401509ba1361e028f1d16709894786344838ca3bf192c40791dd8fb61e54302857ea3b720643254dfd9bfa054c6b64d4d829a053c6a64d8982a236228e9c28f23a5476601c8080a3af17fc30584d0a3ab079c0f48626a3a7076410851d18a7a473e04a84ac8aaf155c29e51cd819212b20e7c043039e1afa8e5c05708d21b9a8e4c035238f02ec12b8080a38b18d434951c38322029a8e0c0c5237f064c05351bd88fe0f928ddc28d057d46e60c8829106ea0d428dbcdc50046388a416c82d101946d625b84e6a00b160c802864aa367467c053805b063146c6157901aa35f17dc8d6c6d3102946ae87b84e6a35317342e7842aa34f138c20b51a58b3208428d1d0c10dc2019a8d0c7d31041467e02e8297014d4676810919b8b9e171a2a8c55102d2072a8ccc0dd0eb5113e1cd8039089e0f22864c0412191465e0c18129226603e28cac03f003d464e35986a6a3230ae419185d300e609c28c7c195231b036407f517388ee45ca8c5c197061e0a5c1a8518984ca0b1605d8080857b0b1404b82bca30f41d43bb517f8a2201ec0bb517b8aca159c26b84aaa1c30e340cd914ca1bb38e41c64f6f8bae17da7a0c4d90cd93a3e19487409c733dbc2b54cbd8ade15fa4c8c58d0fca1f624c6c56f0d99218e25a886292ef15bc86e49438d2a151c48ac7d3106d218e34a84c70f5a20ca3aec4d90a1e159239bc6b90d151cbe397871700a21cdc431805319791cde39b872f8e5e264433788208e6f1d7439b897691ff19bc40f488f86520e1a3aecf41131a142c447862912861a2c35c89150e5e2644337805300aa1d7447f8e1d865a260633a876705fd1d767a0898d0a16223c31489430d161ae448a872f132219bc028805510061d7437c8e388ebb04e47a0898d0a16223c31489430d161adc4c0875d00a6014402a917f12af08cc6b348c1852e0d62447c05300aa0c8446088ff05960c043b186f91d1d1d762858f41131a18a4397899100a601544a1868b0d72223c48a817502ee04e40d188ff065a1d7417f49439c3a015c02885cf12ad223e2858f41131a1cbc4c8805300aa1adc35c8981122a461c447807b1286389c3c990e322f604e487051879e82263435c89150e5e2644337918580a201548c1c2af23034004127517f8a1605848bdc72f00a6015c02a917b0846173c28185011d0218842e2829922fb12042f8517b8e5e2644337805700a2250c8bcc48f104a10ea8bbc0bd095945d61778668a2e70e8c1f151718e32055a1e5c5d10d150f0e1e18011079545be40186d30bf545b605e8080a2d70e741e2516985921d4416d51678f62208289fc5190a8d3d067a0872f132244de3378794a26b1eac3ed857d0c1613124abc9431d76255a895c51f09d9440625a90e98f561312872c3ad20d5438647f90d5865a0bfa85dc05100aa38da85cc50900f604e40ba50b78f5a131285ac76120ea43d284ac23320b5410e0e083869d4314247504fb18a163ec281bc7ab0a3640ae3e785449f6304e427f4f9d8a3213a27ccc7b1102e193a79dc05300ae1cc425b909b0f813cbe30783009c530a5c1ab4ddd901e193a4b3c2b30bf51cde3e28e288e5f1cbc35989811bba203c40b87d30f1e1f6c408873712ce25dc28985450f02389c2418605128641ac1d6857c8e6f1cdc4bb896792ce203c6ee49678e5e1acc4c080530f7e3d544b34ddd8e5e1ac479d898c992b131c26280e3075a05dc22d81a31037120c2a547378e5e1ac44c686b313021ad448a867b0cf2013c02b80510e6e12cc310896712ae)))) (q (q (ReplayFast.packedGroup 6 0x2546317864a929b1aec82b49478c02180c90149418a1e159a49cc6870cf243ca49ac191233d24b60fc82df0e9a1d3c3ef87b10afe182c2634923876e44d2490c60b09861602482c7f90bf52406343868511fb05cc0b880350101237e211845891b71e6c3f048d780c6233e4018799087d22a633d8679083a115a446c51909c9221641287f090fb0c9c2e9807b04e121de006916090e707dc154825290c30ccc1b140858072021242dc05f00ba3d6a42bc38510a70a842fb472b8faa1fea2abc6430d72199a1e8c0030646016402e8e0707a108063c0907505b5000e0018201120a1cac46786331cbe155c194864f0c66017402d880f101a1d4c3ca86710c1233cc6588cbf05d20a040ea8183019e436a2abc0030e56233c43b8e5f013a024c00a82ab041e0afc7258f1705ca3d62270cf471b8a090c7b142018006233c39586b910fa215c2ab866709c2240443b809d0126002c00a82bf04020aac0fb820b1dc1138647e8877013e0274049800b002a169c47982bf095e080415581f709263baa001c72b00061aec42984e090af1cac35d88538aae1ce626c86688aaf027c04e805f00ba186c321864123e11386001920b0aae3534395889310ce220402c805b128e018c39c84e112f51ce64a3809d0136016400b800b0a0e48344ad83c906b626541dc83371b8d13860938d6a800735340018557059e19cc4ad84e10e72017c02e85cf0b9615b42b9900b0c7a263a422c3290d511ce602f805b096612dc386897a89c3027c04984ad0e5635340018985128e256c00b800b091e0f241dc8f8680071ce400184e1064a19cc4b2894d00b2016c42288d3096e068c4b0850b02e5211602c805b11a620840d187b102da038c26344e18e72216c00187390e56138404f809b00b6258429b886089c31cac35c8059002e002c4398885129a199c33488df1246138449c806307660f146de44e18a12236a001c7390e56027c049805f00b2005c005805b0a26000c4398501107a22144b2885b129a142446f83c5095224e449180630766122c6e840038e721cac42b84e112c221f402f805b00ba000c27180591ad6005c005888510b6237c0318939078e173c446845489c30c9435c873910ae144c2ab884510a61a9c2f184e0911312342fa44e1859e19cc4b0896909c218f4435c56f2015214e35c872b013a026c049885290af19044b089650a3225c2429c35b057e0e12422c87d00be017402d8002907b017c02d850b0a011ce641e83250e561ae404f809b0126211432088530a6e1a9c0dc87390719214e192805900b6142c7194845864a1cac35c809d01360d6c8f6483d8aae1cac04f809d0136016c4228537107a19041ad88531d263dfc19b8e65024e21aa429c85312ea146c4bf48538a2a147c4c4483d8e56027c04d88450a6e016c41e885712aa214c4a84861824e3a4a41ec72b0aae211441e88df0d7221f404f809b0a6e0b3c02f8059096a2224490886112ea049c28f898911521aac46b8329111a1a1417e84550ec20eb485b4921813e026c29b86730a2a146c494897f0d4e175424991fc911b027c04984ae911318fc1678e5f00b2370c44688891e51223625a86730126017c02e84d31c921edc12188051c9e15b439c85cc9113027404d809300ba0b947a28f7f04860d6c7b087390d4d21f604e8015041d20f604f809b0a6e016c446883d1112214e09385151d25211635c86730e56017c02d88730cce19a442985010a26236c422888d10fa238e2478828908b1ae4333866911b6027c0498059002e002c46f84a9078a211442b8955126a2484031848b076a3742422c8db0ce6211246fc6b909b619a246dc05f00b2235c204840308a5235e04f809300be016400b800b095e0f1c22948a9925a19cc4a088998766478a429c5570c7e0b3c33986850a12214c4aa8941096a4872429c5570d0a21cc31f82cf00be017442988990c42172a422d1671089214e2848673126a20843d88853214d226602d805f0a0a144c39586b90cd219cc44c88210fa6151424584db124122663148013002a12d4805856d05b2189a439c09f0136017c02d861d0c8214f428248538a12214c07388ae908b12d485384c509b6211407388530766213a422c8af076622a22abc6730e56017c02d855711c621cc46f88d710421ec446d8e6d214e144c280850b108a039c44c4e6d8ce620843d8805900b612d446981a3098e038c0b68845029a47d2469d1a10a8d21ce47188db0a2a137c04f809b0a6e21cc04e80930016005415f820103ee0aac77745579a9a23a439585572416211409388d310e5155e35c872b013e027404d805f00ba016c46f8507241a1404281835b0c3a18843348557070e1a1c2e548818a1a2202469c05f00b2002c02e805b1cf235ac031824511a63f447365225838e048a911c1c70719488624f856a9103017c02c80170016173c440521f8a261754356521d80be01742e5856d0c230ee430892178f6213128ffc51108ad47c62f885cca3b714dc3564d4d8ce63534702c6330c9937ee2ea86929a9b1e54407864f0c62236a476ce051bf6053c6a5486f8a0e4832395c2ef23fe485c39588ed10e63534437488188b2115c24f83c690df0b3c3198881107a21bc6aac0e71aa7476c16e4d4d90e618cc19288810c9e203c3d581b900b2016c0b9816d0a16038c6f8888891db) (ReplayFast.packedGroup 6 0x93493e830109d2014402b843d1c4e254c21d8483091a071c2b583b909ae247a274d27d00ae014449a85d109d219d440187450f3242ec75144e9a4fa24d427485d11d3a254c02b80510cde19c47a8843d1b0a0ee44ae4d858a5236127a8c79d0f321d1494c90bb250d3a76713879d0e321d146a790bb107513a62e8893524fa015c02884e921763a7440187991d4710f41dc887e9d3b19c43398cbb110e04e494644e98a2649f4029805700a21cec3a187450df21ef43cd8675252e13a4713843d0cde254c65d8cc11b0b0ee44a74cc18a5204e44834cbb80a6015c02a8cc10b7632ea49ac51324fa014c02b85d11d3a1cec3a186f90f7a1e6c2748e271222254c29489190f2f19bc4014301849a4a243cb893500a6015475188ef0ba20b2c74e8d8506013a8e77c85d11d453be63ce87990e8a4a52751d27d00ae014421e83b911ee21fc74fd2971b3b1be485d4797a4fa1a1433c805300ae01446ce8797087a10ec241848d0ace15840d183b9250221544ac8ef902a91e5e2e8867900ae01543cb879d0f3220443a28e9d10064a6485d92850d4e16dc2dc8cf49d3b014402a8ec110f136762e8927d085a19e4028805512a6123c71387970f3a1e64408874525324a7494986a6926b1a1c3428935027213fc28086250b760c6249ad27d085a015c028929b12a6174449a8da5100649fc6ce88029b4b19bc338897c9b3b254c34286790906158493e848d00ae014437c8799087a4a041dc928f0cde1e0440890f912b124d6342867900a6015c0288055126a120c2b38d9d0b6e16e46d1815b1d0136763428679126a120c2b381bf0ba21a1c02880550d4e1ab430f861b069a0b046d28319253e36b42f98d9c9b4b014c02b830f0b763a8c2f98e8a926b174433c805300ae01447a886a712aa1ab430f861b0e5e0d346d2830f0b76085c6b88e751d3e3a8c2c580bd1d3a240423889349b4b1cbc343805100aa173418c919d253e36946d68da108de162c8d48d93003a084294fc5cd0ba21a1433c815b0ace11bc8b6801123513d46027805300ae014402a85b70b7217ac2f48f511b463a0405e8131014d4a6e93e842d0cf215042478e270f2e1e743cc88110e8a174494c929b0d4e4a762dc805700a201542db85e91ea245dc6d1529b80a201542e892939d824a12944c24d24fa4a244a98e270f3a1e643a29292a533200c337928ea52b174494a52978ce6200a94ac8030ce64a32949c6870cf2200c33786730ba24a3494783470d5a1aac2dc92918c3e0c4a947c05100aa3b0444a528d80a201547608874a5170a841c45289849a4a2493e805700a20ee421e87970f321eb4262860710054a2693e86850cf2014c02b805100aa174443f81fb04a21d0c38b879b0876120c2b381a30382055442a4953a4fa015c02880550ba2222c0fd82510e861e6c21e83b912a54a1e2948886a50b18ac320864b11214a0e0e08940a50313541dc891ea4ff1e6421d527da4fe174493e527f80aa01440fd82510e7e41d43a282db0c1219d293ec5cf10f549ee0fc857e849b09342e882ab10d909362e885cf049a21b4456873f03ee1f5493d8582849b014402a824ca4f70ee4459424d8ba221b40fb824ca4f30d1c354527783ee32f293ac28f042949ce00c800d040549c60ec8212a4df46a42e3526d817a020a91ec481033e1a9429d4e6b8d661aaa6c4d23d1b1239aa935c63b0c6218dc6485269819203141bd526781820b0a932cc690772313a931c72b0bed370e06f8dc29c8f02dc723455f816e157a930c393085e105a92fc35b06b20c7418c4e338b2638ca92ec0df09f61d6a8c6c1972319496e2ca8214a4b311e427c853aa4af173c2bb84210b8949560fb81f9132d494e119826ca4a3175c34988330eae1f74174860d0b1926462b78cbd0bae2642899c1b9064a1ad41c3412da26604b2927c257249b00e403e49698c5e15bc4b4864aa4970b2480552498a2205da923c6db0efe106291bc153246d491625b84c49da7008c7695243885a0f12920c4f9028948fe0be80b121911bfe0a980ab0dfd48f60a9814d1ae948ee3e9877aa473062c26780f8a46f091c032416782ce1a2a874c4b50c62192c874880ea46b142422b52338dba0192918c1530156019a769c1531da5382601180ab1c1148be2eb8333238948b63a882e0a45706942a5522985c2489e4248582905b20b487c521d8c821992906c60305b947e632586cd1019202e029880aa3eb15bc2be45a38e920b822cfc5a30c36167a704c1531c11468621185c4a2ff174c03d845aa2c30c841ab50f3901e436e3a482daa16f07e4878507783f6160a704c0671c1203b2771c6411dc53bbe1908eeea0af1ec48304269859209a2808c7751fcb0acc1b34fcf997a212416d4f379e6e3f3c2c58fe49fa3209c8454f7f8bae1a42413c827106d3d8619987f31eb70d847a3c77d10713d16193917e9ddf142c09c81709dd70d1c770c31d07113a4e285868a9cdb480487a4e65859207e416d4e5f924640aa727c68323f1392e2e085c30b35392628581769c6711fc1f14dd18ae617326e3c39d0855370e27b875a83cb07941074d4d86424042679c3ab0c4d2626049839d007a007a4c2c0b7009925fe0e484a30acd25d619381730ad2034c3ad49719ee625024b4c80f0fb615f24b2c671059e049c83b4961863a1a2a4aac6450d4d)) (q (ReplayFast.packedGroup 6 0x4304365500da01a46d29e5cecb0ea20b6c30486030c9947be25b91eea793182416d53c7855e1b429e2c6330c5e2d42125c2ab0495494631c9250a7870aa41b053c188e6106c22853bf896a478a9dec5351f494eee02d93aca7734eac18953b7818e1f2a9b4c62d26d14ed6247849315894ece23c847b26654ec6319863115252bd69d88afd0a2a2bd29d8c51b0a322bb29d7c19102e14eb618a831700ba4eaa7dbc05b00ba0c5a7bac5431ee93b367668fb30a863eda9d5c2d505ae007a9d4c05b00b205d29d3c64f274b18cc3188b24a6274c4c9cb53a3868e0e1a765c8191d954e8622c80bd095d4e7e14c86a8a73b19e4354539b86264e662df86268e4b03b439281a8a72f1ad41a386aaa72b14548158feaa72706f41c4534ba6960b6a9c8d1af21f14e3e0fa82daa71b16842ce938b88fe0f829c4d2dd06663d6a9b3c21f26cd4bf625d92fca70f1d349c2c7df24f54e0e19486aca703136c75a537f8ce24d3a9bec7950eea0d9a9bdc5d50bed4de628d8544a6ef123c031843aa6eb07ec82753458f721f02999c6b1266549f618e927d0d6a4d1286dc2af03f609a2803d0f9200e203c30690daa6e71c4c38c90750cea182416e5371909232f29b7c3330d294db60fd91688aeb15d4313536b8a3e146463b53198c5a4c629b4c62f0c6231f29b3c329062d4d963118312a6c7018c6745361903a167a9afc1a510c14d76199901a94df12ec53746d18da2192a9adc33304d14d6625d8c56a6af1f7c93b535583f209a290bd2170fc142be25a8c728f97144485747898f961e229a9c3b923c54d461db84c4a69f12dc8f151f9859247e29a6c3b922694d2e1638312a6930ee496053478c2618542cd5345868e4a4298dd31b0fc14d0e00790fea683146c348533f827e0d3c27f861d0d554cf62b7862f200d1b36164863d0d9942a619490a8a67721241705339834a0d9a959c7d30f761ec431b84b50a364aca99bc77d22394cd625a9209a41237e2879d0f31fe14ca6190813926514cce32086a691b710f446d8580a66307ec997c2c905b532962858321194933ce1d48cf2a45b48b433a532d863a1cda995c06308794ca627f93278c2e1a2a8b4d1690ce94c960738946a64700dc03f5321834a407298fc2a104d9493e2378560928f251c927531d8772039c410931105ba1ec430784c8a6371ec426553198c622fa2943d135250d4c5e0f682daa62b12fc0a084fea627187c70953118e9e1d443d886750c0e1322710c0e71c414c3e8b384caa61b146c4695291a5221aaa985c4bb20154c26189819702894c1e826857ea1e70b24879530580f209c279dc0e71e754c0e83f90a6a60311bc25752ff8c86169297ec51f09c94bee31b851f10254be60518358a5ef180484544b18a8e12c432552f586461cda979c6b124c14bc614b92ef832e0d5a976d23b06cd40ae3df902aa5d7030c02652e9824a38aa973cc950ca14b9600c875aa5c70b2416f52e18942029a96fc6290d6e1a2a96ec63906661a4a96dc1ad014d4b660988172992b144440788170f561f4c64a52d78d66255296ac6b50d4d4b4e3d887e0a15743d485590f8a5a3403439852cf8c8a1692966d0890d254b2e0ca80d90289493e327880f0e921eac92752c9818e12ba3a5c74b1bf149f61a3927ca58f203c328520d8f2a1e044079075241a192a962c1a502b14b0e2b791f6a4ff49fc26352c1a2ce132295fc7f90be93dfe31a8f7ea57b32f42fb92bb8432163295cc6430b354ade559833315191d1e3a382daa56b136c208488d896e2232956c0e725594ace26284d107d615123d4c4b70e621ea426252b18a3e31d2957d135101d4ab60d28df9230e0d9a955d0750f814aa60088202a54f184c34552a5831e0e22951c2b904e949f635a927c8e6f18a439b50bfa17e0d92843ce2b210e43c2950c63b0d99250e28d832d034a250a94fc0e7214d4a761db9060a53716942ce85a707c14a6624f84d50ac1263631d898ca52f169c2ce5295807e116a712c3c108b538863a88df89c37386c712868f1c414a4e2eb91c4a51f41d46fc528d83f2413a944c66f0f2a4a1e40790f8a50b0acc8b75281851a0b0a93fd20105c149f62e086aca4c31904355525b81a603ca92cc1db0405494e88c8692a49f131c30782dc993319cc64c517181ce45c2920d0fd0ca148de318864ca46318b43198a9c92eb143c4ba4089830a022290ec0b1246d3b4e0558ed29c9f19fc72751d188e6474228ec1990a39391e02c8e46a353174492948df8a12237a3aec1bb0eb9447e057911e8aa3064c2a85197819e465a371c0230dc544ae25d912aa1730c8485c4cbb8a1632ea0f1c1e30425469622f9260a33b0a3c92d517f8332496283ec199248141b605d924ea0bb008c9184f518a2245fa77cc29d23493a8e19987f29d3b067c8364e13863a41726e1c1991b853616358921c930b00b44c243a783320e9a67ac6b120f9330614a8e12997704e42804ca5827213fc312831892a7014c02a8e2a926b120414c80a68f3b11f438544e9891e1512180c24d24fa015c02880550ba236143388301110e253c0fd83b904a21e7421e4301849a0c046c28cbb0ce619bc2e884e924fa10b4343867900ae014402a84f912a633d4652893501063be405c80bb061e0e223cec7450f39254e93e813919823be471389529b0b209449ac6790d0a) (q (ReplayFast.packedGroup 6 0xe541ea5535847a07a42e255338816030c2a984a8a57f124c95f5531a40a43d2a97c1f91f9d54b62b98c9caa5704e4a94c6250629376e30f861d02723ec41908ddaaa4f19c432655258272548e1908314aa43104c2e2551f88461c32a8ec1271ea9546e3389240aa33039c6fc5517a4fa13f2a8ac2cb05f9486e0fc921aaa270b3c1745511896a1342a87c75f05f554360d184b0aa1707b465e46d58daa192aa3ec2cf06560ba272cc31f1cb14af62b78831106620d43ed87dd0da64af29b2cc9d04664d9264ec5d119394a662869298932318d44c8521d804648729d1c6b5274512e603d84b8a4431434910546b8a1651aa941c6bb2505391e0cf8e46a3530c7c8d448df8b9e237a3aec6b70eb9154605c85508dc702ac37152618d624982863c50b28f92ebe3378bae88ab0104863445388aa1a14229550982fa519aa83c0312141541615c82b7014d53ce359850729e5540e3ba9096a4c31904353829f24c1540637887710bc117be32285ef0d5146b68d6864ea9ff039c87a54fd818e43baa7dc1c929e93de67bc864a86cb0abc1b254f9870a53de14991c0a9eb0d2c1a480a692731acc1a486a9052624e2a79c5290acd4e8e18e93a2a9e306942a354ef8a321fca951c06f254553b67ba82bea9d7016402f8458a9d3016c02f8502a9cf187430f80e0a7770c8404d809d06b24eeaa72c0b7010149ae316926aa9c70c940e08568a9c3144c2b254df833e0d5aa6ece290322065c0b954bba9762feaa6dc19102d9536600f81352759535e28d8828a9ab0b2ca6554d384820d825d7c6710ce62ebaa68c21f2241533e02d805d0631530633e8176a79f0cb49e1482589164f3c21b860710494b96972823c9e7b017ca604ee5833e0c526d3cda71e7a36d41228eec9b4f3b9412082471b4d3b966c782431dc95336199832d1441532e19682fca993062428054c786562a72a3ec13728f9531629e85009eeb0a3414985c69d7b3dd475e46c581421b1288fc027223d530e0cb875aa9830e7400f54bf8416318aa33c0cb01f10ea61d4842a99074dac639851b190549ae9359466a97b0a6c10843e388fa0f8aa5dcbbb06562dbaa5cc32d06c552de7be94b59f4a1a3c7d450afa6b242bc62f54a7826613faa4ad495294d52ce5d9851b174d52c60fa9086a95f07d410d54ad812e02541ab54aba6d21932a54c18d1ef912a623984a8a94f2dfc19b8b2ca94b0cb4845911905fd06b609981ad02e1528e1788fa6a943045c0b6549f835a0682a4ec07b23fd494e196925305fd2c4e19683331625524e96e94930d25526e7be8f5f06be3b12a4cc32d05f5525e5ba8337164552561999493865a2c6aa48c32d05f6446434b548f8eae20caa46c50f25bd515626d8664a5b718b4a2a41b7836e4b6a25cc5110971522e28584fca9130ccc5475211a42243e2a43c2b31ec152163318f86a907082c645548180de05caa3fcf73014e01bc4ba547d897e13faa3dca8b066e2a7aa3cc493091e3002a3bc2b30ff909861a18260a8eb04c418b54738ba2143c4a65471864e01bc15c8270a8df0ccc1aa546da44e0b6a803c1fb200d51ae09c8502a8d33d7c7cf85f31f51519e31a8c7aa8cb025c04a8358a8c72a140fd8b04a8c315842b5852d1ee525062898940a8bf0a441ac545d86660d82a23c3b9288d516e2948fb0a8b3198c7835457a7e6207aa2ac6370c722d72a28c64328a1514e0d1937ca8a31adc26a944f8b4e19928d5c6370a3e12ec8d58690a4431adc26a9220a89b1adc26c9174a8970ccc36c9292a8930c841a781310629511e1db8c06a88b0ee4a225057a0ae1d3aa22c3b71801510e24f915294df12dc5375359896e4d629cfc34d273e0c4aa20c4a30936029aa1fc139062950f628986aca7af144c9eb4b578c6218cc5ab543b8e7a1dd2a1cc51923de43dc3f9510fa21e125aa1bc1fb279550d63bf86daa3f318cc8fc5393a726029a9a2c4bb26893f9e1dc8fe6a68b4d142734fe7876e300a396c7e30e5a3f9aa19c32925f550c63f187db0efa1fe41b093fb0bed50be31b84bb0a3e46ac845542d80ee4922a15c7d5197950a6164863f0fd1509e0928170a84b07e450f54238c02139aa10c2b30bed42267519089265d507e31b8639152550760fd907704a21d143f1541ba80617ea400c8010bf5506639585faa82f0abc8d8937b8f2a0ca43fc937b19e9397e2498e5ea57f248c95f458d84161632083c6b119ea120493041038206041c0b85345a68a134aa0ac4790a6d4b8624c92e0a827227c16d541194a62cc49988ac4a81f0edc562540d83f20b247e7540ba0ea4cc2a04c1f71491501e9698582a80b123421b41fd807e07f2a01c6d30ef1208e3188822a803473406480a505814ffe2ea85132665476e35a91daa7fb191435453fb8baa0ca467a53f98e6a1fec2fa51ada35a17ea99bd3370ce94fde15585f6a7eb0abc3fe4dfd855e37f29f9c7bd09cd40de81b9060a7e3123c68253ef8a260ca497953ed807205d2460c31911820c52260c019003a1302785c11f1e154fae3f287f6a7d30ab41519154a7cf0aa42fb4a4b85560acc52553e585523d829f1c1d90b414f8604c853ca7bf1e544188696a7bb0ecc83053db89064f662898544a7af175435353d5859242129e9d075271d430606690c0a7a30a341c453cf8766122c2628437279b1e643d750c18252) (ReplayFast.packedGroup 6 0x58ee2b785f50e5615f2b1cc2492c6f1c2416d563586664f0ab19c5d12b5209b4429c5d510a51db625a876cac6301ec46f562f833e14f2b16c5d10466172ab15c423030d4ede9db80c72a86115aa4ec0bd00f94036338900ca387174ca4e4f3f853e470a773c325071109167738f3f048a3bc2773c24704863b9aa60c67b2981536e0cb94da873302cc1cc562980723cf2b13c5f108f6172a6a5d1bb1a95589602c83212c4946ee05d82572375589603b94d8ac471074b10c5cf0d81587e2a99030ac3b1e1c869561b8ba62532b0cc1e1216609cab0bc031224d382e0618e0aac2b0764aab561388f60a4c9a150d388c20fac86943f187360fc2b08c5d3057d583e255850d095d58362e88274a39706048e550ef819243bab05c4730aa614dab04c6a522b5581e04c83e0a7331a849cc56058d4e186c2e250ef852643bab01c3fb103958061f58f18abff15cc2e0859c87b3133c1ec55f3833603fa811c45f07261062705c3f71c16408a9a1c0c1014d46560bf827d0dcd407e1d1901e87430e848ca4207840e46928c3c3e1013201326a8d3430099352e6a881211a9538ce18183271e250fc61f88e3297730c9c037817696fb4f0c8c3938e91db2df44764b2b96562ee41958b6c96332cac199832d16315336a668a2314620cdc52854cda99a28bc1958a3ea9775254a5d4b2996520cdc5bd54a7863e57ca5f0cbe113b6039c5604ef98a16529a2ccc51108a10f9e23f8ef90b3200741f3445581961152afec03501e50f2601c839d079157ee23f83e6abf318a41788d0eabef001c1ea55f589b21992af9d05b032e0c4a0d9c1b306f557c61d4842b05b2189aaf7c1b30ac957b60f691a8a98b0cb41998b16a27714eca6280a69feb03740a14be996aa2e841958be297532ea45af832b17d12e3e3378673171d04a606786df0db61b8486587050e423fd489d8128abd700cc02655e9801e00741e355e7865a5682af2c1ed2459578e247854a8637017c02e805b062e0c6c34486250a05578607390849c03362470055df8a1e05ba7a3cf471d45531604f809b00be016ca62411180b2004c005805b01e604440b95017a2ce429a7b5c31d299d39762e8885a9c07174c80b4dd180be01746e84df783da09aa6becf6b0b9135266a48df682a335f472e81511c05577604e809b00060d42aedc337102547c604f809d00be01748f855d9829e06a2aebc05d00b6575258ac05d00b62c52aeac31d062d565e32285732b2d574e161826a85b3007400d82d88aeb19142ba55d1863e095c1488319032e029a9c9c3272725573e2e982b72a0a510420d9040ab9b0a7c2e34ed588f63b52ae3d5c715d1572e20e85c4ab931864341867f00ba0164a6782710005571e1dc8adc81f7032c07d55c588f212042e255c383ee2872ae0c1f7143142b601f90ad078d56fe0fc95b4ab7b183416d55bb8c5216caadcc0310406076c0ff86830cfe26144038270ab6f07e457255b58b061f8c3a893c9209d4e4ea829392aac7110c05e9562ab6707042b246cf8d9e15f2ad8cc0f01ce279a1e4c445079156be0738adcab5b039c4f54f798c663de23b7c6810d0606dc05380bb02ed1c063408677094a54e219fc70105ca1dbc19f55ab8c7219bc19b90b0ab531744a7cc5730b8d48460fc92108b1b18f42c6539b9e56395c1728f80a1f743eca574107868e041c9798cf5063a1ad4a7c43a786220e9c9cd54f9a9f24e8aad3c5730bc6171aad2c32b1fda0d8410f931eab470cacad0c6732035567e1a38384908b0d842ea8844a90b52147df4ddda26a3772acec1e50b49566e117905aab3317542fa55978bc6166a0f2c29b03c956560fc93caab2719c43c0559188261b02a7bc48129ed563e2f19332a83350642c1558d884632ea943c3b3250d562e24084790d813b960cc8ee4ab1319142f1859caa27082ca8955878a22143c2858c46ab0b29449498a4cab071a143438172ab03007400a800f06424ee2803c62d200d1c96065817d0e495396283850f0289398e01694e485f70cdc16782fa9b03174411983170626188c06e907d0b952df65be8e631b0141a62eb863520d155fe02e829929f92df60a98d8096572fe45be8337165555f60bf80b30de151f631e820b28f955ee23883e4a13f3fb4195909eaaf33c047b182191e55508e28c8ff90f7a508c34855778d6a53d43555575876a15f27a3cf4710c155ce2b080c70ac955c68238e0b80220132700cd511c02053c7054d819b0205346b54e6382a2398aab7c1f903ee282207cc0cf01f155b61928172aad7475411e5569832e0c3c173556789be0512ab2d1d51e25558e23784aaaac30a1c37343d7872a119c1eb555f8c622cd2aaec095014612aaaadc2cf05f9556602a80531acd1e0e01280668dcb1e0c37255578062080aaaac3270ba25232aa9c0c3081a12bc4c284a708de116214ac6b70ad507860f08295041d44260609108aaa311dc1d183e69eb74a4c1598f5aaa9f0a4c8a09026aa9b11b42328544aa97141c29484feaa930a7410a524f8a4e493c27e51dfa3be17fc2fe9306aa8f11e421547378b9e1cda42bc3290ff2215aaa2c42909f9437e94990df1979550e01f8f3ca2ef110c8bb5541a0f6139aa9fc7f1279a4182a9ec58b1f2554ee19083150c3243362e78d4c82d3063c02d80c72199059e0b48166aa7302fc2b5553788ce))))) (q (q (q (ReplayFast.packedGroup 6 0x5d56b8796a6aea71acc73585652d7a1582ba8c67125855d3eb16847b19395d3601b8202ae9701ccb2d57498cde19cc5dd57478ba215e411885c6ae8b0c7c119902ea397039c916493580ba24d284cc45f0166472c84c4ff5832e0c347fa49dd812e02948bd49d5812a028c25749cb939627744ea57439606147c57753dba0d64f6c7505741868e38f618e8312831706040c58e3ca84b07dca12573f81de05b2b9ecfad2a7a3caab9dc4272e6d5ce604f84270a02140c7b686210b995cde28385270a0153de35494f70d555cd60b681770a16530ab99c0c9095d5cc698882dc9b4301540288da0ae5f1ad41a38ee6a49b115c9268450a6e307e49b890b6ae5b0c9c18f89d30ce6512c4dc572b83f251b2b94c4232c4151f6338867315510246195809128f95c9e55d89a9024e2a7ab92c199028d41ee83d8f9ca6ab0acc9aa57238c66354ab90c48f0bf537de0308df6ae3f104cb8ec5e30d81554e8129552ae373bf47af82191e4d5c661788122ae2f11ec215571580b209aab89c29f06ad5c4610f95a8ae1f179c3605541824e12dcaa0955aae1b2a244de80e716215bfe4e480e716a9272e4e589ddadfe277419b89bea9c3068ca704e6d9cda37c2b85c333065a2a22a63d4c715615c2654f87f515155c1e0d2867306564072b82c32d0cde207c40990e30c06532ab81c67324815c06195955aadff0cb419589c89f073dec7ac85f31f055bf607391f2adf7124c400474b834a039c3a5528fa51e1c4ab7cc5c30c4d5bde14382831e215bd69279572ade70534a5c5201a4020b7a06dc0db2be5134625d851f09a15bc619b8694addf0cdc3f956ed8c6618b45af56eba5b618fc5b74c8999063222aecc17b2bb15aa62b996a8ad7b031cb5e43d988d60f629a0c6372681360618f8d80a49f141c92752a3864a4a8a811c42f2045593e06496b4a2eb1ae48ba55b38d7656cab0dc4a52c9d584e286961aac031184b004d5181823542ac4c05f2c250cf6064833ca28f01648a353bb8ae65622380c4d70e0145de2379176a4d71a349354017802e4eea4bfc50d12fd4a6635b9298acff1accb3f555980a255620a4c1950291536619094d8a537190c94d53bb80164eeaa21c50d288506b628581aca78314249e0533f8a664cfa994c50b265125fe35d897ea21b20748868456ac8313e4b2050a180764282aecc0ab2bb103e60c180f8add30c3c04a809729864b940698bb886ef065c8cf436b86d60ddc34556e7881a101c7a856e585360852b67c56f2d9d42fe33990be9bbb0ee46ee5671896e20849bf87c52ce21392b71c54509ca5b8624184130b314abe9578650adbf18bc32645db854e176c2fb56dd8542120c2fd56db8ade5b663b692d32ca93f4628d8fd0adaf1d5c1744f478a363d1ab6ac2b326f94f5e3ca84930f9e47f49eb854489ef189430e939709ee384ab69c5d723f959f635a967caa2718f4a8953058ba60c4498293aaabb7146caed56d18a323f42b67d6bb20c15b362d385569e8f06947a356cb8bae4af47bf50dd8d76143c19290dd208505be286816ead93049ca2b56c7869a0c5ab62d1af0c9541e62879078ad8712dc6f884e7284f038ca1355b38a1e56ca8bac64322e95b062e98f8cad7f15bc2c656bd88ea3cfab5dd2d30af94e062d39380ad7314a49995573aae612ac2b056b7959e2acc1de8a8c909315fc4249698ad6b11d425756b3830205fc4164be397c6039c4ee56b18a665ac428084fd032e187435756afad5e5ac6342867b2c095abe28084fd05ce187431093970d5e462c2e656adad56029c2999576ad5714c42f492d4a003018c8008252a4c70aac93156a98bc61b042e685d119815a9e2e585c52d4b0a642f856a38bae58ea875c05521d55a8601e83c6ad3f08ec0f5569d868e5a6e2f18cf4ad330b2c16f533ba67632f2b4bc1f9267649eab4ac65d0d155a4e2b7965491a70534469567dacfa1aaab48c3472cfa4e5aacfc48f22dd20060d28800a89707e4b4548058d6a0c74acf46e58ce60b3c40243bd8cde512a013c027077a1b94033568b900619d43ef87512d155a3e0fd968d8fb61d24b45d5bd0afd37ee2b685ff1bf6171ab44d62b2d0f1884a8f5685865a1a5291ec4050785102620484a6a2c30a7c0cf86a5247a4584352819f053e120429f813906b55a0e0be81a8a2c305ccab69160a47b142c287923ca8db0b2ca3656818b2a5522b3fc6450a5a17b4353567d8d6a0e1c1c294f70d5159ee07e83e0acf32b141dc8ac6acef02e404156758846468483592350c463ae601c8eb8ac2f1aec4b0425584aa585ab39c6450d553abe75786aaace310bc41451a788d2469a8e7c0a3239d00d60b9803502e159be01d803702e959b63c0966b8c0a15f2b34c5d125e9599e0698144964b2c4c5925495a92a2dbab32cc83191d598e2958ef8a343173c8d0561b8c26586ab30c01d047a0a6492b565f8af258aa8d1c0270156053c8d1812aacbb0c3c6e152638bae498c93b565b8ba208cc18f8272acb3123c2fa5657942e49dc57c5655877215f2b29c67b08b559461938170ac9f07141c0564d855e0d94a0185f6ac9717f492056499506123c53551bf80be11e48df4245848a36e46c882411b55591e33c86870709591624f9038990331c428d8c80ac871a241c3564183325052821c6bb064a410ab1fc325063a050ab1ec5730b51) (ReplayFast.packedGroup 6 0x5a4440293a30c3e470411c9740896314242e78960823f0bb418e83472bae28cc29885330d6a047c1c4950519a63b2c25887511672296c9988acc99a718243028ad114be33369c3938e823f1ad40e1811f014e34e42f785b0896328cc29985310a260bb41a395d7063a1ad42fe864b09623b2c40a881703461d4436987d307120a84a828a330a260bb41a386b50bee13a42ea86a90c364684a084cb5868e2e3eaeb8b7185de041a519c2ed068e4bcc3388a3309062dc44799283181a30944f286d501ce2b2a5b8c2ed068e1ad497986ad2ce646f4989918f063a4a4410b84dd1a6a345c6768d25196a133c1728b3494670bb41a386b50d5a17545b88a33272e18741a392f324fa13f428484dd094e34ba519d2f30bfa19c45194b7185da0d1c35a86ad0baa4bcc2fe867111e628ce9fc8c2491e74e5c30e85072a2d0bb617688f3171e19cc8518b710d6a19c45c38a33171214a466785b091e719cc8518b71171e28cc6638b8885db2e3c33990a316e228cc5c48ccd11e6068c3388673170e2e3c5198b8929e6120c2fe864b102a1b4cacc85fd171e19cc8518b710d6a19c45c38a33171214a447981a30c9620343a98d41199e2e2c58694f30c121ab46a28b852af60ca4694858b099e0bb2667c5e312a928ce33990a316e219c45c38609199e14245c28aa119a659a439b8a33064a27345c1915d81ce429c3d9875103ea0b7a669c673171e428c5b886b5199e173c3388b870bfa2e34669834b2cbe144c35186a520ce468424186152ce9334e3398b8f21462dc435a8671170e2a8466986a90c364682669c8f303462e3c33990a316e21ad430485d50bc62e2c4a8880f102a1d2436985f705420e24191938f1465333e3398cd291e72e3c33990a316e21ad43388b8722ba2e3447992f3069658c45c4965f094e5db466783711a09597e28484230b9e3a842809015097e050a667c673094e5db466756318ce6428c5b88b8f22ba33365c68cc78c825132479c6710ce62e1c5c790a316e245745c686412d561ad447985290a662e2466397332c6233d4a7b85eb199e029cbb680bb199958c633994f506ea02ec667976d199b108c2e79234998f19cc3388b87171e14a45c48ccd198e173c669d631170533363398671170e2e3c29990a316e245745c686412d5623cc2f586a5014e070c3398b8f21462dc435a838919920c8c1558a32998f19c43398b87171e14a48518b7122ba2e3432096ab11e633d4a7a81c31992334c2f98ccf094e108c36086710ce62e1c5c790a316e245745c686412d562e2c1f28ccd0b16331c10b965f297945763398aa10bfa18148ae50a38ce6428c55057af8a521acc2b256318ce615045c0976d094e0f0c992c3b91a35428e3398b83264a2e3430496310e920b6c16e80e7139a07d43388673170e142c5c786b10c52428c1e58a32ac6319ccb188b89171e4c945c68671170e23cc3ba87cf2f5e144c298853329e215144e697b119ea0ca41b086732c622e245c79325171a1ac4314976d055e380c51957b1890617ac053976d0846173c03891feaf5f19ccb188b89171e4c945c686b10c5219c45c392f306520d8c1b081a5055e27348518a332d73142c1e556318ce64c94b5c8b8ca64b19cc5c186730ce22e1c30385fd264a193c4e6880f0f5613141d683b9286e2e04b188a32ad7319c43398b870a0e2e3c29488f30c825ae426c9752a1470c841938a328a97428c2a557ad826a5cfa7d8cca51f6208bcbb157ab8ae6178c2e3867912a944e60bf96c5235a0a2c23280b32271403e338900eaf530c3c0a357a78ba25d14119962d0b92188ca5390eea503031494057a58ae617442e68cc125fd1b562fe86070da95e8e7c88f270b163ea286bc6bb064a435abd0c5130baa4b52272c42f09c95e7e0739334af3b07e4879525184164942bcdc67303f2484abccc5192d855e5e2e885c6af2b08ccbb397938c4658b2bc8c1f905bd5e3e1db856f2d764a72095c0cf02550f5623083d4af1b137c215412b89be04aaa69c32b29a63fb2b91c2c92e455e2e1649412af0f0c9cbc357898cea18142c0578780f6174c13a53fd8d664ff2bc2d4310afd5e06bc08ef6af07190c33457818b163c0abbfc3ad2efb120c835577b8ae6178c9675779a34218847505481837a5202bbbc23b06314fb601e93ecaeeb17441199095062e1864311819f0d16402464e43118c4e0c44ab55691863a0d1c7db9690aee753d4b3e57718b8a172c14c956aaedf104c7f5576d8926123c5c053fba7f60d82bb5cee90cc63bb2ba1d31105ba182430792c0a7d74fac2fb55c1a4921444343845a9a9307e4ae0415182a235226d7c55f21da14343764d63824e32620a8c15102a605346b14af595ea5d0c57b40ad815a370405a8dae815b02b40578f5ca30f37140a98ec6841f461c007820eac0f1a3c7d9420f841e02941f04fcd86a24b541ad43f387360fccb034fc39f863f341f58fda9ae3014402b8d70aed313d423c83a8a133150c84c5767863e0c4ab76c6312dd95d7ebaf8536aecb1acc2f75763897e12f400f57619f5217cc7af56458ba65912bafc53f0d661aa27e4c1910395117e230846508be3f22baec3d3014a5cca841c9ff0ff220bc26d89e92106144c99985d5092617d2841c9ff105e136c4f487cf21055d6e24785f90baa4cccbacc51309d15d5e2b581930ac1)) (q (ReplayFast.packedGroup 6 0x125418785030a7a532430e84812ce912562e784232c5617242b9870686f30c0c176866f0ce203446138ccb060b3a84ac68621197d0c0e181811f01a219bc3388c270d6e18a417684d9060a12542588e9c860b03443378c1518120f0c1dc8d1e860719bc33880d1184e141c08f86b705da0de418283032e765a2426c957286f303443378c1505da19c461386b713d627b4283862925be1e0c2e88c09078629841dc8063194659dc9368566823f03443378c33023e30b456983790a263054337867101a2309c17685fd128e038c07389ed2a1a3bba1bcc66f01a2305433780d115a6047c6198671184e0bb44a380e301ce27b44f58eef06f21af22a5c4810a79047e068866f18662b4c60a866f0ce2034461382ed128e038c07389ed03763bba07ac3211d2503463a580f50a52144c08f82ed1a0a152c6c080d1177e2b1c4f08c0f14aa53c40fd91dd0f9d0346068854b19ea178c2ea874b05da34146c080f50a6614c429486410d62334c08f85b0925f1fe49f345b18c12181c2d88c97125e27a22d8cab3159a26ac50781a51465152e682874b01ea14a428980d10d6218a417683290d4a33c424a854b19620f0c2538d0d0b62340c4ef45b18c0e039c2d84d0d93ce2ce47f395b126225462682c0f50e9614a417680d10d6218a48668ccb94be332a681c48f2649332e25383c3159a59e49da8d1a8a972b344d593b5034a152a65fc509084658acab48500996327846078bfd034a123c2a5474b81a24bcc678832905da03d435889eb2b1e32c465f8c1118522cec4f4874b159d32fe0688cf12666175465f82eb166532fe65880d125e60bb41a793330bd203d435889eb0c82334c3048607125e325c06892f319e20ca499985d50d6218a407a82ed15922b34b6d81a5158a593428496c1141d24be1768609109e278c4d5892f014e3f3cb6d899b03da5d2c4ef4cb181a203d426c8cb0992f039c901492f8c1226ac4978fce8fdf511c60940d1992e137407a866f197e161432285730bc6468469e83c3094e347c697846501a21aa468b867905161b042f0881d0fde58746924cbf8b5234e265dd7632a8a007a658c5070d6614a4084861d1d425bd2656c5070a52188430d84fd0b7a249264bc11f01ea1acc2948ccf05e216a468849eb99764ca42dd8ca4925f07ec4d5443b844e189a084c52910de5d4c49240d1823e0bc467882ed069e0ca407a85fd1a120344765864f0efa1d4440783630f56068c084843b1a1a137428394f3262a03fc658892f099e340c40e9047097a13f2497cb351592278ca8c8c0a887733c41948ecb0efa0d8464b80f505da1a7435285291a2617cc6828495094d042617686090c0e3bbc07182dd098e2b1a068cd0919e203d4176892f1a5210ec0688ca5197613742e0892481a3343460e82ed069e03d44f580d11962133c681881d2d5e178c8de40d181a2463c0848cad197e05346654d29992e03d4176869d0d4a14a424a8c2b180e129c9f84cf9ab5a304a678c11f1566297e304860503f2504a21dc2ed069e0d3419480f50c3a186c6ed86a10d463a844f58c9d2d5e301c52f8413084e0abc03180a706c21dd43c79377087630ac24181c529e52f0e2f1952c92530af467c49258a52464a3c1c509210116c6263908f29e1125628484230b9e1724181868a849f4274a7840f5925219c408f8bc30c1217f412786290d624ccc67a8329166e125407a8d45207e0d846118e190eee34a43ab858b05d103d6338811f178624a412786290d624ccc07a84958ce20bb415082af14b217441198c9d1f1a5d142e48577088e551a07ac24f0ce203d4610811f178624a467a832906c21de436985fb28f212542b985ac892b093c07a892926660bb42e78cf5069e17149d98536849f24a433880f51842047c5e18927124a0bb42fe8c250b62192c407881510321cf4369877d19e258f464e8a59055e3fbc88e8361091e51e4244849502fe069414585cf224a171c36e821f1fd21e0c1274cf18bfa192c40c877d0ce2047c5e18927124a19cc337903f18460acc1b083671a0244e4105927519e140fe4948671023e2f0c176952d14b20abc15e8d0081eb19c407a8641184a40fc2ea85b0a07f19c417680f50c36327452c8641184a35060fb91de81eb1acc1768cd301ea34d629681d099a70d342f586a894674474a0193e681eb03d4494c6710bc6308c2ea8671023e2f0c59b82eb8c0a0acc9f5858c81eb19c45198c2512524ccc67a852f014e02a43388b370652305c08f8bc3056619c408f8bc3124e249430485fd0cde0d843bb87790eae1b4c17582e90bee17ec07a828908ca1bc43b8820b0bc128ce3598671023e2f0c49482ed0bfa192c40c877d0b62175435386a9033e0ca4053836105420abc52c85d104665d1464e85c900e615dcaa345b18bfa19c408f8bc305665b1208fc2ed0bfa19c435a831d068e575c519811f0a5214bc2968cd3184a16c435485d50bd6029cb6281c9251516c6519811f0a52334c33882ed0c3e1914ba08b371846085c2d8820b19e1047e338811f19a630946108a330a260bb42fe8d350c3e186c34f8e132c82171483385cf28f134d6338811f19a6309451982ed068e0c7435a85fd0d52175424096c5054240fc1c44cd38ce20bb41a3969d19ea308caa48b37041616b4678411f94660bb42988cd305de047a669c3472bae) (q (ReplayFast.packedGroup 6 0x21ac3ca84132e3a420a4e0c9471381273632080d1170e12dc55085cf289a2e145c48515103e208484d937f0f7a1f4c07383ad2dc627324f2c21f0b8d213e452874b0d6218a40e880d11c0628cc4f286b10c52380c2e9832302de190425b82ef128e03444d5884f13ce278cb3e85150652207c3c0900f1382438ca148413224215b410f8186928f03444a396c91672145459a4a338c521ac470180d1139a2a84af082c91619229624a874b03a2227c4528a3301a229045598a5383f65a2a519c0d10cea1d4451990b7141d28ce0689416914b18a435880d11c0622944f2cacb2dfa27924a3c127103e5b248718946914b1ac421689ed024e12dc0688803103e5b2436987bd21c6144c398933325e6175419491fd0bee545417f82791566229484c901c93db18a4701898d81a2512c4d5498186564c824a3d3ef2ab5227e068944b15411d2e29e8ad10aeb0344a25453d81a23814aaf857487af304caca8ac685db174c03d8272850b0b2c56241e581c6426a0e8c931092a07440f282ed0c8218a4ac785731b8606648cc862683cb1d2c44f82ed128d07460f286170c3a188431282850d6207441eb958f0bc65c74b5497a501fa11f494d43d7926203441eb81e509660ee429e8c23242e47d2142c2850e9716cc1d546d5a69a4b1a1d5d59727764084b54428581a21d2c142894683a318741d4976903a10a160f284b3077203448f141e5850a1a141d586d50ae65c7481081e48dab1b54498c0d10f13512c56246d585da125606883d7a8962b1a176c3b905da308c8fa87e10f62418460b43ab850a1a0433d8685075619142b985e32e3a1aa4810959c875703443a58285128e16a41e180d107723a6c1eb83b9092a049c4f683aa87af4b0c61143ab93d2143c2538c29091e3f02142c28507ae19049d983aa83cb18a432085e325fe079467a469b838255b21d5c42b075618a4af843d7850a40841eb8c070aea18bc34d8c0487af0a1481083d70d3716ccacb43d781a21b54068893105db0ee49bf428585da0be414286b107ae1e24529869b18091e2617c86b107ae034436a82f90a7a2954608869b81a216269ab88028a7b0ee4068934e882b0bbc2d68ee287c717a499943d78c5203442e885cb0d1615b419383d718022e045fe8c05158a2ffc25b82cb0c7621aa1ebc3e3181a305ca2284b507ad0f8e06883e3170630445638c0b103e0b2c25d92a087c712dc1dc83d781a227b456789e901ce4b02142c2ed05f203443a582f90786034414286d485f315cc2f185cc850b03442d489310d1a034425b83b91e9e14f474d8fbd082a125417b82f91f5e1a942e68fc70ada15dc14286cf07c63eec2c4878907ad12561dc8b8b2d9e2e12176c21f05da260424a86290d62190467a92f323aa17ac2dc85bf0a2608f43458627064e0b1c34d8c0117022b146b189de8d37034436a898d0d3612dc1dc89ed01a25b245c549ed81a24b0a4c6c0d113c627844f4881f096a263224ac2ed1302034424a874b980e5b7c602449585da12543a589818c8a178c9ce971c8e9703443a5893198265b7c608474b87721d2a3c4c7890bc11d2e06892c3209e29740fd8ace892b087c498874b12621744b8e80d10daa1744b8e821f092924c62e8971d1262227e603889f180924c62e8971d01a21b542e8971d130216a41e1893093030344b9683272dbe27a2498c5d12e3a034449889479826227c60849318ba20ee4690853d0d161a642e2856d209a595244fc62f0aeb034432642ed843e0ca417685750c52190444f95648e9730045c08d6315891a6e5c18d63158d15d617682970652087c068869b126208f40f38575128e1d2a2bac5750cfe5c724a3c297047a15e40f383c301a216a44a385c50cfe55ac31586a30a7a0ee45998b831822302c167856f2615251e3529399198a34ac2718d3e92630ca444fc69b01a21744b8e84950e973034611870787724b0a24ac4950e0e358c5c1470781a212dc07393488d3703446008b81024e2602176c29705da19fc2e8956b0c8a40a435180d10d36294c562936d16611a6e068869b0dab3034611944525851a6e1e180d1092a14f41dc8a5526da2cca29ecfc51f7a138c74d4495958e2b3cb3c96cf15910bb614b83c305da08f4a9a81e70d4a178c9cc862909290bb6194821f01a208c417686290d621a2c71989cd13563f4c89042ed87860bb430a85c50d4a178c24ac5a91a56331469f8d2109c6511460642ed84620ca410f82ed0d361b040688495103e438c8908b872a362e3224ac0d115a25b7c56742ed81a21a2c719972d246e278a08fc31f2ee9034633780d1182a12546168ccb0a7a0bb408f8671184e108c2d88d8114c227b4304860515a6039c0fd889f05bd16c6190952b28d514f633780d10b9e19c461384230a1224c417693151d425634280862113da04fc0c391a12c5a08ec11c830914c214f465d873717960694157833d20d600e491a433da9fa0cf466444958cde03443388c270a0e30541768609092a173c29e86290d6e585cb608d4d179629844f68ad3055e039c0fd82df0e9a4c4437c83ad04a6018446f453d8cde19c40688c2705da30cc8ef86d515a6038c07381fb13da42e4530449581a219bc60f8c1518121814b6c43799eea448a181c495061e547a08fc379033e0c0c08f86290cde03443388c2705da332c28484230b9e) (ReplayFast.packedGroup 6 0x65cb894d2ba64609c2694c0990146072a692c0e72135347e665924c9a3708cc43e4d178a0e1a2a689c00d010134360d783250a1604cc682c035010255b2681d5350b9133e6091802f25d533c61928e48999702549f04cc9a20220c2663c4fd0d02189a658c26d2e9a09c2651c4511d72115a64bc6850ad530ce7698252985b067c0534c2b838a3cfa59ac4d70d662ce47fe8b34961b1acc5864c278a4e109c27e4c1f89024e4a60ec66f2161306e90084c698330c7c9b24c05891e301260bc261277105a62888168982b08cc18b4c13a03a53844094c0b8a1a15aa604c4290b89301e193807b0a2205ca5ffc8310ebe1fd25e4c51910252f060938b8c977f0acca2e4bbd8d7607047734b8f8d76488a5c6c81f21c61fd25c5c57323352e1e0e0920b21ba56ca5c2c50f037605c40a48122970717942f380a685fb0bf43604b818e5a49da59cc52f2bdd2cd6a9c80a696630a848d44b0daea61a9a52ec56d0af9296e098950486770cec1c343758d6a0dd4a7b4a578ade5a5a520ca4114ae10c42178dbc94af3e1421a8dbe948337047ca84331f0d27b6aee94f493d71aa4149838893c7530c3ad852f1cd527863ad956c93af14b4297834928fd2736b6e8f50931b07eca3649718c825d4c99942ed864e0bb2479d16504d91d1e16c967a87af25c47b980a7017a15a20f2c197275d042608481e5068e2e3c1eb810903ca1d1c4798347063a1ad486681b9226618641c48e3d237616cc92481191a6d213e27b95168e8f213c3a3492d8c3e5d02427c10903ca213c479c53d167a2b4467c82c91259213e1a381c120865cbc42788f3022a538a479c6b5237602ecba082bf0c3e334a427c1c12e5e0d1c821850f2bae0c7435a82b7092a046478594e3026246eca82852d25211256ad984950a5e45423dbc52911e5125628787b6850b02ec04141e5892a03440f2828503ca1d2c3588629021203448668bbd07724a3455941e583ca213c4c689cd034a0344b6a49cd81a2512c566499b834a44724b3c1a51fc9213e3a584d91b0a16b43f883292d351fc6068909283cb1d2c31481090d62259c86680d1109e20843c087b10fa641d4a0880d107724b0c0f2958f0a261fc2427c74b0c5204243588967219a03442e880f50f120ee4427937f1841259e4b3874a930314a44f549678a1e03443ca87f9082a120c4b349318f0241d49978df903da038cbc38f450542514a48ec22719391d1e26e853d094e0f0c60387ef0e8e30aa452c1fb2395227e2948ea08f6f1acca30450581ce54c217ec81d0b490796602876d18350426084849483a3120c7f7410983a227340f2810905fa141428489470c8203443c087d50f5a5aac3db889f075a418483b8ac8913f173c2118509274241aa3dbc99b141e4a7c52b4505939a079452a810885fb21bc452428590421ec44eb8ab301ce429c5e0410985fa227c068810913ae19d43a894ff15650426084889f139a0a140f2889f139a034408486750ea20bf428287b713c653fc56447b781a21ac441087b1214e1edc07389ec8f6f03444d589811519141656694ff13cd0bf64e686b103ca227c17e86291c062904068921515650bf608489cd113e079435886291c060a1617e851301a21e543e787f9050a0ca467a85d527ea17dc52d835f0a8d0bf69798329050b0accad04109939a07440f286410a12136408441e5892a141417e89cd03a20344142853105de1edc5ff84b503ca277c84d80e71589079648e86410d620344285832503725dcc1c680bb03ca05da3dbd34d0f9e1edc1dc85130c8218a442787f118321ebc3ef965523ea15b48eb8c290bc60f3467a92ff2b3a5da4b544285939a141444f80d112622ffc1428b31096a18fc435958f180924c6498884f183124c61dc876d0f5e1f7c8fa884f2b1e30a2282c2fd198e2732173c2e70a010bf64e681d101a20bf429487950f9e1fe428281d105fa14a428980d10f021eb43ca87cf12621fc63b684e918310bf64e681d101a227843ca87cf0ff20bf4282cbfd177e297460742fd83a227344f080d1266617543ca87f905fa2ef4b2c8bc485fb074444f89cd13c22c345ff80d110061e6440f90e30f021eb497983290772478c26584b30c1e0bf4092850509fe104c285901d0fe205344f34b0d81a21e043d6876d12612976159975a93c31ac426c89e0939b227c0e880d1139a14f46098a5d161a144c2948c2b183a12d43ca91e30f9e0eb4599d77d0a892c3659e82cf0d6a304c0688c1d096a18fc4358ccf185d29862e9905882d301ec7a28f51097205a40ba4a5d9792034440f90e3167a2966b808fed1467049410f968893c3141c29489e0939b27341eb49e1821255cc30e924e939b27340688c070f021eb43b68c1c939b034470287810f5a2cc43b68b3493831914b3f9576928f174c97a48a58a121904294926125e625fc1a5957728824eccb9b928305cd213e1dc91350f9e1fe427493ff2cb11d1e2478fbe8d9b07e42b782c90d9a1d1a20ac4d903760a520e8c1d101a21d2c32088a5082a30345c1944d1816303c25d85152d9229544f04415914a1d2c0e880d1109e273420a8acb242a296220ac641289a295425b82ef0006270420a82cf0d0e28cc25b894694ab0c942888736882b1904a26967d065212dc4e082cf0b9e28ccaa085132b1e1052519c0d113c6279c28a863f201e)))) (q (q (ReplayFast.packedGroup 6 0x53de0cc80a69eb33bcc78e82191eb11cd62fe8734a49b108c8d096a70be211d492654e18ce22b8a604cb83181108d611a8c16a59f1aec68b46af9876018c53b43df812602741618d468757017402c8093013a574a11bc6210bc60eaca7085b319821abc1ef92cf046e19e48109534a9d30f0c2d78fc302115386bd5976905f15316b3b926d0ad5525e23a84730d59520601b88de85fb15cc17e546d856651b2a3fc41d014d51e6aa895fb0b9149be11c80a69c5b17ac2f480a684bf00dc12f43df8c8a178c66786a907be38b28c4c52d0c361a8c5de91bb231200449374a3b94425afc51d45ef8d6a0d242f7546d8556293aa30c21905d1501e32285d10bc6501cb8e54538d6a19142e885e32e3a333c3548479069614daa03d40720b10f7e2f1857307be11e4b5492ce990f0f74643480185662002a23c2b706fa51167fe856a8d33108c284951f0a02188434c91a0a87f18842e2543d8656424aa15d42b16ba18ec5b5542b8c7a18fc63d54298d6a068c1b8943d0a8d504e3388673146d5046325864d101e19c430286730fb62e64b2a8b92a80f13bc96a41438696050a626cc65077231329fac6b30bc656a466793fd045a4fd2a01c097095d4ffea20904089431284b505383a8561e023f7d3830fdd358e26b8d62a7f319c43398b78a7eb14bc1a853f18a161874a74861b2bbe14a4a458cbb0b7607aa9f7d5470d4d1abe11e8f13014202942f5975f0d5d44e62dc9138a7d717043544ef98b8e17242bb842a8a6714cc77c53e3884a4f862f485c4a7775ac4b574b77844e2ddc00f4c09a5fe01741138c09003d4ee624096a6a76f2e646ee8b92a27355943544cbf8a5232b444f8cbf22714ebe2e7816e96d34f1c2fe91b096532da4a628b28a75b0494b4453a38f2a19d43ba87672b4946060319180a743598c05342c181920b029cec31306b24c3e189819706314c0635e8f7302e516d62bc85b4a5f3332c17342c19eea0b02587cb0f066e0ccc5b94b0f961e0cb45904d1f8312347a964c6890d0e116c22c89d50186433a8f1cd292591414698084588b6b089c2da805d25fd32261df85cf0842127c2cc4c818272142c25e84290a052fd605292f89243200c98791e30fbe24825d4c57716ef59849a74b69976a2fd41958b688be3025c04c85f08b6b089c2df85b5013a4142589cb1317512c9631c86932dae20ca589cb25066e2c4c5bb482b8cde20aa630cc8119112d96337867118c10f6e337867116c90e8e1d183db2d4d2fa65f49497065a0ccc58853878b9e061c98585c4a7070ed41db8c3aa6ef16542e353658ce219cc5d65357a5b6204a828c57725fe41442f8534f8842061a643c3df0ae649ba640cc81190e145463e4c8999023232641cc832cca322428a8c7ea6930ed41db8a62a6530ed41db8c369ef7394c7bd82e51e494c962b58565019211cc255532380c6094a990c01b078d4c6e1db9036a62b1ae4bc153139f463e2c21a8dc4a623589c2e3530b853208f2982d2ff204e589c2bb9050a5ff171c2e4805f044d3f8e87f90c30711165e2cb967a9fb711cc2b24f4f8c4218747a744ad9fc63ddc2f98fda818f031c25652eb8a36437296bc67321354b061db940725394afe40187df076e15f430591e29cbf4afcbd08e5ea5634c6c8fa52a19ee600d294fc10915a54a36a6a96f321e94a2e58886d5161d493eb76864aa4470cdc94952158c96484e40788110fb659b2900c5072f5d475e0f691dc8d93123cb2c95e309d217ecaa6827f03021b228eac05d00b209ca6aac2c91aa9223e359888ea39707b4ad251c18656425a7bcc32b2e0205347bc51958a524b5a85ec4f9033242f28c9c21f05f5291e1558a46a2cb5e1c94082eca29b082c55f51398c3a39aa89acf511e7a470a7d8c1f903ee28324e6c9cd2f0d10fe246843e9a7334e45814f85a86e289a09dc5d50a524e0a009c01302750c6e18d8f8496731acc59c49ed868e27b241ec83d1f61440e1919480a20318c4b7544d18c6e134286ec6352d9541e635d9078a173065cbd444158a1e10526b8c0531ae10e9e18783a6a14701c49db4307860e4c1284ec6b72be9061602c95d08253061409448258766209284cc0b123290e660c08398a11f19cc90950839f6e4ee283bcf7302e117b62f69772a0df0ccc7c0504da882159a422c8190efa205436982af108a4f9a823c34f069a46ca821d6ed0c9940fe0e0850f29c6034cab65029864205da686c0951a193fce33c867d04d90b160cf914c84bf097c1624fe78976147cb644fc789ae3f1635d910293831aec0e39442894b127425294f5138214bcbb28ffc9f8311cc23a8fcc9f7f065c8044fbd826a007a595c13f165614043128ee4965704fc281413b863e006c00693b9275a08ac09d80a696332c645954eb98c5e3ae2640cc810a324ac27ddd7272e113ebe5eb832b172d3e1619093ab287d3d3e9f18ff2982f0c7460b4f0b8592039c765c3b92e613ae6318863316b534ae695826c9d5f0b24af04e9b817209c2726d50f1061223e4f181330a523aba386c31d111d04f6bb1813d0e19044e0898119070d3926318862f15e138e6afd8e4d0d4d38ce01b803b02ed36f60db8176875f01ec1d74d63966a14b45864d458a1e1aec8374c978cf2325a69ec3871c7215921b9c097014a12b21b4c36906e501a603485669a732aac1968abc9a5f) (ReplayFast.packedGroup 6 0x2ac2a08d437145d501eb818a88a7eb1e548ee947d03f6504a872d0e524254fc611580a6a7c71754b1053bb8baa54b29d4c4232c5a5e543108302a69f08cc72c974f232209829a4d0f9101e1d7c90c82fb264b175410f919aa5ab08cca9685e727394a8e1db9244a467006c0a2521b83da4f2a90ac13b241b07b48ef51dba80e514a8ddc413043e172a8cac80f10321d243af877d25191dde41c92dc8e6b1dd43bb87350f2942a672c90a9235126de19482a10da1266e4db8a1b13362bfa8c4c5d72d7d04ee8c4813b004a46ec319864b101e20643a4877d1cca55348ed965b235202ec150914f232a0d828edcd41142146eeaca8a8ea31304ec0128b210c66486c55a413b8bfe0ee49449595004a19241788a910c66381432586711a222bac2d59189027646e65e193f4a347087ca4c5195865230628c4c0250c66192c40c877d156e545c57289af034a0d9c15091a9223a5742899c5e32329418e87982c928ba2da610c90628bff48542ff85fd23ed04ee40a86d3156e2bac5098ae30d662da409d93e6a147549c56b50778cde1e027e8c51310553eb6298842727753b9e1db90e89b7b0b2433790849aa748342fe86091aa5351e2bc969e827b003409e4169864e05a2686c57727c532ee2bb934e982719bc60940698d7601a24aac673178124b6338945691371f8cbc443a78c6e576a184c309074d17b632285ec90ef143c83b47eda75236f2377c511214504f604d813c892b482c24a46c98ce64b0a182d32519750c0e1818304884b18dc7e8430781325ce2144d6e9217108de02d8306830b05ec8d1416b81760612070d34912d10096ab482370d920d1c070802505720d2c1e88e2c81c31b24ab480252b5a08dc6a3834701c205ac1a58e2c81c30d2443b4025aad208dc36480e10d6a00941a589550ba23974ac59504804b55a435a95ad046e1b241a3889b01c246e41b783490696052c32485ab2dca0f447808f2b1d8e541422e8fad051208fc34685d1084a11e48a8847d0b923e8ca9e8257016617846e287ed004a48ca212c45d1f5a0a24021868d1f5658140c0902108de54f47d1872f0bc202cc37740e18d9255a4ad680e1046d05ae19281bd254601bc342958302ee034ca6140e1864a351c35a85d1254609d4a7a807502d611e42e286210c461854113905902ce03820b5c0750ba25d1c1928d470d6a4b54b02861d0c3e184c212905902ce007c070c16502d60e3408580e0913755a43648349046e56b443bc50b0ba24a8c82c91fb0c265ab2364c2372ad256b435a8ee7056e0ae4ace86c90bc60f447168eb9282214cc30e96ac8d93174435a8ee7056e0ae419295b10d521ab430d85c50b8e59048df825702da04541c34237846e55a42f186c92b2a3924af846c9aad256b411b86490bc617ac36485ab2a420dbc7fd46c98bd617a468686b51dce479c9a146a3864a1ad477386a9227a451430995df23b508de32495692b5a1b2449691890d4644cc1a3834906961ad429b91451f8211e423e8877046e226a43bc6b503720c941c683470b56398c08a81212e6a53a443b8410a31355a436486b5199e4b5431591889ff75b942d58ffb2af1462632485ab2be244e60fc8f0102423c3a899c3470696398c4f0492d864a1ad477386a90d5a44f48a286130a6e24b44f091892bbd226eb8e82f90cfe44e2364d5692b5a4fc4899834702960d74aca93b10c96203c40a88170da61f4c6c1889d11362aac3648aa2a26755a4ad693f10d6a3b9c35a86a90c361ab40dc9133022a142c1928cf102e246ecb2085cca7e3142c68683250d6a482c2948925199e1ab4863861d0c3e184cb728349184e4fc407883d6ab5b5654ad693b10c96545e4079517101e1b54aa655b187a256c2ad6c805064656b4ab455b186461ad4356852d0a5e5414ad855ad8d6a50a61a393fd846636049484805aad24ff4aca95ad1a820d1c18e86b51412286450886331fe2123c40a8817235a1b4c3e982a12cb220141c485d52851574650886d514254ff6aca93fd2b5b3504504920f14154ff6ab495d1068e4ff475c82a12b5a1754b6255f1a3be19340fb8671142d574e1559000aba30d1c18e86b52b63071c1c453fd8bc64ff2ad6c347063a1ad435686a90c3e38f47098239038e14740608388aad35654ab455a18cde1932acec5d12352596c951805900ea296c130974f0c46089c09a9094a743482c2878c2727415666b16974f085555ce3198b54aad34a2456f86d515d5296e11997952baa306423d8a5aaabf17441198c9d294e2e0c988554d9b062a8aaa3c5b31a1d48a60739228aa8b0aacb9055418556094aa90c1b92a4255e4731811519e144fe747913e9dcf06e4773552183c2084caa496e5001e0064773867925fd2a069448a810f29501614f838885b30b64679532580b6017c2805269864a3a4a917d15b24d13f6e1d992ae9a273f6c2b54889911250142ea9520950319c45404be397c62b0a682cd1313c12cd60e0850f064a34124f0c1c10a1e40fc4f0493995622ab49178a9e925b07046a293252e5e451490581c10a1e5cbc59a8939051a24b2992c1c10a1e1aec19283472e5e4c9408994e3237602ecba082bf0c3e24e26aac6331aa954d69d8864caa57039c90655179b062a92a87cad3091a2b7a4e7c673139d543621191a10a1258b4b53848101460b9aa7ec68904e9)) (q (ReplayFast.packedGroup 6 0x28d2181c2a7127214440e08303113e01ecb09956d133a066445b8d4113c1227e153920b0d76144419285cf21024054309889f133a14b429786a3012e01c425187cb29c64ffc01e842113820f1a351c9ed1c5a1a8a4ced20b250625fc24d957686070a9c49c876f060522de0e0851100f655b40cc85d32416573c27c887d177a0a5c9ff476f8a2201ec2e986bb20260704ab6903f1e8a40649058d410ede06641ad875b2b9e2ef23b7c6bb064a3a84ad994c302250c0e18182a71272192435d83250a2242040ff89c10b6607e46704303a462192c40a86d3101e1efc3d582a703821aec49c8511064a19242e79081116e4054289876f133a0ca4181499d8c320c947728bbd2a4a451429f476f8d76173c80983250a224204905835b177a270489e91451eea16cc3b781131a6d0c0e416830315d65b0c57e435b833e0d6c14b829f233522de15386bb1272173c80981c10a220c94941897f0906127c24d91ad0bea0a842ea8bbd233617141bb956302e5125645b82b70929266e00e92a8933351c41304939a41a009245bc1c1241656cc5de92012e5e275a40dce2d18311ed687a94272a291dde90994d88ee32cd4682875a8a631b4c29845e18b9e38b4ae545dd9b36162c6eb44b183f6400a1edca5923421d9c2ea8776854f485415383db0bba12c42f086330c9643cc0f6807313325c8c0739437267e38122f0c6330c9650dc879880f102a07b43ed86d300e61784a93899c8bc3173c21185312e3a0eb48fa899e896317842ee83db054e12c490a87710f6a5c8c319864b101e1d7c7bc80e71c0a19c45cc47b58c6612c49fc864c8ee318cc32588170fa6203c3af972301ce32fc3b88f790bfe0eb4835881b17351dc66c18b748bc30f6c31982a7242a17844e7864c8bc332fc319864b102a1b4c70290e50ce6120c4e885f50baa46ec83345dd87b618cc258864b054e48542ee8939133218cc32588190efa20343da88150da6203c346842d23be1e540f686710c0e01cc55d88b9116e285c9e393e71fde4474197833108ca02cc0d2957d0f4e1f343b884970a4a17848528aec933320543698d550a63108c28485cf20d6237ca758483017a17d42ea97792d621724298926e927317741ed86330962192c40c877d102a1b4c1539215135224e44d9867129d124e62e78cbf08464ea4b8e899713363fbcbbf89688bbb12c41ed82a7242a1774319893928fa193249cc6330c96205c3e9880f197e17fc6c183ad15562a7c835881b834a206a2eec3db241e269a1edc5dd286e0a9c90a83db12724f2c0f6899900e628ac338952b1f0901ce2e7831f0466596c03c8073197601649d59083261e411c716841d0b91266690a94371aa6039c9d48a26927348544cc8bc3275227144e1862f2a4d0f6e4d182a70bba24e490a85cf1aa6039cb868b4d0ce6049c3268c9907b64f124d1c2a7242a173c211971d1d72192c40785dd1b065c346a94939ae0626f22eec4b1054e48545459703151217745048bc327523924a938a948bbb0abc2ee8a950ce254d22eec9a5197e2a5c0d2873506cd0f6e10f95a6854f12c490a82a707b61774a1b893921e607b44208a7892730f6c3378e0490830c7c11991a92cb632ec02c80792756420c5fa816a8bbb18cc325881125122b0c2ee8a1f2752564c57e45dd8c962054369880f0fb6173c9f3906d1fde17542848423090646842ee845087b70a9c90a8841286e4a2451793a907b6410a420d2312b422a72153c9392f3a24e44d1823f054e203c92742a7a49e1d244df88190efa0a9c420919529fe2d52420d137163917761d68a5c854f1d7c3a489bf0962272c4de89c910820d8c1b0882d06aa448487880b1054e06042ee81f321d526fe2588b2f161626fc85580e7164524e625892152462192c407880d10221d7c7fc8a0b144224e45d787809273108c52c8ab128de4f8c49c4a2195862a7cb848fbb26920494b434a0ba462192c4078d831511268e25892150c5a192c407880d10321d243af8ff90ea61df45059437299a2884b918a3113463de49448a3e9347418c4d14a3194a228c4ac2857326912886517899914464a345104a0b896218b432588190efa203c90a938727ea1d7c9e78a59141658d455853cfa26e2b0a9c3ca8b153a2a249e78a089f773eec561534f8ca2203c4919241267f19c453852138476420a8ddc5132ef118b63168633282248c2836c64b101e384ea1b87950ce22bf2258d595096135561d69212939f19c44e74d418ba61434440894d0c3218549a744b189620c8c6a086b52852350490a85ff075a545c35a83230ba6108c3c188df23f6184c30a80730b9608b4b564d41a5124854a2b93a92a362bf2427c56d237512c6aca8d55251248546a08a1f14264abc70983ad0962546c50b44b1863a0d1c7db86b50a124cfc427906b11be12c429880bd0c32184c9cf80a69c2748542ff9407075a18cc325864d102e19cca3e87d31556108c83588df27b65274310800f270d355694492151aaa0c74836941314f20d1c7db8e12a82750dc836cd55242a4a244408e131a82287a709c6bb063a143484086130c32173c1a38e132e824e7c9cb86a9033214742e0944103924ffc228906d0711355694492152a4250dc53c8cbf2826490253cca2f14f235544d15521a5124854a2b8cbf2a2f51f492054e99c0a2692a2bd23111ca) (q (ReplayFast.packedGroup 6 0x291e1598a469db702948a04ebf83c249d41354e9d801a4c82679ccf308553a6e06195389d1f0a4467a4e4dadca552467a46a79c3246f43534e4988ea4cca715c67b23c1389624091569c273c842358f288503010c1404df19db63b7c2f98ebe8503075414090ea9baf09cc94082749b3714dc3534d558ce64f5a6a3ce9b1a5534163379236928f14244a34cf18c521ac47014cc98a2625fa644ce4d0d2513d627a8536984f12dc338937f1052403c1d696e0983f47949fb49158a36151448a8f7e97d315cc6609376975f3cf422b4bab9eea4c125ccc5d10852214c1824b85a28a4d0a5bbc2a1217d2cd663480e714052c8e53b80e713410f4e1769787075a0a341e98f50963b07e49604b0b8a3618dc337930d1d1e204a540c1f9143529e60fc81f7142d297682884a692430edc4904a5b8cde4c3252cc6790d0e0e3251fd2bf076e288251dc3b715a928e631b851f105528de2498424946b19bca6b4a3199924d02517c66f2da528ae40e910d08b1248649086050c0e485c2c04a218c0a181c06896bb26a1287e2459036941731441dc8c6c93c319ecb2149d79d424684b15951f1996066449a49cf8b9e3a842118852893319bc24c49cbaeaa510224cc1fb245906262e7842320d61264b5386212a3e3a840cc818893934bfc2e5847b1e7d26fe1188304845f08bcac049bd80f20f04b2243a9ab52172c2f283a8933f0174b8a48b78a1e06ec8a943bf8b9e10841df8598878f0f1cb50942c9103144403b929487ff144403b8e248513000c15383ff137a192417882891f4d0ffe00189bd07fe1924440849f0b66528a440c3ff054e173c4408421191226148204881854e000c1ff89bd0376302c359888106f619f41ad88b7057a144432482f103fe3e9c77e86510b56203c2b987ab137e0e8c4cf49bf83760d4c5c28f7d2936038c5f48df1281126f600183ff09ae19242d982f11a2249024cfc7771d3a227a4b4c5cf208217140c38071126924e609a8318916f173c21185270a56410403880a72eaa188411381372a3d214e9dc85c48d33108400f462d80f60c9c2e7851122ca0bb4bc38f4502e608b411883d301a60b0c8ff898908b5152e34c854a894304d497f43ff854e128403d864900060bc41448fa70c5a108c46f91c307fe1372316c2a7094201ec2e78969248114f608b811d1e8912862e782a70942108c4cf971d0c5a152c49c44a190a614f44cf964b0b9e000c2b9864905e222dc32686450bc6569c68481e10941267e001864905e216ac6888eb90c9925a68ef81ed2cb6181c339867100f60c9c5cc92e7175524e632692890ce62ac4a1b8a3e8a970c844e186210a9522de328880f2512384c54048538ca2203c491934f248250dca7046998b9e14441908699264e270a34cc1390d310c1628590c7060912862d283f90b390f7630e8c26874704d4077817086d3173c20e84750b3104461ee83a280070a9c49c8003022206e40d6c5110ba647ec19286b5254e298430c81ad2026406403d8f452ada034c250836907111286a6191a10d4a3a820d6c6b5064a0d1ca24939f272e307c3544111854e06e41538939000604441a583472bba214c19286b50942404c45b81ad249122de08a838c90a7000c08880c106920afa250c5cf127106b603885e113d9044600186b5054e24e41928389022201c435a85cf202653b2088c2a7064a24e400186b5070e0d6c1c48511249255b408880ef03590da695386ab0d52066414991510eb613e422b41ad8d6a173c8408227254e18647ba86ab0d5244f48af845708461704ba0875a80070a9c0dc82a71272000c32481ac8607296cba241ad9e8a06b4144d6e70b6506b608a8103822e3e9a001c2a70372000c0ff89390b9e0a9c2888649020618542b989c906d20d0c7fd41039272173c081885b23e1040e153832512720c0c001854b05120c942888345026206b40818535293d0a26153832512720d6c18180030a9607fc2888853094201c483892492f5a227c2ea89bf054204541c1832905120c341aa8cbb003e50946a396811e01227e92b88b72335214e49c82a7064a000c3248651102a1b4c1ad81ff0b5625a44de9549113e214cabc489f854e24e4001832506b6227c4b4c5cf012e01c42f893112f5a495c45bc23b003d227e32485ab1272000c4de9549113e4514813489f83fe04847878f3504323dda250cb83137906b689e83450705000e15381b9000624e41538511064a06b42bc857306b62ddc0778171026e267a1adc0f1285906b6001893917520c0c1538325113e06b425090e706b625a20d6c8b7000624e45d485cf06060a9c192889f08464684b8784a1057e2e0c0d681150705128621185cf00e233c446f84a1246922de18193690c9620543f5880f0ebe24e42e782a70a220c9444f8423234258acb5385d50902087c23a850120d604941d688b7286e38ac51d49c9864a188ca6785790aee5894a6c89c9007a49224e4c5790aee188c2e785111c7a58942e184589387108ca3549bfa35e19424dec5cf2336171411c947e8a97144421191a12b1a2cac2a549698b9e108c8d089a317065a9a44fc2a70a22194440787ab0f7e25a4a1b8d83113d25a6328880f0f7e1eac15385111b062aac4b48ab09347144421181330a01267e5d794aa92d32a94bcc8aa8916f25a46c18aac913f28dc51c8a3f2f32) (ReplayFast.packedGroup 6 0x19bc5b58b05059207f2184cb0510922dac2998c9106121f8c3a88e648a672c144248533190a01c45b5868d04de322c3b78f789093280c5828b350a66321463480710ba2049c0fc88491f0a213c8434533960a01c42e8832316d6263c6a0850b19b6324435a9059254e185cb5585332a0a2ee46fc874d0fbe0c2603881b9035a07e41844bb98d6a01c4191898f01c606e41c48bb929e9336e6a0850b0ce601c41918b6b0cea1d9c66d87f501c604948824cdb96d60b3c66d4d4196d60b3c3398b352109336e3a8979084df18e419b8bc880e32c14634807114062a145b582c922ba31ea0fecb3504dd05de99881f50e9a1be4aa04071960a336c28786bb064a2a144c78d411fa21d3437c81fd0b9e538c809806100e23b040bb821f03ca172c8cd8e2d1da93f469988b6a9a8331ec6348c4f16d62a143b687b30ea24cc266dca85160a336c5b5946324ca489c9984cdb950a2dac58294632662423c3a88bb70cea152c3388c849753578463447ffa7a61d820fec1c10d76143c2e79013160a07f403d81ad1a8255b45db812503f21ffc8438329043e2ef47ba931083fb1aec0e09443064a1aeca3180e303fa2ea4634850f210230bcb5083b703fe336a0fecb0528c631a42ac8b6b190a0b2425b8c1a82ef2c145de82a10382143c19281771e8a0184542946304a61cfc83a932f03f93de6932972a9eef19bc9ae4f3585de4e0242dc85b1705164679a866d0d6e19a42c885ac9e6b046c1bd4e478c7a18d45b74d599e6a271a66ad2b715a5209e26a89708443146c413934083e31b84234805701561b8c8aa81a703e208849f49002999350d40334cb9957a0abc50c4c939c8e4582641c4df0a692c8e5918a1c984f06f40534b8590a613f259ec1ff15923382599d13d25492b260fc95c2946332e47a949cb833e467a39cc6b70e71267631c82e9291e1fca4bac2ab041643ec998496981a2512c564492f93365662480d68f125d092e0fc824b11d31cfc83a87d5271e183493d488f8ba256a417ec1e105f92236159935a8f1b51947b846a38efa1d443b3928c8d3f35641728d948d37189c82480dd2a8514c633c9652896719f433c82bd2226452413943ed8006320a184ccbd24ca160a16fcc8504162d8a128c31f0d6a0d1c18193fc83fb0c9428886bb05be07f42e792a7133a09445b741fd8b9e07f416f8a2d0d760c9428888e9210209440fb8b6f0a5a14bc0ff86a30556025c5c28cd485bf07f40e083250a2201ec0b982df033235044ba42dfac2626743b7425196a60c24516866f10061f7c93b8b6b10421f1437c81f70c3218545a982df03fa2d8c28883ed2c42466c209821f111a1cc41288b67024a018434d43ed91d217941f6907104c2548a1f6c1fd16c623a4092813123de40345c18cc916cd0c262e781fd1a8a2d8c5b38519184d0b7e54d908f163507f60fe89c705be15641848529111d0c260fe89c705be156421185cf11d224045968d451ef218542958527139625a216fc2df03fa271c2a58b1b0ce60c241d684230b9e5c749618b6a861307f44e384230b9e12e451681f70612152c58d867315360b2c1f6971d16d650ac5ae8b53096a25da1f6c30905bf2d9c16f8b6e8613108c0fe89c7097228b40fb906b0906127c5ae8b53167a0edc2c187e10fb61e343fc83ed0bea4f8c5b541fd8846173c1848b6f2e3a07f454d8b6b16ba12cc5a980e72562429c96b83ad0f5e14c458d43099fa22d9c16fcf77146107f60a58b33075a3a84a8f84230b9e23a4b8e8b6b05be175434f81fd030e4b0cb1d867309062c6c91a81410072089a0fecb33075a07f43648b1a83fb2ccc1d68ea12a3e08cc11d8a2d061207f40fb8c9325850b7e54d85cf08465c745b58b33075a547c09285c9043e47d49618c990fc6182458d8751046628b40fb8f3505bd2ccea8f8ea10332144c09284230b9e23a49e0906b11be120c05e80a72e1e2dac8348b6f0bd62a6c2e4821f0472326458d4a3196a62d7428d9341146220dc1d687d316653f46211850911d240dc2b9962b1ff6076c7e884fd0c2e187431284bf2ec60e84a405037829632fc80c86211fa23a8280cc5090b9e54349264fd1829632fc5b78f7725b63f427fdcffb203240dc59691b916de2104a4a867516361d9c54d94d522420494093821f2d122d8a81bcffb16a6350454d80e723e62c6a80cca2d05563fec2b98a9b03ea405660f932520053fee337867116de44cc5b14b2baf264252519c60d234637ea4e1c8392d0924061ae949516de2c6c54d89011386144c5198b670a362d724e1cf7715360b2ca488697043e20c43af93ad29a9240658d8b6f06ba5254480851326ad24065a38a9b0a1619cc5a98795103e1dd441890e3252653548908b6b024a087c27f8b5d25b6188434a8ffb0d262d9c59e85d51386586c2e395a91201270e0d194b893031acc4c045598642142c2e784231386563459586170c4215644b44a3394663de45964ffb896a22627ddc1f5211d3e1607381272d324aac39847478e8e0f82447cf79165a431c28484231d42140430e8a9b111e28cc5b74f798d76268cb2f4a3396363ddc51988311ef128ce165875f29aa28cca4c4f79a5b6524a7bbc5d50bae5ca45b54f3581ce2d4a76fc593237938e618691988f0b43143c284cf08d657dc91c44c1898241220c8c19103264bca07ec0fd1c71)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c142f98f2d114a036c7fa96091c8204ac73948a58182090c05f89bf009624221cccf2707f63c82121c14b00ca3c7c13c80bf1d66165c0618f250152030405b8f171b2a447c37087210be63cb4649914b1e39019613c80bf1d66165c4df80c31e4a02a406080b700663c5c6ca80511e4e1e742028f21008a11844528981022e38440b680230486019436d83990dce3c7413f91611e59260605f8eb3006602dc6ca8f27114a10140608279137e030c79280a9012a025c48480db1fea3904739903d1315242678b8eb31e3a0e0c8a148a58296053c0a98e7324b638422cbc17f02fa3c7406d8e40848709e4311861f0c4a025c672823f04860c4478843f1a0463c8a13cc2791e4d09f6b338e7284f309e413e8f21016e36542cb8f1f07e21e462078f2a87e3030c7928435137e04241f84597880a030478b80c31e4a09f479085f313023cb21f8c0bf1d66030c7928461137e02a46658541092e1e8436e88a487330ca41af90990706242213ec2790132339479583f90b2e386213cc2791e52030c7928543083109e679483f11e4202dc6ca841900a201140618f2508c626fc054827907321e7c24b842d086210d47918f1f00663cac203916a84f3280c0618f2508c626fc0608f1704fa09e478e8f1116d61e8c3d087870f2217047918395086254dc8d38417099e39cc26f8e41061e05225b5c9bf01863c940548497086217047914b058be63cb2446c79120450fce2e08f2c87e33ca458283f11e46030478b827f04f2223479643f181863c9423183f10f421e4436e83f3166b030478b43f381863c9413e82791e3a3c4405b8d95166a0fcc78f4b35a34a447c26f84e3029642e473943f1937e030c79280a9092e10c42178d951e3e02ec78b827f07e12c160028a85816e3652002c005083302fc75943f19e5a0fc4795400580a2030c7928f2908c62a143bf8399000a2c14791843108312c16025881c950b26fc0618f25015202643cf8497086a3c7c385c70b1e4d26fe7938f2b137e0fa476f8a0394063cb2242c153090a5422501c0c31e4a03042f98f16937f0fa40618f2501523c8406080b7017e011423083eb1e2e36547598f1f00a2262c36e89811e5a09fc4df4981808a030c7928461017e3acc05b8d9513161b6c3bf86dd006626045018f23072a1062501c0c11e2e02fc75980b71b2a014405485c11e2209e44dfd12502fa263e0868e409303030c4c08f24931700cc4528981885a10c48b58f22914b417408b8e10911b1704788483d8d6219049998fd70d5114ce31486b121990e8615581f71701056603d88df0a66108c2e991a12e8e172431086230c2a186c116951f02b20e84b0641ad8ba606b453091fb037a06bc30a8e2d2341180e0ba821f25d116c609c82330c0514ce09b84bf2a3d12c60fc888c87a715fc2be81ed07a50e5e2e8832704ea434403a89be863707fc15e8ef083a7467c49a975e82b314448e1915f09f901c61509744805300a45018c6903a601c42998bb706362c1459a93732e860eb41db9265185e143424f964500c205640ab81a3024a047c1c0431b991600a45018c6903a601c45fb8533176e2c1459a8b6b2a324ab43a782a10e2e5d1403092c483a700a45018a8518d22c1459a88a50c0e18249014029960a14cc5db8029072e074c6428c810272142c2588c4f150a322c19081fb17720ca42d8831b08264994b3793ed19ba22120e9c029191612c4627848f072e01c45fb8a85055e074a258c533176e00a41cb807117ee2a1415783210a96321458294630ce212c480d8675043e0ca43a8934a872f14cc5db807104660e5c3388c850a1604e4301c11f19490e5ea258b0483a719c48b74029960a180c0388bf7005232441998b6a8053180c41e8c85065214cc5db832100520c4c0e98a85043e19c40388bf7055e12c20e9c53304662eda014c60300e22fdc5b58331065250ac41e8c8518f612ec35985330296262c397861f0d56144c1648671249619d440f9085201e0e5c3a887bd05b6139c0e98029218120f61948533176e01c45fb95250c4a2daca2d83331921180e0388bf70a1e14cc5db8321131e321409c898123622a1480e81a31dde00d4071883d210a180c2898529102632424c0c533176e19bc4c08c90977301c45fb8a8528c60abc1348b6a931f19c4038909317ed14ce4c78533064e01c45fb8b6b160a19cc5dc8685211e07b49d14bb980e22fdc582898f0a662dac1958327109f19cc40f901d0cea438c0d1884e8a67280c582853318d12ea619486ab0d52144c2ea854906be17e24c7ca851f762c12427c7510f6914ce07394ff0e9e1ec48538c7a80e301c4582853314062dac1648ba886130c8c72c823318325e546c08cbb0c3e0c5c8c8847b2aee409c11b41fd864617441198c192f2a360493e847b0be2409c69540718a6607f41848bb700e20c8c3378c910d6a4ff2299c1fd06122edc03883230a6608ac15b8317109e056c817484f83fa01c429982b706122edc11583232b020e2433c867b04da38cc10148498ba64b841ff91348a6707f41848bb700e214cc09882332ba914ce0fe8309176e01c4299876f8ba239641198623262114ce0fe8309176e01c44c786b52726026440d41fd86122edc1a38c9106860ca4582807116d6174411981f92622188c30a905b024a07f46a2813919163214a1c8c6883fb) (ReplayFast.packedGroup 6 0x2b94079c2b3289650c4302927a81db1cb465e40eb8ba24f8206dcc652b2a2b9206acb4f15ca4db45728b4f01aa2f74337867318ce2e6c06d8c652d3a25d463140db81aa000c5ee40d5855203541ae8b4f047e2b94178892926d9035606a866f18ce18245a780db19ea0ca45be8ae481b719bc63385d50bc60bac63140d5969e4db457240b98a1616c2044c1f9289618247e7406998ce56dc6318991297e2d3a032c06923be0192034cfb1056601a403ec1f9011101a603480650c6201f2034c2bd0b6601a2044c1f7142901f603282bd235a5b142ea82f11ec6103cbb0406985e23d8a032c2bd28da07fc56482f11dd100e62948925053e39aa011c6b524f1004e343867906762962003c62f1c8d001600280b91d6500160098005000d004e1cc83e900263c7c0798f268027004c7918395004600147928543016611a421784970f4601a43c383d4800b001401c806500d255c479040698356008a01cc06900263c8c8128f1f004606546ca89850a4a384406580131e4611a41f483f700723c82013c4331c11008e7938791004e001e0038022804f3ca43c880052c3d001e2928e1102a6001a011c9851b29004e0098d9501723acc2928e1102a6001c793818504f9004e0098f212c063c9a009c5251c2202e475980131ce605340bd80cd00a60354044802308863c940138f1f00be0014673807d04ee029c0cf80db1e3901f62308391008a02cc01586e70dd61b0c379878701d6434c0f99382802703540118449088e3c9c672801302c61a2c2aa964080270224002805f01aa066405384f920fa5c94006807d00260d3429f40d58046110c79280271e3e0fac23080b91d6602cc2168f290a86125c3d18787029d022601184431e4a009c78f83eb08c202e475980b3085a1494708847908363ca40c681810a8606a424b814b029a1e7c739878525963902011c0b91d6603b479280b3004611e40f840239e4e035413c8f2719ca157c7318327004615542a683ca8047398c2af814b005a03b47928461008a09e405c8eb30166149470896411ce65944066850b0a6e067c78e80891e2217048e3802284f302e475980ed1e4a02cc0f8cf290302150c0c681a90296157a0c6cf2701aa009c78f871f0f0e3ca40a7c1ab2c0103b613e8f2681b70a2c1f996f681ab0634790404187d6118401cd239099e1c0c3c58f18804f3c9c2928e1107923654013800702a60474759402783e23c9a011cb051e2d001e79380071e4a14947088033080a0474759810d1c82009c790846100723c8c1ce802302fa490c769402380be3c9405785410a863ca423c96411ce6123c02085251c22008c0028067101604a413b8c2d1e3900e623080af004610c406a4027800e0474759810d1c8205f479285251c221e7479482790a863c8c2188ed2800f3c9478f911f0db61dfc00383e907d6036a003cf251e3e447c36d877f0dbe1bdc21a85251c22008c0308ce71e4e001c261802701d603b479083fb007220744b48f2308a604748d28c0313be14540b6814f1e5103b688f86df0f0e1b6c02880450722580486986bf0c7607cc1668976804f149470880cb131d001e88f86df0dee02bc0118027000e03b213cc3ef103907c6220827c832b05f42928e11019601040a980ab0046015c0028ce72a12121437d90cb20aa150436e86f50e3e4174075842d08663c7c0198401078a12a41c78f2903e21b2a0c2c42d0826110422182791e3e365436f86e10dba014405590cb0e420614739901f032906162928e1109060334aec8185272a03e44c74195832a066427c960a832b3c8402285251c2200147948e13030206ac892946704ee39040ca90ce84fb11bc002840b095509e62928e11085a110c82e8d94848702c48a54207819648e20d5c4cf00d3263c793403983563c941cd820727163cb41f0847d014a001467285f31e2e00e41e1850d2c2228aa01cc39b0072113c1e2850d00d20b0a103c3ef1e4d06ae793811d035506360c6881c83573c9c75983fb103a263c78f8f251e4610bc05985410a4a38440be8ed31b2a36bc0a59683111a1c720c6c3f91e55053e23e96410332081c79140f388063caa06dcf21103a0fc206ac067072a491a05cc11d1e4d01962058f26804f10d40134005950a019479480bf1d6606040618f250a86118c4df80a90172125c3d287210352035470880bf1d66001404a814b029e09f205cc0c31e4a10d405c8f1e81ab030c79280651e5202fc759854308c626fc054802302a604ac78f80b9221e019a05cc00501863c9404c842d0862371c791400589be036c0028e73017236540a78418817309e426f80051ce6036c0a580b91d66053470880d52bf900165428b3504f2036c0a58ff51e3a0194794818d01863c9405480bf1d66150c002835f0355036e20c80b71b2a030c79280651e52118c13c89bf0152150c0c080f31e3a036c720812b1e3e090c29187cd0e4606a2292c1171e4d090e0328f290132133c3858f20825710d4887911e81e70194794818101863c942a180b71b2a02a40d4800580ca3ca40c080c31e4a150c0288463137e02a438d87230f921e9c29284970d1e10c47968f230b825bdc00286e7008a3c82032c243017e3acc13c80b71b2a01940a781531ce6384406e802f01e501960328f1f01863c9405b8d9501823c5c1218279017e3acc2cb911f0db6)) (q (ReplayFast.packedGroup 6 0x8d2242c6711fcd04462bb811088d30ccc41644658ae616d2231c6b70891113e2b7861088933d0426c82950aca10348858cf9001a414a223c2ef09b22e1a221c2ef08850cc621684a7091e3e82197c32d14650c26a418b6680e30cc4197830915fe111c31491db08922c0c54b863906620cbc1848aff088e59a42b98071106a0c8ca9682332c5a1754349869106520c5c2798af488932c0c54b863906122bfc2b98071106a1d8c19781c5066e1a4c2ea91932f2d0c262238331065e59a40388759117e2a5c18486410892071422784538652544a227c8bf065e0cc42238a970612190419182ef2cf911261918233272e0d1c1288d8102ca0c5a184c58500e220d419785d106620c8c58185d7244647140e28329046639643b782d5056e32c2038c071088d07f618481fc888f0cc40018b0080e31b4c224844f152e2c0c198832f14aa251c57b845315fe15cc198832f128e2bdc3388a55136a59a45e081c52a5a58b42ea844700e217da229cb03136a0cc419788bf0b0a175c22983090652437c0f68b310bed114e0e2812717fe488a227c32f06622a5c320844901aa251c57b84b714aa26d43f587df28a62bfc2b78cbd03da01cc0e2863d2d7e5e844b2444995b20cbc3ef85d108922b34227965501a9113e198856f1e6a2bfa224c6d30f321f7caba83b50ada2222198cabd06622bfc19785d108920714339844f2b4e087c33a87671fda2a5a227c4491a7207143399093157911261988aff065e2af45e18b030cde2a5c36c93bb25b90f6e2f195a7178608b441e43a187422af41988aff065e0acc2e995a71786087c0e2909f152d0e8655e8b03152e0ccc31c866f06622bfc19783a1136a0f6c0e2952d0baa42c21edc33115fe15cc3378abd17820f6c57b43a186622bfc2b98a9716062af419783a1043e08cc0e282fb07b61d9c41c8af52ddd0e86ad4887d0baa0a849c4433186622c0c55e83bd152d0cc6197844906622c044a8933d101e07b43ed83a088930cc4580862f11ca0712198cabd152e0acc198832f056650c465e81ed07430354b49807315b10cc62248abc865f0cbc57f8a1907422a5a197c33119720cbc58082bd1a9207fcbb58cb9057a35240ff8ef086630cc41978b012d9a35242278acc86630cbc1778b00865f0a9c0a5832f15fe18bc50c88bb117a192c40a88190da61df40018abd0bb64f9c9e38fef223a17640bf80b31dad0cbe50c8a97000618cc55e832f16060ccc9e3432f8d1a000c55e828915b22a5c3198a190b0a22ec45e8cb9278e46b4b62832f0662121c2489500889f2bbc96080d4889302440e244438d7247b20ebc6710cea1d9cb8294cb21aa14840eb90ea886323a40fd82af04a6412c1708153266d1066a38868522050f768df96a91c490f5e76d9032838b0f5c0e28bb2840b0f5c1028bb287af2c5cbce8aaa87075a5c302944a85cf12d493f421d83f20acc10e968d0e4d086e9138e64838b0714102cb7b040a03cc555420596f62c5c5949355155507263a48e64838b2e8c06a84b515562c5c0e280e3241107165d181c509b62e2406a8b1d155507161779175105e2c5c5d88bb504162aac002954924ea0854b728383014a06e488a89d11c3606d607380d48287175c9c84039836a53cc900852909ae00e4aae89a3197d00e64378039036a53cc0618e2c825717746f740398a5200e465686b326662494356861d2a96462c0a140af815e04aa0dac86f0a521acc0da8e6b0d5a1874aa5818f038a38b20dac86f0a521acc28381b52d7a04742b041b58072249430e861b2a96462cbcb852900724ccc0324143af2e019201cc86f0a521acc0a18039036a53ec0e480a70bd61ab201cc039018653ca01cc529028600e43598507197e45ea01cd4f30a521acc01c8bbd1cd61ab414980c9040900e6a798039028627b4900886f06920c94359852906960f5c0648442828700e429487b70d66141c05280990146050ca79846f0936525c23a821b05cd050e05185290f6e141c0e0842705cd00e629487b70d66141c21883dd028613f421385070a521acc3db843107ba050c27e886f06460f2c30986ab00722494b5694fb0b820ae4a7980bd205d0f76294849510de4a0c218813308320d2419186b30f6e0f741eb95050887046486b43dd8a0e0f747e041438c3a12fc0a186aa88631acc283954b0c2e100a20cc6b3177a525ca82440b9c5a2472202c1f71459100e19183ca88031ad477543fb8566579a1fcc4b510d50fce28696c087e337dc67443ef9eea458a1ead0910ed90f2635780632b5d0f165508aa515464f74553439b876625a21cccd5915350c4e3448313062e0b5ca724395868a3b821c7d2551a9206947d8433b84c238f2175cac91e010b36341861906310a2e2b989e484fb2e0ca9642798c6e146c25a866f261a405c51a88211056204c0bf80b30f761194145845509a5086e7e68771040b18749d041f3841600120f8d2ed29e106ae3208e5e83531444193807b0c060bb20cac01500ba002c02f82050ba2172a0c6d5f30245061603a8270829f143496f40db8cde512a06acb4f15ca0b2406a952f18c5035606d814f01aa29cc0c2894718b619c4a258ae4830b0614607814f01b630dc253848d07864ca41778f86830b053c79a80da829f2f745a780db030a0ccc0a78c66830b2f745a7935515c905ee172821a829f) (q (ReplayFast.packedGroup 6 0xee4aca93b111ca2a92261c2890ca2203c261954d09865e741448651101e360c94544c38e0a0a2432888190efa203c3a481d1098628947328a1089870a2415380030c9202e45e184c321460a9c90d86d18466174419091a92cb642a48ea82a1017601d416b86d108160ca4a3a47058512194440c877d101a3fe440782a700060744382870b01724a24a8d8c4a8e17174415383270ebe1d24144913716922b7c5cb91cb265d1c165368a69144a4dbc5324703824a104c59541d1a86e490433885fd03a21c0c1448ad68e07377457141d1a48217f42ff83ad0ca2203c6c182a7102a1b4c00181d10e062ad46ee8ab68e07000c3818651102a1b4c153880f1b0617fc1d6924103a217f440c877d278e3fbc88e8329091e068c55188af1dde0c8464080f10eed0746290906b03a22a7a381d43700e11bde0ff8e0e8deb142453046f38a1a1cda2cdc59b00e11bae02e805f013a027c6be40c98192129c2e98a5c8c77002c31d46e7a10648cc18b46dda25a09d236cc333298d1b2e00e86ae8c77005431d46af8ba215e411885e48d5b0dfc1c44699803e4eacacd463b8d0a080c8ea460380be1a622f2c5c72e2e172a2d1c675210a1d4416582e103ea28f22a4d2db220231fa0c6c2ef0319151e0ec974c8933078493a826c88c7025c89744499e123c141f58f0c858b010cab041e3842e078cb729766857f0cdc92842b7a27a0e520dac4931809066e1949250831b063415b882f153a06d454990dd031a144c28d819b00e106360da818d105e0adc15f8b5f0ade49ec3f087b1214e2d5215fc2b7036a063415f83232ade4cea15fc1b50bae1ae4334862b0cde30743ca8856856f17940dac1b5031a4c5441782b7047e07fc24c8b6d284a0b2415f42b7836a063498a882f056e2db40fc866f24590ade0da81f9031a4b8c3a787b10b4620c498a882f056e429c635866f289606d215bc2b7036a1ae4334861f262a20bc63e8a7b2cd20b143f98c61128e142c62a8c431e1627da162c329066e39645d242bf99b2421215bcb87036a063498a882f057e19bc15b82bf0cde0b145ad8eaf13ed0b1633784b51b7a34944e242bf98fa2db499a8c6a856f4f545a841b5836a4c5457341b5a62a2bc40c69315105e1ae454c8b07036a01c428d90a710c61eac19483370f9e2ab42a3831d0e8106d635c81c703361124417931511861ae4334861b0c3e141c4f08e2b245e0a44162955f057d066e0e386b9262a40d41bd840d0b59063635c86690c064c540c68ae7105e1ab40cd8b07096a19bc30d81b514364d4c0fb82ab202a2b6a0dacb070cde230c30d861f064617440da82b9056e4c44aaf821f155a3f4c17d41b58d720e345c781a314b601c20c6c60301c64c5441781b5031a1b2a0dac6af0d5a180c07186b90cd218ac98a866f08c606d406a8c390a3606344f9848f027a15245ce881303461c320dac0e708c619bc35786ad0c06038c98a818d036a27bc24794d688c71abc07186b90cd2187c4178b87038e48948c7855f08c61a2428389e11c5648bc31d834306320954b2d82be8d5f180c07186b9262a063435781b50a1a071c22446af905e4c5430180e3031a1b2c2a086ae8d9728140738c6a836b06d44ff46af8d5a1ae4334861b0c3a4c54417851b139e4ef2356c603262a315407193150c062bc4073818d13ed18ee41786b921c2048a317d6e524ea0e12301c19b0bcb1ae481a931504160014b4082172dca084c93a800f0032591c97f419b8c0617940cd866f0c2307e49c146038bca038c98a8b5101ce06344e245e5a62a1ae43348a990336175c549866f0c562a4495e8c1f2db64d045048a8f2c2601c20cdc82f153a5bfc071818d864a1ae4334861f105e110c0dc838d0246063414880c1231e066c006973f057e301c8e3925e831b1ae40c683868bb33db41c4459ba1ea0712268c2931d1d03b60f680ec890b0b2484483331ec208644ce41898cea41943a895bc827b146c33788e325d617640a5851b0bca180c2688943090a173c346866f0a821424211818920320eb41e0862108ca3a8409e8d1f128e4efc5ef44d19286176433784d12e52175436c934089a3179430185a70c8615cc30881272a3a46ac3e085d50f72166c1e684d08c230e9c79a8b268c0717942ec85cf05e6146c31b86030c2215cc24a86431056175492b919b0b8a4a6c1f08e4b111e2fa2308d2eb0a36121689b88312dde1cbc242827918b9180e2f286290bb2173c0a582f30d1a150428484230c06406431086230c363a8466590311945180e21185090c52173c2b984950c86275c3128ca3095e275497c45e58bb24bac68280290a3618dc33785e5090a512c57d45e5ae52175441545d98bb2146c33785e525d6180c30886d92ddd184679a8b448c070bcc28d86370c062c3c84546038cde1b622f2c66f0f12177628d866f092620a22eccd05128a0e9c13c8c3a8b6b190ca2745b18926248c4824597864e0f2a2bbc2ab0bf5156615997208aab406c8478675054207b43b394d104d9153628c93de89cb12ec28f90691efe20c43ed87bf09ca47d22a5c6791bae5302121c17f04850cee7b5833a830b0c9c0c24529a4e23afa292c3b3143d0e8e19083a28a4700e44f145218ab2152a261ceb9285504f600c813c8953065c71c44958bca588a1bfc37f288d1246339943c890f34f41c64235813a) (ReplayFast.packedGroup 6 0x1ec05c8131026a08cc8d4827d0d9611945d540d7809e1994358917f0cf2056c0b0807500f6261406b86b122ee19e40888429073a052495a865f0715035e06b8ff301ba0c1476d842a81bb01bc03d86af2e8e04cc213885b204d035e0ad816500ea0c9c314823104ae170c00f80d701ba189c32986430cae085cabc466582ca18a42cb463f86021a2a126d5550499156e47c893712960ee436442cd9b3237b42c58dd4849b044c18082cd049a514426a850f0d6e523431f849d0ab615943ac8199081a19946c2853f0c3613e4b53475986425144731872f00a6014402a8d671ae233042e08d651af6162c6b783f51af1156e24e804f0a1e523435b862900a6014402a855b02ce05747b988271aee359c6b88297051a17046b68d691af61c6e3478895055e246231fd48d06421cbc28786b70c52014c0288055052a1584bab81bf02ce05746b38d71126a33046bd8d650b1655446b742cd849a127c20a424d859a228c126886d291a0c8474f889c859b0b34028805506421d74289863f0e3623dc47883b7283918fe029805700aa21e443f888310ea21c44a9863f0eca52943e288950e6200e4443474190e218e4a52472d91de23349f289068e47254c38ec7630e1b1be471b41ad9c6e50ec88e4113822606b4385c4d903190b36180948c835b06b4448805100aa231c4ac870b0e863b020d6c1ad10ca044c35d805100aa0c8c2e889590e161d9434a890304661c3468b82cd193e231c0a095fd01ce32aa386c86500a6015c02889790e621f1c38c84388e1706b4432805300a21c5c21ccf53118d06b6089804f00a601540d68439118e51cc30a87031932240a381d74f09db174411989988873224402a824b118d06b646381130e16240c0d694730c3239620d6c70b1206044c5de82a103821aec029805700a2015444881f5049258e439d860f058e1ef471e9525051a25e4158894109d9055e39889588227014c02b805102ae06b4089897912b21cc43e087c720ea1eb438c88c711ce3d4c4329331112210e407190a712d510e60ab81ad022606e402b805312f2256439887c30f3201447a284388d2b254c4634525897625aa21ccdff12890e6e9e68438866342d44a94113831a013c17784db06020cc445c895f124e253c25a8113020e23ec4a987610f5a4d42089c18d129e136c493895f05de1ae4314805100aa25f429a85250a364acc49d8765106e254c34a88fb06520c746a68385022621740738d4b1c2d0cc60c6830109b60bbc35c8629009e014c02b80510e061f1c38c87670e3a254c38681070a6a0cc44a587a91ea60e6c6a688588663013c17786b9031a136c38187c70ece254c3868107063a1efc3e780530662257489f942e8663145425d82ef0d72063426d87030f8e1d9c4a9870d0e321f043d6805300a23d4c3149351109a4334198891a8e3b1c0c3e087ad116a229c45984bb26a11c3638187c10f5a23dc95188f08e07014c02b87311fd6252a0d6c157130625cc4b184bb009e014c02b84eb00e21f1c3b38953038a2dc44c38963031a014c02b912b0f821eb426d892b253a03520abc05300a2055c0d686290d720634381870d00e2136c4b1892b01aa0c0499692690a12217c49f8f5320fe4f72386c703031a1ae4314870d06024cb493485090e3a21a442884db10b21494426471d8a162152386c31d0d720c0499685090e1a1c744ae82ef1616252a38ec18d00a601440738f530e261eb426590a709b60e6e1cd89368e1b063446588b3115a136c45a8525114d1c0e35c86290e06241c33788f7113a014c0289171060249a442347038d7218a4385870300e11c2e029805519311c0e465824d116a49a409e883e89ef1cbc263805100aa36ac2e0812a898f015c0288de0835b06b443281571326260c33784c70a423a5c4a244c7918e055c481895321c623fc4c941ad918e055c4c9866f12b2014c028917082af014c028870b02ae231c263890312a61d9438b81ad10ca3d4c4ac41ad918e131c48189530ec61e6437c805100aa142c7608891035a389c4a244c78d6a0c741a384f712d6131c432813928d6376c9f58316898f231c029805112b2039c9818f5282af055c35a818d0c820bbc26d9691114e355444e415782ae1c0c2638cb50e1a1c6e4a982cb0ffd1c36029805111ee039c7a9907f0e19131e02881771085055e180818d0c8218a435a926902ae20ec4a3885110aa0bbc26d88592d22213425a88470ce622620abc05300a21c6c0ab84c70e251c6e0c686410d6a039c17784db2d22247c6aa88f6898f1eb483a8df905ba183c26388d48e1b1904177969111ee429c47c470b80a601444c180710e06217c06a80e71ea64c0c4b147038c521ad419286e586023a4a2fec2330ba25e545958fbf0b91130e5518a1101722b5a0e8c00309861c2c9d2828903a24e9c407870d0dca290c2fe8a448dcb1efc14482a700061c6c5e68b21096a43a43818b730dca15ec8478ab48e0702e43818bd08e371efc15380030bfa360c5ba80b90e062f6a386c70b09860a240018bd30bfa0352381c8230e063faa385c00309860a245e786d517b11b4632480648bfb18c47cc876c89870a9c00181d1098617fc8ef8735077207b406a92410ce217f432588170fa61c143858d5301c61b445388eef0346578a368c5fd01721b445b2470b942602e457147058bfe)))) (q (q (ReplayFast.packedGroup 6 0x377c9778dcb01a611fc0eb8dd281a7015c0288ddf02b2378a01dc0c9007a031c000862900a200ec05280a3276611ec23b8357026e04bc0a4919924ba170c3138643045e1cbc10b825d059900ee064803d018e0004314803b2ab204dc069864119e24bcc2548cf281a70c9caac818f00a201546978d9f042221f488980d28423015402895590292355c6d490211b42075e267825681a71d6c00d80d322223d14215418f852640ba09bc0c9007a4ccc1a98051000201546d680c9266636a401e80c702b2367a01dc0c9007a031c00080510b824ccc01d864306a61cbcaa88217025e0b340a482108077032401e80c70b824ccc314803b1c5204bc8cc925d2df104be0649333007a031c000805300a235dc6bd81591ad900ee064803d0b824ccc000832700a601440eb851129ba00ec6bb8d7b02ea35b434780e3026d00ee19392572e8e0004027818f025e492400f803b0c59084612e822e83af0324999803d018e000402890210856006c1088149298608bc12b825d1abe3754266825903ae244a12cc05704b2403c4be425d84ae01440ac8dd9099e3582117c0511b9e37246ad84cf12c625bc28c895e84230324999803d018e000402980511aee35ec0ac83531ad905663478257130e14544be40c9818e0004029805100aa03240cc819f1ae2359c2e08cf50a690326063803d0002505482286291ae21d6c8cc8dc30032189c29b805100ae0294240847d0ae60844397403d800200f4029805100aa04c44ab403d8002014c028805512ae0564299803d061e517c43e403d845e056401e823910fa0a4c60c403d826a00040ac83270c5243342e780c91ea244d4440803d0a950326027813510920974288844101925d1212ec5cf009e5e9c8ff4159818e0004314825d02b219049d98cf3046609c4186955882b30564000830529b6517cba243058002031c12e8271acb630642de892e84bb0004028805700aa08cc6d142118ac608446cb4159818e0004b2d86cb0df9031e05c80c6826f241c19888ca818f031c000825d026604dc2e98327009e015c02880550846237c0ac91ff1b460a64abf90ef0462212413a899b078d09762118d70818f0c9c31480c701af1ac437240c78a160004193805300a2015432b825d01ae05cc6b394dd1ada1dbc6b8805300a2123c21380c71ae5097602980550739075e4c3832d0409035e0eb8ccb0132025c09b8001009e0974a4584290ba2142c19386290fda03c418286dd04625d1c81380d704e5097619380010a16013c02b805100aa13ec6d182312ec603c43f64257921e25bc19688f883af0004314850b0b2e075c27d805100ae097426341d7809e000428581d700221744099832701e2095c13897970b8a08b421387ec84e31744193805100aa15cc397839704e609c4a3c8da11b5a474c2c58d92872f18a4285859700ae01442e18de104bb197c6df42578ba2015c028805510b6095c6d185bf1709095e2e884270b82409c13841d78ba204dc099832708ca075c00f86dd04625d1c7ba885b2621075e2e8813708ca04cc00e8c091731035e32190a080030c9c31480010d621b9406b805300aa075c0ef88fb193222e20efc05300ae19c496841d780a6015447b8c991165035e00080d700de01d4193804f011f425411982d7062e0d3c205408d8f321e5a045c9531195021e47789531145000603d823f010e022c046808f00a6095c0ef800104b2075c489425980a6015c02880550d5e1e4c6ff87591215077e4c383a91291000619380d704ae3694037807504b201ec49f806f00ea0c9c0a580870002013c0298055212a174459586cb0466188c16b962925fe0c5c73e974f11c2272403883b9053e077c73093d50e4a38d212cc04f00a6015484a85d1165608cc31182d722ee4bfc741831713923db473085431d0d095e06b807b0a16194c332807b00a6015405c865704ba1dc47418e9904b2095c14b94df072d1dc60298055091e252447a90d50ece20e4b42893684bb01ec12e848f0edf252419688f484bb0c9c314805300aa3a0c12e8e931d22197c7544665a2ee473ca64465780a601544778c991145194e05c89870cde244c02980551c3a081206bc6650cf21ac406b8653026604dc037807508ca17142e58231126a0c12329c6650d6201ec11f805300ae014402a86530cae1abc3c98dff121625243acc8f5127641ec86a46af80a60154871869b122225f486a88fa8d37438c3de805300ae01547ce84eb1e5e241a32bc0870116023404780531226261c0ebc97303ae0812329c0d70cca1ac433c8075026a156e232962c8753014c02b805112fa25bc6ff8e511ea9035e06b86650d6245fc0ad816100ea18a41d484fb060a412432b8655231e048a1d4c6530cca1ac406b81ed00de01d403d805700a236943ac83a922f225221d4d02104b245dc33c86290ab61cbc321857307521a6c02685a72569156e0f6863500a601542ad86af0a36242ca5288f48eb301bc027813104fa1cbc6d293828d5f015c028856f11b60ee44a584e5129d194e33286b101ae09648bf867900de01d403d823f0c52021c045808d011e013c0298913127e261c329897303ae0714098827d0e5e13944b146539226014c02a90c7027213ec18292ff040a41242ea862b24a5035e33286b10cf2013c06e80d6873b261c102838b8cde387206ec06f00ea) (ReplayFast.packedGroup 6 0x221c46e88b91276253c412892709b616d44ba872e818f014c02b867101a6031c96888d481a719c4029805725a222ca063c0010ce2077c9b6887e807b031c00080d30002031c04680d71b4a00f206bc88711ba22e406b90da807b014402a803d01be460c44a403d80a6015c01e88ea81bf0ccc02980571f3a43dca7740d791ba0ccc4be408d80760c8431480d70076000429080c7011a034e4c3888b11c203261578f76811b032444a808d10f5032602b805100aa367471b87430f3637fc3cb8948818f00ec3148913018e2444290890b060203d43588919011b023471340c791a2000443c805300ae228c486873128161f0201ec8210f8a3e7201dc03d0076000402b805100aa0d4c06380c910ea241c46683331e96372c1578f65051a448a064c0010076031c029805100aa032444a88eb06561c74aad40c9800200ec063805300aa43543b3883901922384b4288d88193014c02a90d50ece20e43b186f92176222c9b78882818f014c4778919122623443fa876710725bc4487403d80a600f428980c7019223bc46887f522325bba064c001007a144c06380c9007603f439640c980a601543a08874818f000401d80c8807b00ec00080c900aa031c01e803b01a623bc1a988cd06663d32069c001007600f402a80df00a603fc31b94a501a503fe487803b000200f406f80fd865a03fa06fc05300aa21e443a8741112900f601d800101fa037c01e888b0a36220a01ec001007603f406f803d038a146c47c403d8076000401e8001007603f406f851900a6015417f87630f3203fc48884231c4e242a07fc05300aa0bfc3b186f900a238da06fc05300a2015448c889501be241a07ec03b0002095c07e851b007903f644a890700a60154a5888ca81bf1c7417f40c980a2015448c8895120e1c8c46540c7818e00042e08cc10b86032406f80fd01fe052439795511e6d03fe9b0872f22e63cda07ec1630b7618a40b2868b0b82170c32e865f02b5037e00085c10192037c0288ded1bca17cc15e8db681bf03242e185c1018e11bc8bb80511bda0004660812f1bd603f425380df095d03f6028814907ea0b3439740c98b8616ec00085c11982031c01d80c901fa04dc09782c101fd04be000803b007a04cc4ea8da502921cbc2eb812f12f90526321929681ff11bc2e185c1198218a492e80ff0c8616742d394032ad503fe2e192f10b8203fc8d0814902b2554411740ff8e5e49742e192f1198218a40288373047a0c4400c80ff2aa2175c27b8919112a23ac204865b055e1a7c7b3413781fa03242dd8001018e0af4000803b007a4bc43148051026e05842a185f31afe36e40af815d2d29058602881370be636d209bc0511b661c6c6e640fd8192170c2dd80010b82031c01d862902c605948bb868b007a0de407e813682b7056c0b081231cc646840a4413782b604dc32e8df0826f3b642f98ebc81fb16ec2e185c106f233042a180fd0cba198432a84db2bfe2074b9e872e81fb12b432f8f9e8193032406340df812e468497240c980a2000401d803d0b7617040648ca901be120c07e851b110637f448740fd923237f444a40df8b8218a40288de70a8637a46c6815f02ba1a2c32e8dee8193000401d803d0b8616ec2e0862902c605940ad91770d160de406485431fba19747ef40c99be2197476e40c7818e1704063800100a601442dd85c3019235dc75591771d4e0de42f98e8c8193032406f917700a601446bc40df80a601448bb8d7500a601443318d6a8193014c0648ea900a63a943318e908193031c2e18001007600f42a1848f01be032448c890b0a32468448840df90f622548d08519110d032602880550359031e02980552ab23a1c8bb8e830192031c74240c980760004314803d2ab2014c02a85431cc20c040b340c780a601543308e78807b014c02880551226261c102888b0e3a435201dc001009e014c02a803b276600f406392f3266616f42e08e87222e3cfc730955900a601542db917706f23a0c73b854312260abc44540c7807a00ec00086b10c52031c0648cf500aa014c73d95590b6e16f40b383791cc239dc1af887911de034ea5888a2819300ec000803d018e1a9402a80531d12032418085c68193014c02a85730af21cbcaa88e7f0b1652f473840c7a766190431485c119ea067c27a9564807b00ecb2092f324c2065c1a8403b8d620004314803b007a031c000805300ae0154740829701920c0468140c980ae014c02a8e810002031c78981db1cde07a46608e75007616e41bc80c8818f000401d805300ae015467a80c71d02330498585b90b7e39d40ed83791cde032610c8e8a818f000401d86b10c5200f60b181650c7d00ee320862900ae014402a8da31ae200ec9798cf51b8616e42df977080771ac4320805100ae01546d18d710c523c4cab281e72cba377cac780fd231a374c15e8d5d099e291c6d840018c52015c02880550002031c01e80c90076368c6b880d325e64ccca6184a901be4e62069c0d3000200ec6b8805100ae01546d1803d026e372ca568376826f015c01d8051000204dc6f180c7007a03240ac8dde826f00040288057007600f46b88d2f1b96034c06381491aba03246ef8257099e374c09b805100ae0154b528da2826f014402b85931bc104be34d881e81a7031c01e8001007603241f1805100ae02946b881491aba)) (q (ReplayFast.packedGroup 6 0x2c6a07ec64501fa07f432093650c8a00a485781370d9a271a09bc641215e4d943228029026e1b345a9413782b2039c5d38e6d18e503fe32280fd0d6a184c01c81370dea000c0a481fd0c82055c0388add01fe2aba0abc64102ae05740ad8a0101fe274a0aec0d501fe2e7a0adc64101ce056c63b92050b35056e3208159174e03fe33980fe82b3039ca9890a7163638843d9415793e2311461d85051729052635a86132d7104de09b86b50c261e0c40241378c82191401481ff159216ac671938282670e64170411382261ad4322862f070e19042d58105273504be0148a9b26e22c6a089c6b5070e19040018a9b16ba07e454d8b5305ce06e41cc40ff891e20a490f91fc81fb575c1e840f595c6037e5a68e6528961d34302938481af11cca7b40d3864a0d14098839502e205cca9d91c92ba9031e0a38145001a1b9a045c9750051021e1a383250d6a09441199291183201bc18b81991c59018e119857304fa1c0ca3a4057abc2183c692405581c606a2029c2ab202901463fc855880772b744dc80631439000601d880f0001013e0398840807700ec000c651000100f62e7841d06d2171201dc03b007a0154499403b807a013c000828900ae014c3df87310ebe1c4401d835d00a224ec45689531ea623d405c885080ab0a24000404f8e7a00ec028804f10e621fa027c73d00760144439887b10da015c02987bf0e62221c3af871100a2254c7a988750a4220ea01ec42d101a3fe4408878f0ebe1cf401d800100a2015402782a703a223540438fed25ba1a3447b85d5007a37d443f403d80760d742e88233183202e401e408792ba00e4ac9894e809f015c0288eba807700ec00180008077228c468804f00022344319805300ae0a9c325880f0ebe1efc04380b9122213ac25d890e8003000408988a311a200ec027c87900a205da000c03b011621b4000803b0116013c4458d4f0e2e1dec4b3404f8116000401d88710962225401c804f10fd023638b877b2239022e0fb808b00020aa4028805504921d0c38b8d4f0df21de439d87bd00a6015c03888972c6a232c01c88b90e6222ca045c2af00a20154046400180760004089805100aa20ec425883f011607d4046d6390c124612045c0010226212c01d82a91075013e02980511ea63cec38988dd20ea546201dc05300ae022c389870f20ea1ef4027803b0002217445c894f01ce37e446e408b8076000402980510116217445c8f53129d022e02980571f2e013e39884eb0976252a01ecbf51df100ee027803d119600f401d8001022600e441f88a300e2353c0d287170ef6330c069403d8226014c028808d01ae00f44868f5301ce4a3a01ec08d018e0c0401d803d0d62035c04586290226014c02b8d4f034a1c4c38b90750ef64cbca8c836706c607b4150832925e623dc18f8f8d04ea13c427785511ccd031e01e803901ae0234029805101be1d3c38b80c681bf00e4a8c80d4807b035c046804f0226246406f803d130d037e6a7871320ea54644ae40d7809e035c0898919011a00f44c38d4f0e2625743d680e7214e25ba01ec08b009e241c18f803d0075035e01c88e1011a044c46888d51a9e039c38987ad214e2362046c0011086000402788690072217c01d86b10116211c314805700a221541808f8d0a12214442c808d09b621349ee83b309160e6a046c11300760f6c02a872f03c6082c1198f1481170004339808b107e3f4c4a9408b811a014c028808b007201c406b80d48117013c029805112ba022c3b287171ea6232a045c04f01150236027808d0076014c02a8d4f0e1e438c4a982ff0652232c069cd4f0e321f5c979851329e10236000811300a60144069884a809f0004089808d009e212c06f93a911de04f448740df809e044c046866f1d2e242a06bca3112a5013e046804f1a9e1c643378674809f0234337800100ae014402793a922f22142027c001011a211c02788590ece270a046c5d1007618a4000811300a60144046884b12261adc2838f8d11de034e45189530eca1c5c7a9890c811b1744337803b011a0c7c9d480d3127e015c02888030f3210f41dc80d481a7141c96f408d80020234423889d0cde014c028917111ed031e7a980d4811b014c02a838a809f0004089805300aa211c86a884a807b141c18092de807700f408989170002219402880550076224471b87430df21c5c6a7804f130500ee01e805700a200ec38a870f0e321e6487186750d2a19bc4818993275200e44a28dff130500ee000886500a6014401d403d92f22564000886500a6014421c805300ae1c3c3de8156807710e44ac40018002015c029803d0e761ef401d815712f100ee01e86f9000200ec027c0390f2e264a01ec001007a224408990bb122d00f6089808d01720004027894500ae01444bc803d0f861e6421e83b912b1013e046800102965cb401d8113122e01ec0278979007a1f043e187d50da6596c0f68cbd28424eec397404f80f6013c09c9073180e35c4aac81b108364fc2046c0011206000434a90e30ce6207a01ec00100a6015c0ab403b8002239c00088c70002260c01d8891000200f448182c90226245c05c89790ce2037c4c98bc30e5e18f4292886a807b0004089891700a619cc1958fd480770004089891700a20154998870d0e9900060898057049a000401d808d007a1ac429980c712e6) (q (ReplayFast.packedGroup 6 0x18ac34683e92a4e03f20e1c1d103850b7e089840084e319c428a900d11a6405a0e1c6410c8a00a40978ae915e601c430d81c3143a0aacb6d8add04e21f043fd85f70baa173c8d085c52ede2bea138c0290faa49da0e1c641025e19140148ae915e62a6c3158191038507ce3ab951283872abc167867307f1064630d861f1cb21a8464e412f8c82191404480288227044c0e186450d6a178c354837106da0d1c6e88ccf0ae617bc1ee97728227064408d827102260d1cb728003005207cc097411385be000c35a83851a1e0b3408984030c760dd216fc00306460b360ff82ea84e316ac0c8c6b50c82064413883472bae1aa405f8e2c84e3064416683d104e10b3667a837102ce3b8a075c5e91a1a4fbc07542c58d6a38b42f08d9a82270df408942c18d56120435442bb8526501213cd505057209e2146d67f0bde1914251944104f314bcabb42758d6a17448fd92a71c5a53d43544271838638b2134cc332459096628d8484840b01c48788204835700a4184820b165a06944e340f383562f9c578825918fa09a40e880f3005109a612c8c7d007231c4338944b15e1097619982c90efa1d4436b836116d24cba12bc8350da650820d5c257035631f412cc0db15e1095e0018028835731543858c75019a06ac4b4425186421dda126c6251181055e35881568497011c55b4249a10a183c84d4247a29a2a2a121cad3066e2a82000c001058908f60008454845f000413c421180023b5a103c0010d8507a6000923e83cf000435f41df80021bc2004c0010011075e24086a52c5d073e15582b314a106b629681d283530ee40fc8ecb0c1a183c2c092d3240d069ea2581f92791063e9388498829329f433a877d223a068c40186f9055e10c40fd89f9211e48b41298ba701c601841908569064229f4157896d18ee0524290851118e619c480d8329100619d4369877d223a068c1d1835b044e227c3bb85d50bf2120c24983bf12d1052663b832114fa31142478af303f6063c3388c73027205245ae418f855e45ba0a4c2c9055e09a49b38148831753e401441678b5603342d641658cde2e320b1d67902c30ed451d415f8a32147c5ac415d8d1a037a0acc19703324bca07ac641032214bc1bd86632139037e07a80df02b203cc054415981be0acc05480df01fa16c4038815906ba0fa426c8d85237216b20acc0a902b20d7408180fd076e02a4a188a790b050566571815914e1037e06f80a90c8203f45718abb1cbe513403840df81fa037c0fc83b70b061f8c3a88e65164e02a432080fd1cbe51345b04159855e5a3c480877527f5055e320945481fb02a407e9595025104ce1a38b15010f0d1c0438bc303f903f605480fd026604a4044944b00522f0c9b24149ac6e3fa2099c0a9025203f409980fd184a03447028b36826702a40998a7f0556092c10f968f0e4e52bc10482df0bc6321cbbd413394f24f2a094c0fd159604cc56b812915f504ce0998afb029226cc0ab81591fee2bb20accae300ca203c3ed85d300f60c9c64a860b07a5055e09983a10d662bec0a489b3093e22da0a4cabb056605241d08b570d66193c40c877d06ce068ca214149834a1cd47f2413380062bea094c6d515c503f6084812901fa033455d40fd95c61ac4320835d0566515454a85a715f203f42b7813300e2568c554814915ae5a4c3958558829301cc0f69784826717441598ae3092250c45549655063e053c56b412981e6042406681090d62136c2da812397da07e42b7978b164d040e15582b3149103f6b2b94311575033626d818c81532bf4023ca5f289500be0d293368043040c0108047017e3b1c0608f63015226146e28e23005e461c37186e10e42090c7c080cd1cae048c0be968301fa15041ae94651dc61372066c10d1f4d00be7b18dc5047e091c27091271e01008600089851b8a01348ac802f1e02388c0108fab019a3e4c23581570dbe1c7c7d3810d023a395c0c58ec7230e032c26780ab243a1b8c0d390c91ec608fc1ae8277057503367d3804d005e388caf58011130a04748c3813307c1008602680110042145c7c94021930a57ac026800d005e03340108d0f02923e8c7d3811d2a6653040b68511285a43340cc86870eb613e422c40cd9c4605648c34021809a00440ae802107c23e4a010c04d2bd63e2c010800d130a37141c881591d8e02ac0668e950332051483e84df1f36119c2198cc9082d033600089851b8a013400795eb1f1600bc71181491f46056476380ab072245647808021019a3e9c08695331cae10b403386db0252073c7c090c30009057623e84731f2605247d14159823a3e9a0abd0cb1f4e04341038e5682930004af58f8b07220114026802f1c4645647808021130a371488f86df1f4e043472b81ef01961b1a099c45d1f16371423b84711f363e8c9898393248e447a07fc6dd2aad03f64c281171b8a46dc37f8e22811703f43228641005203fc0ab815909761904322802902ae19c404586cd1459022e32086450052056c309808b16ce0aac0fa93af168e4c8c39f90750265022e3208645011503f63228641005203fc07e814902b7271c4ba89a082931904322802901fe03f40ac8157029254743e09075159243c20accb5d12ea29f20a4c64101fe191401480fd02ae187c0a4415796c625d453f41498ce220843e28f55024a0c5409bca3d12ea) (ReplayFast.packedGroup 6 0x101c6918059196634b468e8d3301960102075c025022a046c02e804b004a042c09080150d0619dc31497192b92176202ec025002a18a40908cfd1a6e16bcadc859519be0864675405982420454657404d81865ad2012c02501d6343a012c6292a8d00560128d51004a1854309801500ba4e34008902c802b013400a80250c2618a48de85af1a4e261402c90ef08ea593c889913d04f2409a026c0250c5201342d781679a6e02ce0908d0e809b017401286150c2616749a380c1009a0044107405d804a56ea02cc0690d0219fc69883eb1a420f0c74e95e900662eba012c025002b002c02e801500b2393c8f34025804a02cc30a867f03c246742e340b3816606d40b38024816706d40ce80250d0218543098683016603041fe840d0b4a3f1c2f686830cee0e1c0eb86150c26186430b83371a16562466381de816700940da8681016610347e340b3804a0ff41128179036a0dbc0ce8025021610342078115196633446968ceb1a2a348c65782e501660a1c230823c844b06d41b78259004a185430986190cee185c1fe840f26861694160847b0902331c0ef8d32836b06d414786290d0619fc03291632c3106d693382930c26185401286290b560ff42d2419d833a0964888419d86fa0094075c40f1a0d009601280eb2bf20ae412140eb86a2009413a83e90d02185430986770cfe090c0ce80a3061206d469f82fd1f8e077c16280ea833b090c11f8d270c2a19fc7ba86130c3254140ce955f067e16142d090b303c243fc6708cf7039a0d7c1b48d1905060bdc1128cc50e6606648c787871a7e0f6465b436986de343a1afc62903f22aba19fc629005208548138cef0b16350a0cec17906ba184c33b868d29ea565c3558d19042a06640ce833e86a3185433f835e804b0d4430a867f03a200941afcf750585009626b86810c2a1a0c33b867f1f8e27040e38487093a45ec402802506fe14ac4cd82550bc90d4638081d084eb57e4340827507ee3f1a19bc6810d0619dc30b8387033e065c1af8d0a84eb074412182b90d02184c30c86830cee18a4687836f1a3239641b48a9b155e0cdc58482c106a209d21b4cc9b28950d7e27f81de86a305e41ae86130cee1a34a7a95770d5234640ce819907ce0cfe65b8cc519de1ba4143833e836b028c04c80a50c2a19fc87781b48613185433f95c485fb185430986190c2e109c66341df8c520fb20e5c78b03bd031606281ca84b3185433f8f74848718a459e41b5a19e1712084c22d1eea40ba068c329024a50e2034c575253e25a454686390d1a1d2c0348acf0c86034408485071596147ca268cd5102504260848ab30d1a335454686390e96034435b84d9182504260348acf0e96190ca2680d181a2512c3a581b504b20bbc08489690aae1ae45698071151a0bf41848acb04861a24585424395a60d443a5932d04864bea184c74b0d720d4431492690a1226ac996813d15410bf61e18163094e0c24a424259836a09640848bc5179625a428d8b1f0c721d2c32183511056175417e94f884b309640848ad3167e0b240688201021209640fc8ad284b3096419987f084b30344a258a8c836b01a459d810906be09640348acf12d230c431c8c11036a5e7c4f441b58e9601a46148c3106a218a493483250886308c19496d114aa06d212cc069159e04240348c3112d22cec6148259178d0d7e0848069186230a44b4851b0e962cec35c8bc7090a2b3a188c1ed270501a6084806901122b4a034c06925d625a2034c58500d215d4b5b40698e960d7c191835125ea1ae431480d10ade01a417586f30a0e0c444b4836918022ff44ef84bb1a490da627296db181901a61af874b0d7204242c283510c520344038836d18060da4610926913ce4c74034436d80e21d2c35c862901a2380c4f3805700d10da6272896886bf03442c48089141d0d5e9bd901a86a30d442ba8ab301a21744507810919aa46c21a8c5d106a10c46188896886a315d43a5818d0d0e1a14507873703ee07fc1e1816328b23bd2198d0d904450c4656296d9158d0c269da8070860b0cb43da430181ce0e0a169d33120ea564a168c4ed0ae65d3a114c5d107b5070e5068967132d064616a9776811f0c8402c806f00ea023c09a81310815038607081d0825f01c489081c481c3000c00482a701c20c9c8f586b30a1e165c8dc8649025e16a4afc412f8ba2143c35980390376358ca2180a50bd608b477c40e180721a340978b5701fa192c4078923000600e40978b570c961acc070412f8ce219343188633276250dc514412980061b42070c00904962114538402182420082004c0e1038600e409780090c56193432586710c0a203c56b81290fb655d2070c12f0c82070c01c8afb0ce2002456e864500521c1c0704009825e03840e180390c820a2485786410c8a00a42b7803915f619c45798a9b118a173c315978f15a2127c4e08ac10f2a200c80592c30ff21be416982cf05a20eb41dd83b10bb6002455790392262064403082291c6e2872097c301051204ba180c12f03861acc309830105d60a9a180c12f01c2070c01c862b279607ec6ee92af14ca299c512857b096a19c48fc42ff838e159a070c6410c8a03840148ae9281a2d4a175c50f0b2d0386315864f101e0a240e186b30c8a184c15382eb0a1e165c08480e12d1e05842ff40e181c229d2175c1c30072))))) (q (q (q (ReplayFast.packedGroup 6 0x2a445a082dd0c1a55d20a1c28901c201a407e812316a903f607086330c96203c3a48df915be37745754025802a074415381bb01c2143c07e823f05d63d14b2894c1024a01840a186330c96203c40c875f0f565c040128ddd2546130c02e825d01722e5a012c633054e074419391eb01c205745758ba1004a4f2a0aec6330c96203c3c7881904ba058421f8ad482870a9c0e8832723d61744070850f02462a445aa93cb21f207b440780dd0e921d7c1828b1082470edc95740fd81fa041c14481039fb6040c963410781c22a445aa9007144d03f60e882a703760a2407e86330c9620643be880f0f561d7c3ed80e1020e0edc951858300ba3bbc0918a1129a62a8a091d68f04ba29b2083cad52d1e298a058c3330c66192c40c877d04ba2844455886106c25acc05882a30421040e547968f144903f61da85fe81bf005440e8517074a163c18582f8816701a4001824b03a202cc01c9319051237747738bce816701a4001805d01c2092c95187b1102e43e47f88b2e81530054a39405d802a03f403480df0286017412580a9016612342498bd117d6561c35b90cd16f2165c5248259157502a606f814317ca01740ae80a901fa01a4059824b076e4c6c5f5875d082a456c23984ab1576050c06f80b303f25caca0c8b790542346c08140df8246041c02e80fd01660c9403481bd0886035462983290916109406f4243899e3e3a0dec10701fa01a41d9842d00ba0f0c1778123020e10b407e8069094e12347c3412380ba111c059410780ba02cc223805d016629540838b930ce603f403492bf1869041e00a80b300ba1ae48668c47127a0c9407e8069187e0bbc2218107065228dc05440fd80ba03f426a818d02862aeca28812281fb0174066814317ca0fa407e8beb0a361a3429a805d09b6050c1f480fd21ba2fb42d38fe08287050c54a805d02ba02a40a181bd0192285a0dec05d02ba02a419981431eb60fec12185d5037a54b4554424384ae4b720dec14315f105a60eb82b31209050e02e815d01b602a203bc32d0aa900960f691a9136e009202ec015016605a40a18103064e0f7c2e88077051207445ab95df0c9602a440a87eb05662c9c8c4805d048615cc2ea835524320ca45bc892f0049050e00a807703a22d5c05996c50baa06f419385d12bbe02a40a18243002a01dc2e880b303a20c9caef80a902862d5cb6285d52b2a0914a968af8848b01dc5ab864b10321df488d8289276d090e00a85d1016601dc0e883272bbe02a40b48bed2a5a2de49088aba837b01940b4c00300ed059e87c880f0ebe48640b382fa80ef2bec0fc8077189205a41da95b515f505a657d8077189203f433786750ea20b6c30690650772317a03bc2870ff209d433780b300ee06f42e989cd1ea207b424185f5031608b40b480e3245a2bea0dec2750cde29fc5298afa80ef0eb403b8bad2e562bea03bc7f904ea1a344bd80b30642090c33c828b051e06f4030807700f6111453f82451976061c9d5893908c909161d6821f283a2bea0dec28f0582090c33c80b3064209d4346851112f647fc0de88a9048a08e4053813105ca4c02122c275048619e40598511051e0b0445491ff037a596c53f842112f6062c9f385f717de0a84172833b182e09140538623078216a42f385c6837b596c53f8421048619e413a868d12f602cc0de823b03164fda0dec321037a1af47ff8fbd20e506f61909071037a04d44c4924885830eb413a84830a7217d4b5185d52c4200a2147c0b304ea273453f828f04760b042ea85d724ae00a424a82c5090615da172c321035e4b62162c2430cf225ec05985310f965894194826116c62fbc86d8afa8583090c33c897b016617d49f3848317de14c43e5859900ee108420e826104a10a3e121867904ea25ec0598cbb031617d49f3848317de14c43e5859900ee107460b418b8baa175c0c5428b848619e405983210ff209d4288828b001e00344408e3300ee59bc01f84830dde04c422c85f5219e17542eb823903150a2e121867901660c843fc897b051629fc8938cbb27560c6409a92ff0baa4fda145c2430cf225ec059807b04665d1465d82a1275617dc84a85d509410a1e0eb8afa84eb317c07e83e9147d09661db898c8487005486680b2833b123403440b3854e067406f80db01660acc1538afb152a3ddc06f423d924201a2059c0b3054e2fbc06f80b3164e2aec16489d90cde57841254225876e01a2107c06905665bea106c31f2ece0c5c163812507e20b6a0efc01507e5075e0fc968c836b0024b4840b381660a9c0cecafb13fa06745b18c5f266a31ca0cec0e718bd05e696682dc82cf175414540b3831a136405980cd00d2057405481670bba314a0b3c15d015219bc066813ba57e01a2059c07113f62d8406a979f18dd0176593918917d901663069460808315e400c823b05aa0644b159308804b08cc2e8831f062e2104b2d80dd0275005631481670b66059c00a840f0216341a00ac0251a6e56ec02080251a76005467e8059081a017202ccd37004b009402c80b301d7030c2a9820c80b3103cadd4025804a010400a867701d61a04090811b00b234ec67e8cb31a6633442b280cb04fe11b472181e9099e348a075c0eb016734dc05980eb8c5203ac20785b281d7010400a8d3b19fa01762f98d2c8083009402e810b024203ac0b3840d07fa) (ReplayFast.packedGroup 6 0xe001829483a7000c0e940fd800603f20c5c003031506ae00181aa859b000c1664137800604da01dc0030075022e001808a8877000ca594149800605220adc00302b50e6600183988873000c2a444358006168a202c00308090f2600183c88867000c5914029800600a2215c003159110860018a0a883b000cae3441b8006313220cc0032e91105e001946c881f000cb96440b80065922204c0032975100e0018be087ff000c9ac43f980064daa1fac00311910fce001886687e3000c4ad43ef800626521f6c00318ad0fae0018b5c87cf000c5d343e3800631da1eec00315e50f6e0018b7e87b3000c5f943d3800630ea1e8c003168d0f2e0018a6a878f000c56e43c5800631121e0c00317a90efe00189f0876f000c50043b5800626821d9c00315810ea60018aae874b000c54d43a180062ba21cec00316590e6e0018b52872f000c53b439580062a0a1c9c003149d0e2e0018a86870f000c449438580062d9a1bfc00317f50df60018c5086f3000c5dd4377800631fa1bac003191d0dce0018b6e86e3000c636436f80062e521b6c00314790dae0018b1a86d3000c5cf435f80062c221aac00314590d4600189da867f000c4e9433b8006281a19bc00314f90cbe0018a1c860f000c4dc4305800627e217ec003138d0ba600189f485732ea484b42ad861e4bc2153d0c700b90a261598b2e81ff261440380fe81df0294077427385560acc526426d8566288a122c5cf07fe0efc12841d18a1a0912094ce5d0ae6266cacc80b904665d3c070855f2e89038618f82b92a0a0984063c13f062d02ce2e8826d07de09ca001c2ad01660a9c09481d1002a03842e886eb00060a241748bd721f2203c3df80c7017217f402e84130ae2147c5e740c781660a2400182e91642038406342e981660a9c09480e10ba21bac1449289169218cc32588190efa0ba48e08b9685d32d2431980b92a4e0172156c0b30252000c070828904962d0461e90f928de175c40c85d518721df4a9691c1172102ce153812901c2174437587050172017433886d521fa02ca151c5d3063e08cc0208cb0845b13f402e42099ff20cba0b3cb0f1f5d031e00182a70c92031c00186330c92019432585d1101e20643ed877d05465e7410481ed197a470455f81671585082632480032f3a0b3c319864b10321df44068753102a1fac407875f0ba20bc41a995a5158651ec90c918905d2175455f8209045a56a2151c6330006192c40782a303ae2a7a151cff110220a9c00182890c920194156832705450ab6324835d05e20d4c319864b20de203c0e48ab0854719241ae82f10ff617442d582a3055a07e417e81e12c650bf61ae82f106a62ac41999633045b3d641169266855b0d741a98ef321e61b62151c6330c96203c3ed864906ba0bc41a988330ff607b48798ab1154640142bf8333056617ec21a8dfb225236ea14ac1f9137108d61d9806883a72e7c6f98ae8835b13540c64025804a1fba0b6c35d00c9057635a81598a220c9413f401d803a025c11a41458eea1dcc3df8ff925ee139a07ac66f0a322f2440f860127e5037e09a82330ab658b42e481850ae6553a05cc1390a1608cc05c95d508320c1c13040c7864e0192061c08f2cb502be2e9850d02b9002e26c800b204a20bc08d800b1b0a101c182400d85660cda005cd850c821adc00583fd1dbe1a9c67a93332cfe037c151400b905e046c4178d85007202bc206910b022a030c4c2800b001a031c07a816d02b22ce40a241598a9e3924b074145835a0634156803900ba19c432086b712e2344c0e981452896265a0a2c2bd1b4d03d601c864102b2539429190290289031e0a58e0102b20512057c2ad015e031c2248068815f20bc0d6818d1f620a5435b8c0b0a1e0dec2898039015e398c02e8671022a3804092941714de24b2063c6b718160a54344850f06f600e4057852d035a398c41780f50c8204540258e0103a60bf406340af835a49540d68e63055a150422492551e0a363c7848f0d08c202ba19bd41b212d06b60d682ad8072190401882ad040506b60d680c1035a134426c818d058506b64cf833706121904135833b035a136458641ad807214bc0d6433b866e0c2435b84d91d350cde26c86b7002a0cdc034882f0abe046c910433787d22612184c68529f90c1635b8c0b07850bf60cf8039028e0d3428e42f98be64aea175cab914be512c55c4055a1e243d40f6805485cb00e402e4015802a0baa16cc01505b10b1600a8402858300542cb42ad802a1302151c0150e8d0a3e00a83ca851700549674287802a10ea13fc015210109d600a8d4482df00540b74267802a298212ec0152199096600a96c084af00541b54245802a585a108c0151c0506f600a950682c300547c6415d802a25320a1c01512c1048e00a8266820f005482c4103802a1a2a07ec07113722abca8e8af281df08e419d40b381c243e4ab9864a8163142402e4025816601a4001802501c603bc14480b101fa040c08340b1851207442a082a7029643e440688191ff21df4058810728ba5c8c234833325ba09fc50988b106c611b41568181042102c60e88541054e052c943810328de11a423680b081df038400182a700d202cc01280f10ba203bc23280e30512050c87c880f101a20643ed87490f563fe43be81231bf24b742ea91c1193a0f12091c2890246)) (q (ReplayFast.packedGroup 6 0x1aec162802500261c2c0a9c33f0ce602f6183839926da10ca012c0130e16009421581f901f90096009870b0b660e6405e81ff015e03f4012821a817b071c7588153130a3642009c0e3017a1aec0e0850f064a538cad98121002502f607194e3016e038c05e94e3051a135c05481ff01521aec0ac85b30856476411d428d817a154c20a4279874207d41cb423b804a3c1a05ed4e320f202a405e849f1cc502f6a719079017a1aec28781c11a2612ac22682748177026422c4013871a040c05d8265002507f60fc80b908550746a328bf5095d061e1fc83750a2a0dda0aac3a107364db41cb408580da0ecc0c3808502aa07f41ee81d106bd07f624d849f12fe0fd414694f5005255ec1ee81c7079e3b220e8c63725f6031460e4127a9ea049a0aac0fd010a00ec1e38483022610744674085830e01b41d986bb01fa021428682fe810b00ec1e3832f060e0e840428235038e0e02042c6bb038e159c13e92450f5e1ecc3cc8719265605542718d8b010a3b420c3c0fd030e0f1c0d18113065e0c1c0e8841d11ad074624183810339061e03683b3030e044c183881f1ff20e941af86390d2603142e7895503a20ea20c3c3a505ca068c35d811307ea049c1d0834706920d2c1d482cf03fa061c1e341fd8a1a41320c3c4b7199e00a431e844e80db03f4197806d022646c40368329024e0d7c19983a4824f002473541138cde19c4172835e818b0d7c2ea85d70052108cb10408d8eea4474197406d80e20c1c06280fd034a044c1d4808d00da00bc197406d86ba0cbc1fa866f0ce20d7c05881f30846173c0a0813f045a0abc31083c9030e171414c823b1c5a0cf400f806d08ad02361838071034a03f419783c7011a4d8a062c07106ba03f41978125024e19c415781f3078e00ec24780c519f649b465041f38162108c224412781fa0cbc183802f00e1044e18380fd065e19cc6c186750eea1c6433982f300e2069402983c706ca0abc8c082f726c503f6183803901720ea407e83b31b061dd40898673103e438c172812703f9044e4b3807081fb097c01c83a90ce603f43c08d830eae1f3c1e380b9001207cc05c83a50d6a333c08941f385ca5d640384113805202e435a80390752114c35540fd81721ad412f803907520c1c09380fd08ba1a1400482d9005234d41fa80b9074a00e41d4811300120c8c35a827907120ca4aad81f30ec10b66b3f971d05b25e3222ec0b90d6a0b1207ec039075219cc40f87bd01f9097e01c83a90ce602e4183881f0f7a097c35a826701620e840048127236a144c35583a5065202ca12fc0390752097c1838d830eea01c44b383b284bf02e401c83a90ce60c1c17280af024e0ecc12f867487d30fa424b4069892601a21e7c3cf00d1116626f853e88ab137c29d414789be051a02ec4ff00b91126280805c888f140c02e442388460172213c42700b904fe09f805c888b13ec02e44298852017220fc41f00b9110e293805c887b13e402e41418282017209cc13900b90f2625e805c85f312fc02e42d18a16017213ec50700b9042672e82d081df2f0c17c40d78ba20422069c1af01a5025e72e827c803b025c077400f801e0072026c40d0099016e02d80d6878b1744375434f864210f2188c23f07910c0e0cb8b3285f30c7c96a42958d76121a145d5d7060504f658a881a816719cc7ea4039817204f401c805d178602cc014413d817200e402e8671018f2f0c014831100e502ce20e9750807300e49d480b281730be405c83070ba20d7c14a834f018e0ea41fd83b306460a2c09e42f986be19bc3ca87f90fce00a431a856f0bae28bc9c182f90bed0d3e1af8295088a4ea41d495ab074902e61af866f052a02e422284232386120c8fe40b9878e0a541fa80b9075217441af866f10061e643ca8775069e17542eb80290d82104c20e8885086e01c42f980a922360eca1a7c29507ea02e41d4835f08860d3a14ac44700ba0d7c337881f0f7a174414a85d700520f1436044478baa0a5602e829506bd11161af85d50bae5ca40144443815201c4247835f04420f72063d3bb063e0d7c33785d101661e541458831018e0eca1e2c41325fa0f721a7c3fb07650a5651c83dc827b04f4038425f8ece07f6b8083a480a7014c01483a90ce61622029c23f075219cc2b9842b00a5066e24783c6827b04f41ee41958052066c0fe40e18bc6191401140c7a5ba0e92062c6c5060e00ec1d981a5050a0314a008d8681670c7c2e88233032a46a4b2d91d5017602e405980c7103638b41a68fad014d031e1a780c681670654b2d85d1063e475405c91a90466097cba780e10165097e1e282a10466174431185731cb200a4194816b084e17242ea85f70ff21fdc9a68ff925260dc20cac5d1032a1bac05c825e832b07b45e18029197a1f7c3ed87f9052a065464e8087017217541e296590bee0acc1ec4295978608cc311974110060bc42d58d1084bf0a54119831f04be157c817425f84be110a14ac1ed0c4615cc72c80290652437c14a44438ba21bac119831f2c5a5d3c08480e10d7a0584279831728ca0b0a1e2c3c7077e0f441e980e7266a0f1203bc077067d07a6bb58ef71c1a38fc7568eff08d6032c26781e8882310447e1806885970b2c164836a888312d41ee443f88564c1a0b7c5d302dd0806100835e887b0b5c49c429586be0cec210922906e1) (q (ReplayFast.packedGroup 6 0x3fe401e84130b8a17543488639073500f600d839700de005c33886750ea20dc406a8519201e183c9c740178272005a003c06f00360c840c8801700ea02640dc803511fa125401480070102125403786eb0c8e0e8c113801f050e0e7c01e4081892a00a433882c70c4600f41d6856f07fe1b3a03ac06f002e320c03780f506421bac03a817102e602dc03786eb01ea01d405382610202068200bc06f05a2020402f80930136027404f8017015e09d489d408186420b44081806f01be09d4051819101b2020431282f9062a0c6400f82972541020619082d101b2064400d805d088e15742118173006a0204a3294d8814709d419082d100de028c221824d00b9037e19082d1020601bc07a80df084e02bc2238481287d03d6190823906320c5c31195cc81bf0b4406c83210322037c01a94d92756007c18c82a71996272a06fc6bd00eb06bc613406f864201d409c82d10322040c06c80df084e03d402f806f036e00d207ac32104725b1a06fc2d102720c8405784470d3a54a206cc3c90852111a03ac671003601d4014856f087d023e00d8064810b05241ee407580360384032406f84a2007c34e82a680c719c49c1401b80360c842e880c3011e381cba28087222603fc933804b069a04f200dc0630152006c098813500de0ab400a85d1002e517c804812880df3964031801b02720494054806f0f8220cc2e880df1832104c2ea873106e2092c96e839a80df41d40318039058e006c05493170ba2005c06e965a80370c8460a8063003606ec603401b80c602a403781bf0036005c19088c117ea188c1858f3f2f2d01be031850f2ca2038c190803500360ca405488c105ae01d200dc32900de018c2878321014606c40f28c0700365e34595401b8036038c19080630a1e00d460380758872018c0548017212a247416380390baa05e41b884212e8501be031850f064247a4031850f0152005c03a806f054e01741e4869880df018c054850f023d018e03182d102720c841198b2b05820c5c02f842709da1af2031c06300de19bc19085d10466425437583170316188c194870300721534042406f80c60494037818707c643748d593bb005101be03181250cde036460c85d500dd03660318125065203d2037d423103d018e08482d100c61af4160406382120b4403780d907de0c848818062821319c403780d9064217441199095062e0b1c194810904020dfc0f6931f203501be09380d9026204e411985730ba2025cba785cb00de5e344cd965a81b3049c1be80290ade0dd41f780d902561fe43ed84210af904ae119834f0ba217d4b9085d5054204a60c2891c824f08cc2e8807b0a22097443e86bd04ae0a2a06cc48f06e902be09c82d1089102161ba83d909620e12012c0850052003c52b8024810b003c2d582cd022a16ac21586f6810710641bf84092361009605480fc80270d7c073833a801f00940d6800f07e21aec0e384d7010a02bc02580d9024e0c7409483710cde004ca2283430d5a0552009c013004a06b41cc800f07e2071c042804b01b2049c18e812906e218e428986bb2886157c17483d302560e2418982a104aa596c041412b8652204a094c6bb001214b4a7a89eb014d049e01281ad001e0da4339944b0741036601284d70096004c0d68399010a003c35d81c705d20fc41c08565093a09f4095812706d225541b840af810a009435d81c72886135c0d6800f00260ba41f880e3244a157c47680d929ca58fc14a4085801e00940d683f1010a0dc406d83a0810b028c04a852f024d020e1d0839704f24cc4024c7092645003e0098025035a0e640578433001e0c1c99890750092564c13e4049835a0fcc26b8fc502b641dc01484a50675003e0098025015e06b409480e7010a0fd40e38083063a038c0258049001e3f1c0a3812b033238bc2158150825704ac05341479f8e09f40e381ad0d7614b41ee835f228a50cc1c4412b863a1aec1a18146801f00940d680130092012c07383f5015e10cc35d81c728860c440948083063a127488583f7056e029c00782bb1fc6167c0958028810b06b41fa831d09ae071c35d80850702159415b83291ffa051e9e8831281071aec0e3944309ae004c9368083050a53141c080950132100422c827c8253004c05790ed0026009405781ad0252039c0e3839902a606b41d48125032a051c172816506bd065626b86bb033257bc344830282a7135c6c44129802600940d68153015f00940d6801301fa02bc1918025035a004c35d80e7038e0654150838907320ca410d81e7067604a431c82c9067e41dc847875728c104a605781292351079e00981ad09ae071c1f981e68437039c0d680130052494411a833a832b00940d6801301ce06543fd821b005208d47b7833a846b06b4014801305ca19c425b86cd0731086e0ca8025035a004c05780e709ae071c1f990770676079e1728009094a021c64b82d8832b039c83a8025035a004c001932f0731056613e82c4817b079c36d402580261c2c01282e9060e056428683bf046a02f4b95833e817b004c385802505d2056428683bf046a067434283f3073202f4043833b032a54b411985730bce5d3c2ea8d7d0bea104c3fc878f086d02f60ac827d0ce2004c385802501790566009870b004a0e641838159043610cc0ad9331005241d407090770675086e35d82c482b3) (ReplayFast.packedGroup 6 0x108c1f3971d097200a41d696ce81370f6c1b584b106f1022e04580070751025631c8673103e307487185d5012a0bea04bc5cf084615ccb1085cb0baa087c6444095843e2e2a045c3b3074a0cac339881f0166438c0928fed043e022c05c8015180e21f40d18b7681170ecc1d28673065646c41974079874e08ba035c66f0c12017c8ae833a80bf19bc1bb4051875a0272024c19f08a900ee173953103ea0db201cd0f1007a0b82011c15d002b008c00a8673078e0e84220805e80475e6c00a401d8c12012416d4015802a007401183cb078e00e43028609199900e601183c707964db41e8402380ca001c01c803b00a2181430480e1004600a42ea85f70ff21fec3a487dd05ba16341cc405180f20144035407983ea4004037d36d05f901ae8b4835480a301840fa82c900de0ed4af083968077019416f9145065e028c00391cd01020a14183803b194e07dcae9403985420b7c20b4023863a0d1c0458022803b00541b783a906da07d4ada83b906d1005e9ea83ea802b005c338801500722f0c3088028802b0dbc1d480172b261eb41b484b7003a07143598015007a481a00ec369002e0dbc2e8867107720074442971f0051005e17285d100a2005c18f8bc30466063c2d5813305e200140d58ec71012351a028c2e506de0ea40e28051020e0b4401e838280a30ea40fc83db23ba0142031c0b104cd010665881d91fe500de0088037027e0d1418f8c14806f00dc311801123525d3ca8240378022006c18f85d104663964868965b04ae02c42af401386ee0dc400990a6802310e4035801128ca006c11985d10dd60c7c03c91a91a5607b401b804119764eac00f909501de0504031802880f301ac0088bf50652006c119816b220e00e4311804f2f2e175404d8c1d06e20dcc785837c80d70044a328f712e89004600d831f2f2a30642de80112e8a035c933401184665d9c16a82d718325e5423d831f062e1744375806b012a04fc00880790c05004603f80112f190256119976705ae3064bca847b063e0c5c2e880972ace409c2118d2a80d708ccbb382d7063e0c5cbca809500d6559c21493aa813b02c4211845081370cec17e84b106a1023e0098370810b01a4038401980320b5482f81db261e559a030c1f506a9014e19782f300a5017e9a983a0807b0cfc0738368806b453c695400980be143c1688671007a002403080352ce20f6201ac2d10a1e19c401e805f001201848068007006a0214b3881c4810b19c419682f503fa080201ac6710cea1df43448685006a0d841bc835f055215541c54061807a001c168836904960dc419680348013143c16886710cea1df440186d30cf60024030808504960ae406a40858a1e0b44338805f00c200f4042928507b10216338967080c3143c1688671103e1ef401e805f00c215c4217937e8103066c0384061891e035202fc2d10ce219d43a880070a220f1c85b836e806b204c9358671103e3fe44098601006900f601e867b0a26002435583290a1e0b443388685000e1a2402f80610a2a0f640e2855500e1018616886710d0a001c34483dd07ce1554175405f8ce219d43a8881f21c6017c28a83d9025e08141ca82412035017e17591b1066d00f6287818705a100d6342900f0d2e1754ac84025833a17ea00ec3b92ea1001e047801d004a173c00b825d0d6a061c2888007024a403401e402580de009402f8035064205dc1c182d300c2038c09c82d102e900d601a81d70ff1017e00e838500de00940fd805f265d01d6070802880bf007403781fb0ea2106c44d4035aa8a0f42012c025003a0f7420e83a1078e41843d587cf00e25b6c247802901c24de41af4025803a006c037851104ba173c35a8017000e04940c383ff09ce1f04394843907ba0e941af842b285e4d14155817a803b006c03280750b9e026c02f850f06421a3433c81c101a600940408573003a187c16a8fe3006a4a0c7128458806b143c0e0801b0642154c042830d006a0272042c1c10a1e0e244ee82b0803b006c03a85cf013610ac0ff850f004a15cc33c868d00be034c0e080812416003c042801d015e4a0c1588ffd14b216cc08c8e0e815f116485e8481228a17341878bbc810302042b2409b8136006c051c065013f0384012409b86be01bc0fd80750b9e017c33884210311024e2eb8028810b006c02f809b0126021404ec50f038255b48b69282810b0c8418a8329003619bc97d808505d5024e190850f0036024a04dc321062a0c6414b801b0d1a017c772809b03820d6204dc50f017623f202fc50f064204e400b80d90322017ca67831506320a5c2dd80af088e110c17c887701e2007a02fc3210272064428780d90036189416b844700be007c049c03503820192040cd1308b101be00d8065003601bc00782750b9e0f2c1cb81a9065d01be04d848300360274037838b01260e5c0408355072a0e1c20580690a22091406880068137006c1ca8093013a01bc1c5851901020e5c04d83cb0a22001c092902b2369026e00d809b01250276049801b0b9e0f2c205809b872e0e5419b851507a9024e00d8397072a005c2e783cb08160ee419b876d2a7e1eac20987cf27b202ba040c01b0726006c0b6403d80de0dc400d8397002e00f401485d727ee1fdc7fc8f7f0a3e0fb201ec03d00eb09d4047403d8ae60e840378371002e035428c8671103e)))) (q (q (ReplayFast.packedGroup 6 0x3da02bc0ff03fd014e011831f27564e72028c02303fe50940e782bd19ad00f601181ff284a073c15e8eec80770894adf403780460bac9af8a92805f00bc01d803d0046092c06a8f47006d00f60288053007a000c54881570b4e02245a8403d8046000c028803d0076014c12580d5034a055c2d38e4d15ce5b5410584db19d900f6011803c80ab000c011831f0d62190411985d119a623ca029c02300760354107824a80a3008c5758b55007b092c01d80d5034a008c12581c9202100ee001800b00762bac011821d049500ee06d8a910046092c01cc3330cde424a017c00300720354005802f18b100e601180390076092c400800300d2055c2d38ae1011203ca01dc02304960694b6a8fe5100219c430287750906123c3ed8c3d0afa173c0284039804619bc12581a52da900de011866f0496069454887810cea10c483a877d0e321a8c80e8a2706ce2c4419482a104660832017c02304962d2c2588ae08047008c52f944b004500a64c294a08047000c066800305de1c2c0388069003a2b840118ee30aae2bac48a8ae68047000c5708069031a196451a8aeb036a2a9433991fd2f4220a200ec225144204ea00dc3211f6e174406182332cb6567406e8316802f03cc5ac925118f1005608895fa8027000c0c6835305d603cc5898ecd16b20ef463c4011833a4a12007d44b00e100263b38208800f028484640038012001c1af83a100060f7425a90770022004c3d6800f0992270420e401380260024003835f07ba0e841d4807900e100460088009000e0d7c33787950ff20cbc15583a10006405c2fd800f0109004e00483dd000e0d7c33783a10006004c0079016800f004400483a10006005435a805307520c7400383dd060e027c03882710051004e004835f07ba18dc33783a100e2001c3ca851b146a0c1c4188691010209c40624011801202e40048003002a099c288825e8013000c008979b0012004c01e836d034e005c83a80152b26018a009c01b005e004433a8751002603541db95190709004e008801b0f021eb43ca8831000600740998233078a174421c801303164d0441583ed060a146407395e5006d007600d800922ce008a00dc003063a0024337867100360e2c01c80148037002400d86090c0e19c43378011000604cc1e2808f006e07b460d401b8cde000c1f88397010e0dc2004d79b0022000c11f800905d20da413c831d0556006c3378671003a0dc41e980398d6a00a6058827e803700249b6839a80135e6c00d83e700360044001830507d6039c4ba80750011006e017979b0006006c01c81c5070a03844ba80288073006c00a85cf00061ad411f8011007203840a18029016209c40ad4039847e5e6c008803d0075006e25a823f002201ac692801a805f000c01c8323005e000c01c80550d7619c40ac40558006003c0fe922c807300e4001800f2f36027c172836907ce19c480b40398006003c01c838b1b7a0d5201cc03900aa0dc41b982c922ba0dda02ac66f0006003c91693d500c100e6008833b0cde006a017c16f0029004e0088012804700441cb8433214e0cda00dc06f076900460018023002207f48474011805e038c00180110152006c0e2837906d20f9c21d81b91e8a0dbc27487cf0f561db2017c0110036005e0e98419049100460038011002e0e2c7dd8378802f000c0078419002e0db49b6836a802f3eec1cb839500f20cda008c4190869002602f801707b9000e001801100ce0024201824b07260bac0fd82e68023019c004800308060e749ea85d10cde19c4339837f07b6005421180b10bfa0582001c0650006019c00480110ba21064017833b081e01da017c0670006004420c8057005d000e00a85cf0012019c03680030ce21824211971d00523f3c00a8673067e07b403981f50769000e004806d00ce0054216868d005e19d43be8003076a0abc8d8911d03ea19d43a890f122d20152001c015018e01b400480670cea1d44001803880db019c180802f80da00bc0f6808b002a01cc13c408b805e01b40088278805f0acc036806700120ba40458371002219bc1cb8675203600bc800877d0e8a0cd4134836681170e6c8b4932f0ce21d24172877526720352036c3690566568c1cd40678742002418383b3001203f4036832f0a260abc045809307ba12d4033808d0f2a044c0f88070811b002407e808c812701b4289835f0cde1e544188ea30749022e004806d0a260f74045824f00e1022e089901680cf0694038814d125a0b9202ac17f10061be4916900304a603a414180ab00ce0d043b486da8013001c045805500120dc412584b10735020e21185cf03e6111c31088528013022c165809b00aa1024004809301062df41aa40838812024c25880830715024e1ce837f0726028c1e08639012a024c60e40a38ce60ee49ba400980aa102404d8673011600241ce837f0c7219d460e87670baa175c89097110051002602a84090136022c1938009109d01560458015013619cc40f867521c61d4405180af00aa0e4a057c09b1f76022a051c09b011619cc33a875110061be400a80090922028c10f8c99024a02bc20286730cea1d4440f90e300aa0052057d6991fd2038c1d783548147005484781ed05da018204dc08b07b6026c1b580a306da00541b585cf015e5c741698422815f04dc01440a3802a0da42e989310ce2) (q (ReplayFast.packedGroup 6 0x1a40134015802a00d604f80730047028c007401581a6005403582b31ebd005e05e800e802b034c00a8f5f002e084c14e80d32e8e04aa00bc21501a60056002820b153a08740364013810e02ea007c00f013e02ec03986790cf6004c00a97612aa6009a00ac00f0176021c04f8073020e030440389850225004e00980c101b9004e00780bb0b2a001404f80730cfa19e40438f5f00ae086477e400f81a6003c7d28ccb000e053c046946901a6332c0038c8323a2016c0588082801f003c00980f301a6144c684801500e2027464681d7296a540a00ac51b28962c1a009c0d3001e03cc06b85f11ebe05540098f91008a11ac2678e552a92001413d80151f4e10342038105004e3e2476290d3016a06040e54015a2b25c6a007c0d302a6035c7af8155001e3e44009c0152379003e7d381532d02001406980d71ebe11ac007971b04160aac02680310286009c10180b5046207747a180c329520a02007cfa702a65a0400280d301ae3d7c007820b0045003e0a980d301ae3d7c0aa8513001e04c400b80350026058201ac0d3011e03d47be401780ca057c28c8333002d004e34485f101620b4401a96a5046611d40778012801f342428d800e82ab144c06986790d0a17442db8073007a04c430e851f0459054e7d481532f46175c069803d0ba2034c10b815500e6186c2e341558cfa085c01e849923a601020a9cfa702a2041c238946882a30ff41f2414f800e45f2061c67d011e4c3c061413d80be531c04440f1827a03c45a4402380460a220a6c0231495052e01181d0806b008c01a4149804623ca001c1e90005051e011838e8017002c001414589a2000a0a1c02304d9050601183de827f008c139413d8046059a09cc023038504dea0b8002826b0d5c00141338046091a098c023148d04be2da8002825b008c8f1412b8046073a094d09d0005049e00180230451049601183d6823f008ca2f4119829e000a089c0230965044639c80028213008c18d410780463b6a081ccf100050406011911281ff008cbae404f8046013a07ec0230c5903ee0118be281f3008c1d540f780462fd207ac023162503c60118b0e81df008c69440e9aed6000a073d485000503860118b1881bf008c93340dd8046453a06cc0231f61035e011954e81a720bc00140d180465192067d22100050336a18800281974ccc00140c7a532000a062cd850005030e0119008817b19b400140bb9d6a000a05cc023114102ce26d8002815f136400140aba06a000a054c65f0005028e35b80028143196c001409f8c86000a04ec02317e1026e0118b208133008c125409580462ad2049c0231351023e0118352811b008c161408b80462afa044c0231585021e2d38002810b008c545408180460af203cc663000501de333800280eb19ac00140738cd2000a037c023141901b60118b2e80d7008c5fc40678cba000a02cc661000501260118a9e806f008c3c6402b9c9a000a014c023000600ac014805d0cde507c01b8a8b05d6146c11084b50a8a17543e787d10f561ee4262951109a60f3417187e90ada161c55f92b90b4e089201bd41f005600a402e83331526146c25a85450f9e1f443d587b9098a54441e68225005201740158003075a009c26d84110cbe017c19988010772269412e8a8e805300a400180271f66198c7da4029804e042c0158059005200dc0248023024a0ca43468353027250bc57040498046065c34682ad024a0ca42a0842506a62fd41ac82f3027209dc14d8519009250e40a28e311cb63ccc7ab8a8b01f64f0c0ea83310df500de194802b084a008c4d882eb006e48ec9154029865200ac01484250046150434694651f920d4c179832900ca26c40d283631cd238ec3bd80670fa640ea014c02302960ca402c802b0a821a341a98bf505e600a428c80491cb63a9c21291968053008c34683530642150416881e5118218940144067830603e4067812c80cb008c1754059822a009a015c071004600ac337805921262a2a02cc00300ca51440158415005e19bc31c8795044a45bc3aa904f00b247da032c023005619bc0329093157d0196015925100c7008c5458f5b153100ae0018415005e136435b832900be00ac03185b51532498c504831f051e360411981b30625018e001841509b219bc0328a9924c628240318c1880cb0194ab78061844a413a015c0030046017c1948415005e19bc1998061005608940328fb1209d0196001841509b254b4031cd810b2100ae001802300c213643468abf00560baa030c0030046136435b85b5048e3cc40118abf03c6498c506405f80465c2ca3d405d8046092c1998a90805f00bc4d7402b80560f3c7e540438b9e0272019c27d0ac100ae01191bd1c320f947ee8fd917ea581a013c003004e136c7cf402980ba111c23c962e804f009c014809922b100a601480050086009c7cf90ad133607fc7c383e1047e3e3c1c8810d022e261408e80311ca6387c6e08ec30406032c01586e3039a02f2014d615004f3bec02f800300463e7c26c810d022e261408e8e531c3e3b0c065838f005200cc91e807d004e590440e82431f41009e7c38dc11f2a290401381f9281d00ceae0924900663a74af486871e7a47fa02fcefb00be3d744c2826b03c20864002405f80be26146e0405f847e008c7cf810d022e047493391091ca6387c76182911ef6) (ReplayFast.packedGroup 6 0x21c1128019027a012416780170baa223a00bc2b30132089431c8017164a08642c14019810e004c9dd80172bda160a00bc0270fb21f6c7fc87f90d2217d4289848300d20dec038400f802a04f4159800e802b0acc044400d8ce2007a004c027026e0abc67f400780a2036c0068033001201c40038329027a04a430f81ff2ece076caab40078012001c038400f802e022a004c541001201440078029094e02cc00681ff0cde00cc8fe801b0baa0112007c0510cde150400487950eea003c5df80148013014400c800d03fe174c0f680090166006e019805c801319bc09d8675103e4c1c04c800915490066006899b03fe15040288033063e00640348029029603fc60a82371cb1006600681ff063e174c4cd92731c0e00cc0598019007600fc84182030d324eac068803701ee065c8d986dd053e112c2564019801a07fc18f8e070032004c02d4019803200340ff82a3001a07fc01980d70089006600692730166266c7038019013e06f41fb8f4e803304bc33d809f03fe0c7c4cd92731c0e1bb4aab81bd20be006422240179eb64944042400d80a219bc0198017014604a404f9139001a016409e801b0e0e008c04a926303be01ba011c051006604f405780a30666015c0ef804a80372a64199808a801b44e400b8007815e04a404f805100c6494404580f3290e00342418006802f017c00d80710072014400b8639009e00cc60e8bc90baa0b4416080410046014a00dc039009e00cc194801b027900e602880170102018401c80d900de0aac7784061802e014483b84b120ea0364997401780c20204ab780171de10186028804d009e19bc07e91fd01b6005600a8070809f013c038805f81b60142027c05101b6013c15582a1005e00cc028866f0f2a04ec3ba80b3027246a402ec13d00a7023c7dc404f80a219bcacf8053009e04240a3937d01b1014e01980510cde025402b901a809f0144019866f009e04f480d80850c72013c024813d059e09bc15f809701150146019804701120acc54e80512b462ac2028c033008e014c0288089008a1754a3b40518066011c04482b30ce62ac40288045063e08cc2e885d51a0217dc14987f923ae052202dc99b0066174c7a2807b06b61bf412880370db9014e019812b00a5016602e8aea80af522456f4053a84a0422019c0330189013602680db010a0fec544404d8baa01342eb866f28962a62026c66f01b60214548952d056655bc084808700c10116ba385d1063e08cc0228c18809755bc7874045806e32c2020d1a918323274119811f0c46529a01dc03f24b100060858000806b0454000403382420002018c0a9000100b60508000804f01e4000402380b20002010c2ab03fe0204074401f85a20b02009c11b0001003e2478094800b051406f40038ce204ea000c003021a0002001c0010166003c001800501aa01c40098021094e009c0ce8c41003e2d0a010c53d0001004e04081ff1a920534774400f800a003c00180130089007e11290571cc9004e00084630026129a00bc2ab0285004e08e8985022e40940094015891e2a3a009d2c92491000e0078003000216b4010400f81660002001c0010166000400180670041000e04f800500ee021c001800f0076035404c806902d1003e043802f044a132c3d787ad0fbe021c112966c8007027c03b808700060074017400381c6000400281f9001e009c07f812d009a03ac3b58e43043a032c78180030bbe03ea007c069047a0352002c0af0003001424180130cde47f401a800509060004009866f0bae04fc8b74005806a004c0078015000e001200ac00103fe020403e81311dd1001e05185130a3e00ca002c00103fe0004040801321ba04fc77481f71501000601a801501a60004080810701ae030408f9149000a005c00397670c3e0b5403995570225005e00280010182015c08380351d9e0ff470580ab0062044a003c0d31efa5e8c07040058002041c08080d3023e037c01a80d70026098c13294b701a6001c22c80a3022209f4953400180ae0054069801701f2008c2068407001e028c039861f0c36000406380cf0a1a174c08c89bd20720414087819308a2096c85e847903d6539c22c841f003d000600780a30a82015c011840d080e0ff400b80d3005a02b4184826b0ad65d5c2b080bf126a01047be802700ae00540028013009646fc22f8a4107d200043cf404b802a001401a801301a608ac070805f03f25e02020c0f71395000600083350672026a016c0a3016e00b445b807e8047005c00a9578802f008c00b403180ea186c0558679006a1044aab955103b6172a011c0230062015c10181db081a010400788b700961a14344850d1a55012e02b840d006201041fe8407001e150410181db03ba0734013899b028208fc06981230ad65d5c2b080ad0096144c02980a708b209dc02d82f3063e416c841843d1856290422f83e90f4243641118f490be63ce202dc0350026034c0478f7d21ba0382029c14101a6029423c848100a6290404780f11f05012e2e9845a8083012c02b4015802a0784020805b013e01cc2a38ff280b7084caa49746808304040839146802b0784294809f00e619e433e96190081004e02b80d31f4e005400980d70102040408f8f7d00b63064070405b802a015c00980d324ea035c08381512f45015e00780a3017a01cc04f85ac808b))) (q (ReplayFast.packedGroup 4 0x2c038800700620acc09a86710ce602c40218259090620044d34005801601c400089ad151e2b6cb8382b315460334002400d800e000c0438001020600341dc8a8f15b60acc0488aa301da0152006c103001601c4003803100022b54159800d2b3d0016a8580548007000c1128163005e040c5754003800e16b409380070062000400a8aeb153a00144dd95a3041e2ac4038831f000609f41474005800e00c41088007004e0f0ca8780e7024a3da2000c007000201bc06c80208003003c0198013010e022c00081330056009c0028f1a802700cc09385ac801f003c044866f0132001c0098225010e022c8f28f6e8027001c00780890026021c04591f50e563dba009c0070062009c2e8800f011216b400980170baa4eeca7c8049043e00643fc80250bf6025424180690037302c03840198ebe0bec0424017801e17dc3fc87db0f5615f430584c50131003e0008017011500062c2800f0b0a001c2d6856f004e0aac03782b5054a02e404c800b005601c40428133003215f465e969307620eec0f78095020600d40008013081a024c70a8e451d6e3cc4072817d0912081a00cc7d90fc21f943e996bf0baa17cc9ec80ca801f003c1598085002a0acc04582ab0542082c03795ed1321005e00a82b3010a18e4155806f01320a84003802d0026) (q (ReplayFast.packedGroup 3 0x433787fd1eee0132002c003010200040038a1300122bac0648a908007000415980030cde1ff400180010baa175c00283fb00020acc001866f000e00c4013901b065230645518aad025e0042002c0030baa0004159866f000e00c410883fb2036002c1948c19134d000e001800500020acc066966b0269000e00280070006021c0008b0723ea1f8c3ed877d0ff250842ea9097065230643648ab0800b001c018800515d60ee456f800d0006021c583856f002a002c98389bb03da03f2006c6710ce602c412c8ab08017001c0188027000245bcb6a84830346069400d4005875a001c0018087001a00bc1dc80050002) (ReplayFast.packedGroup 1 0x8e001c00280870012000c04081ff00020acc013803d01d200ac0fb956f1e36082c50d4005803a0012004c0010566)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35226 : (runProg 6 (evenMask 217) (s35226,get4 s35226 0) p35226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h50 h56 h64 h68 h76 h84 h90 h91 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u52 := (R u56 (R u50 (R u20 Z2679 20) 50) 56)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u54 := (R u62 (R u56 (R u50 Z2783 50) 56) 62)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35226 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3832,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z913 u84 84) u114 114),Z5040,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u68 Z1857 68),Z5655,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2940 57),(R Z7064 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z296,(R Z4216 u106 106),Z296,Z296⟩,⟨(R u7 Z1141 7),Z5291,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z5818,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3205 126),Z7337,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 (R u68 Z574 68) 76),Z4404,(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R Z1472 u30 30),(R Z5401 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2345 u125 125),(R Z6527 u52 52),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3428,(R (R Z7529 u28 28) u52 52),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z714 7),Z4655,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1652,Z5521,Z1652,Z1652⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),(R Z6936 u28 28),(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,⟨Z3627,(R (R Z7739 u28 28) u52 52),Z3627,Z3627⟩⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z1024,(R Z5208 u91 91),Z1024,Z1024⟩,⟨(R u117 Z1903 117),Z5680,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2961 121),(R Z7134 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4261 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R Z5328 u90 90),Z1182,Z1182⟩,⟨Z2069,Z6059,Z2069,Z2069⟩,⟨Z3255,(R Z7386 u52 52),Z3255,Z3255⟩⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R Z4476 u106 106),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨(R u126 Z1536 126),(R Z5432 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2415,(R Z6622 u52 52),Z2415,Z2415⟩,⟨Z3472,(R Z7590 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z754,Z4935,Z754,Z754⟩,⟨(R u65 Z1695 65),(R Z5550 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2663,Z6975,Z2663,Z2663⟩,⟨Z3690,(R Z7760 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4061 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,Z5235,Z1077,Z1077⟩,⟨Z1951,(R Z5718 u107 107),Z1951,Z1951⟩,⟨(R u121 Z3045 121),(R Z7217 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4295 u90 90),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R Z1232 u120 120),(R Z5350 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6271,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3318,(R Z7447 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z644,Z4528,Z644,Z644⟩,⟨Z1579,(R (R Z5454 u91 91) u106 106),Z1579,Z1579⟩,⟨Z2454,(R Z6703 u52 52),Z2454,Z2454⟩,⟨Z3531,(R Z7646 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z800,(R Z4954 u91 91),Z800,Z800⟩,⟨Z1751,(R Z5589 u107 107),Z1751,Z1751⟩,⟨(R u117 Z2761 117),(R Z6996 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3737,(R Z7810 u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z247,Z4096,Z247,Z247⟩,⟨Z1115,Z5257,Z1115,Z1115⟩,⟨(R u7 Z1984 7),(R Z5767 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3116,Z7295,Z3116,Z3116⟩⟩,⟨⟨Z436,(R Z4343 u91 91),Z436,Z436⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2306,(R Z6394 u52 52),Z2306,Z2306⟩,⟨Z3376,Z7490,Z3376,Z3376⟩⟩,⟨⟨Z683,(R Z4592 u107 107),Z683,Z683⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5481 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2501,Z6916,Z2501,Z2501⟩,⟨Z3593,(R Z7694 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z849 65),(R Z4992 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z5615 u106 106),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R Z2851 u53 53),(R Z7025 u52 52),(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z3782,(R (R Z7849 u44 44) u52 52),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3840,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R (R Z5193 u90 90) u91 91),Z917,Z917⟩,⟨Z1861,Z5662,Z1861,Z1861⟩,⟨(R u57 Z2944 57),Z7076,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4224,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R (R Z5313 u90 90) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2038 56),Z5837,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3209 126),Z7342,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z579 76),Z4423,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1481,(R Z5417 u90 90),Z1481,Z1481⟩,⟨(R u126 Z2382 126),(R (R Z6555 u28 28) u44 44),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3445,(R Z7548 u44 44),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z722 7),Z4672,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1656,Z5525,Z1656,Z1656⟩,⟨Z2630,(R Z6942 u44 44),Z2630,Z2630⟩,⟨Z3649,(R (R Z7744 u28 28) u44 44),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1049 u53 53),(R (R Z5213 u91 91) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1914 117),Z5688,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7146,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z334,(R Z4268 u90 90),Z334,Z334⟩,⟨(R u20 Z1193 20),(R Z5332 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2078,Z6099,Z2078,Z2078⟩,⟨(R Z3259 u125 125),(R Z7390 u52 52),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z620,Z4484,Z620,Z620⟩,⟨Z1553,(R Z5436 u91 91),Z1553,Z1553⟩,⟨Z2430,(R Z6647 u52 52),Z2430,Z2430⟩,⟨Z3510,(R Z7594 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R Z780 u12 12),(R Z4939 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5558 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6979,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3707,(R (R Z7765 u28 28) u44 44),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z4068,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R Z1097 u30 30),Z5239,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1960,Z5730,Z1960,Z1960⟩,⟨Z3071,Z7235,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z370 71),(R Z4308 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),(R (R Z5354 u90 90) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6307,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3322,Z7454,Z3322,Z3322⟩⟩,⟨⟨Z651,Z4551,Z651,Z651⟩,⟨Z1588,(R Z5463 u91 91),Z1588,Z1588⟩,⟨(R (R Z2478 u46 46) u64 64),Z6887,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3564,(R Z7651 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z804,(R Z4965 u91 91),Z804,Z804⟩,⟨(R (R Z1763 u106 106) u114 114),Z5596,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7002,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3750,Z7822,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z271,Z4119,Z271,Z271⟩,⟨Z1121,Z5261,Z1121,Z1121⟩,⟨(R u7 Z1992 7),(R Z5781 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3120,Z7302,Z3120,Z3120⟩⟩,⟨⟨Z460,(R Z4364 u91 91),Z460,Z460⟩,⟨(R Z1363 u28 28),(R (R Z5380 u90 90) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2319 u46 46),Z6427,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3384,(R Z7512 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z693,(R Z4604 u107 107),Z693,Z693⟩,⟨Z1633,(R Z5493 u91 91),Z1633,Z1633⟩,⟨Z2505,Z6921,Z2505,Z2505⟩,⟨Z3606,(R Z7708 u44 44),Z3606,Z3606⟩⟩,⟨⟨(R u65 Z856 65),Z4997,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,(R Z5624 u107 107),Z1818,Z1818⟩,⟨(R u117 Z2865 117),(R Z7033 u44 44),(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5197 u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1865,(R Z5667 u106 106),Z1865,Z1865⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7097 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z4247,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2046 56),Z5868,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R Z3232 u64 64),(R Z7357 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u76 Z584 76),Z4439,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1490,(R (R Z5421 u91 91) u106 106),Z1490,Z1490⟩,⟨(R u126 Z2394 126),(R (R Z6563 u28 28) u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3452,(R Z7568 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z739 71),Z4707,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),(R Z5532 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2644,(R Z6957 u52 52),Z2644,Z2644⟩,⟨Z3663,(R (R Z7750 u28 28) u44 44),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3882,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),Z5222,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1928,Z5701,Z1928,Z1928⟩,⟨(R u57 Z3021 57),Z7164,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4273 u90 90) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u20 Z1199 20),(R Z5339 u90 90),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2082 u120 120),(R Z6195 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3291 126),(R Z7409 u52 52),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z628,Z4512,Z628,Z628⟩,⟨Z1559,(R Z5443 u91 91),Z1559,Z1559⟩,⟨Z2441,(R Z6682 u52 52),Z2441,Z2441⟩,⟨Z3519,(R Z7623 u44 44),Z3519,Z3519⟩⟩,⟨⟨Z788,(R (R Z4943 u90 90) u107 107),Z788,Z788⟩,⟨(R u50 Z1720 50),Z5567,(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6986,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3713,(R Z7783 u44 44),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4079,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5246,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1971,Z5752,Z1971,Z1971⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7251 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4319 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1250 57),(R Z5361 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2210 u44 44),(R Z6334 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3333,Z7465,Z3333,Z3333⟩⟩,⟨⟨Z657,(R Z4560 u106 106),Z657,Z657⟩,⟨(R Z1600 u91 91),(R (R Z5468 u91 91) u106 106),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2484,(R Z6897 u44 44),Z2484,Z2484⟩,⟨Z3570,Z7673,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z817 1),Z4972,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1776,Z5600,Z1776,Z1776⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7011,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨Z3760,Z7834,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z288,(R Z4195 u91 91),Z288,Z288⟩,⟨Z1126,(R Z5269 u106 106),Z1126,Z1126⟩,⟨(R u71 Z2010 71),(R Z5791 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7320,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z477 76),Z4375,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5385 u90 90) u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2325,(R Z6443 u52 52),Z2325,Z2325⟩,⟨Z3390,(R Z7520 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z701,(R Z4620 u107 107),Z701,Z701⟩,⟨Z1638,Z5509,Z1638,Z1638⟩,⟨(R u57 Z2521 57),Z6926,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3613,Z7720,Z3613,Z3613⟩⟩,⟨⟨Z869,Z5010,Z869,Z869⟩,⟨Z1847,Z5633,Z1847,Z1847⟩,⟨(R Z2876 u120 120),Z7037,(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z971 20),(R Z5201 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1894 u53 53),(R Z5673 u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2953 121),Z7122,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4256 u90 90) u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R (R Z5322 u90 90) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2057,Z5931,Z2057,Z2057⟩,⟨Z3245,Z7365,Z3245,Z3245⟩⟩,⟨⟨(R u76 Z588 76),Z4467,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1498 u125 125),(R Z5426 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2404,(R Z6594 u52 52),Z2404,Z2404⟩,⟨Z3458,Z7582,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z746 71),(R Z4922 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1680,(R Z5543 u106 106),Z1680,Z1680⟩,⟨Z2658,Z6968,Z2658,Z2658⟩,⟨Z3675,(R Z7756 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1064 117),Z5228,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1946 u46 46),(R Z5712 u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z3031 57),Z7196,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4283 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1222,(R (R Z5343 u90 90) u107 107),Z1222,Z1222⟩,⟨(R u57 Z2091 57),Z6246,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3303 126),Z7428,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z635,(R Z4520 u107 107),Z635,Z635⟩,⟨Z1572,(R Z5447 u91 91),Z1572,Z1572⟩,⟨(R Z2450 u107 107),(R (R Z6695 u44 44) u52 52),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3525,(R Z7633 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z796 76),(R Z4950 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u50 Z1729 50),Z5580,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u117 Z2749 117),(R Z6990 u52 52),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3719,(R (R Z7792 u44 44) u52 52),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4087 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,Z5250,Z1108,Z1108⟩,⟨Z1975,(R (R Z5760 u106 106) u107 107),Z1975,Z1975⟩,⟨Z3105,Z7282,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4335 u91 91) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5366 u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u76 Z2287 76),(R Z6363 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3341,(R Z7479 u44 44),Z3341,Z3341⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4583 u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1604 u91 91),(R (R Z5474 u91 91) u107 107),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2488,(R Z6907 u28 28),Z2488,Z2488⟩,⟨Z3577,(R Z7688 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z840 65),Z4983,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,(R (R Z5608 u106 106) u107 107),Z1790,Z1790⟩,⟨(R u56 Z2831 56),Z7021,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3775,(R Z7843 u44 44),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z292,Z4203,Z292,Z292⟩,⟨(R u7 Z1132 7),(R Z5276 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),(R Z5801 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3201 126),(R Z7333 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4387 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1464,(R Z5392 u90 90),Z1464,Z1464⟩,⟨Z2336,(R Z6495 u28 28),Z2336,Z2336⟩,⟨Z3422,(R Z7525 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z705,Z4643,Z705,Z705⟩,⟨Z1642,Z5513,Z1642,Z1642⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6930 u52 52),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3617,(R Z7735 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u50 (R u20 Z879 20) 50),(R Z5027 u107 107),(R u50 (R u20 Z879 20) 50),(R u50 (R u20 Z879 20) 50)⟩,⟨Z1852,Z5646,Z1852,Z1852⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7055,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z5049,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1858,Z5656,Z1858,Z1858⟩,⟨(R u57 Z2941 57),Z7068,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z297,(R Z4219 u107 107),Z297,Z297⟩,⟨(R u7 Z1143 7),Z5296,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,Z5821,Z2030,Z2030⟩,⟨(R u126 Z3206 126),Z7338,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4415,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1475,(R Z5402 u90 90),Z1475,Z1475⟩,⟨(R Z2346 u125 125),(R Z6543 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3430,(R Z7530 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z716 7),Z4667,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1653,(R Z5522 u106 106),Z1653,Z1653⟩,⟨(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),Z6937,(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58)⟩,⟨Z3641,(R Z7740 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,(R Z5209 u91 91),Z1044,Z1044⟩,⟨(R u117 Z1905 117),Z5682,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2962 121),(R (R Z7135 u28 28) u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4263 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1184,(R Z5329 u90 90),Z1184,Z1184⟩,⟨Z2071,Z6071,Z2071,Z2071⟩,⟨Z3256,Z7387,Z3256,Z3256⟩⟩,⟨⟨(R u76 Z595 76),(R Z4480 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1541 126),(R (R Z5433 u91 91) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2423,(R Z6638 u44 44),Z2423,Z2423⟩,⟨Z3475,(R Z7591 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z758,Z4936,Z758,Z758⟩,⟨(R u65 Z1698 65),(R Z5552 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2664,Z6976,Z2664,Z2664⟩,⟨Z3691,(R (R Z7761 u28 28) u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4063 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z5236,Z1079,Z1079⟩,⟨Z1954,(R Z5720 u107 107),Z1954,Z1954⟩,⟨(R u121 Z3046 121),Z7221,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4296 u90 90),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5351 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2145,(R Z6278 u44 44),Z2145,Z2145⟩,⟨Z3319,(R Z7448 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z646,Z4535,Z646,Z646⟩,⟨Z1581,(R Z5457 u91 91),Z1581,Z1581⟩,⟨Z2463,(R Z6710 u52 52),Z2463,Z2463⟩,⟨Z3533,(R (R Z7648 u28 28) u44 44),Z3533,Z3533⟩⟩,⟨⟨(R u76 Z801 76),(R Z4958 u91 91),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1759 u106 106) u114 114),Z5590,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u117 Z2764 117),(R Z6998 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3738,(R (R Z7813 u44 44) u52 52),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z267,Z4103,Z267,Z267⟩,⟨Z1116,(R Z5258 u106 106),Z1116,Z1116⟩,⟨(R u7 Z1986 7),(R Z5769 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3117,(R Z7297 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z440,(R Z4344 u91 91),Z440,Z440⟩,⟨Z1353,(R (R Z5374 u90 90) u106 106),Z1353,Z1353⟩,⟨Z2310,(R Z6395 u52 52),Z2310,Z2310⟩,⟨Z3378,Z7495,Z3378,Z3378⟩⟩,⟨⟨Z686,(R Z4595 u107 107),Z686,Z686⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5486 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2502,Z6918,Z2502,Z2502⟩,⟨Z3594,(R (R Z7695 u28 28) u52 52),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z851 65),(R Z4993 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1814 u67 67),(R Z5616 u106 106),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u117 Z2862 117),Z7026,(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3783,(R (R Z7851 u44 44) u52 52),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z926 20),(R Z5194 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u68 Z1862 68),(R (R Z5663 u106 106) u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2945 57),(R Z7078 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z307 7),Z4227,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u7 Z1149 7),(R (R Z5314 u90 90) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2041,Z5845,Z2041,Z2041⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7347,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),Z4427,(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨Z1484,(R Z5418 u91 91),Z1484,Z1484⟩,⟨(R u126 Z2384 126),(R Z6558 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3446,(R Z7555 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z723 7),Z4701,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1657,Z5527,Z1657,Z1657⟩,⟨Z2632,Z6943,Z2632,Z2632⟩,⟨Z3651,(R (R Z7746 u28 28) u52 52),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1051,(R Z5214 u91 91),Z1051,Z1051⟩,⟨Z1919,Z5691,Z1919,Z1919⟩,⟨Z3018,Z7158,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z336 7),(R Z4269 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5333 u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2079 u120 120),Z6122,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3260 u125 125),Z7396,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z621,Z4487,Z621,Z621⟩,⟨Z1554,(R Z5438 u91 91),Z1554,Z1554⟩,⟨Z2431,(R Z6666 u52 52),Z2431,Z2431⟩,⟨Z3512,(R (R Z7595 u28 28) u52 52),Z3512,Z3512⟩⟩,⟨⟨(R Z783 u12 12),(R Z4940 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1704 65),Z5559,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6980 u52 52),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3708,(R (R Z7766 u28 28) u52 52),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z4071,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5240,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1963,Z5731,Z1963,Z1963⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7238 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4311 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z5355 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6311 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3323,Z7455,Z3323,Z3323⟩⟩,⟨⟨Z652,(R (R Z4555 u106 106) u107 107),Z652,Z652⟩,⟨Z1589,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1589,Z1589⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6891 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3566,Z7654,Z3566,Z3566⟩⟩,⟨⟨Z808,Z4966,Z808,Z808⟩,⟨(R (R Z1764 u106 106) u114 114),Z5597,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7003,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3756,(R Z7823 u44 44),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z285,Z4120,Z285,Z285⟩,⟨Z1123,Z5266,Z1123,Z1123⟩,⟨(R u7 Z1995 7),(R Z5782 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3121,(R Z7303 u44 44),Z3121,Z3121⟩⟩,⟨⟨(R Z461 u12 12),(R Z4367 u91 91),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1364 u28 28),(R (R Z5381 u90 90) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2320 u46 46),(R Z6434 u44 44),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3385,Z7517,Z3385,Z3385⟩⟩,⟨⟨Z696,(R Z4615 u107 107),Z696,Z696⟩,⟨Z1634,(R Z5501 u91 91),Z1634,Z1634⟩,⟨Z2506,(R Z6922 u28 28),Z2506,Z2506⟩,⟨Z3608,Z7712,Z3608,Z3608⟩⟩,⟨⟨Z859,Z5000,Z859,Z859⟩,⟨Z1819,Z5625,Z1819,Z1819⟩,⟨(R u117 Z2866 117),(R Z7034 u52 52),(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5198 u90 90) u106 106),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1871,(R Z5670 u106 106),Z1871,Z1871⟩,⟨(R u121 Z2949 121),Z7101,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4248,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2047 56),Z5899,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3233 u64 64),(R Z7359 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z585 76),Z4443,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1495 u125 125),(R (R Z5422 u91 91) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2401,(R Z6567 u28 28),Z2401,Z2401⟩,⟨Z3454,Z7572,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z740 71),Z4731,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),Z5534,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2645,Z6959,Z2645,Z2645⟩,⟨Z3671,(R (R Z7752 u28 28) u52 52),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3883,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),Z5223,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1931,Z5707,Z1931,Z1931⟩,⟨(R u57 Z3022 57),Z7173,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4275 u90 90) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5340 u90 90),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2083,(R Z6218 u44 44),Z2083,Z2083⟩,⟨(R u126 Z3293 126),(R Z7413 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z629,(R Z4515 u106 106),Z629,Z629⟩,⟨Z1560,(R (R Z5444 u91 91) u106 106),Z1560,Z1560⟩,⟨Z2443,(R Z6690 u44 44),Z2443,Z2443⟩,⟨Z3521,Z7624,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z791 76),(R Z4944 u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1723,Z5570,Z1723,Z1723⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6987,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3715,(R Z7787 u44 44),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4080,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5247,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1972,(R (R Z5753 u106 106) u107 107),Z1972,Z1972⟩,⟨Z3102,(R Z7252 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z418 65),(R Z4328 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1251 57),(R Z5362 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2212 u44 44),Z6347,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3335,Z7468,Z3335,Z3335⟩⟩,⟨⟨Z663,(R Z4563 u106 106),Z663,Z663⟩,⟨(R Z1601 u91 91),(R (R Z5471 u91 91) u106 106),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2485,Z6901,Z2485,Z2485⟩,⟨Z3572,(R Z7674 u44 44),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z821 1),Z4977,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1777,Z5601,Z1777,Z1777⟩,⟨(R u126 Z2818 126),Z7016,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3762,(R Z7837 u44 44),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z289,(R Z4196 u91 91),Z289,Z289⟩,⟨Z1127,(R Z5270 u106 106),Z1127,Z1127⟩,⟨(R u71 Z2012 71),(R Z5794 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7322 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4376,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1447,(R (R Z5388 u90 90) u107 107),Z1447,Z1447⟩,⟨Z2330,(R Z6455 u28 28),Z2330,Z2330⟩,⟨Z3412,(R Z7522 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z702,Z4623,Z702,Z702⟩,⟨Z1639,Z5510,Z1639,Z1639⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6927,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3614,Z7722,Z3614,Z3614⟩⟩,⟨⟨(R u50 Z873 50),(R Z5016 u106 106),(R u50 Z873 50),(R u50 Z873 50)⟩,⟨(R u68 Z1848 68),Z5636,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 Z2888 56),Z7038,(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5203 u90 90),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1899,(R Z5675 u107 107),Z1899,Z1899⟩,⟨(R u121 Z2955 121),(R Z7128 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4257 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R (R Z5325 u90 90) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2058,(R Z5947 u52 52),Z2058,Z2058⟩,⟨Z3246,(R Z7375 u52 52),Z3246,Z3246⟩⟩,⟨⟨(R u76 (R u68 Z589 68) 76),Z4471,(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R Z1499 u125 125),(R Z5429 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2407,Z6611,Z2407,Z2407⟩,⟨Z3469,(R Z7584 u44 44),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z748 71),Z4925,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),(R Z5544 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,(R Z6969 u52 52),Z2660,Z2660⟩,⟨Z3677,(R (R Z7757 u28 28) u52 52),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4055,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u117 Z1067 117),Z5230,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5715 u106 106),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3032 57),Z7197,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4285 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),(R Z5344 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2095 57),Z6247,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3306 126),Z7438,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z637,Z4523,Z637,Z637⟩,⟨Z1574,(R Z5449 u91 91),Z1574,Z1574⟩,⟨Z2451,(R Z6698 u44 44),Z2451,Z2451⟩,⟨Z3527,Z7637,Z3527,Z3527⟩⟩,⟨⟨(R u76 Z797 76),(R Z4951 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u50 Z1732 50),Z5586,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u117 Z2755 117),(R Z6992 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3722,(R Z7801 u52 52),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4088 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1110,Z5251,Z1110,Z1110⟩,⟨Z1976,(R Z5761 u106 106),Z1976,Z1976⟩,⟨Z3106,Z7284,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4336 u91 91) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5368 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2288 76),Z6370,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3372,(R Z7481 u52 52),Z3372,Z3372⟩⟩,⟨⟨Z680,(R Z4584 u106 106),Z680,Z680⟩,⟨(R Z1605 u91 91),(R (R Z5476 u91 91) u107 107),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2489,Z6908,Z2489,Z2489⟩,⟨Z3579,(R Z7691 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z843 65),Z4989,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1792,(R Z5609 u106 106),Z1792,Z1792⟩,⟨(R u56 Z2832 56),Z7022,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3776,(R (R Z7844 u44 44) u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z293,Z4211,Z293,Z293⟩,⟨(R u7 Z1135 7),(R Z5280 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),(R Z5809 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3202 126),Z7334,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z517 u12 12),Z4391,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1469 u30 30),(R Z5395 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2339,Z6515,Z2339,Z2339⟩,⟨Z3424,(R Z7526 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z707 7),Z4644,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1646,Z5514,Z1646,Z1646⟩,⟨(R u50 Z2570 50),Z6931,(R u50 Z2570 50),(R u50 Z2570 50)⟩,⟨Z3618,(R Z7736 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u50 Z882 50),Z5029,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R u68 Z1853 68),Z5652,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7058 u28 28),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3835,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z915 u90 90) u114 114),Z5050,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u68 Z1859 68),Z5658,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2942 57),(R Z7072 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z298,(R Z4220 u107 107),Z298,Z298⟩,⟨(R u7 Z1145 7),Z5305,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2032,Z5830,Z2032,Z2032⟩,⟨(R u126 Z3207 126),(R Z7339 u44 44),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 (R u68 Z577 68) 76),Z4416,(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨Z1476,(R Z5410 u90 90),Z1476,Z1476⟩,⟨(R Z2347 u125 125),(R Z6551 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3441,(R Z7542 u44 44),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z719 7),Z4668,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1654,(R Z5523 u107 107),Z1654,Z1654⟩,⟨Z2613,Z6940,Z2613,Z2613⟩,⟨Z3642,(R Z7742 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1046 u53 53),(R Z5211 u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1909 117),Z5685,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2963 121),(R Z7136 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4265 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5330 u90 90) u106 106),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2074,Z6079,Z2074,Z2074⟩,⟨Z3257,(R Z7388 u44 44),Z3257,Z3257⟩⟩,⟨⟨Z599,Z4481,Z599,Z599⟩,⟨(R u126 Z1542 126),(R (R Z5434 u91 91) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2425,(R Z6639 u44 44),Z2425,Z2425⟩,⟨Z3505,(R Z7592 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z774,(R (R Z4937 u90 90) u91 91),Z774,Z774⟩,⟨(R u65 Z1700 65),(R Z5554 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z6977,Z2665,Z2665⟩,⟨Z3692,(R (R Z7763 u28 28) u44 44),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4064 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R Z5237 u106 106),Z1082,Z1082⟩,⟨Z1957,(R Z5723 u107 107),Z1957,Z1957⟩,⟨(R u121 Z3055 121),(R Z7223 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4305 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5352 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6286 u52 52),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3320,(R (R Z7449 u28 28) u44 44),Z3320,Z3320⟩⟩,⟨⟨Z647,Z4547,Z647,Z647⟩,⟨Z1582,(R Z5459 u91 91),Z1582,Z1582⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6711 u52 52),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3534,(R Z7649 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u76 Z802 76),(R Z4961 u91 91),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1760 u106 106),Z5591,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z6999 u28 28) u52 52),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3739,(R Z7815 u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z268,Z4115,Z268,Z268⟩,⟨Z1118,(R Z5259 u107 107),Z1118,Z1118⟩,⟨(R u7 Z1987 7),(R Z5772 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3118,Z7298,Z3118,Z3118⟩⟩,⟨⟨Z447,(R Z4351 u91 91),Z447,Z447⟩,⟨Z1358,(R (R Z5375 u90 90) u106 106),Z1358,Z1358⟩,⟨(R Z2316 u46 46),(R Z6410 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3380,(R Z7508 u44 44),Z3380,Z3380⟩⟩,⟨⟨Z687,(R Z4596 u107 107),Z687,Z687⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5487 u91 91),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2503,Z6919,Z2503,Z2503⟩,⟨Z3595,Z7699,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z853 65),Z4994,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z5617 u107 107),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u117 Z2863 117),Z7028,(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z3784,(R Z7852 u52 52),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R Z5195 u90 90),Z943,Z943⟩,⟨(R u68 Z1863 68),(R Z5664 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2946 57),(R Z7085 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4228,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1158 71),(R (R Z5315 u90 90) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2042 56),Z5846,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3211,Z7350,Z3211,Z3211⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R Z4431 u106 106),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨Z1485,(R Z5419 u91 91),Z1485,Z1485⟩,⟨(R u126 Z2388 126),(R Z6559 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3447,(R Z7557 u44 44),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z725 7),Z4703,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1658,Z5530,Z1658,Z1658⟩,⟨(R Z2635 u52 52),Z6945,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3658,(R Z7748 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3880,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5220 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,Z5692,Z1924,Z1924⟩,⟨(R u57 Z3019 57),Z7160,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4271 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1196,(R Z5335 u90 90),Z1196,Z1196⟩,⟨(R Z2080 u120 120),(R Z6131 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3261 u125 125),(R Z7401 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z625,Z4488,Z625,Z625⟩,⟨Z1557,(R Z5441 u91 91),Z1557,Z1557⟩,⟨Z2435,(R Z6674 u44 44),Z2435,Z2435⟩,⟨Z3515,(R Z7596 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u76 Z785 76),(R Z4941 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1712,Z5564,Z1712,Z1712⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6981,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3710,(R (R Z7768 u28 28) u52 52),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z4075,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R Z1099 u54 54),Z5242,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1966,Z5736,Z1966,Z1966⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7242,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4315 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),(R Z5356 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2204,Z6323,Z2204,Z2204⟩,⟨Z3325,(R Z7457 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z653,(R (R Z4556 u106 106) u107 107),Z653,Z653⟩,⟨Z1594,(R (R Z5465 u91 91) u106 106),Z1594,Z1594⟩,⟨Z2481,Z6892,Z2481,Z2481⟩,⟨Z3568,Z7657,Z3568,Z3568⟩⟩,⟨⟨Z811,Z4967,Z811,Z811⟩,⟨Z1765,(R Z5598 u106 106),Z1765,Z1765⟩,⟨(R (R u117 Z2771 117) u125 125),Z7004,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3757,(R (R Z7828 u44 44) u52 52),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z286,(R Z4191 u90 90),Z286,Z286⟩,⟨Z1124,Z5267,Z1124,Z1124⟩,⟨(R u7 Z1997 7),(R Z5788 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3123,(R Z7310 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R Z462 u12 12),(R Z4368 u91 91),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1367,(R (R Z5382 u90 90) u107 107),Z1367,Z1367⟩,⟨Z2321,(R Z6435 u44 44),Z2321,Z2321⟩,⟨Z3386,(R Z7518 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z699,(R Z4616 u107 107),Z699,Z699⟩,⟨Z1635,(R Z5502 u91 91),Z1635,Z1635⟩,⟨Z2507,Z6923,Z2507,Z2507⟩,⟨Z3610,Z7718,Z3610,Z3610⟩⟩,⟨⟨Z864,Z5001,Z864,Z864⟩,⟨(R (R Z1839 u44 44) u52 52),Z5627,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2868,Z7035,Z2868,Z2868⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z5199 u90 90) u107 107),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1873,(R Z5671 u106 106),Z1873,Z1873⟩,⟨(R u121 Z2951 121),(R Z7103 u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4251,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R (R Z5319 u90 90) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2050 56),Z5907,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z3234 u64 64),(R (R Z7360 u28 28) u52 52),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),Z4451,(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R Z1496 u125 125),(R Z5423 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2402,(R Z6586 u44 44),Z2402,Z2402⟩,⟨Z3455,(R Z7574 u44 44),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z742 71),Z4732,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z5540,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2646,(R Z6961 u28 28),Z2646,Z2646⟩,⟨Z3672,(R Z7754 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1060,(R Z5225 u106 106),Z1060,Z1060⟩,⟨Z1937,(R Z5709 u106 106),Z1937,Z1937⟩,⟨(R u57 Z3029 57),Z7176,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4279 u90 90) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5341 u90 90),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u57 Z2086 57),(R Z6219 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3294 126),Z7417,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z631,(R Z4516 u106 106),Z631,Z631⟩,⟨Z1563,(R (R Z5445 u91 91) u107 107),Z1563,Z1563⟩,⟨(R Z2448 u107 107),(R Z6691 u44 44),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3522,(R (R Z7628 u44 44) u52 52),Z3522,Z3522⟩⟩,⟨⟨Z794,(R Z4945 u90 90),Z794,Z794⟩,⟨(R u50 Z1724 50),Z5571,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u117 Z2746 117),(R Z6988 u44 44),(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3716,(R Z7789 u52 52),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4083 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5248 u106 106),Z1103,Z1103⟩,⟨Z1973,(R (R Z5756 u106 106) u107 107),Z1973,Z1973⟩,⟨Z3103,(R (R Z7253 u28 28) u44 44),Z3103,Z3103⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4331 u91 91) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R Z5363 u90 90) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2285,Z6358,Z2285,Z2285⟩,⟨Z3337,Z7474,Z3337,Z3337⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4564 u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1602 u91 91),(R (R Z5472 u91 91) u106 106),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2486,Z6902,Z2486,Z2486⟩,⟨Z3574,(R Z7676 u52 52),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z823 1),Z4978,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,Z5606,Z1787,Z1787⟩,⟨Z2825,Z7019,Z2825,Z2825⟩,⟨Z3763,(R (R Z7838 u44 44) u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z290,Z4199,Z290,Z290⟩,⟨Z1128,(R Z5272 u106 106),Z1128,Z1128⟩,⟨(R u71 Z2013 71),(R Z5797 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),Z7326,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨Z512,Z4379,Z512,Z512⟩,⟨Z1459,(R (R Z5389 u90 90) u107 107),Z1459,Z1459⟩,⟨Z2332,Z6471,Z2332,Z2332⟩,⟨Z3413,(R Z7523 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z703,Z4624,Z703,Z703⟩,⟨Z1640,(R Z5511 u106 106),Z1640,Z1640⟩,⟨(R u121 Z2548 121),(R Z6928 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,(R Z7723 u44 44),Z3615,Z3615⟩⟩,⟨⟨(R u20 Z875 20),(R Z5019 u106 106),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1850,Z5637,Z1850,Z1850⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7047,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R Z5206 u90 90),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52)⟩,⟨(R u117 Z1900 117),(R Z5678 u107 107),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2956 121),(R Z7131 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4259 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R (R Z5326 u90 90) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2061,Z6038,Z2061,Z2061⟩,⟨Z3247,Z7377,Z3247,Z3247⟩⟩,⟨⟨(R u76 (R u68 Z590 68) 76),Z4472,(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨(R u126 Z1530 126),(R Z5430 u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2412,(R Z6614 u44 44),Z2412,Z2412⟩,⟨Z3470,(R Z7588 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z749 71),Z4929,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R Z5546 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,Z6971,Z2661,Z2661⟩,⟨Z3679,(R Z7758 u28 28),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4056,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1070,Z5233,Z1070,Z1070⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5716 u106 106),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3033 57),(R Z7200 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4287 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5345 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),(R Z6254 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3315 u120 120),(R Z7440 u44 44),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z638,Z4524,Z638,Z638⟩,⟨Z1577,(R Z5452 u91 91),Z1577,Z1577⟩,⟨(R Z2452 u107 107),(R Z6699 u44 44),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3528,(R Z7639 u44 44),Z3528,Z3528⟩⟩,⟨⟨Z798,(R Z4952 u91 91),Z798,Z798⟩,⟨Z1734,Z5587,Z1734,Z1734⟩,⟨(R u117 Z2757 117),(R Z6993 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3733,(R Z7806 u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4091,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,Z5253,Z1112,Z1112⟩,⟨Z1977,(R Z5763 u106 106),Z1977,Z1977⟩,⟨Z3114,Z7293,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z430 65),(R Z4339 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5371 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6371,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3373,(R Z7485 u44 44),Z3373,Z3373⟩⟩,⟨⟨Z681,(R Z4587 u106 106),Z681,Z681⟩,⟨Z1606,(R (R Z5479 u91 91) u107 107),Z1606,Z1606⟩,⟨Z2490,Z6911,Z2490,Z2490⟩,⟨Z3589,(R Z7692 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z845 65),Z4990,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1794,(R Z5610 u106 106),Z1794,Z1794⟩,⟨(R u56 Z2833 56),(R Z7023 u44 44),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3778,(R Z7845 u44 44),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z294,Z4212,Z294,Z294⟩,⟨(R u7 Z1137 7),(R Z5283 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),(R Z5810 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3203 126),Z7335,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z519,Z4396,Z519,Z519⟩,⟨(R Z1470 u30 30),(R Z5396 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2342 u125 125),(R Z6518 u44 44),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3425,(R (R Z7527 u28 28) u44 44),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),Z4647,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,Z5516,Z1649,Z1649⟩,⟨(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),Z6932,(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58)⟩,⟨Z3619,(R (R Z7737 u28 28) u44 44),Z3619,Z3619⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5034,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u68 Z1854 68),(R Z5653 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2938 57),Z7059,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3837,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z5056,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u68 Z1860 68),Z5661,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2943 57),Z7073,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4223,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),Z5312,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2033 56),Z5831,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u126 Z3208 126),Z7340,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z578 76),Z4419,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1479,(R Z5411 u90 90),Z1479,Z1479⟩,⟨(R u126 Z2377 126),(R (R Z6554 u28 28) u44 44),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3443,(R Z7544 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z720 7),Z4671,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1655,Z5524,Z1655,Z1655⟩,⟨Z2625,Z6941,Z2625,Z2625⟩,⟨Z3645,(R Z7743 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1047 u53 53),(R (R Z5212 u91 91) u106 106),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 Z1911 117),Z5686,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7139,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4267 u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u56 Z1191 56),(R (R Z5331 u90 90) u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2077 u120 120),Z6083,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3258 u125 125),Z7389,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z609,Z4483,Z609,Z609⟩,⟨(R u126 Z1546 126),(R Z5435 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2429,(R Z6646 u52 52),Z2429,Z2429⟩,⟨Z3509,(R (R Z7593 u28 28) u44 44),Z3509,Z3509⟩⟩,⟨⟨(R Z779 u12 12),(R Z4938 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1701 65),(R Z5557 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2700,(R Z6978 u44 44),Z2700,Z2700⟩,⟨Z3696,(R (R (R Z7764 u28 28) u44 44) u52 52),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z4067,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1088,(R Z5238 u107 107),Z1088,Z1088⟩,⟨Z1959,Z5725,Z1959,Z1959⟩,⟨(R (R Z3069 u91 91) u107 107),Z7232,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4307 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,(R (R Z5353 u90 90) u106 106),Z1235,Z1235⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6299,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3321,(R (R Z7451 u28 28) u52 52),Z3321,Z3321⟩⟩,⟨⟨Z649,Z4548,Z649,Z649⟩,⟨Z1583,(R Z5462 u91 91),Z1583,Z1583⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6884,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3563,(R (R Z7650 u28 28) u52 52),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z803 76),(R Z4964 u91 91),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5593,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7001,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3741,(R Z7817 u52 52),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z269,Z4116,Z269,Z269⟩,⟨Z1119,Z5260,Z1119,Z1119⟩,⟨(R u7 Z1990 7),(R Z5773 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3119,Z7301,Z3119,Z3119⟩⟩,⟨⟨Z459,(R Z4363 u91 91),Z459,Z459⟩,⟨Z1360,(R (R Z5377 u90 90) u106 106),Z1360,Z1360⟩,⟨(R Z2318 u46 46),(R Z6411 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3382,(R Z7510 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z692,(R Z4603 u107 107),Z692,Z692⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5492 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2504,Z6920,Z2504,Z2504⟩,⟨Z3596,(R Z7701 u44 44),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z854 65),Z4995,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5620 u107 107),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u117 Z2864 117),Z7030,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z5196 u90 90),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u68 Z1864 68),(R Z5665 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2947 57),(R Z7093 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4235,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),(R (R Z5316 u90 90) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2044 56),Z5852,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3231,(R Z7356 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R Z4435 u107 107),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨Z1487,(R Z5420 u91 91),Z1487,Z1487⟩,⟨(R u126 Z2390 126),(R (R Z6562 u28 28) u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3451,(R (R Z7562 u44 44) u52 52),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z733 71),Z4704,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,Z5531,Z1659,Z1659⟩,⟨Z2642,(R Z6955 u44 44),Z2642,Z2642⟩,⟨Z3661,(R Z7749 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3881,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1054,(R Z5221 u91 91),Z1054,Z1054⟩,⟨Z1925,Z5700,Z1925,Z1925⟩,⟨(R u57 Z3020 57),Z7162,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4272 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u56 Z1197 56),(R Z5338 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2081 u120 120),(R Z6154 u44 44),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3263 u125 125),Z7405,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z626,Z4508,Z626,Z626⟩,⟨Z1558,(R Z5442 u91 91),Z1558,Z1558⟩,⟨Z2437,(R Z6675 u44 44),Z2437,Z2437⟩,⟨Z3517,(R Z7619 u44 44),Z3517,Z3517⟩⟩,⟨⟨Z787,(R (R Z4942 u90 90) u106 106),Z787,Z787⟩,⟨Z1717,Z5565,Z1717,Z1717⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6982 u28 28),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3712,(R Z7774 u52 52),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z194,Z4076,Z194,Z194⟩,⟨(R (R Z1100 u30 30) u54 54),Z5245,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1969,Z5745,Z1969,Z1969⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7245,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4316 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R Z5358 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z6331,Z2207,Z2207⟩,⟨Z3326,Z7462,Z3326,Z3326⟩⟩,⟨⟨Z654,(R Z4559 u106 106),Z654,Z654⟩,⟨Z1595,(R (R Z5466 u91 91) u106 106),Z1595,Z1595⟩,⟨Z2482,Z6895,Z2482,Z2482⟩,⟨Z3569,(R Z7665 u52 52),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z814 1),Z4971,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R Z5599 u107 107),Z1773,Z1773⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7006,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨Z3759,(R Z7830 u52 52),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z287,(R Z4192 u90 90),Z287,Z287⟩,⟨Z1125,(R (R Z5268 u106 106) u107 107),Z1125,Z1125⟩,⟨(R u71 Z2007 71),(R Z5789 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7314,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u76 Z467 76),Z4371,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u76 Z1439 76),(R (R Z5383 u90 90) u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2323,(R Z6442 u52 52),Z2323,Z2323⟩,⟨Z3388,Z7519,Z3388,Z3388⟩⟩,⟨⟨Z700,(R Z4619 u107 107),Z700,Z700⟩,⟨Z1637,(R Z5508 u91 91),Z1637,Z1637⟩,⟨(R u57 (R u50 Z2509 50) 57),Z6925,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,⟨Z3611,(R Z7719 u44 44),Z3611,Z3611⟩⟩,⟨⟨(R u50 (R u20 Z868 20) 50),Z5007,(R u50 (R u20 Z868 20) 50),(R u50 (R u20 Z868 20) 50)⟩,⟨Z1846,Z5630,Z1846,Z1846⟩,⟨Z2869,(R Z7036 u52 52),Z2869,Z2869⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z5200 u90 90),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1893,(R Z5672 u107 107),Z1893,Z1893⟩,⟨(R u121 Z2952 121),Z7115,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4255 u90 90) u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R (R Z5320 u90 90) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,(R Z5915 u28 28),Z2052,Z2052⟩,⟨(R Z3235 u64 64),Z7364,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),Z4463,(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨(R Z1497 u125 125),(R Z5424 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2403,(R Z6587 u44 44),Z2403,Z2403⟩,⟨Z3456,(R Z7578 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z745 71),(R Z4921 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1678 1),Z5541,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2647,Z6965,Z2647,Z2647⟩,⟨Z3674,(R (R Z7755 u28 28) u44 44),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1062 117),Z5227,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5710 u106 106),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3030 57),Z7182,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4281 u90 90),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1210,(R (R Z5342 u90 90) u106 106),Z1210,Z1210⟩,⟨(R u57 Z2089 57),(R Z6226 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3302 126),(R Z7419 u44 44),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z632,(R Z4519 u107 107),Z632,Z632⟩,⟨Z1566,(R Z5446 u91 91),Z1566,Z1566⟩,⟨(R Z2449 u107 107),(R (R Z6694 u44 44) u52 52),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3524,(R Z7630 u52 52),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z795 76),(R Z4947 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u50 Z1726 50),Z5579,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u117 Z2748 117),Z6989,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3718,(R Z7791 u44 44),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4084 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z5249 u107 107),Z1105,Z1105⟩,⟨Z1974,(R (R Z5759 u106 106) u107 107),Z1974,Z1974⟩,⟨Z3104,(R (R Z7255 u28 28) u52 52),Z3104,Z3104⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4332 u91 91) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R Z5365 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2286 76),Z6359,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3339,(R Z7477 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4571 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1603,(R (R Z5473 u91 91) u107 107),Z1603,Z1603⟩,⟨Z2487,Z6905,Z2487,Z2487⟩,⟨Z3575,Z7679,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z828 1),Z4979,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1788,Z5607,Z1788,Z1788⟩,⟨(R u56 Z2830 56),(R Z7020 u52 52),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3764,(R Z7839 u44 44),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z291,Z4200,Z291,Z291⟩,⟨Z1129,(R Z5275 u106 106),Z1129,Z1129⟩,⟨(R u71 Z2016 71),(R Z5800 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3200 126),Z7332,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4383 u106 106),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1461,(R Z5390 u90 90),Z1461,Z1461⟩,⟨Z2334,(R Z6486 u52 52),Z2334,Z2334⟩,⟨Z3415,(R Z7524 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z704,Z4631,Z704,Z704⟩,⟨Z1641,(R Z5512 u107 107),Z1641,Z1641⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6929,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3616,(R (R Z7728 u44 44) u52 52),Z3616,Z3616⟩⟩,⟨⟨(R u50 (R u20 Z877 20) 50),(R Z5024 u107 107),(R u50 (R u20 Z877 20) 50),(R u50 (R u20 Z877 20) 50)⟩,⟨(R u68 Z1851 68),Z5645,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7054,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3873,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1023,(R Z5207 u90 90),Z1023,Z1023⟩,⟨Z1902,(R Z5679 u107 107),Z1902,Z1902⟩,⟨(R u121 Z2957 121),(R Z7132 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4260 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R Z5327 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2067,Z6054,Z2067,Z2067⟩,⟨Z3254,Z7383,Z3254,Z3254⟩⟩,⟨⟨(R u76 Z591 76),(R Z4475 u106 106),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1535 126),(R Z5431 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2413,(R Z6615 u44 44),Z2413,Z2413⟩,⟨Z3471,(R Z7589 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z751 71),Z4932,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),(R Z5549 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2662,Z6973,Z2662,Z2662⟩,⟨Z3689,(R (R Z7759 u28 28) u44 44),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4059 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,Z5234,Z1076,Z1076⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5717 u107 107),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3034 57),(R Z7205 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4288 u90 90),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5347 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),(R Z6255 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,(R Z7442 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z641,Z4527,Z641,Z641⟩,⟨Z1578,(R Z5453 u91 91),Z1578,Z1578⟩,⟨(R Z2453 u107 107),(R Z6702 u52 52),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3530,(R Z7641 u52 52),Z3530,Z3530⟩⟩,⟨⟨Z799,(R Z4953 u91 91),Z799,Z799⟩,⟨Z1739,(R Z5588 u106 106),Z1739,Z1739⟩,⟨(R u117 Z2758 117),(R Z6995 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3735,(R Z7808 u44 44),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4095,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,Z5256,Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R Z5766 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3115,Z7294,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z431 65),(R Z4340 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5372 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2295,(R Z6386 u44 44),Z2295,Z2295⟩,⟨Z3375,(R Z7488 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z682,(R Z4591 u107 107),Z682,Z682⟩,⟨Z1614,(R (R Z5480 u91 91) u107 107),Z1614,Z1614⟩,⟨Z2500,Z6914,Z2500,Z2500⟩,⟨Z3591,(R (R Z7693 u28 28) u44 44),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z847 65),Z4991,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1797,(R Z5612 u106 106),Z1797,Z1797⟩,⟨(R u56 Z2834 56),Z7024,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3780,(R Z7848 u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z295,(R Z4215 u106 106),Z295,Z295⟩,⟨(R u7 Z1139 7),Z5290,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),(R Z5816 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3204 126),Z7336,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z4403,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R Z1471 u30 30),(R Z5398 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2344 u125 125),(R Z6519 u44 44),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3427,(R Z7528 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z713 7),Z4648,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1650,Z5519,Z1650,Z1650⟩,⟨(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),Z6935,(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58)⟩,⟨Z3620,(R Z7738 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z5037,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1855,(R Z5654 u107 107),Z1855,Z1855⟩,⟨(R u57 Z2939 57),Z7062,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35226 ok35226)
