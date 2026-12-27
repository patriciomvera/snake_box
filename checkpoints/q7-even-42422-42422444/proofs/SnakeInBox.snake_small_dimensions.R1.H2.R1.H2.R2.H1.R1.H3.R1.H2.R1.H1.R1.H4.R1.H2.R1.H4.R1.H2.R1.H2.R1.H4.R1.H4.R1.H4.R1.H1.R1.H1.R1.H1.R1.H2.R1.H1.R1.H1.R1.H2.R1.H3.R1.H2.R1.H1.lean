import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s29020 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441021) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 119858310889516) (lf 15235080355) (lf 15235080355)) (node (lf 4899512329) (lf 891789696731086860) (lf 4899512329) (lf 4899512329)) (lf 109412288167125515646877738)) (node (node (lf 352267) (lf 1116998270033264704) (lf 352267) (lf 352267)) (node (lf 846773498580123788) (lf 8043699260418551283784) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449731147) (lf 855768595756695572) (lf 7449731147) (lf 7449731147)) (lf 140754200461496)) (node (node (lf 12013756563) (lf 8486484142194890063896) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261784) (lf 792716005641420822) (lf 136352328261784) (lf 136352328261784)) (node (lf 1794139) (lf 7453376400973216923670) (lf 1794139) (lf 1794139)) (lf 3326231)) (node (node (lf 10478164982626875817996) (lf 119852807651368) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1597507) (lf 5682272789415183171592) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 8781559997477323096102) (lf 15504023779) (lf 15504023779)) (lf 3211591))) (node (node (node (lf 1204359) (lf 864776899690758172) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 12482723892) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1044949476249747652) (lf 7010456379322219577356) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7315497005)) (node (node (lf 95118293049477) (lf 1026940571136852058) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 14228750412) (lf 7449600047) (lf 7449600047)) (node (lf 44535523156041) (lf 792724797103849492) (lf 44535523156041) (lf 44535523156041)) (lf 17181819070)) (node (node (lf 10256632912558071889926) (lf 10469310492) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12953559227) (lf 1103492970520854566) (lf 12953559227) (lf 12953559227)) (node (lf 999919527894007962) (lf 6494019610548032061466) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195173)) (node (node (lf 4228112411) (lf 1053947873035026472) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 7231817306008113594376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099005867797004484) (lf 7305793455477668479024) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3342675))) (node (node (node (lf 106501) (lf 327687) (lf 106501) (lf 106501)) (node (lf 3288670217) (lf 14630469684) (lf 3288670217) (lf 3288670217)) (node (lf 8043708269824413548682) (lf 7674593209172499939340) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040943823)) (node (node (lf 647199) (lf 774702701744554008) (lf 647199) (lf 647199)) (node (lf 35737416572945) (lf 15705210986) (lf 35737416572945) (lf 35737416572945)) (node (lf 123159329734856) (lf 936859778536783892) (lf 123159329734856) (lf 123159329734856)) (lf 3293443)) (node (node (lf 2214797321) (lf 10469425180) (lf 2214797321) (lf 2214797321)) (node (lf 11732417495893935505438) (lf 909831586185822270) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1843423) (lf 7674755346455666966554) (lf 1843423) (lf 1843423)) (lf 3211569)) (node (node (lf 1318945) (lf 1008926169741606952) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 7453250292487068925960) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 1044949475108126800) (lf 128108608413863) (lf 128108608413863)) (lf 3424613))) (node (node (node (lf 1630343) (lf 105562444922934) (lf 1630343) (lf 1630343)) (node (lf 129205167022243) (lf 981901279482298426) (lf 129205167022243) (lf 129205167022243)) (node (lf 130305886871693) (lf 693636807732150292) (lf 130305886871693) (lf 130305886871693)) (lf 1859763)) (node (node (lf 5435957261) (lf 981868287690719256) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 1103509461182251016) (lf 3959873587) (lf 3959873587)) (node (lf 134154714497220) (lf 7674593214670058078230) (lf 134154714497220) (lf 134154714497220)) (lf 3293453)) (node (node (lf 85232590957989897477251082) (lf 136349911810076) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691421881) (lf 6272523563778688778248) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510321697) (lf 828759099599880230) (lf 6510321697) (lf 6510321697)) (lf 3440955)) (node (node (lf 123705863954585) (lf 1116987273641361452) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503843527) (lf 7674737322161552801800) (lf 15503843527) (lf 15503843527)) (lf 66527500509225) (lf 3482023)))) (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 6778429475) (lf 9150611975841031946284) (lf 6778429475) (lf 6778429475)) (node (lf 57729796874249) (lf 1044912086343385100) (lf 57729796874249) (lf 57729796874249)) (lf 131407411765419)) (node (node (lf 1400971) (lf 981896878281670732) (lf 1400971) (lf 1400971)) (node (lf 1062952877763674252) (lf 14228717640) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14027448523) (lf 936833390257324052) (lf 14027448523) (lf 14027448523)) (lf 1007675)) (node (node (lf 29138736029715) (lf 774704900767809564) (lf 29138736029715) (lf 29138736029715)) (node (lf 11585104751532957909034) (lf 1071939182538899478) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357961290) (lf 828750302701420570) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3277083)) (node (node (lf 103914654638221) (lf 14227521576) (lf 103914654638221) (lf 103914654638221)) (node (lf 5033746499) (lf 6493929528659879837704) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 909828291207708714) (lf 15772475619) (lf 15772475619)) (lf 3342663))) (node (node (node (lf 1335435) (lf 10470121500) (lf 1335435) (lf 1335435)) (node (lf 127005338427555) (lf 12885426228) (lf 127005338427555) (lf 127005338427555)) (node (lf 1663051) (lf 7674539165976971395084) (lf 1663051) (lf 1663051)) (lf 15906676941)) (node (node (lf 774704907278172292) (lf 15033524320) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040468655) (lf 128656551526476) (lf 16040468655) (lf 16040468655)) (node (lf 101553310987325458780586000) (lf 909818389160312852) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2105593)) (node (node (lf 10671562903) (lf 8043555121041219354652) (lf 10671562903) (lf 10671562903)) (node (lf 12953559197) (lf 134702523875376) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 7674611231267590848538) (lf 6510321741) (lf 6510321741)) (lf 3211559)) (node (node (lf 6375858207) (lf 13422362664) (lf 6375858207) (lf 6375858207)) (node (lf 117111747322053) (lf 6125039683181291503624) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029942616135) (lf 7674755358550294872112) (lf 61029942616135) (lf 61029942616135)) (lf 3359067))) (node (node (node (lf 565253) (lf 918828891312324652) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 15704342580) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 7453277316283856453644) (lf 1679437) (lf 1679437)) (lf 1076488969238724782)) (node (node (lf 1433739) (lf 1008889885857480728) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681310224) (lf 126458870415456) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1522266157645053970) (lf 1071984262045827092) (lf 1522266157645053970) (lf 1522266157645053970)) (lf 3449251)) (node (node (lf 101715631349897) (lf 8265006121918684200988) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691405471) (lf 1103509464806129726) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967070927) (lf 8781587012478017601562) (lf 14967070927) (lf 14967070927)) (lf 3375413)) (node (node (lf 53328528777233) (lf 1026943867054456872) (lf 53328528777233) (lf 53328528777233)) (node (lf 56630151012419) (lf 7231916385199915925512) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407143297191) (lf 7453376422963449479230) (lf 131407143297191) (lf 131407143297191)) (lf 3309929))) (node (node (node (lf 79791760533807327459983364) (lf 119856096297014) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633913991695749628042) (lf 123157785346106) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886822541) (lf 792716001010696212) (lf 130305886822541) (lf 130305886822541)) (lf 991349)) (node (node (lf 3288604689) (lf 8043618169236979400728) (lf 3288604689) (lf 3288604689)) (node (lf 3557187605) (lf 1103466580496564236) (lf 3557187605) (lf 3557187605)) (node (lf 14161600663) (lf 7231889371298733047830) (lf 14161600663) (lf 14161600663)) (lf 3260687)) (node (node (lf 120409073885339) (lf 900814488306286632) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691389089) (lf 8781280757807751200776) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345375905) (lf 8560081975002093977638) (lf 141302345375905) (lf 141302345375905)) (lf 3277119)) (node (node (lf 123708011454617) (lf 109962706092076) (lf 123708011454617) (lf 123708011454617)) (node (lf 4899528773) (lf 8781559980984648679432) (lf 4899528773) (lf 4899528773)) (lf 136904835915977) (lf 3539315)))) (node (node (node (node (lf 286739) (lf 83571943735320) (lf 286739) (lf 286739)) (node (lf 6778429485) (lf 112155286749236) (lf 6778429485) (lf 6778429485)) (node (lf 110514274869385) (lf 6272568601973985820684) (lf 110514274869385) (lf 110514274869385)) (lf 1062978719843958954)) (node (node (lf 42334217707533) (lf 119860995645530) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719399) (lf 125357748158536) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 792721498568917012) (lf 13893198023) (lf 13893198023)) (lf 2105533)) (node (node (lf 83417800140907063963435012) (lf 864776894657396764) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015911276715) (lf 1103492969715548186) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066955) (lf 7453205266386399789082) (lf 122610245066955) (lf 122610245066955)) (lf 3391773)) (node (node (lf 103364630364300) (lf 864793387331960872) (lf 103364630364300) (lf 103364630364300)) (node (lf 13624729795) (lf 7674521149379438624776) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 7453376411968333201450) (lf 15772442787) (lf 15772442787)) (lf 3293515))) (node (node (node (lf 1597603) (lf 105562444922920) (lf 1597603) (lf 1597603)) (node (lf 126455515504774) (lf 1008918473160097844) (lf 126455515504774) (lf 126455515504774)) (node (lf 99740291179273090748661770) (lf 828750301761896460) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1957999)) (node (node (lf 7527046286980775231620) (lf 15704612970) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 1035951073825439840) (lf 12819226791) (lf 12819226791)) (node (lf 114912858317001) (lf 909823886718533652) (lf 114912858317001) (lf 114912858317001)) (lf 17249018049)) (node (node (lf 13745439023113) (lf 981870486713958428) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244535) (lf 134703329247300) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034767) (lf 8781442897289941483546) (lf 53332690034767) (lf 53332690034767)) (lf 3326247)) (node (node (lf 14966595743) (lf 1026932871938015272) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 6494001586253917896712) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 909831590682116158) (lf 61029808136231) (lf 61029808136231)) (lf 3293535))) (node (node (node (lf 107761535877253) (lf 1116987274916986924) (lf 107761535877253) (lf 107761535877253)) (node (lf 90068884532267570048622602) (lf 123159530176566) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 909828289194442764) (lf 42336231399437) (lf 42336231399437)) (lf 1007715)) (node (node (lf 1695879) (lf 954857689203441688) (lf 1695879) (lf 1695879)) (node (lf 11879694508) (lf 136354877866086) (lf 11879694508) (lf 11879694508)) (node (lf 14295916691) (lf 6493947550754970746902) (lf 14295916691) (lf 14295916691)) (lf 3211529)) (node (node (lf 101165338640520) (lf 8043699236229295472668) (lf 101165338640520) (lf 101165338640520)) (node (lf 12819325103) (lf 1103509466014089296) (lf 12819325103) (lf 12819325103)) (node (lf 14967070879) (lf 7453277327278972731424) (lf 14967070879) (lf 14967070879)) (lf 3506485)) (node (node (lf 87046200935750735069642768) (lf 1117018059967332392) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12027736546106405347334) (lf 8781442887394336833544) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1071984270166769830) (lf 7674737355146901635140) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3457387))) (node (node (node (lf 83572078723204) (lf 1138742) (lf 83572078723204) (lf 83572078723204)) (node (lf 3020251149) (lf 8412634137495366893632) (lf 3020251149) (lf 3020251149)) (node (lf 1062963875027648652) (lf 936831191234035732) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2007269)) (node (node (lf 1543675923) (lf 109961363914776) (lf 1543675923) (lf 1543675923)) (node (lf 65425170161703) (lf 82471224000532) (lf 65425170161703) (lf 65425170161703)) (node (lf 14094483606) (lf 7231916392896497319958) (lf 14094483606) (lf 14094483606)) (lf 3195157)) (node (node (lf 8043618172539944263818) (lf 1035922479140667432) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557105825) (lf 747672307484491784) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214564843680) (lf 1044936279760633894) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3408193)) (node (node (lf 1008911880453079192) (lf 8633995055385167888428) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57729796874311) (lf 693631310173995020) (lf 57729796874311) (lf 57729796874311)) (lf 1117020816129425608) (lf 3424633)))) (node (node (node (node (lf 1138821) (lf 85771235426332) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 442420) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 6125012663782550487052) (lf 128107132035269) (lf 128107132035269)) (lf 7315742797)) (node (node (lf 81000833945388945089052676) (lf 125358553784420) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 981901280690257996) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 891800691847462932) (lf 16040714439) (lf 16040714439)) (lf 140753864851644)) (node (node (lf 30238650343447) (lf 1008892084880736284) (lf 30238650343447) (lf 30238650343447)) (node (lf 855787295844221082) (lf 1103509462792863776) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122060489244874) (lf 828753601236353050) (lf 122060489244874) (lf 122060489244874)) (lf 3211553)) (node (node (lf 2214846487) (lf 1053944574500093992) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 6125012661583527231496) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280644) (lf 8781559999676346351658) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211601))) (node (node (node (lf 1409359877) (lf 119856096297000) (lf 1409359877) (lf 1409359877)) (node (lf 7046766631) (lf 125358553464884) (lf 7046766631) (lf 7046766631)) (node (lf 129206509478091) (lf 7453205258689818394636) (lf 129206509478091) (lf 129206509478091)) (lf 1648378493358686254)) (node (node (lf 647185) (lf 7084252369413516525592) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 15302557796) (lf 1450033) (lf 1450033)) (node (lf 1008921229322191048) (lf 909831583300042772) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3195139)) (node (node (lf 1677910025) (lf 10469408796) (lf 1677910025) (lf 1677910025)) (node (lf 35738356211743) (lf 114361558327376) (lf 35738356211743) (lf 35738356211743)) (node (lf 1576312102422429726) (lf 1044936278955327514) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3260715)) (node (node (lf 12819095703) (lf 125358553464872) (lf 12819095703) (lf 12819095703)) (node (lf 7822338331541218279556) (lf 7453232278088559411208) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608643271) (lf 909835988728627270) (lf 128108608643271) (lf 128108608643271)) (lf 3490145))) (node (node (node (lf 581639) (lf 119856096297012) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 1053962166686400566) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939107644646129676) (lf 7453376395475658784780) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2007267)) (node (node (lf 927837191354269830) (lf 1026904284635496472) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 1466419) (lf 1103473177297993736) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 828750302432985110) (lf 14698569923) (lf 14698569923)) (lf 3326217)) (node (node (lf 50031738724379) (lf 14228357148) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356162593) (lf 5534653800828964536328) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510338129) (lf 7453376406470775062560) (lf 6510338129) (lf 6510338129)) (lf 3424567)) (node (node (lf 88521357631641) (lf 94561624293420) (lf 88521357631641) (lf 88521357631641)) (node (lf 127007486189767) (lf 7453367386077380771848) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273498665) (lf 8560199086184591867974) (lf 57731273498665) (lf 57731273498665)) (lf 3260783))) (node (node (node (lf 109961364447366) (lf 981890281211904064) (lf 109961364447366) (lf 109961364447366)) (node (lf 97318390292621) (lf 14228652096) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 747682203089190932) (lf 6376005711) (lf 6376005711)) (lf 7986798647)) (node (node (lf 5570256915) (lf 1026937273474383896) (lf 5570256915) (lf 5570256915)) (node (lf 136902151184537) (lf 16443179028) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510157849) (lf 8781442895090918227990) (lf 6510157849) (lf 6510157849)) (lf 3211543)) (node (node (lf 18143888236557) (lf 3624304680) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595545776) (lf 882780298318872584) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181492323) (lf 7453367402570055188518) (lf 7181492323) (lf 7181492323)) (lf 3547567)) (node (node (lf 352291) (lf 1026937274816561196) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 792710503452540940) (lf 57729259986953) (lf 57729259986953)) (lf 59930564976683) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3473789) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 123156845821996) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 909804095509004300) (lf 57729259970569) (lf 57729259970569)) (lf 130307900334283)) (node (node (lf 614411) (lf 1026930675532202056) (lf 614411) (lf 614411)) (node (lf 1062952877965025450) (lf 8412634141893413404744) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 6375989319) (lf 882790193923571732) (lf 6375989319) (lf 6375989319)) (lf 1153058410180968632)) (node (node (lf 14161240211) (lf 123155503644696) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261784) (lf 792716006044074006) (lf 136352328261784) (lf 136352328261784)) (node (lf 51133398212635) (lf 7674755344256643710998) (lf 51133398212635) (lf 51133398212635)) (lf 3162395)) (node (node (lf 10478164980977407000588) (lf 426024) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4765294659) (lf 5903633718300100444168) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 7453277332776530870314) (lf 15772459235) (lf 15772459235)) (lf 3227975))) (node (node (node (lf 1335431) (lf 918820095219302428) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 900825483422728244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 936859236700815496) (lf 7231817308207136849932) (lf 936859236700815496) (lf 936859236700815496)) (lf 15906726117)) (node (node (lf 112710479093893) (lf 1053962168901124186) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702699) (lf 119860458373196) (lf 11879702699) (lf 11879702699)) (node (lf 53331750412365) (lf 855775192826560532) (lf 53331750412365) (lf 53331750412365)) (lf 17181687998)) (node (node (lf 10256632915856673923078) (lf 774704901304713244) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12685107373) (lf 936839990213214246) (lf 12685107373) (lf 12685107373)) (node (lf 6510321755) (lf 828755800259641370) (lf 6510321755) (lf 6510321755)) (lf 3227941)) (node (node (lf 6375596059) (lf 116561654906920) (lf 6375596059) (lf 6375596059)) (node (lf 11953940559313576148996) (lf 7453178234893030866952) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1099008066820260036) (lf 7453367408067613327408) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3178841))) (node (node (node (lf 4630618117) (lf 327691) (lf 4630618117) (lf 4630618117)) (node (lf 7046832169) (lf 15033172020) (lf 7046832169) (lf 7046832169)) (node (lf 8634004080183119200394) (lf 828755799320117260) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040943791)) (node (node (lf 647215) (lf 83566373699608) (lf 647215) (lf 647215)) (node (lf 91880723694654925561987088) (lf 16644735096) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728595) (lf 999910174259494932) (lf 1728595) (lf 1728595)) (lf 3318163)) (node (node (lf 88520954929289) (lf 102265050841116) (lf 88520954929289) (lf 88520954929289)) (node (lf 11732417495893667069982) (lf 1103492972131467326) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101321375) (lf 8191264180520473935898) (lf 15101321375) (lf 15101321375)) (lf 3244337)) (node (node (lf 18143888220177) (lf 1035947767908483112) (lf 18143888220177) (lf 18143888220177)) (node (lf 43435608825923) (lf 7674611221371986198536) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407143526599) (lf 1044957171689521246) (lf 131407143526599) (lf 131407143526599)) (lf 3457381))) (node (node (node (lf 1122313) (lf 109960491499574) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 1008922877246570554) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323589) (lf 720658405899026452) (lf 130306155323589) (lf 130306155323589)) (lf 1728691)) (node (node (lf 2214731785) (lf 1026904284635512856) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 76973665845260) (lf 12550824099) (lf 12550824099)) (node (lf 16376307908) (lf 8781397859094644441110) (lf 16376307908) (lf 16376307908)) (lf 3162383)) (node (node (lf 85232590957989897410068490) (lf 94561624227880) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691421873) (lf 6493884492663606050824) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510223393) (lf 7305703377987562766374) (lf 6510223393) (lf 6510223393)) (lf 3522875)) (node (node (lf 106113677893785) (lf 116559775711276) (lf 106113677893785) (lf 106113677893785)) (node (lf 8486430125394151096454) (lf 8560181037701221892104) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13282128667113555558440) (lf 3359091)))) (node (node (node (node (lf 155659) (lf 9060024331) (lf 155659) (lf 155659)) (node (lf 3557138473) (lf 128654404042796) (lf 3557138473) (lf 3557138473)) (node (lf 7047028745) (lf 1071933684510261260) (lf 7047028745) (lf 7047028745)) (lf 1071986469458690250)) (node (node (lf 1663115) (lf 1026932874555457612) (lf 1663115) (lf 1663115)) (node (lf 1062952877965025420) (lf 1117009269243183176) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027448519) (lf 1071941381091704852) (lf 14027448519) (lf 14027448519)) (lf 1711434936395595868)) (node (node (lf 29139004465171) (lf 85765396955164) (lf 29139004465171) (lf 29139004465171)) (node (lf 11585104751532957909018) (lf 1103469879971020826) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357961242) (lf 7010483408616565243930) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293467)) (node (node (lf 87971467575436) (lf 125351036895272) (lf 87971467575436) (lf 87971467575436)) (node (lf 5570650179) (lf 828744803935240200) (lf 5570650179) (lf 5570650179)) (node (lf 15504007363) (lf 1044936280029069354) (lf 15504007363) (lf 15504007363)) (lf 3162443))) (node (node (node (lf 1597579) (lf 1116978478823964700) (lf 1597579) (lf 1597579)) (node (lf 95668720124038) (lf 13422362676) (lf 95668720124038) (lf 95668720124038)) (node (lf 50033081294923) (lf 8781343810401557757964) (lf 50033081294923) (lf 50033081294923)) (lf 15906676909)) (node (node (lf 918820095354028164) (lf 15301959780) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11745452199) (lf 1008926177526284378) (lf 11745452199) (lf 11745452199)) (node (lf 12396576851988690042896) (lf 936839987327189012) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2105569)) (node (node (lf 711652314142883974) (lf 8412490002516081475612) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12684992669) (lf 101166881923120) (lf 12684992669) (lf 12684992669)) (node (lf 6510321693) (lf 8781415875692177211418) (lf 6510321693) (lf 6510321693)) (lf 3227943)) (node (node (lf 10805829787) (lf 116561923375144) (lf 10805829787) (lf 10805829787)) (node (lf 125907840344261) (lf 6493974564656153624584) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029942616103) (lf 8191264192615101841456) (lf 61029942616103) (lf 61029942616103)) (lf 3490139))) (node (node (node (lf 9463472261) (lf 116559775629319) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 1053944574500094006) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 7674638245168773726220) (lf 44535388921925) (lf 44535388921925)) (lf 1007735)) (node (node (lf 1695883) (lf 1026904284635398168) (lf 1695883) (lf 1695883)) (node (lf 11215908654132547092496) (lf 126459138850916) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1745107) (lf 5903651740395191353366) (lf 1745107) (lf 1745107)) (lf 3547567)) (node (node (lf 828750302635278472) (lf 8412580074508629049372) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953575611) (lf 1103509465343000646) (lf 12953575611) (lf 12953575611)) (node (lf 1827035) (lf 6494001599448057430048) (lf 1827035) (lf 1827035)) (lf 3391797)) (node (node (lf 53330676293661) (lf 15033172008) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027628456416746422278) (lf 7305703361494888349704) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1071984270166999238) (lf 7674755366246876266558) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3342697))) (node (node (node (lf 79791760605864921497911300) (lf 123154631229494) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 8634103149472806371386) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697860) (lf 101165136265236) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 958565)) (node (node (lf 5436088337) (lf 8486340027006813945880) (lf 5436088337) (lf 5436088337)) (node (lf 1387172460461703188) (lf 134702523580428) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14966907031) (lf 7453250300183650320406) (lf 14966907031) (lf 14966907031)) (lf 3293455)) (node (node (lf 120409073901723) (lf 116559775629352) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691323553) (lf 675614712372822024) (lf 106115691323553) (lf 106115691323553)) (node (lf 140752589668560) (lf 8781442903887011250214) (lf 140752589668560) (lf 140752589668560)) (lf 3309887)) (node (node (lf 864779649745649816) (lf 954875282731925548) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 57729259987013) (lf 8560226073697495678984) (lf 57729259987013) (lf 57729259987013)) (lf 136904835899593) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 83572212285464) (lf 548883) (lf 548883)) (node (lf 6778429445) (lf 14227521588) (lf 6778429445) (lf 6778429445)) (node (lf 128107132035271) (lf 6493929530858903093260) (lf 128107132035271) (lf 128107132035271)) (lf 1071985919098699946)) (node (node (lf 42334217674757) (lf 123159530176519) (lf 42334217674757) (lf 42334217674757)) (node (lf 4228259887) (lf 126457259802696) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 101165807435796) (lf 14966972619) (lf 14966972619)) (lf 2007277)) (node (node (lf 10182728842672787832836) (lf 918820090991149084) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015911276699) (lf 134702523744288) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 7674566195271317061658) (lf 122610245066907) (lf 122610245066907)) (lf 3490077)) (node (node (lf 103364831715468) (lf 116560715268136) (lf 103364831715468) (lf 103364831715468)) (node (lf 14161600707) (lf 8559964864919107715080) (lf 14161600707) (lf 14161600707)) (node (lf 8634112179769926238370) (lf 7674755355251759988778) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342667))) (node (node (node (lf 7158066364012550996100) (lf 109960491499560) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 13690830900) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385855918090) (lf 7010483400919983849484) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1648378493627318318)) (node (node (lf 139275) (lf 16644137080) (lf 139275) (lf 139275)) (node (lf 16040452263) (lf 1053965472334954592) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 936845484885409812) (lf 123709085573325) (lf 123709085573325)) (lf 17248821441)) (node (node (lf 1677910037) (lf 1008892084880834588) (lf 1677910037) (lf 1677910037)) (node (lf 35738356244527) (lf 134703463465030) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913153249393756454942) (lf 855785094605422618) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162411)) (node (node (lf 10671579287) (lf 13690830888) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311429) (lf 828753600028393480) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798886) (lf 936853188446388286) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3318163))) (node (node (node (lf 73735) (lf 9328574516) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 125358553464886) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928551710733) (lf 1044936278015803404) (lf 59928551710733) (lf 59928551710733)) (lf 1007667)) (node (node (lf 1433759) (lf 8412490000317058220056) (lf 1433759) (lf 1433759)) (node (lf 105564995961004) (lf 16443179131) (lf 105564995961004) (lf 105564995961004)) (node (lf 1794259) (lf 828747003898052630) (lf 1794259) (lf 1794259)) (lf 3227913)) (node (node (lf 101165808427144) (lf 1008922875233304604) (lf 101165808427144) (lf 101165808427144)) (node (lf 12819325087) (lf 1103509466953613406) (lf 12819325087) (lf 12819325087)) (node (lf 1827023) (lf 909828290536620064) (lf 1827023) (lf 1827023)) (lf 3522869)) (node (node (lf 87046201075363972919820312) (lf 15435874344) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12027736546106338197510) (lf 909828288926007304) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1071983720075411622) (lf 8560181070686570725444) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3162479))) (node (node (node (lf 900803497552822404) (lf 136348770959414) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7315234859) (lf 112163071557696) (lf 7315234859) (lf 7315234859)) (node (lf 1695823) (lf 1044917583901540372) (lf 1695823) (lf 1695823)) (lf 2007253)) (node (node (lf 1812111379) (lf 954875281389748248) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 82471626653716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14899789974) (lf 7453277321781414592534) (lf 14899789974) (lf 14899789974)) (lf 3227925)) (node (node (lf 8043618172539877081226) (lf 1053936877918584872) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288670369) (lf 765686706262409224) (lf 106115288670369) (lf 106115288670369)) (node (lf 140752589553824) (lf 1071957877524906022) (lf 140752589553824) (lf 140752589553824)) (lf 3440961)) (node (node (lf 1008911880453062808) (lf 112161729380396) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 44535120453641) (lf 720652908340871180) (lf 44535120453641) (lf 44535120453641)) (lf 136355080093896) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 774704907143184412) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 918836583665713204) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912455598217) (lf 6272586616372495335436) (lf 114912455598217) (lf 114912455598217)) (lf 7315742765)) (node (node (lf 81000834017446539126980612) (lf 128657088667754) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 1008922878454530124) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 909815090625380372) (lf 16040845519) (lf 16040845519)) (lf 17248805055)) (node (node (lf 30238650327059) (lf 1026906483658653724) (lf 30238650327059) (lf 30238650327059)) (node (lf 855787295844155546) (lf 1103478676869480486) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122060489244826) (lf 7231871359099246788634) (lf 122060489244826) (lf 122060489244826)) (lf 3244321)) (node (node (lf 4228128799) (lf 12482723880) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 6272586614173472079880) (lf 1613893) (lf 1613893)) (node (lf 130307766132963) (lf 909828291610361904) (lf 130307766132963) (lf 130307766132963)) (lf 3244369))) (node (node (node (lf 73733) (lf 125353654517800) (lf 73733) (lf 73733)) (node (lf 26940786663433) (lf 1736756) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206375243971) (lf 7674566187574735667212) (lf 129206375243971) (lf 129206375243971)) (lf 13503516619794991923246)) (node (node (lf 385035) (lf 954848893110288408) (lf 385035) (lf 385035)) (node (lf 35737416605737) (lf 1117018066141511780) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912791199944) (lf 909834881834975252) (lf 114912791199944) (lf 114912791199944)) (lf 3227907)) (node (node (lf 18143619751945) (lf 900805692213346332) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576148527) (lf 134705074077790) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321435) (lf 7453340374375221149722) (lf 15101321435) (lf 15101321435)) (lf 3309867)) (node (node (lf 14966579351) (lf 128657088397352) (lf 14966579351) (lf 14966579351)) (node (lf 8412634141899923931268) (lf 7674593206973476683784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608643239) (lf 1044943977549987910) (lf 128108608643239) (lf 128108608643239)) (lf 3514795))) (node (node (node (lf 1122439) (lf 125353654517812) (lf 1122439) (lf 1122439)) (node (lf 129204227498147) (lf 15033172022) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724082885) (lf 7674755338759085572108) (lf 114912724082885) (lf 114912724082885)) (lf 2007251)) (node (node (lf 1140957193) (lf 10200973336) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 1103478674856214536) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 7453205264187376533526) (lf 14698569875) (lf 14698569875)) (lf 3178765)) (node (node (lf 50031738740763) (lf 123155772080156) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926223028272) (lf 5682227753418909384712) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510338081) (lf 7674755349754201849888) (lf 6510338081) (lf 6510338081)) (lf 3522871)) (node (node (lf 106113677910173) (lf 918828887084269612) (lf 106113677910173) (lf 106113677910173)) (node (lf 15503794375) (lf 7674728314962298044424) (lf 15503794375) (lf 15503794375)) (node (lf 66527500754985) (lf 8781560015069509140550) (lf 66527500754985) (lf 66527500754985)) (lf 3285391))) (node (node (node (lf 1138699) (lf 1008911878976176192) (lf 1138699) (lf 1138699)) (node (lf 130304007577771) (lf 8265123235300205346880) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449747535) (lf 765696601867108372) (lf 7449747535) (lf 7449747535)) (lf 2039929)) (node (node (lf 10403111059) (lf 1053958871238656024) (lf 10403111059) (lf 10403111059)) (node (lf 12886417560) (lf 134703328296980) (lf 12886417560) (lf 12886417560)) (node (lf 8120967193) (lf 909828289865531414) (lf 8120967193) (lf 8120967193)) (lf 3227927)) (node (node (lf 15944730714125) (lf 102258474123304) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595545760) (lf 909801896485748744) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6913024067) (lf 7453376409769309945894) (lf 6913024067) (lf 6913024067)) (lf 3195205)) (node (node (lf 2886000675) (lf 1053958872580833324) (lf 2886000675) (lf 2886000675)) (node (lf 5436416069) (lf 101164465160204) (lf 5436416069) (lf 5436416069)) (lf 61030076604459) (lf 3375485))))) (node (node (node (node (node (lf 286725) (lf 3506557) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 8634103141776224976940) (lf 15235113123) (lf 15235113123)) (node (lf 7047094345) (lf 936825693675880460) (lf 7047094345) (lf 7047094345)) (lf 131407411962059)) (node (node (lf 1155211) (lf 1053952273296474184) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907596) (lf 1008922878186094664) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731143) (lf 891797393312530452) (lf 7449731143) (lf 7449731143)) (lf 1007723)) (node (node (lf 945853788618670227) (lf 8486529178191163850776) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1531963) (lf 936831194120192022) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 6125039693076896153626) (lf 52232909840411) (lf 52232909840411)) (lf 3195163)) (node (node (lf 10478164982626875768844) (lf 136347495333928) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5033730115) (lf 6124994647185017716744) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 7674638261661448142890) (lf 15369789635) (lf 15369789635)) (lf 3260743))) (node (node (node (lf 1597575) (lf 116558702665756) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 918839882200645684) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1044949476249747592) (lf 7305604284502109274124) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 15906726093)) (node (node (lf 112711552835717) (lf 14630871130) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 8634103159368411021388) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412361) (lf 882796790993436692) (lf 53331750412361) (lf 53331750412361)) (lf 140753462083774)) (node (node (lf 10256632915856606773254) (lf 7527046286976412385308) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12685107357) (lf 1103492970789290026) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 7010528444612839030810) (lf 6241869901) (lf 6241869901)) (lf 3309861)) (node (node (lf 4228112407) (lf 1008916274136809512) (lf 4228112407) (lf 4228112407)) (node (lf 125907571876035) (lf 7674539163777948139528) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099008067021611204) (lf 7674728336952530599984) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3277145))) (node (node (node (lf 172037) (lf 1138728) (lf 172037) (lf 172037)) (node (lf 7046766601) (lf 15301640244) (lf 7046766601) (lf 7046766601)) (node (lf 8634058124478226456714) (lf 7010528436916257636364) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16040911055)) (node (node (lf 81605370723245044590002182) (lf 837753097467265048) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215841098488869093392) (lf 123159932829786) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107586627) (lf 1044946171204288532) (lf 6107586627) (lf 6107586627)) (lf 3326211)) (node (node (lf 101715631349911) (lf 954868684588318748) (lf 101715631349911) (lf 101715631349911)) (node (lf 11732412989545260630046) (lf 909831586588475454) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321423) (lf 8560199061995336056858) (lf 15101321423) (lf 15101321423)) (lf 3260721)) (node (node (lf 35736342732825) (lf 1053962166686400552) (lf 35736342732825) (lf 35736342732825)) (node (lf 56629748359235) (lf 8781415865796572561416) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143526567) (lf 1071984267011932264) (lf 131407143526567) (lf 131407143526567)) (lf 3359079))) (node (node (node (lf 22541666230281) (lf 112159514787894) (lf 22541666230281) (lf 22541666230281)) (node (lf 8633859947400709554314) (lf 14228602938) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724033677) (lf 747680004065902612) (lf 114912724033677) (lf 114912724033677)) (lf 134155586912434)) (node (node (lf 3288473609) (lf 1053925882802389016) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 134699569807372) (lf 12550824083) (lf 12550824083)) (node (lf 14967005383) (lf 6494019608349008805910) (lf 14967005383) (lf 14967005383)) (lf 3211535)) (node (node (lf 102815008792731) (lf 837764092583575592) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691421857) (lf 7453115184498247565320) (lf 106115691421857) (lf 106115691421857)) (node (lf 12986944728738600452128) (lf 7453277330577507614758) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3211583)) (node (node (lf 123705863938201) (lf 1026915279751790636) (lf 123705863938201) (lf 123705863938201)) (node (lf 1646665) (lf 7674755336560062316552) (lf 1646665) (lf 1646665)) (lf 136904835916005) (lf 3391859)))) (node (node (node (node (lf 286731) (lf 14228217863) (lf 286731) (lf 286731)) (node (lf 6778363945) (lf 102258474139700) (lf 6778363945) (lf 6778363945)) (node (lf 114912455614661) (lf 5682272791614206427148) (lf 114912455614661) (lf 114912455614661)) (lf 1071986469458690218)) (node (node (lf 1155085) (lf 1053954472319729740) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 8486484168583169130568) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 747685501624123412) (lf 14966989007) (lf 14966989007)) (lf 2105589)) (node (node (lf 29139004497941) (lf 85765531172892) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104749883086422042) (lf 765696606900404250) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357895706) (lf 7231844337501482516506) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326235)) (node (node (lf 103364831715482) (lf 126450682740776) (lf 103364831715482) (lf 103364831715482)) (node (lf 13356277955) (lf 7231799291609604079624) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 7453340383171314171946) (lf 15504007331) (lf 15504007331)) (lf 3195211))) (node (node (node (lf 1335443) (lf 9328558120) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 116561923375156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 6125039685380314759180) (lf 58829979623499) (lf 58829979623499)) (lf 15906480301)) (node (node (lf 918828891447050372) (lf 15435874315) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819226795) (lf 14631469146) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502292496) (lf 909820588183601172) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2105537)) (node (node (lf 1253401) (lf 918820090991247388) (lf 1253401) (lf 1253401)) (node (lf 864795044787617948) (lf 1103492971191943216) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6241755165) (lf 7231916395095520575514) (lf 6241755165) (lf 6241755165)) (lf 3260711)) (node (node (lf 10805829783) (lf 981896874993221672) (lf 10805829783) (lf 10805829783)) (node (lf 125908377215173) (lf 828750301493461000) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273252903) (lf 8781560002974881234992) (lf 57731273252903) (lf 57731273252903)) (lf 3162463))) (node (node (node (lf 13221568645) (lf 116559775629323) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 981894675969933366) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928820162635) (lf 855785093665898508) (lf 59928820162635) (lf 59928820162635)) (lf 974947)) (node (node (lf 1302663) (lf 1053925882802274328) (lf 1302663) (lf 1302663)) (node (lf 106114751783085) (lf 128658162139236) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 6125012669280108625942) (lf 14698586323) (lf 14698586323)) (lf 3383707)) (node (node (lf 87971199107208) (lf 105563585773596) (lf 87971199107208) (lf 87971199107208)) (node (lf 12953575599) (lf 1103509465611436106) (lf 12953575599) (lf 12953575599)) (node (lf 14967070879) (lf 7453232291282698944544) (lf 14967070879) (lf 14967070879)) (lf 3424565)) (node (node (lf 53330676293657) (lf 1053967664244621352) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217785703672605851654) (lf 7453277314084833198088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071984270166999206) (lf 8191264200311683235902) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3359083))) (node (node (node (lf 79791760605869319544422404) (lf 125353654517814) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288703019) (lf 128655343566906) (lf 3288703019) (lf 3288703019)) (node (lf 936861435992506508) (lf 882787994900283412) (lf 936861435992506508) (lf 936861435992506508)) (lf 958517)) (node (node (lf 5436219409) (lf 102264782405656) (lf 5436219409) (lf 5436219409)) (node (lf 34638307680295) (lf 101164466003980) (lf 34638307680295) (lf 34638307680295)) (node (lf 14899888326) (lf 7674611229068567592982) (lf 14899888326) (lf 14899888326)) (lf 3326223)) (node (node (lf 6862900449933387776138) (lf 981879282806915112) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557171377) (lf 693629111150739464) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709957996704) (lf 909828290939273254) (lf 123709957996704) (lf 123709957996704)) (lf 3350935)) (node (node (lf 1008894837821505688) (lf 8043699245025388494892) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 40136939708425) (lf 8781587002582412951560) (lf 40136939708425) (lf 40136939708425)) (lf 136355080093924) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 837753102903230488) (lf 548899) (lf 548899)) (node (lf 10773132750418941853700) (lf 125351036895284) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 114912455614601) (lf 7453160222693544607756) (lf 114912455614601) (lf 114912455614601)) (lf 1941613)) (node (node (lf 42334217805837) (lf 123159530176523) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 128656283091016) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 855771894291628052) (lf 16040714443) (lf 16040714443)) (lf 2007229)) (node (node (lf 10182836931263069331460) (lf 116558701854748) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 105015911211163) (lf 1103496268653133856) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 6272640667264605274138) (lf 122610245001371) (lf 122610245001371)) (lf 3522845)) (node (node (lf 1302559) (lf 1008908577555300392) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 8781325793804024987656) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 8191264189316566958122) (lf 1876069) (lf 1876069)) (lf 3490125))) (node (node (node (lf 1089541) (lf 112159514787880) (lf 1089541) (lf 1089541)) (node (lf 3288670247) (lf 119860995244084) (lf 3288670247) (lf 3288670247)) (node (lf 99740291233317385788735498) (lf 7231844329804901122060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13503516619794991923246)) (node (node (lf 253969) (lf 702645107438092312) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 15034122336) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573321) (lf 104465953177620) (lf 123709085573321) (lf 123709085573321)) (lf 3162371)) (node (node (lf 18143619768329) (lf 1026906483658752028) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356244511) (lf 111063023394890) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913153249393756454942) (lf 891813891624452122) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195179)) (node (node (lf 12819095707) (lf 119860995244072) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 7231871349203642138632) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214755541699262988326) (lf 1044939579503476798) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3342687))) (node (node (node (lf 188423) (lf 112159514787892) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 126458065109046) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388872717) (lf 7453340366678639755276) (lf 44535388872717) (lf 44535388872717)) (lf 811091)) (node (node (lf 1695903) (lf 94568200896536) (lf 1695903) (lf 1695903)) (node (lf 12886352046) (lf 134705744666728) (lf 12886352046) (lf 12886352046)) (node (lf 1728707) (lf 7453178242589612261398) (lf 1728707) (lf 1728707)) (lf 3260681)) (node (node (lf 1269787) (lf 1026937273742819356) (lf 1269787) (lf 1269787)) (node (lf 864796144299262110) (lf 1103512766159634536) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1826975) (lf 1044936279357980704) (lf 1826975) (lf 1826975)) (lf 3359031)) (node (node (lf 87046201075363972919820304) (lf 15704342568) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13490512067) (lf 7453340364479616499720) (lf 13490512067) (lf 13490512067)) (node (lf 1908841) (lf 8560199085085080240196) (lf 1908841) (lf 1908841)) (lf 3211631))) (node (node (node (lf 109960357789828) (lf 12483387450) (lf 109960357789828) (lf 109960357789828)) (node (lf 59926403964941) (lf 981901279884951616) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465227) (lf 1071939182068416532) (lf 5436465227) (lf 5436465227)) (lf 8121147495)) (node (node (lf 5570207763) (lf 8486421091800106762264) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544503578646) (lf 134700509380628) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122059885166742) (lf 7674638250666331865110) (lf 122059885166742) (lf 122059885166742)) (lf 3277077)) (node (node (lf 1286173) (lf 11543085096) (lf 1286173) (lf 1286173)) (node (lf 141300197695665) (lf 792708304429285384) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859683) (lf 7453340380972290916390) (lf 1859683) (lf 1859683)) (lf 3506497)) (node (node (lf 1335331) (lf 981901278542774316) (lf 1335331) (lf 1335331)) (node (lf 7047028807) (lf 747674506507747340) (lf 7047028807) (lf 7047028807)) (lf 136355080077512) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 85771235524636) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 116560715268148) (lf 56628540153895) (lf 56628540153895)) (node (lf 128106595131529) (lf 6493947545257412608012) (lf 128106595131529) (lf 128106595131529)) (lf 7315693645)) (node (node (lf 81000834017453136398098442) (lf 1736839) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228243495) (lf 1026937276964044876) (lf 4228243495) (lf 4228243495)) (node (lf 8781650092566125297862) (lf 936836688792256532) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16040845503)) (node (node (lf 84022336846697872777953286) (lf 1035913683047612444) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 846779546229620890) (lf 134702523793446) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122060489179290) (lf 7453232287984164061210) (lf 122060489179290) (lf 122060489179290)) (lf 3277089)) (node (node (lf 6375612447) (lf 116561117970472) (lf 6375612447) (lf 6375612447)) (node (lf 55530505150531) (lf 6493947543058389352456) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074085041039229124) (lf 1044936280431722544) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3293521))) (node (node (node (lf 4630585349) (lf 126453166161960) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128487) (lf 136353669906484) (lf 57727649128487) (lf 57727649128487)) (node (lf 129207314784459) (lf 6272640659568023879692) (lf 129207314784459) (lf 129207314784459)) (lf 16040943847)) (node (node (lf 385031) (lf 8412417942723020161048) (lf 385031) (lf 385031)) (node (lf 26941055115281) (lf 1053968770869837926) (lf 26941055115281) (lf 26941055115281)) (node (lf 123159329751244) (lf 936856480001851412) (lf 123159329751244) (lf 123159329751244)) (lf 3252619)) (node (node (lf 2214797333) (lf 918820090991263772) (lf 2214797333) (lf 2214797333)) (node (lf 34638576148511) (lf 134705745166440) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321435) (lf 7453367395972985421850) (lf 15101321435) (lf 15101321435)) (lf 3326251)) (node (node (lf 14966841503) (lf 1736744) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172895966150788) (lf 8560036922513145774088) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407277777095) (lf 936859785516154954) (lf 131407277777095) (lf 131407277777095)) (lf 3539297))) (node (node (node (lf 1237127) (lf 425991) (lf 1237127) (lf 1237127)) (node (lf 129205167038635) (lf 15301640246) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323595) (lf 8191264172823892541452) (lf 130306155323595) (lf 130306155323595)) (lf 2007219)) (node (node (lf 2214731789) (lf 864774695634255896) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 134702523547656) (lf 3959857203) (lf 3959857203)) (node (lf 134154714497220) (lf 6494001593950499291158) (lf 134154714497220) (lf 134154714497220)) (lf 3195149)) (node (node (lf 85231410240267290920763402) (lf 8486529180390187106332) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028256) (lf 5903588682303826657288) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332689952801) (lf 828755801064947750) (lf 53332689952801) (lf 53332689952801)) (lf 3359035)) (node (node (lf 123705863954589) (lf 116559775694892) (lf 123705863954589) (lf 123705863954589)) (node (lf 13893165251) (lf 8560172030501967134728) (lf 13893165251) (lf 13893165251)) (node (lf 66527500738633) (lf 8560226107782356140102) (lf 66527500738633) (lf 66527500738633)) (lf 3309935))) (node (node (node (lf 106507) (lf 1035933476740448320) (lf 106507) (lf 106507)) (node (lf 103915728511117) (lf 8412697187890150195264) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302214727) (lf 792718200033984532) (lf 5302214727) (lf 5302214727)) (lf 1693419988264583272)) (node (node (lf 12013723795) (lf 14228324376) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 134703730999316) (lf 16644571321) (lf 16644571321)) (node (lf 8120770585) (lf 936849887629803542) (lf 8120770585) (lf 8120770585)) (lf 3277079)) (node (node (lf 18143888187405) (lf 112155286732840) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595480224) (lf 936823494652624904) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7181459523) (lf 7674755353052736733222) (lf 7181459523) (lf 7181459523)) (lf 3227973)) (node (node (lf 11476983971) (lf 14228488236) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 855760899175251980) (lf 57729796874309) (lf 57729796874309)) (lf 109412288176133265261609034) (lf 3391869))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 548869) (lf 548869)) (node (lf 1017911383730471075) (lf 125355869110316) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 5436416009) (lf 999876089398591500) (lf 5436416009) (lf 5436416009)) (lf 131407411962027)) (node (node (lf 1269899) (lf 13422911560) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488486540) (lf 1053958874459881544) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449862223) (lf 909811792090447892) (lf 7449862223) (lf 7449862223)) (lf 1007707)) (node (node (lf 15944596496403) (lf 125354526933016) (lf 15944596496403) (lf 15944596496403)) (node (lf 34638576050203) (lf 1103509462121775126) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 6272613645666841002010) (lf 50033349713947) (lf 50033349713947)) (lf 3244315)) (node (node (lf 88521223397517) (lf 105557411676200) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570601027) (lf 6272568599774962565128) (lf 5570601027) (lf 5570601027)) (node (lf 15369789603) (lf 855785095679164458) (lf 15369789603) (lf 15369789603)) (lf 3293511))) (node (node (node (lf 1204363) (lf 1053928084040663068) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 116561117970484) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044949476249731208) (lf 7453178237092054122508) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 15906726061)) (node (node (lf 112711552966797) (lf 1117012563684425818) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 125358016593996) (lf 12819243183) (lf 12819243183)) (node (lf 53331750395977) (lf 891803990382395412) (lf 53331750395977) (lf 53331750395977)) (lf 15973728446)) (node (node (lf 10268893331) (lf 954857689471877148) (lf 10268893331) (lf 10268893331)) (node (lf 12953559213) (lf 1103509463463952426) (lf 12953559213) (lf 12953559213)) (node (lf 6241869853) (lf 7453250302382673575962) (lf 6241869853) (lf 6241869853)) (lf 3162407)) (node (node (lf 6375596055) (lf 1035937872303685672) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 8781343808202534502408) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 7453376415266868084784) (lf 1892455) (lf 1892455)) (lf 3342681))) (node (node (node (lf 4630683653) (lf 136348770959400) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128457) (lf 1117018059967332404) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634058124478159274122) (lf 7453250294686092181516) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16040911023)) (node (node (lf 1302667) (lf 864774695634141208) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681342992) (lf 125358956118106) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107586579) (lf 1071967769371164692) (lf 6107586579) (lf 6107586579)) (lf 3350935)) (node (node (lf 101715094462601) (lf 8043645193033766928412) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691405487) (lf 936853184352747582) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321375) (lf 8781559990880253329434) (lf 15101321375) (lf 15101321375)) (lf 3309873)) (node (node (lf 53328528777241) (lf 14630469672) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630151028807) (lf 828759097586614280) (lf 56630151028807) (lf 56630151028807)) (node (lf 127008828350631) (lf 7453367415764194721854) (lf 127008828350631) (lf 127008828350631)) (lf 3457383))) (node (node (node (lf 79790579942186610048679940) (lf 14228217910) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8633913991695816810634) (lf 8634058113476532584506) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130306155323533) (lf 765694402843820052) (lf 130306155323533) (lf 130306155323533)) (lf 2007157)) (node (node (lf 5435957257) (lf 7527109335172172431384) (lf 5435957257) (lf 5435957257)) (node (lf 102266595197074) (lf 76974068498444) (lf 102266595197074) (lf 102266595197074)) (node (lf 14967005335) (lf 828755799991205910) (lf 14967005335) (lf 14967005335)) (lf 3244303)) (node (node (lf 102814874558611) (lf 864785690750451752) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691389105) (lf 7674476113383164837896) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025113761) (lf 7674638259462424887334) (lf 123710025113761) (lf 123710025113761)) (lf 3244351)) (node (node (lf 123708011454621) (lf 954873083708637228) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535120453701) (lf 8191264170624869285896) (lf 44535120453701) (lf 44535120453701)) (lf 128108608659657) (lf 3424627)))) (node (node (node (node (lf 548875) (lf 702645114081869848) (lf 548875) (lf 548875)) (node (lf 6778429481) (lf 105557411676212) (lf 6778429481) (lf 6778429481)) (node (lf 128106595147973) (lf 6124994649384040972300) (lf 128106595147973) (lf 128106595147973)) (lf 1071986469458493610)) (node (node (lf 24740957921293) (lf 13691347020) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719403) (lf 8634085142770878251080) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 765699900402040852) (lf 16040730831) (lf 16040730831)) (lf 2105581)) (node (node (lf 29139004465157) (lf 837755296490520604) (lf 29139004465157) (lf 29139004465157)) (node (lf 105016045559987) (lf 134702523695130) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584816600607743361050) (lf 7305631313796454940698) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3375389)) (node (node (lf 846764701413228684) (lf 128649974431784) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13624713411) (lf 7453160220494521352200) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 7453367404769078444074) (lf 15772442819) (lf 15772442819)) (lf 3244363))) (node (node (node (lf 1597587) (lf 9328574504) (lf 1597587) (lf 1597587)) (node (lf 126455045701766) (lf 981896874993221684) (lf 126455045701766) (lf 126455045701766)) (node (lf 58829979639883) (lf 6272613637970259607564) (lf 58829979639883) (lf 58829979639883)) (lf 1067481769849749676)) (node (node (lf 918828892453707914) (lf 15436177510) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16040452267) (lf 1026943874570682464) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502259728) (lf 1071950177184858132) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17249018081)) (node (node (lf 18143619768341) (lf 116558701953052) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564735) (lf 1103509463866605616) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 7453277323980437848090) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 12819112095) (lf 1008918473160097832) (lf 12819112095) (lf 12819112095)) (node (lf 125907571875973) (lf 7453205256490795139080) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808365607) (lf 8781587024572645507120) (lf 61029808365607) (lf 61029808365607)) (lf 3277151))) (node (node (node (lf 13221601413) (lf 11543863340) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 13422362678) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 882806691430170636) (lf 44535388921869) (lf 44535388921869)) (lf 974899)) (node (node (lf 1433735) (lf 774702702281457688) (lf 1433735) (lf 1433735)) (node (lf 105564995961004) (lf 136354743648356) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916739) (lf 6272586621870053474326) (lf 14295916739) (lf 14295916739)) (lf 3178761)) (node (node (lf 101165808427158) (lf 109961632350236) (lf 101165808427158) (lf 101165808427158)) (node (lf 12953575583) (lf 1103503968455868496) (lf 12953575583) (lf 12953575583)) (node (lf 14967070927) (lf 7453250305681208459296) (lf 14967070927) (lf 14967070927)) (lf 3473717)) (node (node (lf 87045020344130017658339344) (lf 15301640232) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12027736542807803314182) (lf 8560081958509419560968) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1044962122311188646) (lf 8781560010671462629438) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3391851))) (node (node (node (lf 79791760605869320014209030) (lf 128652189450294) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055131661) (lf 109964048269376) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 909809593067159572) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2040053)) (node (node (lf 1204243) (lf 954873082366459928) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 1103509461450686476) (lf 34638307581975) (lf 34638307581975)) (node (lf 14899888278) (lf 8781415873493153955862) (lf 14899888278) (lf 14899888278)) (lf 3178773)) (node (node (lf 8043492070650799079562) (lf 1026915279751708712) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557171361) (lf 720650709317615624) (lf 106115557171361) (lf 106115557171361)) (node (lf 140752589668512) (lf 936849888703545382) (lf 140752589668512) (lf 140752589668512)) (lf 3375425)) (node (node (lf 1008911880453079196) (lf 8412634126500250615852) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5436416071) (lf 675616911396077580) (lf 5436416071) (lf 5436416071)) (lf 128108541542600) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116558434230296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348923201055637508) (lf 126450682740788) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 128106595147913) (lf 5903651734897633214476) (lf 128106595147913) (lf 128106595147913)) (lf 7315742821)) (node (node (lf 80999653353768227677749252) (lf 123159530528864) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 136352864600136) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 882793492458504212) (lf 14966972615) (lf 14966972615)) (lf 1941693)) (node (node (lf 1237015) (lf 981870486713860124) (lf 1237015) (lf 1237015)) (node (lf 855787295844221098) (lf 1103503965234642976) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 120410684874907) (lf 6494001596149522546714) (lf 120410684874907) (lf 120410684874907)) (lf 3178785)) (node (node (lf 2214846491) (lf 1026922976333217832) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 5903651732698609958920) (lf 14161633475) (lf 14161633475)) (node (lf 7047258181) (lf 8560199070791429079082) (lf 7047258181) (lf 7047258181)) (lf 3178833))) (node (node (node (lf 872488965) (lf 14228217896) (lf 872488965) (lf 872488965)) (node (lf 2751782921) (lf 123159530176564) (lf 2751782921) (lf 2751782921)) (node (lf 120410416455883) (lf 7305631306099873546252) (lf 120410416455883) (lf 120410416455883)) (lf 1648378493627121710)) (node (node (lf 385041) (lf 702645108377616408) (lf 385041) (lf 385041)) (node (lf 8781505959783715651750) (lf 1117015867118256224) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085556937) (lf 111063023042580) (lf 123709085556937) (lf 123709085556937)) (lf 3187075)) (node (node (lf 2214797335) (lf 1035913683047710748) (lf 2214797335) (lf 2214797335)) (node (lf 35738356211759) (lf 134704134553680) (lf 35738356211759) (lf 35738356211759)) (node (lf 1576312652513787934) (lf 909828290133966874) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3244331)) (node (node (lf 14966579355) (lf 123159530176552) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167502018) (lf 7305658325498614562824) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407277777123) (lf 909834889216999492) (lf 131407277777123) (lf 131407277777123)) (lf 3408225))) (node (node (node (lf 319495) (lf 14228217908) (lf 319495) (lf 319495)) (node (lf 129204361732267) (lf 1736758) (lf 129204361732267) (lf 129204361732267)) (node (lf 100344827939109294114947140) (lf 7453367388276404027404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 111830139851395718072385586)) (node (node (lf 1695919) (lf 116558433517592) (lf 1695919) (lf 1695919)) (node (lf 12886352044) (lf 1103469878763061256) (lf 12886352044) (lf 12886352044)) (node (lf 1728659) (lf 8781343815899115896854) (lf 1728659) (lf 1728659)) (lf 3293449)) (node (node (lf 32437673631771) (lf 1053958871507091484) (lf 32437673631771) (lf 32437673631771)) (node (lf 1581121) (lf 630578715964833800) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 7453340377673756033056) (lf 1843297) (lf 1843297)) (lf 3408183)) (node (node (lf 87046201075363972919787536) (lf 16643981352) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13893181639) (lf 7305793433487435923464) (lf 13893181639) (lf 13893181639)) (node (lf 66527500755045) (lf 8560226106682844512324) (lf 66527500755045) (lf 66527500755045)) (lf 3244399))) (node (node (node (lf 900803497552822404) (lf 116561118584896) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288702989) (lf 1053958873923010624) (lf 3288702989) (lf 3288702989)) (node (lf 5436465223) (lf 720660604922314772) (lf 5436465223) (lf 5436465223)) (lf 8121147447)) (node (node (lf 1812127763) (lf 1008922874964869144) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 134701985955860) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120967241) (lf 8560081966206000955414) (lf 8120967241) (lf 8120967241)) (lf 3162391)) (node (node (lf 18143888236565) (lf 1116987273641295912) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695649) (lf 855758700151996424) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181475939) (lf 7305793449980110340134) (lf 7181475939) (lf 7181475939)) (lf 3522881)) (node (node (lf 319523) (lf 1008922876307046444) (lf 319523) (lf 319523)) (node (lf 4899528713) (lf 765688905285664780) (lf 4899528713) (lf 4899528713)) (lf 1925227) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 85771235541020) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 1053944574500094004) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107132035209) (lf 828747003226963980) (lf 128107132035209) (lf 128107132035209)) (lf 7315693613)) (node (node (lf 81000834017453136196747268) (lf 1736843) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7449468967) (lf 1053958874728317004) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 765703198936973332) (lf 1712209) (lf 1712209)) (lf 17181819102)) (node (node (lf 10256524826167014998022) (lf 1053928081825529884) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 855786745484361882) (lf 101166210834470) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120410617757850) (lf 8781397861293667696666) (lf 120410617757850) (lf 120410617757850)) (lf 3178789)) (node (node (lf 2080595991) (lf 1008911876090232872) (lf 2080595991) (lf 2080595991)) (node (lf 11953832472922519257092) (lf 828747002958528520) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1099008067021611234) (lf 7453340386469849055280) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3342673))) (node (node (node (lf 1409392645) (lf 128652189450280) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 1008926169741606964) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314800843) (lf 7453232280287582666764) (lf 129207314800843) (lf 129207314800843)) (lf 131407411994831)) (node (node (lf 385055) (lf 8486204919017992585240) (lf 385055) (lf 385055)) (node (lf 35737416605713) (lf 15436775526) (lf 35737416605713) (lf 35737416605713)) (node (lf 123159329751240) (lf 909835981346619412) (lf 123159329751240) (lf 123159329751240)) (lf 3260675)) (node (node (lf 1677893641) (lf 1026906483658768412) (lf 1677893641) (lf 1677893641)) (node (lf 96111964126363120197550110) (lf 127555697860712) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321423) (lf 7453376403172240179226) (lf 15101321423) (lf 15101321423)) (lf 3178801)) (node (node (lf 8191210140627843104918) (lf 136353669906472) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172896167501956) (lf 6494019600652427411464) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407277777063) (lf 999910180299456586) (lf 131407277777063) (lf 131407277777063)) (lf 3391845))) (node (node (node (lf 1368199) (lf 136348770959412) (lf 1368199) (lf 1368199)) (node (lf 102816082649251) (lf 109963645616186) (lf 102816082649251) (lf 102816082649251)) (node (lf 112713566560397) (lf 8781559983183671934988) (lf 112713566560397) (lf 112713566560397)) (lf 1859795)) (node (node (lf 3288473613) (lf 918817891968008216) (lf 3288473613) (lf 3288473613)) (node (lf 3557187603) (lf 101164197568520) (lf 3557187603) (lf 3557187603)) (node (lf 16376307922) (lf 7453232285785140805654) (lf 16376307922) (lf 16376307922)) (lf 3244301)) (node (node (lf 85232590831888008332066826) (lf 125354795368476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926222913568) (lf 6124949611188743929864) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510321745) (lf 7453250308979743342630) (lf 6510321745) (lf 6510321745)) (lf 3391803)) (node (node (lf 106113677910169) (lf 11543150636) (lf 106113677910169) (lf 106113677910169)) (node (lf 15503777987) (lf 7453376393276635529224) (lf 15503777987) (lf 15503777987)) (lf 66527500738601) (lf 3342703))) (node (node (node (lf 221195) (lf 12886040640) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 123158187999296) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989323) (lf 101165404733460) (lf 6375989323) (lf 6375989323)) (lf 140754200461544)) (node (node (lf 14161207443) (lf 1117009266021957656) (lf 14161207443) (lf 14161207443)) (node (lf 16644513944) (lf 134705744510996) (lf 16644513944) (lf 16644513944)) (node (lf 189122443018264) (lf 7453340372176197894166) (lf 189122443018264) (lf 189122443018264)) (lf 3293463)) (node (node (lf 10478164982626875818004) (lf 14227505192) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 9445602263833815416992) (lf 1071931485487005704) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7181459491) (lf 8191264187117543702566) (lf 7181459491) (lf 7181459491)) (lf 3162439)) (node (node (lf 12013854883) (lf 1117009267364134956) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 882782497342128140) (lf 44535120437257) (lf 44535120437257)) (lf 109412288176133265261609002) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p29020 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3dae24680d89ed304ac00d8ee28f070aa416a46f58fb61bd2373c0c50dce1fac3c18f3a9ecf1dfc3674f6580a6020c3638f3e9ec705d40f54f6184d60b0a7afc44909753d7677e81d69d4b3a940624f5b852e398a7acc7810f1b1fe43c64f5781120a8c06c4445811611127aac053018a1b8c3fb86cf00d6001473244478116111a7a9c05f054a03627a8c3ff09513b4e0378ed303ad3d2e0d0807f1e953d3e06b82d09e9b0bbc7394f4b81ee0bbc7504f4984a600440ae4f47806e026a7a2c5570a6d1bae06286eb1e871ecc3ee86389e833b4439b4f2b81ca11f47954f3f88ea014c1c483f307993ce679c80c49e7b1e5c2554f3b80a60fcc1e84f398dce3b4403546ed8dda031279bc26b05a13cd60298135023d3cce06982d09e6317ec21a4f2f8662073a115c0d3019a08aa796ced10f353cae12383f90d7b014c35e4f298d8e0f42793c6e30189399673282228fcb1ffc3f286568e5f088439787b30dfe0492792c053046e00ec0334f23860e0cfa790ced10e853c7e02980691d133a243674f1d80a600f420180689e370d641644eb18aba12ba739c0531d621ecc3978221002200147394eb180a61b5c37f8eb09d4b3a9411247698fb61da278cc0d305a93c5e1ab8f1584d60b3a789c0f7033e020418382ef02ba3c0c75487069d03005c0628e810d713c463d9873a9e1f035c25f477d8fd61df23c4c76d0f113c361b382d49e171b940624e07818a12a470386e29e133b4c0e74f0780a6036c04b80691e0b3b4436f4f0381ee0472126c30704993c06040824c9dff0aec1af475f8ffe1d7a77ecea90e353bee3ed87389df3093c77bc0971deb1cec3d986e09de70a9416a42c784d60b1a4abc7f10ee51b0e361879e91f723ec08689569de30a941154eef8cfa1a2c3f787ff0ff93bb61278e759cea1cda775c6770cfa0bcc11e835a9cb33aa439b475d9cb21d723f8c7f30fe13ba637580c49dcf19b416e82ea9c6b1ccc71a82c28d9b0d6c366875c9dcb079c1be4ee3828601c2770c48f01b13b7e02e81b902553b760a4836903d53b6e1278ed9818a3a0439a4ed78fee1cca76ac7eb0e553b4e38d8ed18fd61b4a763c05704763b1a767c055023d3a8602a8ea09d9b03b40624ecb90121d72764c7351d5a0b12763c03900cd1b763fc86dc9bd7195c3458deb0fc53b16040805703f63acc12787291d871fe439a4ea59d4a1caa760c1e706fd3afe02b8eb29d7b037c13b82c49d3b021402580a88d8f1e24361c0c50d8e1bb235bc7270e5e1adc36186cf0f0e3a7275dc6e701891af606286e30dce1adc35e86cf0f063a7674e806a9d731fac3c14eb78e5e1ecc3c34eb58e8e0b12759c1fb04453ac6033800302393abe04b82c30dba3ab63fc87409d57022c24480d89d4f3a9c0624ea39d460312754c7eb0df53a9e37d8ea58fd61b9a751c6e91c5a0472750c0c50dce3a7e35e86fb02491d1e36187469d3b001c1e64e9b8fee1bda73cc0551cf13a6609680709d2f015401d80e3026a3a560338e5f818a397c3674e9385623a4602f822a9d1f1f6c3844e8d828e13c2737ce6f0e4d3a2e0cf811c9d131adc37b811e9d0f1fdc3934e858ff21c123bfc7f70efd3a0e06286e70d7a1e0c1e54e818ff21b9273fc6b71cfb1c5c0e84e7b86ae11cc0e780c51cbe1c5a0b8c08702e139e607b8e77818a1b9c73ac6bd0df6047a37ec6fd0fb61cb2739c11d00ce39c637b8e6f8fee1b3a736c7191cd71fe43784e238116388a734c6c30e5d399e02580708f9f1ffc3e74e658e5e031436186ea82e7021c0b94e6383f608820b9c0fb02e53986062873f1cbf1fdc371407780b601da72ec2a71c1137fe0268dfe8ff71fec345475b810e05ca26ec3c109e10ea633983a909b91b2e365875a9cb707fc10086648bd319bc2f4867e82ff05640bf47b78fde1d2e3ff874a8d931fc4364877306b51dbe34585650f6e1ff2366c6cd0edd3966366876f06b9395e1ae82f50ede1d5640487548f6f1ffc3db4e5583960d72712c6730996137a3a6c2eb0d1638943a64e5385b6087417947e78fce195a728c1010cc91ea640487a89c9f1b243ac82f49c9b0c6418d82e304c9392e3f9874c9c9300b401785929c8f081415782649c8b0ab41314e4385560992720c01b005e0ee271fc34b063138f627584e5020938ee02d80709c0b0e447024e39811612441c884469c6f0b143938e358fee1cfa719c323063938c63568e2f864e1a62716c7db0df938ae1f18e298b721992068c0cb01a200ca713c68b0f8238963f988009c47124c2234e21835a050c0f54e1f89360362341c6b10d0538760d6814303d9386e02d8e19829201c23d6c7f70f59385e02d841f00e91a0633786809c2b159c709c48d097d384616a8e0f81a607ba706c05b00e9382e02d841d00e938261b982d49c0f1fdc3cb4e05811612442204e038ad21a626fdc08b071e37ea700c48b00c210341c683e29bf3122c6fc4dff80b6106c03a4dfd80b6122c20a83e280e7016c20d80729bf7116c24484409bf3105425f4df78d160d6c3fe87ff0ee137d6273814e9be70cac34c4df186521a626f7c5250d0e10b430c8ded8a121a2c3d48deb90121fea6f4c1fd04c5379e3f787bf8ffe1efa6f2c62d0d31143e3438525085a143a6f1c4b501b13786081816e899f133c26880329bbf1a241708331061108ce0fe82ab0465) (q (ReplayFast.packedGroup 6 0x5dc5d780e5047600e40628eb3002e01ac23985a707020f141f283e31ab11d96149808103f60c1c12987350ff21d045bd8c9b01ca08ec78d4727852634746a681a1060e0d6439387f90e6a3e0a393c76506811c2604082930582047c38481fb0e4e04b40a28fa10fd61cdc12983071a6d3e863698bd3196e3e7e0728ec68e4f07ec0d6829300ba04ac00d802f01de03f418f88fb1746321c072823b00723e7c0fd8057010206a46a184eb1a7e0fdc03586cf0fee1c9c3998e63067a094a7cfcba3007208ec07281fb01020a4c02e8e191f3b09b41274f6188ce380a70cc1fb00ae020439b87350fd61fe435d86d30e561b9400b806b1d6603141e283e50b4e11cc1f18d3e95fb021405580a903d618b4193828291f702141838e9902ea02ac05481ed03d618b435983270d3219cc32c8afd0c2223ec50f47098582047c5dc8d1d0e1205146b64709860e06840d6829300ba04ac0778ca91c3200e40728053035a02041ab81eb02ea057438387090fd61f6c369873904a20aec09f80669c33090407281f901de006c1838081052602141298e990e6a05d43fc80a90e823d82160c11f058234bc6b28d8300fe0684183829d03f6094c39d87b30e1638646248f631f3635440bc8e9901e632c27cdc05d035a050c0954f6380fe03bc0ae817b1961386670e8d9a8583047c14982c11ec6349c03f8ead1a9e03a41ac8f9b188e05e47ce8e191b113e7601a823504ee3aba038c05d00e13e6e70e8d889f3311e42418d93082a36427c5c62d05053d8e149808103f63ab47b18f8b184e3444137824f0e6a1fe43a082351dd93e1606f826f02f23e127c5c2351f153dce7b9817902ee300a7c5c293010207ec18382530e6a1fe43a08f8b04de30e40748f1a9f170a4c040830704a61cd43fc87411dda30e406f8f731f0b020418382530e761ecc3708e990006025a776c2931dd93dce61c817b19353d8e7b18f699c3a34da7b1c1fb05263bdc74c80f31e93387465b4ef79c3a354c0bb8cb69ddb03a41ac82c29d5b01740d681431ed13a7e12787350e761fe43d987410dc20b0c04b83571ec53a6604081a1060e3e140ae42c18526357c68e808103420c1c1608d4d01d23a6461f826f02f2094439d87b30dc21c2c7cc4e999c3a35b2382c0810e3a1c643ed87f90e721c147a44e1d8096386602e8f729bcb3ab439a42c1810201740d681430256009c00d80ef19520b0461f80df04de00fc0bd86fb9dee0942160cb210582388470e8e9d01561bde35983271bc90b0604081751f15047e08f82c11aea367c69d8d8d19fe0a4403f81fb0dee355c07486fb0e5f31541378179049e1cec3d986e1012e00fc65c46fb9a7603dc0cf807f04da012c02d8e9903f60a4402b8eec8def1bdc62a829100fe07ec137824f0e6a1fe43a080df046a0b1237bc05b009638646d842c1858234bc6b28d8319e601fc0d0830701ee015c14e81fb05de3a7a160c29305821bdc37d8d2719d6068407b82ef0e5d3e5e0d08f031dfa073a397c05703ee08d439746fb852602040fd86fb19aa30540d0830701be09bc12987350e761fe43d987410dc21c2c67d8f9719b605e47ccc097000605727cbc26f01be052411a82c31f1b0d5c17d4f8785f6354a37dc2ef03f6020402b82930df6309c137824f0e6e1fac39582351cc51bee17781a503f6020402b8293060e3e1a37bc2931abe347466f8c3f0102068418380f704de094439d87b30e160574163c17b19510b0602d804b1f1a0b046938ceb1d32068402582931e061bdc3fb87170e7e1bec6a780e906b2073c0ba82c71d391bee70d8d8885830b0466a8f951e461bec0748d109f2b012c02d8e988df70bbc0d281fb05263c8c68883591f2a1fac37d4f9581021c6c39b81cf049e05d41358e9c8df7015c37d8f7d190d3c8e025805b1c3234da160c1fb0102015c14981a1060e094c39b87350fd61fe437d872b0e321d947ca80e91f2e0bbc73182c11e453e5e025805b19f6386466d4f958096016c74c81a11e0633ec7bb8cdb06b2073c7c9c17718dd3c0e0d0805705de3c0a7c6cf8d1a393e4607b8f8f80aa39d27c6c04b00b63a6466f80f700aa06846af8307052639d47c14f8b9f16057208fc11f1aea367c69d8bd519fe04e465c8e8981ee067c739c0e500ae3a24763411f9ce635946af8bb91a3a337c18381a101ee014c1498f830e6e1fac37d811e9f0702047c14f8b8e121f6c39c8f8383f2094a739c29d1ce60bbc66a8cf3171e33ac03f830703f6094c39b87eb0da63e0a7c4c0f318dd3e0e0728c6f027e3b1a739c29d1f062e8c6978cd501ca08ec0d28e730262321a08fc139023d3e0e0d0807f00ae0a747c18d8319e60c1c0fd8f8781ee3a7e1298e9f0e6d3e0e14e8057034201fc7c1830703f6094c39b87eb0df61cac731823b171e03dc0924f83853a06846758bc104763e0a7c2cefb04a53e0e07281391ce53bee77d87088ed71ecc3b54f81853a06841838e63068a1cac3f587669eff35b41778cfa8f271db43c94ecd8fee1c0a73fc0e901063b342b18e7f0dc53df6078812f02393dee1598e909ef30a941684ed9835a0362374c0c50dd21f6c3d785328a0f3b641294073809a01ca281c5070a0637aa7bbc04b1c353dd637480c49ee7051c0384ecd88ea3b327b8c1ad09dd3c4e02b8f129edf008c00e8075882e01d27b6c48b01b1) (ReplayFast.packedGroup 6 0x67c0988ec780ce3b163678eb39d363b3a758c7550e913abe7bb8d6c8e471c8c39b4e6582f63992752c72d1c5a049274cced51bc93a5e09a8de09d1712fc7b084ba9ceb3aa40924e6581e6200a731ceb70799391e07b81249c8b069c73a476580a61d92395c28f0e55390e03e8eae9c6b015c7324e2b80ae3a9270cc0611c5520260418f2a900f11f47b246b780b21ada402c1991d2d200e14c8e989003015c7c0424d810209323ffc0e71ea11fe623c8eb085270a4c78d47f781063cc229cc4870a711fce14e8f4a8fd701f478347e983323df203ac06100e91f9e0308f6c8fc3066479a47df80fa3d1a3eec2971d8901ae029806a80cf014c033406d80a601b2034c05300d101be029806e8c031a1430045ff8d0a17fa2fec6850bf91436343850c8a131a1c284415d80fe0572110c0570441026e03e809a813f01f404f424f8102093a0afc07f02bd058e03f8162879f01641e743cd80b20f3204bc07d012d10c60418430879701641e543d380b20f4a1e8c05907a1058603f8160844f015c113422380ae088a112c0570449049602a812482430154090412380aa048a08ec055023910ce0418432813301f404c409d80fa0272175c66d05d5094e0408252886b020c21a467d8cd219f2184c6890611142e343850a861b1a24186430b8d120c2a128c08104a1166633585988fa71fcc3f347598fe61d623e0c7f30f811f463ff87e88e231ffc38846bb8fd61aea391c7eb0e451bce3f586f28f771fdc79346b58fee1ad23c5c7f70fa51de63fb878a8eef1de43bb47638ef21d8a3a9c7790ea51c563bc87148f731eec3dc47ab8f761eaa3cac7bb0f291c4e3dd87128f9b1f843e847c78fc21f1a3e1c7e10f851b1640486c48f8b20243e6476d90121f12264c76d09911f6e3b687de8f971db43e547b58eda1ed23d3c76d0f4d1e7e3b6879e8f671ecc3ee47c98f661f22392c7b30e491ebe3ed87ae8f4b1f6c3d2471d8fb61c7235cc7f90d711dee3fc877a8e431fe4390468b900e1a2a3fec8050d151fa63fe868a8fc7200c34547a190021a2a32bc7e90cad1b163f1865689931e8426440178d8a005a360c6c1002d1afe35f80168d771aec00b46b98d72005a35ac6b5002d1bee07180530df537a618381a105320cfa6f2c0571eb5378607b80551d151c260cb87089b3f012c71d48fb80be3bc2472c05b1dc51d060d78edc8e77022472347358112390a399c0891c891a0e33786828883022c22040b1810a02c2056c0850159167e338859e8887022c221422f80be08ba116c05f045908c602f823084d3022413442638112098a132c08904c9099e04482668e5f02246f4467f8cde19fa26fc67309bd0f8e03083e282570174095407980b601e2055c085015502a604280a8815f0214057459d8ce216722d2c6710b49168633885a08b4719c42d144e38ce6138a270c67309c11bc60438de082df021c0b7416d810e05b2119c05f04651b4e3558698823f0ad477040c5823e03146ba8d9f1a763634148807f03f61bc46ab80e90e5e367c3788d571a7601c45ea86d319711cae71a824e8da703a4079813b02ee00e4369407180e2051c6d84071809601c2378cd8d03f634ec03f8d9f052232e43788c5501be09bc01f817b1df11bc665c8d3b056e2f546cf80e51b1a07ec03f8291027e3b1c36787f70e663e72160c6290d310ade02e804b1dc5031608f82c1056e03146978d651b06312403f81a1053a0c1c0fd82530e761ecc3858f631b362394372c05d035a051409540c5852603143728d1d1746309c6938d11047601f413781fb049e379477646e583421b9402b86f11782311c6a780e5047600dc1ac817902821bee78480668de301fc149805d060e07ec7c182530e6a1fe43a086f10476326c601826f1dd91bc61498baf1f0a2d92372c07f0526357c5dc8d4d187e0c1c0728179006e09bc37d40c5818a349c6238d5f178232b409f817b01ca00e407986d39d8e041e36887f90de2044a062c1ad0526017404080c5190e34745d18c270072015c0fd80e5047609bc12787370e6a1cec3f587f90f661b4c39587410dc23e7c73182c3012e04b40838339025600bc70c40c5810206b4149805d03420c1c47d81fb04a61cdc3f580c5025604b40a28fa0818b0a4c040830703f6094c39a87f90dca1cdc3f5872b0da61aec02b81a1005e03bc74c8afd01ca08ec0628eb308e6169c769817b0072005c03583c907ca0f8c62c4ed38b4e11cc6018037002e01ac1e483e507c632fa57ecb7b02f62d9247dc081187e32a413780f302f6094477d815c856f047c15b8d2f1aca360c03f81a1060e0a740fd82530e761ecc3858d9b0dc623966a88cb10e1301fc079817702b91b8e02e81ad028a04ac00d80ef01fa0c7c47d42b78582047c3848d271abe2f040d082b71a9e0d643718cac8ecb158c2038ed28e4f163c01947038ab6075a371c0e5027605dc7848ec6856f0adc0a28d88856f06b46af808500ba04ac00d80ef15fa32b40ba8727027e039402b81a100fe0a4c76386cf0fee1b8c38180c502ba11cc19880d911ca190c15b4727995a04fc11d80e505263b1c36987eb0e860b22384c2c1023e1c24393876517463444643823b01ca0a4c09d8ec70da61fac3a18f1a8ecb01743b28f83852602040fd830704a61cd43fc86e50e6e1fac39586d30d76068402b80f31d32))) (q (q (ReplayFast.packedGroup 6 0x32b26d3ccc5178208ec1b480df1b4e33ac0a282fa9b4f00dc03386cf1d363e32662c36902920bea596cd1d1c86357a395c0c5198a1cac6b28d2f1b062f345968d511f4e3b146d482371f4e038c0cb807f1b4e019c3688e6b196203cc0bb81129b4f0a5c0fd8057006a00f46d18465015a09ac12787dd0e6e3b0c2d38ed11e16380403783c71b4d3e9e09d8cb09d8b038c0cb8cb1007205dc20380690daa1c746d5c56303a12cb66978d831f5a33cc6588131007208dc03f819f1b5603dc14b81fb165a3b140364b2d86d206bc59683e51f6a05d40c48efb1f4e3a2a7dacfb7009e3ed27dbc0ab08ca3ed62008da29ce7122c25c4dab852e015c0428da901ce39cc03486cf0f7636ac23b80611b4d39ce2038da88e573314062872b1abe2f047398cac9f673b147924e739a4e03cc01c8e731a9e05dc09d8faf820e3e7a739cd2701e63eb4675819f026239ca7d6c369035e05140f881eb03123bc27cacfaf08ee01846c84eb39d961fea6eac031077536b63dd86ed0d9e1e246ea472b9f5a08d46d68cc51d6604b4662872b11aa2e8a6d6cfad046a33146d68eb39d662e8c643813b11a93e1e203806e9bab01ac00383ca9b5b3314062872b174634440d7836903e207ac0c48c871de2335409888d4998b012c6d68cc51aca34bc6c1805703f601fc7bb8d511b3e04b4658817701e637fc7068da3082a011c7c38da6998b36b402580c5198a349c6ea8d4f032e38ec0968147195a33ac0bb80f30dde383277ec55b03a23bf47674e37852216ac71b82228ddf106c3778d8e9f1f088c6ecc7310f120f3a6eac04b035e0da43a0814903e2062403b85671de210542794cc580960a3c7d681fb198a3ddc6888e3b025a051c643826d19aa03c412781991f1d33167d681fb00ae02046d6804b1d3e3acc11e8d9f1bfe3834096841f082a33146ea8dd902ee3e527d8c0471f0d3eb67218d1c9b5b016c04280c51f5a35946978d831b52015c14b807f1b56367c09681491aa232c40cb80eb1f6136ae23c8dad037a36aa6d6c47308f6036415a8dac9f5b016c04280c51f5a357c6938d9300ae0a4403f80ed1f5e367c09681491a9e32b40cb8fb182ee158c73ec7bb1cf93ebe23c8faf037a365279ec7bb1e793ebe239847b01b20ad46cc4fad809602041478fab1a3a350402b81fb01da367c7068e1b028e344466a819904da093c7d78ec3047a3eb27d7c0ed1d913eb67858d4508ee105c69f4fab9c8608d47594cc3832e1cdc39c8ec31d521c746618f0a9da703a47644eb39c863d6c74f4cc78d361a62377c04702263acc3774cc3832e330c0bb80f303a2158c7678d02998711cc660847908f6330c66381bd1da53ea6136824e9f2b011c0798f8787063d9608986f58dea1afa7adc0e91ec93a7e72182350e5532fe74f8efa8e57390c0fd872b01ca3e1c65f8c3904de3b227a0c1fb1dae094c74fc30506a93a2613780371eb532fe7c3872b1c863a7c0968f41025a051465f826f18063a2460a4cbf83f60a3c3ee824f0b4e1cdc7688cbe9d3f390c0fd872b018a06bc74f8f871f293a7e072828f010209bc01b8e9e9e8307ec1478c51196e09bc7cf8f41049d3e1e7c3872b1f5204fc64d4efb82ba3bec1294fa991aa1caa7c3c72b018a23547c3813f196d3e1e09681af06d207c40f581891de204fc7c34fa39da201aa7c3c13918dd3e061c683e29e0f03942038f06997f03947cf806f1f02101c1fb8cc11c0232fa7c0c0e51f3e019c01e8cba91ab09b4072828f1ec11cae72181fb0102031446a812d1f023e8c61c826f01be1cac1ab8f869f4704b47b280df1f2b3cc46284f8191aa3e047ca8bae9d333a6439b4f8191aa03147c080ed1f2a2f945bd8bd3035e04b41b481eb03e206242b3856902662e3c76f80fd063a3e761aa82b50d3d23567c080df1f3a30e45b280df050209b4628814911a93e767c080b51c863e8c5d781fb051e09b412787371aa63aa46cf814719363e7466d4fa39c8603147d181fb16f60a3c136824f0e6e3aa405a80f317a63cc40a28ecf171d3e9e18280d706a93e8e1368fa31c853e9623380ac9f4707ec147824f0e6e3aa405a8d9f028605247d0ccb719f63e760798ece850b30e47b9828519353e360cf80f71d9d3e1615a8f8389320362142c03f012d0a06142869705013e067218f6584da3d927bece2d1d9d3db631286989ecb07ec764c28f1d913cae6f286fd1bc13b4e15a80d89c873b4c6a68e431e5609045dc4f4b880e35f2795cd6d1e560a3c0748c3f04de05e47934f2b9e56367a721ced31a9a390c7a58bb88df7065c0bb80390df53d2e7a58ca89ec711940564f6183f200ec7adc24f1e82019a7a5c0e902ee04ec0798039020e019a721ced31a9a3d2c61f81791ada3cac7214f2780823c9a7a8c0971deb3bd41274e43987e09bc6a680e9051e32a401f8f8d1c853d2e6a68d9f1ada3cae0968197028e337c07b828f04da07e47c7824e9da70a3c7698c3f04de037c7954f4782f6025c36f8f359d523b3a798c36905f53cae654817b007e3c9e04b86db1dae07e41274f1b851e07e4764cec9049d3c26345877706b93b4e7578bb904823b4c6b64f0788f612aa77cc6a90d013b4e7578bb901ca03146548ef9028a3b4c66f4ef986d206bc0f581f103123b4c66f8ef19dbe03f418e8ee386aa0ad476ec6ab0a821a7a769c03901e6) (ReplayFast.packedGroup 6 0x3e8262fc0d91cf60d5262dc0f71c8930fe0cb819f19b51d063a082b718a2050c70d801b1dbd1d063a0817517d230540258e1b19f52fa60d7836b054e0a5c0fd819f01ee32fa3a0c1af054e1d0467d829703f6015c0cf853118a12f7e135824e8a63016c04080851d3a036413584731db501c6163829700e601c469d8ba30a6234445ef8c271b462f9e0be8c8697bf2ee42988d1105de1c140ba8c870fd30a5c0fd80570fd2011407886f90dfe39ac7618e690222093c1058de48e0b0a5c0fd8e9d04d6093c39b8ea90e0a2ee67b48cd48e0b015c17787e9190d14c614b853102ea3c8c6d18c268a633c8c613853119aa38841b98d368a630bbc0d28c87052e07ec078811d0df23b0c6624071858e01cc038853108d602347b9453182c211ae14b8da286830aa41684161811a05d40bd8afd19720a5c0fd830704a61cdc7548f0318de38841b98cb680e30b1c14b81fb0102015c039834108d6317c0388bd516ca2ebc1838f13010a1c141298b8f03a21ce4761805d1d1e3c2c0b084730a622f9c0dd84eb01b22f7c154848517d101c616381fb17720b1c0398c3f00e230fc67f829703f636c462f8f91049e09ac74e818d06da0b5a61fc1fb10063c4c0798f4918dd11ae1a082c703f611ac5f2cbd5100603cc5bd446b86820b1c0fd846b1773315440180f3180511ae0258e1b06820b1c1b8cdb103f6200c0798cb6868301cc163846b06e21cf47b982d503f60a5c0ba8e9d04d6093c39c876918be0d5c1a088e59aae05dc65c4341852e0c1c1a0437188d605d4163829703f6020402b837117aa2d9418381a1010a094c39b8ec31d523c2c7818473171e205602e8ed886e30b1c14b81fb0102015c039805b11ca315418381a104a61cdc7618ea91e163c0c2398c15035a050c71080d9102a0dc418d48e5852e07ec04080571d3a012c135824f0e6e3b0c75488e51c42386c6d88f0319f52396025808500b6367c47281df01b211cc78584b78342067c67f446b82ea0b1c039846b0e7a0a5c0fd805717723dcc62f82a902ea020474e84b704d609f413f8df9049e0c6c3078ec31e1629b41838dcf090a37225dcc2a9052e07ec02b8bb9187e316a5dccc5f055205d414b81fb0102015c74e826b04fa09fc127831b0c1e3b0c7858be51771317e0d081971aad2f9623d8dcf060e29b25dccd5b02ee3302590cea91e05292e0ba8e9d0e7b2ebc0bb8b7a88d701cc15480d3052e07ec0408057198607bc23585670e7a2f545f48be7060e068424385068e7b01cc15480d303de159c71084b718aa317c62e8c15090e1fca25bc04b1c1a12dc055446b81a607ac0f78073055202045258c3f08d62f545dc8be888d7155c1548e9d009609ac13f8e0d0156093c1f284490e7a11ac3cf8411095211ec23b8dda949701cc6e58be518b62c841838e21029209f413f8f7f0636292a661c2cd06e6314474e8bd2987f020462a8c5f17730c1c0d0847b0a0d2c865f28e9d18b512962248098858f01cc5908cc31772357c6ba8299094a30fc06d8da31a3a12941638c3e9afb159c0f74d4d8d5a1a82252c073094a2c861538f0d1ad912965908d5f1a3a35d47338d1d1abe360c6a68d7505322c846618bb901c60c1c0cb870503a2387c367807f00d20f942ab805303f2094c7618f0b08e6129425f8d7c9b072c840398d5f1a3a32a46c18d751d8b0a9c72ec36b05a9360e07981f910052c860ba8d1d164235340bb8ca89643330c5dc80731ada357c68e8b2106e63abc6be80e71b0639746ba4d8383f20a6418382530e6e3b446c14eaf9c220b5c2b4827d04fe1a626c1c03b00d2360c7a54e8b837a0d526f6c52300a61eec7b0853104e637b2733c003000a200a70fc30705323b3476b8e1f0022094a70fc307034205726c1c3e516420dcc16a82d701ae09f47454cc39a3a01cc6618d6d187e357c6c18d751b370d9c6b24d83995207e47324d65854e0b52661c0731a3a357c7578d4d1ada35946618d749497183c5254d81869203626bfc2a7037a3daa596c1bd16591c8e0fc824f0e46085a6bdc5890c2135e626583a899870d9c15382cf04d6016c03f80851cce012c0a38e0d1952337c0fc804501e6015466180b701d6093c6be8737082a106c35d8d7b070635e2661ccdf00aa32a40bb80f3054e065c02d807f1dfa35fc0de8f6b165a360414d8cc3049d35961838299032e32a4079817703f23bea6a8c32b018b189c144407380e603146cd411f8372017408f4c498b4e0f8a062c073018a3622596c2b51c3d1cae2c18610818b01cc7d58d3680e703143958b2d1aca34bc6c18c4900e6354414b817901ba368e1388f2680e7360c6248073179a32c409f82371b453a7e2038f1e9b4f00dc06d8f509b4700dc06d81fb052e019c3678ed7198b09c412740739b0607ec14b805718921d040a4828102ea0104138824f1e4e1cdc78880e10dc236a404f80731b4634bc03f8cb10322138c07986970d7627ec308839d0b0627e2596c72b165a0a446628e9f1a4e309c0fd8c8701d205f401f8da69d3f08d474f8c4702f207040c58ec49cfb03dc0cb807f0dde364c2b18f951cf93b1613b828112113a7e11a8f5a9c87062c45a4da784de3d42662cb2d05221cac0628cc51a4e309c68881fb04de037c6d38ba304763b226d3c74102ea3c9a662cb2d0e56031474f8c471a9e33145e08da7027e)) (q (ReplayFast.packedGroup 6 0xade1538e9d031a0d8c1694111858e07ec03880b700e604445f282b70df611ac1b846fb8df603cc4018c5501ba355a37dcc9b01ba300a235c1fb0166015c70e804b1c1a11ac65c8d5701e603ac6e58dff082a371c7d88dc888d707ec7898f8910050ade163807300e202dc0888371058e07ec0398071016e04445f283731eee0adc0c8832b05ad0ade0a483731e3207aa0b0c46b116a23346a882ce822307ec0b08f7311ca0c1c12987371d523c0c0888ef70e7905860ba816116421bec62882b717a51bee0fd86fb16692c860fd81cf166a3ddc62a8b2118292cd60fd8bd5171e2c861838f03123f396412948dd9d32094a37dcc511d3a09ac12787371b622c8467d41119f26336a04ec2ef1e5501c60398071013a366c6c4409d80e2362403882c7013a01cc11b811082af155c25f41119b1a349c656829d03423d34675811101e600e403386cf1d9a3a1c0ae815706620f260fb822082af0f2437d8d4e822305d40e78d4f02ee32b204ec0711a4e0b1c0398bc1013a36241538367094604441678ceb195a311c135819f01ee00fc7a34111995a3b146a78177094633ac07b819f00b6015c042804b1c1a39f477e829f1b2a2cb46cc409d80e601c45e082c71b1a055c6c48d27013a32b462380f302f6237408881a1053a016c03f80570df23c2c781847319d6051c71d807900323e6406c81bb1b292376693809d188e32b40bd80f303420a7403f82a91b32311c65680570472365c46e8d4f02221c6478581d108f612142ab8d931bf23642088c03f0dba39ac04b820b022123766238e1b0292013403c8d8f083e364c23684e308aa23ca0abc0711b1a01cc5e082c71b12349c656809d188e05ec0ab82d508d7034c154846b0316247c307862705ad11ae0a481eb119a183c34b819082af349c656809d188e05ec1ab83731a9e390c7cb814719d5027665680f30342012c70e8e1b1c1a33ac6a78f0302ee3a6c37787171b56364a038c2c700e601c404e82a708d623740ab8197032a0a9c14b8f250d9e3d041b58d5291bb055c0ca82a7052e0d9c7a086cf1e49128620783e282af3b1411b82971e4a1b3c0fd8ed704a61a240ab8d53196e2cd462f43c380ba06e406c41579e4a1b3c14b81fb1dae093c13582a7015f0d9c167409d80e20b1c14b81fb00e6027469d80af02ae06540cd81a9034a34446a18cd507861b3c76b8253066a0cf469b8373028a23721e1cc27006e01a469b8373028a12842b381f082af01c404e8073058e02bc1e181568943101c6a041579a22309c01b829703f6128403486cf0daa3b5c38e824f04d62f9c0ab44a19a22309c01b829703f6020402b8c8702fa369c135815707ca1c6438b86dd0f7602642398449094212ec6a043c39a7634dc6138037052e07ec1b983c300d21b3c76b8b41049d0f0e69b8373184e00dc14b81fb190e0f0c66a8b45039d0f0e1f2829703f6020402b82ef01e2047437c86ff1c5a1ae47348f7507020f0c1138473189234fa1e4c373028a231a057cd3b015e08dc62e86cf0791317614b81fb1d0e3b5c6f2833d04a502be69d8c5d1a2208dc69b82971e9a33540fd80af07921b3c36a8e871dae1c746f28f2f04a50f260338039190d02be58882970102015c0ba8f611e4a09ac36780af0f760f246618d4108ce0b5c662c36d0d31330e23b84791a7e13ac6a14c5d9a6e08dc1b98d3b052e3d3466a81ad028a07c462cc6ab0a821a8a04ec071058e08dc04e4c578f3e12ba5a2c1751b4e2d0613582d6839f06b40e744b7982a399463743c986ea0b5a1e3c1bb0255073e1b9814503d5055e0e7835705ad027603882c7013a068414b81fb197203cc01c80670d9e1b4476b8e6b04a6055c089409d858e01c414b81fb013a0f1c129830718aa00dc03386d11cd6317465c43c7852e020402b87371d863b4476a8f0b00ce01bc75f8473007a00dc1f283c70b4e315c7c08c58813b01cc1638071013a12dc1e48d57168a2d0462f8cb8997f18943084c5f852e07ec040805701e600e40bb80670d9e1b5476686b50e3a057c0e884c51bd90f26042805d052e07ec0408057035a32e4079803900ce1b3c74387bb0d6a3afc23983c901b237241548dcf09d6121c6e644b7852e07ec25b4c5d81e605ec0894c3f98a2399465b409d852e07ec04e8cff096f0c1c12987371da23c9204ec4b701ee3eca038c2c700e601c404e82a708d711ac16a4bdf9d8a3442235c3671a6d027604e846a94972e3c5e9853183720d9c62d8b7b060a094c39c8e8f0e122ebc0a281f103d60c94778446b9b362f4a142cbdf059d02762988ec5013a11ac14284a3828e3b7c00d8e3a813b3b1402b81fb052e30fc04e8da3050b05e46a9409d811a0a9c0408367059e3dcc135824f0e723b0c788871d1e161b841428097013a074401f8043094632ec6ff8cc08e8305ec65b4531852e07ec3a08a4b0a6230e40cb8f73180603cc77d830518a2316e0dc82a706ce0d52298c1b900b60a9c14b81fb0102015c0428e1d01b211cc6a981970a623ba47ba81751e221c740e78f17049d292e14b81fb00ae30fc5258c1518a203dc1538367059e09ac1278f731df6316c1828e8b18b9292e61f8d9b149633ec042805b054e0a5c0fd805701ee3bec1828c5f037a36fc62d8f37049d317e14b808100ae317c6a94a4b9b3630fc14b81fb149609ac12787371d52) (ReplayFast.packedGroup 6 0x1ad25c2ccd501e6044a55ec66309e213bc24b8661172a2e1455e8b9108f6369c2fb85fb1c722e3a6d3c6370faa36867618d42957b2af45ca4b938cc613c427784970cc2197407680e5172a2e445c38b59170a1a6455ec4671c0a12e43098b8f07b6104c2fd8b930b562af26c8c1af06d20d5418783131b213666189830f0cc60514278806109de125c1a88d909b2f3e7c034840719c1365635c86d09b2714ec3704d9186d206bc59285410dc306440f74251807e0a3c1378d9104a21cdc7888ed10dc2356404b817b1701364613785f71c7236445ca85fb171d364601f8d590da21b743ef8097089e05ec66a4d8f98ce31c45b58407051e09bc01b80690d9e3b5c78081fb1d2231926c6cbf718162fc46028081051e067c07b8d8388f6356a6bac5f70bf638e46134d5b80aa39da695c03f01e2356436786d70db23b5c74d87470f3e3b3c05f819f1a563a446ad4d2b8476357c695826f03f63c026afcf07058a1124227826f1c0a349a6adcd1f1e0e11242278e051a39356620380689aaf03c40bd8d53833e3cd4383815c9aa31e2c74d8ed701e23b3c05f80c1033e34c46a882530c7607ec2d3822d1a2d35462fb85fb1c7234ba6a7c6ab0d3d35162d186290c5602c26a1c28f03f23ea269fc4850b520f3269ec0d7045a007470643bf89220efa69dc1991d4e048a681c1b5062a0ab41aa4d01814e064a67fc9830bbe291267dc6b10d31336e2f5867e99871ac465cc2f90d010efe1c883e2876f0edc00f83be996f133426f4b438c2e2d0a656c4cd09c1326e1d884e08f9b0eb427146018fc61f343004c5f8762168a62ec7611c963b9a62ac25d1c65312e2c1860a988f079c1bd4c3f887a146261cc7130ff930562c38032975f14ac5d74be982d22f9e269851a97cb0c8c34c4bdf92ae0d720eec1dd01b12f5612e860c97a7152c3514bb985ba0c325a1c08301022d0a5d7c07f00fa2d160e58180968715dc3004b4180ae1e1c75c8e691d7600341114b35810612043dd4b25810a0362590c32901b202140c74b11860e0d12525c0e701b6039462548e587120fe446ec3cd119b3d9c03547e983623daa3a0c03d01ca091c201806a8e7b1624305472b9ece01a2393c3f708023682391c2a9091e1922382c0fb1f3515262a486fb89a61462377c1b301f605b2371c62d08dd170e28986f08ad30a9c1684531809a382a283c1a505de047225bc23b11a911ae072823b052e07ec74443c981c2010c22a809a878b188c395437184da3c6a1b1c29703f60c1c17788dc85a706b41b581f0858f164439342858b86199213ec27d0d310586069812a816715042b5409d872a0e4c332407381020a64183850680e301cc1638071016e02740598bc101c6039c06d8d4f1b26311c6938ec502c1073e737822282c308dc0fb8d8d022233ac6c481ad164a0dcc0a281cf03e206242b385691c0609fc16982a90d4904461778f030dfa0882059c09d00e202d40598d4f01ba03ac6238d931a9e349c65680f302ee36240258e1d1c1a1bbc67540b3858e01c404e80b3188e03846c9816100e63b1408841619b12052403c8239083e365a088c09d1a4e02cc6238cad02f601c405b82c700e604441428ceb028605846c442859b1a0bbc78186ff1cd20f22088c3731b1102ce04e8f771b11027603880b5016e0b1c039811101c6039c06d809d1a2235046138c87046e021401c80b3054e0dac0d787e71e8234fc36783f700d902ce69d80b319aa34dc0d68b1106e605140e781f103120d8a059c2ef01e2379437e811c813b01c408880db01c602dc1638073013a02cc61c41d38f5e14da059cc0301e602cc7628c54816707ec183880304a605d439b8ea91e0612dc0e78c3e813b01c40888073013a038c7628d9b1aa50276038811101ce038c16381fb016602dc02b809d1aae326c6ad830701e600e412987371da23b5435d8381046e01b475f83e5078a169c15b8d58813b0444163823700e2044407380b3016e0b1c03981d3013a32dc07980391b6207ec02b830704a61cdc7688ed50d7601b475f838107ca0f142d382b71b71027605b80e703a60dcc04e81ad039e05140c481f1050a2d0c1b1ce0304fe0b5a142c1fb0dc5027605b80e703a602cc04e80f300720d8c5a18373050a3abc05082d6850b2d0c1428eaf0312380c16a82d701ae029c25e436383f6015c18382530e6e3b447548ed50d7601b47818ebf07020f941e285a71a020ade24583e2813b32e404e8c6e83a707ec6e58cc1060e03cc12988030e6e05d47548f031a06073c6de411180e20b1c03981111746074c69d82b7184e03745ef42b780963c8c68880eb1a820adc11c8e171a890ade68880eb1a82074c69d8c87008a34dc02582a7016e0d9c70b8dff059e351469e826b0b2e1c8a0e9c1d3184e038406e8d411a2234dc0a48079082a107c1388d3f1a8a16b411c87dc83a7321c7918d110e0a05d45dc82ef0fd1044603882c700e6074c088428584fe3e920e9c1fb016e074c1428afd16ca03745d78be914950a166cd828518a203746a942859b360a9c1b582851c42064419582ce850b31443a08be919f5074e0e98b7b17a602dc05a80f303f60a9c1b38531171e3cd405b87370509074e04282a703f602d405b805b1d8a366c6a983631afe0adc6df8cb704d60b540bb824f06ae1ce438e855b03a50d8e6a980eb1b79)))) (q (q (q (ReplayFast.packedGroup 6 0x7bc6958d5102ea1ad6167826b0fd50afe693829b01b60ac41538d1d1a5e08ec6af411b825a198c0a284ef09e206242528661035e0da434e849700c22d84581854b18260afc05f8a4b02ea12dc1aa82b1054e046c35a8c871a8e01c45848d2e8237125c6908c7b1a2a34a408d8f9f081a1b4436e82bc8d6b036c01b86b5191634c468f826f1f3e1e9e78280968d6b036c2bdc5fb1b4512de187808d03210afe06d805300fa0afc25b86df0db63aa476780f1191631ec643829b166912de6be817501b600dc24b82bd07ca103404c80690d9e3a6c76780f11906114464342bf991235046948d4901e20a6c15f44a581b600dc029807d035e125c0308b6106d21a74330819f01ee3b3c37c8e2d1d0a1b7436a815f00d214041f28c13057a129425b857b06aa150418281ef02ea354a2bdc28d054e3dd46d484811b5d12de01b80db01ee067c74f44a5806e036c07b819f1d9e38b436a8abc857b036c01b8d7d0ace12e40ba84a4831306bc331814509e213bc24b806116c20da4581869d029204b4330857b096e01fc0cf80f71d9e1be47618e850d6a2c94146815f057a06245c287a7134203946ad8481085e350c65749a180c206bc24b8b25054e2bcc65947a7825a01840d78497164a0a345c282a71d9e38b436a87010f4e1bfc73486f91cd600e45ac8f9f16d22d944d08da4970b039c23a8d5a96cb04b41c68061035e125c59282a7051a2d845798d85046e01b475f83e518912d6601c8061035e125c59282a705620a340968ecf1d52015434e8b591ad6120475d80e715e6359a5accecf1c5a1b540728abd8482019a4d0c0390802044c27f81750aae07ba15fc4811ab5062615e86610cc6051427881af06d213bc34e849700c22d8425b857b033e03dc0968ecf0df23a140af85011826052458186b509be2c9415382b11c5a1b54735865d16b23b8c34d81ef02ea062434c8abd170a32c465d8ca901ca00f411d8066857b06bc1b48663028a13bc34e84f1092e01845b08661096e15ec0cf80f7025a3b3c37c8e8502be1404609861302922c0c35a84df164a1bfc3d98e6b1d863aa415e8b7b06a206bc32e8ee30d3607bc0ba81890d322af40238bd882bf06bc0b1815f060a05d477181ee857b01840d78497164a0a9c146819f00fe01545b0869d02920af45df8c2b17a10af603081af092e2c94158828d16c20da434e814916ca3aec0768b6917762f0c5f681fb0bf6093c15e82bf13412da624b8af296cb06bc24b806116c21a74240842f1a862f12023c047022518de2fd863696c3022415680d88d6b04b407b819f1d9e1bfc3d986f91d0a01fc0d7869d149605d46a9815f060a14041aa828d05620a9c5c986b5181e2da45b08c1316ca30ae2fd84810c6d304e71c8e050c4a1832607c0f7033e3b3c37c8e8502be140471686d500fe03946ad8c0f007a00e46058bff090237ec6014c0f81ca01a41f28e1497273b3c37c8e6b17f22d8c5c2c03902252d9e71686d51e49292e0d7854103dd1ad67678e2d0daa1ad45b48b6701da360a35aca4b1b1a00e47cf8069080e310225bc57b06d2198c0a284ef09e2052435a82e31d261ad41878311035e2c0c34e812d16b2364c25b82a70cad2d660d78061092e0d4459246b580aa06bc581869d025a19741aa8ee3051a0ac415382ad0a961a6c0f781751c4a12dc0c48699157a1ad45c2811b1a42345c63e8d2d1a5e02040fd80f100722d625c2c05516da2e8c5cd8b99174203c404181fb008e2d661c28f648d6b1184702411b81ca01545ac8c83191631ec6438c79007a10041c2808103f601a43678b3502361ad25acc0e501e200e47d780391a36041e200810700d12c2601c80f10bf63ebc68e44b7983630745ad8c2b183235d425b4b0382020c4c580c54b0eb5195e0d78b008b5f03c407b8bf08af706bc1b48663028a13bc2788061092e16bc32b857b18260a9c580c3550a820c3c18986e08af7198c0a284f100c213bc24b814906d206bc59282a7171215ec0738cf515e706bc6be81890ace19746638467097915ee0a2866309e201840d784ef092e2c9415382b119ba05245c48369046e00e434e8cf9055a3394146812d05b20cbc579857b03de03cc0c38cd095e705143318af18a8213ba2bdc08103f6015c5818b0100ce1b3c74386b51d7e0e042bd85a70cf216ac1f182f519ee1d5c20787e5070e33c232bc1af18d22fbc1538b248b5f06bc1b48663028a13bc34e84f100c2125c0a4812d05b20cbc6c8828d05620ab432b8c6517de319c5b58c750476039457881ef1dc60c4c2d74af18d3a31d424b82d9065e061c2d7cc61007603e603386d1010207ec02b8af115e6019c3678e871d7e169c33c85af0b560bd463987570fca03e435c8381070e0f8c2078c6c8caf051433184ef09e2125c0308d91055a0ac414681af06d21a740a4812d065e3664771854b0d3607bc712865711ab04043ad465782ea198c27882d911aa06245c9865691ab2d64608838b181d195e0ba866309e213bc24b865d0d3223545c38ccf0072195c0798106957b0e340278469015a18ac1de48d58cc613c4277849705b22af41c58ce30cae1b446d085f70bf638e466f46578072365c034846707ca12e21c5c03900a608ec7cf81fb0d9e1b447438e6b1d7e19e417a86cb11aa02042fb86850af238e45c285fb1612335c32b80f30716) (ReplayFast.packedGroup 6 0x1f0c2cc487b810a02240438c1b1a0e05f463d487788fa2392406cb810cf91e9e44683c511151de60ac88a28df31a243e846e1810a021c37043098d120c220f4c085010e07a43bc41c9964a38940e4889083d31be464a817b186507260638e25032221d406481c906aa219c43d8117104a05640428087190230840be8b3510ed072606380270256072435981e910dd1de63bc8d0a839338940c888750392219c7128825112e19dc1708159022e2df404380271f361b940638e25025604b4045808500f60cbc19d833d09ee203435686a309d62e7c69b8c1f18fe34d401c80db00d211f472f41c99c4a064443a88670d5a031c0138e25025604b40648029170a051c7488825112e0564043867705c2389408b8b7f065e203442b88370d4613ac27b87a7021f022c042807b0112021c087810b1712305c6138c1916b6306c61281c9170d2e26045807b0112021c0be8d071a222e5c6828d0f01b62e1e03481fb071236525c2c82502b202140438d09183e05f463f4b818d961fd25bfc67705c205645bec30b1c9e1d825bdc6690d12148c41281591d660c2a437c5410add21b604580890c36187c436886e90ff0cc443f4b258116021c269851e96131ab4410487f8d5a21e23efc03700d23c143ef419190ea009c063812b022e02140438b2516122dec43f869103212dee01380c702560324042808706aa2de61948b6983c6063a436c3c510d92d9633b82e105d63ac417a487f90fe0ca40f1837a96b3021404381e5031d21fe438887f010a021c59a81c1031521ee43b833110cd21ae43d833110d52cd633b82e10662395a584c027018e04ac592887501922bf4348832b06520d545844b25810a021c0a2818a96130214044868110e6220442883311b0e09c46264afd810a021c0c84af382fa05dc6144abd84d6292e06482d093431a1c3e848cd8d621a023d3cb6d05d631e43a9823f0fea19f23bccc8102fa308237cc17702f22ff2370cd33189a05ec65a43098c36092c3fd8ecb0611081610182050cc91b6e040828f1dd11ad6056832b015512861c684a08caf12041c485b107a515ee2d883d0896f2f9c22344a5810611fc3dd446b853a06a475d442b8272048a1c5c5590a6d0c3e0d780d8857f0dcc16b42bd83620362137c2a305a1094624584ba831306bc153836b06a9057e6f3867c8137017404d411b96c20364043831c81f3113c2258bfe81bf04e45f7409f8c261894220409b80c213ca049c4990d3d024646683d080130da400482fa80fb17ec1b840718b9208b2004c6610cc606bc0a4814509de13c424b80610d3a2c0c5b08189011a152c60980f900122e8c5b68b9b174e00fc14d85fb00e2129415882a717322e740fd80df04de3bd404d4071892e11242278451174a046c5d04009825a05240a2866309de13c40d783690d3a2c0c0c4854b0cc2125c0308b61182603e4004819f01ee3b3c37c8ec31d0a057c0388005007e2dcc5bf8b7b053617ec03e8093049d01c60cf80f71d9e1be436e808d035e125c0308b6106d21a74048825116f62f0457e8d57013e0c141258355056201c2128c19f01ee3b3c37c86dd00fa355c0bd83050132027c1aa80df054e09c45df407d833e03dc76786f90f1a3b0c03e8b7316fe0a6c2fd84810862356c00a80df04a62dd418282a706a902460d7849700c22d84224809116f6113c2288b7d16f2046e2b3840d0971024607b819f00fa355c0bd830506aa0a3415882a701222efc5e080df0856356a048cecf0df21b74761807d0122025c6ad826f08562f32048c09101be2f345d8842d03f6093a004c1af092e01845b08369171e2dac5ca8b87170200fc079817b00122e442b380e10236112422884b9081a2e3208dc099013e037c1358b89054e0b3a070c6df0de6044a004c4810bf60a6c070844f01321b6c76b8779086210cc0048015166a056c12940f98cc2198c0a284f1035e0da4277869d092e01845b081890a96304c0a4812d006e036c08d82bf057a03e4187844f04a23562187c03719e631bc153817b080e1ad2128c6d90f3e1b4436e80db006e02640ba817b03de31d42ab840708f612a207cc0db006e198433184f109de1a7460980f919de33ac203847b089e01a479684aa81f3127c06d866309de1a74278849705b20cbc07c82b103fe094207cc26f051e036c01b830f18ea319411d80f8861f036c01b817b0f4e365a128c49f0cc613bc581869d09e20d5418282511b1d0af60c4811b057e06bc1b48663028a13bc2788b03011a152c18780db0cc206bc1b4869d092e01845b08c13028a0b64197828d05620a9c15e8c6919f233cc672817b0af50af6096846b1afa05d415e8c6f19d60e2c66f446b98e233b4670817b07150af606d8037025a05d415e86df1da2019c034823b07ca385467042bd81b600dc24b8099012e11441378ce919da103415e42bf8cc2198c0a284f1035e0da4277869d092e01845b08b030a96304c0968cd519ae333c2fd8a4b096e0d5415882a7199a11ac668411b8312036c01b81af0cc6051427884ef06d204b408d82bf089e11d46ac86d10db21b743cf809902ea07bc2ab8407095112961b48663028a195c277430f86aa150418786e0857f129406d80370cc206bc1b4869d092e01845b08b030a96304c6438d271a8e101c03486cf0dae1b643a3879f057e0d542a0830505c6)) (q (ReplayFast.packedGroup 6 0xf4a430c6950511217e71d885b803a3a4242cc2911c69215635b822290a7067c0d08e56840f197c331820690a30c8c18c484f87060fa41e5484783ee20ee14f8222906f3e8c3cd48358efa1e3a068c0d107c520be24c83e2905b1624309482b855609ec168482988be0e3c22045138a261d6a413c34b1601209672d8e9090430c9434c481f8a0a058a409c19f1c8d203e02a81a71dd11f8e28a8e048f730a5c11347a7834a049221bc4370a911de62b5809b1bc50e6624a86050732110a3b1ca3912aa043447c46e180be08b401480d88c2b0c8434c45ff8d6638ba2cec5770b3114762698519077e13d21d8c6970d1e3b921d4c1af16c1023e2c0808e850f0cac31680a7050d0e961d283af006502c602780b086df022c0448d7a8677064446680c900523a440c880cb0116022419d85ed078a19244388845115e22c410e8d5d1ada17ec6b9433b867603240148e91032221c442288af043a35c219dc1910baa0cec3418845115e176c459433d8d6219fa19dc5d5019200a474881910d0622cc42285e10bbe221c455830d8b020c261ed85ce839f073c035407b80f621d2047c5e70b3901ee03d808f116509d604580870a3902560148e90811f0644466407b90e2043c0c8884f00f6023c44f8829104e19a40648085011200a4043852702b20b843448d23183e334c13a868b0ec60c2c1778e911a31023e40d88a880f70214043807b011e2de403d8828811f208427d880e80f7213c33486890322043c295807b10da219c34586e10e2a21a40ac84cb0a5613ec27b881310c60ea44328095030207040a7407b8a5605d44278191021e0b8403d861f011e0c34592889102b20c245bd430d821e064442786690a561a2403d861f0d161d8c170830d06160564413430d8dc2207c0878191109e023c295807b06130cbc42782e10c3e0c3408780c9010a00a404386ad0d4218f4116836e811f19a4295807b05c219dc04786e1061213dc30a43098d12187c3fd87c505c2092c2bb8309061a17fc19781590c6221fc350408f8d12187c3fd808b010e226c1258577061a1b140ac84c30a3e224203dc52b0cd21a24045808500f6022404383b10ffa1ee427d84f7011e18541e2889911061b8426588a1075205644458095183d023e170852b04960c246918ce71886362419e833b011e05e473c847508fe159230ac175010a021c44d88850dc2132c3bc83a90fc6307a1d8c08b010a022430a86210c361e9c45583c511360ec42374361992631fc0bc8bfa8323043c1b08875109e208c06480291d22064443841e98c5619c434c419186ce0dcc0428087031620a441b81e9060e0642411c08501120a0240ec2db05d50d861b0887490370ca404280871055206624086ea8fc702544464377908a177c455436f84e2303460c82ef184106460428087032207a21b0c10f103600641b0837306d2386c1b78847019200a47488089010e333c68a8d211a4a2e6c177837686df20941b74377847620ba1b7c36f06ee0da406480291d22022c0448819103a1f8c41d8822903b20bc10588528fc70214044882d0ce21a643148835012a30f460882ef18890d8640d882506c21f8c40e88371051209e37088a4903b09ac064882305a22072411c24b10a12076592882710461894356881c9047208c0ac888890a31de4370889a8fc71f8c55e88468fc7032413580850112021c60d827705a234821b0c0850112021c1b683610fc6211e042808704e209b460e436186c2206441b830703d120ee1e2882d905a082c108883a905b20b4106885a906b20d410588549073022c043853d0a3920de044887b106e05e40bd8c8e906f21ec042808917ee05dc617481d8116021c34c865b0a3e206441b8859041620e240cc81d0416206241bc085010e05645748af502fa2c2a413c8a510520214044808702b2025460e826d18351de63bc88269057079c0c747a78116022430d861f0f4d20961948085010e2da417f481b903620861948afc9037389440d46e18116021c370481b85f2205c40d8866902f209440b810d10ad206e17c80c900523a4408780c7104a208440d81ec904320dc17c8817003238ec0428087104204dc4154831826e2daa415cc8d16de318c177823b192a0d9c648482198c22fbc0bc8c629037043c35880cb005619fc62c8edd0a820da4279856d0b7a104c1f147e3983609dc69046e1899a147a0e4c1e305fd064644082ef18c2332c0be8c0c821f031c0428027011204ac0c881c9021e206c37087e318b60be4423885f04160a0442847e39036072446688b28dc3009c063812b0fc62334370882a8fc70be43f1882a9037043c0e4819110ea009c063812b01920214044835510421f8c40c881d0416206c16a82808b6f16dc33248219df220ac0438b25114e0564699481f82b222923f1c14503d1043e0e4819110ea009c063812b025a03240148087065e2c943f1881f02b2208462c81ef10d621cc33786a90d421a8c33f868109ce13ac0a38e9105ce19942db888100ae20c44308853039631dc5cb8d0f07ee043a418c3311062087443e4881810a021c6828c7902fa3062439c87306622202410c6ad10410c363448089010e0c345868eb290f30c9c0428089051120860638027025632e40e488b2903f207c415833110422c2465c47e3914e21a443f83310d020be443c47c38fc6) (ReplayFast.packedGroup 6 0x28c0ae44578b021682138c3db0b9505767128471064a05d42c2845708b2142421684fb0cda1a1c1828271109a212c4f182db0cee1d34022815d0caa13142638601022607e437a415d8cda1a1c3d0804505b61ff43d58b350afe0572138c42d0cda1a1c3d087f10ff61f143fe87ab0f2a295c33b867d04e217541cd85a10b4a15d44a4868f0bfa0554318850d0a5e1a7a284cc6713f511667128aa082bb1a1c6f787d30a1e068c2be80f302b9115e7128ab484e310b422b84590ab209c4615850882bb057474786be8b0b1614310861913f5161654f861b13d50ee600e8031077111c623885290a462a62238ca9b0a4a2aaa051c0a304bf152c5f440a38c52268c1d585851902028c238808504be168c19286610b0e0c5c654869b11b9279e560861b13f9268e7128ac3134628ea051c629003e028c1d98470934732d427b89a30416279a662c2db0cee0bca4a4c6610b0e252265ac9b7041627da63acc9b062d097e63a80cf04be32a22c2c5850b4532ce18c831b0112326a658c08701120c6a657c4cb0cc932a61928c9b0066059c4a44c9b85c60b940194c9386360224649474d8cda1d3264ac34b06f52966343868514b111c6238846e99271ab41a58e4d0636324615786a0991f1a3c350473b862e1cec3324c8b822639b40e84c87871e110a554caa90c32186c4f9408f8c52023a640c6710c522082554caa90c42282a63fc6a90d3d31f62c68664947f083c4bb4949863a0c641568264926725244998527147d2526291852b1261251e4a385231291255e0e5895698f7198418b4c778a5a2462518cc77146214b44994c778a5214ac4964c7598da0992639c21118d51b26364867c82bf185c0af859c954b0ae45524c719c4e1672637c1e3032531b62c385a298d7082c4dc47c98f921e1a634c01d11f5319e10589ba98cb0d4c35146c585b619e43624a178cea285a60ac5a50b3e0ecc60a4c61841e25aa626c20d12fd145e28b8664954b07041af4a0587b613b24f7c61713dd27c6502861f0c3a27c2502ca050c422a924f7c61b0c3227ba625c2b9050531262448442984f18646134c45872212442214471888e12242384c17864e305a621c6a90d4531061518268987b0cbc1794c3785720d7a0ecc1d901b130ce356869e811f0eac0474c2f836603ec0b74c1b8696306a327c7d10f421fbc725864f0cf930ae32a86009853077c17c837a984f15e43004c2580660b94610c4d70cc9041626b810492af0d7c4ab867c983b008c067826898371ab43514c178cde33ea608c3ab0b45303e1d985a28c031a143004c0d85460b525f6c4130ba617b258bc5590ac62c5a5f3c6171571287e3448685143d01ce0d080728ecb039c3b24b6b892a2daa363c4830d8d2186349886097b703b4164446b80ae11aa1c5c47907152c4614c8b1082230a740884bd9847a38da403c0e7100d2e0624f8b8096bb189c5ae4bd1854a217a361c3f90d85207e0d1881e8af712142bd4bcf854e0c3a3fcc6ab10dd093614c824c8fd703ac3fc429381d20a4a29cc1a90a7100de01b87ea979b07fc1174935854a24d2592c1b716492f161548e0897870acc0384bc1864238fa5dfc6231895144e0db8512977b1aa433f4bbb8d5e1a025d3c04b1c19170e0db85c28e77181c39d4ba58d521a82397c2ab0e5d2e8e347869e974316c442a4b9f8a36198c18e4b9b83ce15c25cbc2a504612e5604e82b69727160c311859e813f027c306488b826a222a5c8c383079d2e3e1368eec971b125415786090c91215643f88548f7307ec3dc4b8b89a6152c2764b898a962f9a5c3c6ab0d452e165c28acd0c3a2aa25c2c6190c2e2a9a5c0c3f30db9144e081851296ff1bf40914b7d83ee0a74110417f8a4e05fa5bdc58d00652de62de882e96d7182425b4b69883e01da39ac1fd0e69209e0da8315055a03ec1aa875b09a6209c276487d846e21f249ac5bf046124ae02483fd0b2e0e82491c0fb1dbd242648489351246083c49549358416083449a49099212246c108890a96bb0974141439f8e421ca2021c3fb08aa010c23b8383109e0e7c3c046df80fe03dc0cf8e808d8f01fc02c81a30d8e213a1e4c38308ee0f2436f8eb907952d6e026841d00ed2cd616d8dea907716c441d48a583ee2292592c51502dd2c3632d84f496171aac2b940b38d5602ca584c199160303c47674af5834e3b3a574ce2507711b7636e83ff0806377236ecdd10812374a04bc6dd012d2af629e84be9123018402f85ce8d870fc4448437586ea3312256c6c3095923961258dde91bb018402e865f09e91ede33e87b705d522c60fd8e3491570a5c75f48a99daa088a453c36d05a9229611a8858914704dc0cc81d6914318f4350489d87ca17d2327c64f05d522663c28eb91c5a3aec0058ece91230fac5ed488d8cbe13c2435c86b1779222e14e8f4c813305f404c48899112343c0bd8c36911305f40bb8c24910b132c64d488385de0a7469d4881833e39e2070c0e116de2d5c0bc8b6c81c303845ae817b172d03860be817716b50266070809890ff005400288dc90fb09046b1487390e6227243dc06100ba13c22b0c5610fa10bee17d8ef890e7018402e84cb09e10e7e3bd839e827704dc5c54131826204d409d8c6a8263324c0988cd890db3a94113486b846a2f3a434c32b1a01219e06782d490cb0c841be4863802a))) (q (q (ReplayFast.packedGroup 6 0x16ce33c85b29a67162431e860c9a630cc46ef835b0492312a697c6731be534b666b85d2872f0e5c28884469a5700746ea4d2980623a4215ec49b0579349e2aa86a29a4b126c249873c9a4718f42e64d0d89a62a2a64ac21d192921ae4358237048235a2664c0e5048e33ea0eac55d03a9063e34b818e991719cc34c483581e2066464543a1870a10c441a83a08097012c05645178a2e0c72523c62704ba0c6c18b866102022c9430849859992261452345a58c521692684c089055e3b82664c17d148d30660be81771831089614e8224974312145d04c99833603ac376476f8ede1922648c679043a3242366cddf06621b3264bcc971b3a08d46b84c97848608e46b04c858d5a2ecc3514c358b5a16c46644c23984605ec0bb8c349847308c0be8d0c983f307c6004ad195a22fd2641c01f1c1930c66418179192d307e64c817919092b4663c817919192b3e5ff8bf518022b2e24281f707060fa46334a47986205dc60f49d787d20e0c0fd848518cd26160bd8d088bb327942ec89d692ef27444c2821112ed2856105820d148d27965658acf139d27664ec8a15041627924ecc20f041a2762567c5d713a52b2e2ed85df1595176656785d915a1025604a80d89a43091c0374d1f807601a2412c2b11049313611d8c4c9a3b08141314d1b83fa16fc1164d198a6603bc280816e9a2f081439942c39e420b0a68ac5bb0cc9344617781229a1f1b543d284fe9a17035425d4c878912321a185c2e10615341e742871896230a547308b1086c72ff45f78bf117ea0d8c5fb4d0183323d7408e4cfb851e0b2267cc1f70445167e2c085e50b3d335e0fe82ab1d21058666b823101fe058267bc4151c191f2e2d588470e621f2c2f14cf596820f34679c00f002a38d2666c623199933c602a805705ed33be21e851e99db14f428d4ceb856608c2674c4750955339e249844099cb198c27748d191a213ec4fb4ce389ae13c2670c6af0cfd1bee2a586fa99bf16c42d58dba8fd31fa424584ec99bb13941024cd980a63ce266bce5b045d33562e084a09257112c4954cd388ee213a668c08905560362667c47d07120f2a083c039020d33362c1860c999703940354cc78daa01a265cc331195132d624281f718cd32a616e830a992b0b841794c9387da375a648c2e106620bca614cbd504ba31ea5eac62717a92f6e3588c2896230a545ed4b0983422c42097c12f16112eb63568bac97371acc5cd4c818c5a303a2cec6170b39317e3148c5e96bb0c8c5ae4251882609422c3c62b0b0d140e343850298e319a4775488380ae220a40cc083103131ae02a8ea290a7065c4294899852e3d0204cc055113100fe01f809898cf16c4731883a98c30ffc01e8068989b1cb436a8067000a088a615c07f1101309e16680d897d314943d046478c8e1a82352c7230d492f7e35082af13c20c6c080816e978f2f7c33e42bd85520af25d9c34f069a03621d8c6ab069a1a8415483b0975b0c8464a4b9f809a01da5bdc32903ce064a268c4cd09a21d6a2c3c5870b3d2a6e0f2856f0316144c26f413b89f62a6a098c13102762eb25a3c08701120c7259ac2a304c52c8e0d980fb02552c160da875a953f26dc10e8ab095333b3c00587ba849f17ec1274a8b872e11020c3c18702a52a1624b83e294b30c1c4624a23837a13ca501c04f1ec523fe5118a028973123425c48ef91de13ec54244c591fe131455b4a23848208d45d94a039ac208dc5e345098a122ad2143c66501fa13c20b4c1fb00e5009619585830c4e0974306802502d22e7c34e831a804b160c313825d0c1a184424a828708820094045832b14050a1e51185830c4e09743068783050d28fe2a1856c9407190c06c83531405288e3388a0b8c4e38c21a3c3471b01280e0b2831a8bff189c2ff486f8d66079c43749d585521a822b5c5df12e9026e05183250a82316404d835306a22bf42b543c789e20f1c276456b8d5627540eec56b0ae615140ee4a0183ca1fe24fdc21118c127c61a58c5893df1acc0f3857293d71abc65c49e186a2324418b49d5896603622c5c6650b162dea4a4ca251af2288a051ce251292028c51c8c6b13f1270651f89e09347154c34f494993fa084451d48dd89f623f2216c42d0e91230e4d78525138121363428c709097083446147fd8422083c4ba47d390e603623e2ca390f5731344ee45b3843a16ca3cac6a9174a1dbe24d86a28d1f05140c644b189620362341c0611f0519561eb86488c030e6c27145fd8baa2ef2285c9ef13e1131627c8a8a814738940518a3a894f1354332444589261112216c7a90a15028e051842d094e0cf2260c2f90d05129e051842d098a0c9425381690afd129e71286b1190211c42f584c11552179433683250afe0d2c60d816502ce2e9465c852f0aa604ac32482a905660df40e08aa1094e1dbc5828a59168e0bbc591442d84be10b2253c4a7151110b60518e250d5232045de84710bca2aa432a842d0c022802216ca790d1e2afc4fe842d0cda1a143fd87c50af2309c2fe8631174a0cbc1368df68d1f27cc10589b28cab282c10589d48c03082c4e345858a462ab2262c4c5140515fe1a58c928afb124c22140a384be028a287c6850fa114262948aa08147028c263ce25147509c62c08270898b082c4e540a38146057222ccf7b0b9505767128ac28147028c7128aac8147) (ReplayFast.packedGroup 6 0x20361f983e717b912e60268e0c86ef072c0bf430989720ddc40685d5105a160406480291d220c22416c4b9108a176c457480d910e12e42f088448fd3189c1b747c58c5a37ca3d2c08b011220b236ec5d507f21b723d1ceb9199d1dee0bd8c2c8ef3222460f47638192031c03d83548da302140448bf704da2fe2333c59717fd07460bc81d08c17169c1e945fd9d720f322f8c78919311586044808709ff0c8418d44b98bfa22ca1d1c62918290b7e018802f05cd0b0e2c08d2c830f0a241458c1d1ead05f6295895482a7251c295852714f5050e044808b0789045612e8323021702ac14441078a961a7a01fc2df02160baa01cc65d0d2a02240428b4710c201ea01bc7631a76196c01b81070072054459e841709e100e601f81430072041c01b86710cde196c6b084f0807300fc3b18149022a00dc0968d3b0cde2b845838b2f007203940c34107807e1d8c69d810702921e8c57080391a761d8c01f80370cde054c0838115025a2c1c0be8b5101ce061e03486cf1d362c045a4836905f905f632d84ef09e2125c25f41438cde0dcc17e4115806e054c01f87631a76196c1f284f109de125c08381490c162b8420384bf16a1041e338866f0bea2cf201bc03f0ec634ec0a28b3d0c161d8c01f814502862b7401c8d3b167a04b401b8b3701ce01a436786d50efe1e94083839b09fe156459d811509d6108a08ac6710cde17c427585a717222cca083c03f0ec605140a18add025a00e401b8b3701ce01a4367877f1a7605f201bc763007e00dc0a2814315ba00e409686710ce635043f48107101a1f12083c28d06ae1a54346826b059a0de459482b101ca2c74034823b058500de6a0803f0ec605140a18add007234ec59e8153025a12e43058107166e039c01b8560820f1d8c01f8145028634ec59e8add0c1606b40a986710cb219bc3f480d70cce00dc0728b2905523d4c5f684be806f05d401f8763028a050c56e8039025a041c034801301e61b44587877b1cd6061c1d1811515d6084401b46678ce219bc59884190be9182e338866f1139158659e8561166e039c03486cf0efe05f659e86710cde05f42fa456196621fa420c8f0e897300fc0d6815303dd05f66ae8b3308ee0f442d385ec82a721ec0a9865b15e1054e6a08b4e807f19c4339803f02a626241078a5282a719cc509403f9a761d8c01f8153029a12e402e81170cde19cc32d82fd1a8205f451e812909da19dc33e87ed0eaa1584346869506fa19cc3388a3912fe154c61389dc8ac319cc3378a3d0cee0cbc17a82e1069628720bec17d0cde19cc4df8671157505f616d8763007e05346a0866f02a60bf469d817d09721de402e81170ce2196434a868d0ce61a4c32d84f70cee19f43f787ed0eaa0bdc17a8219065e0df409484ed0cce15844068c27091a124c24d8be70ba6182c54385ed0849203633386710ce627e44b545618d1a1a541be82190cb219cc2b0880d0ba6126c61389fc901b19c433785ec8ccf19c43398c728ac3199c56a856116311de602e81170ce2196434a868d0cde19cc32d8897156e2abc51b812909da0bf452882db0cee203417b82f504322a7c19785d306fa126c613821113ed12e60be8d3b0ce612e455a86710cde2c5441a8779163120d658a86710cde156c5a98779882617d225cc763007e13ac0a6417d8ec600fc0a6868d0ade155c338866f09d605f42fa803f0ec604b469d8b1915c22d2c01c80e307ee343c034417d8ec600fc0a68d410cde054c17e868d0ade13ac2b9848d0376155c02e812d1a760f946a884ff0f4a1b540be8b1915c200e4071806882fb19c432c86950d1a19bc2f6817d06fa3d4c15485d282fb19c432c866f0ef20ac45f640f1882213c201fc7631a7619c4337865b007e2c4c58c814709e2105c2fa403f82fa359c3b18d3b0ac600fc0a38b3d166e107c3d1403f9ace158c3b1812d1a76196c27884ef106a2e9c3d18aef16a22c1c06e84b901e2112401f4835882e10545a847a38ce219bc2fa417d8d1a15cc2ab87631a7619c4337804515ae1e8c5d385f5025a2cf4577814701ba05f441a8b068f471d8c0968d3b07ca107c27f8b3d0f46051c74d812f160d2b5e338866f1632107c2fa49f9841e27e23b1c66f1aa604f43b182ff16251d8e6a98d3b1abe21ec27d813f027a352433886950ce61a4c6b18d9f00f2359c56b87631aae2c5c0f580d71ad2309c1454d698ce219cc484810d0f55277610689dc95af01e46cf866f03ce2b5c1818b3d15d6107c20b8b3700862cca6b3c6710ce62abc4db820f146d358e6a9813f0cde0bfc56e4d6187b617b26afc6710cde19cc4df8a3d1577083c55d4ad78cde2b5c1818d5e95af079c5bd8d9f15ad357e59e8b3116b62b726a9c67311f92d3e62c8edd01661fe415a8d571dc113260f3856e802f0e1c2648016962f1a346a980d88ef31a3459682b50ef12c5658b8b150ab6158c5a74b01834a2c026aecb3d081e2cc22a1c1e10a8615ba426c6171099356632e869501922d1c1aa4bc78cee2f1a3f4cd5710f6196c3f480d89aaf196c0d88f709aa714fc3bc4d5190f61a342b785730a86378a6a4c6950ce62bf440b4d479572175c55f4d418cba1a546a0487b8cb621ea6a0cb47021d34ee33886731a762ae433786730bbe2b0a69dc67313792c460768b109a6f17342e983db0be934d631385890c19)) (q (ReplayFast.packedGroup 6 0x37fc5ff8c1f083e10546048c0109e608f44df8bf90f0a35fc60e4c1f9bfe2ffc7068c15180208d44df8bfb17f21e146cd8c1d9c5a34445fe4c15846a2fe45338bef17f601e40a48bf3033204b411c8c0903ee015c0268bff003e2de4605829f182a30146cd82b717fa169c1778b7f044d30565f7819900f204b40758c1507f6158c23d8c03092230ac5f88a99095211243f18d0d09dd2a663cd87971d522a6260ac475010603ac20b853100f238345ff80f9003e2de46058bed17ea015c14f8bfb028e2fbc2b183fb0332381a5f6c4170b8234f41f14bdd8032022c1848c031812383420f8c05082e1e8c6004bd980b603625d8c08105323aea5b4c14517f52d4e148829717f23d5c5fb47a387de03ac3d1879b12312cc6146828f05220a545fb8bf51a36302a49ac29108ee0164076849b092a301c6018083126a2fcc0ce8b2f9d763ae41f78cce926b020c23b805907de333c75c8ebb034e068c597451787de2fe40768241007601ac367877f0a2e2fd458389348a2f0fbc5fc80ed048200ec03586d70e8e1b3c3bf85170b4e22d449acc0b092a333c60148b597f20904076829504660b141368bf68a2f3cfc60184950f92302a114c22903fe07f41408323062e39740fe83230512189c31681ff1c6608a4018802d00be064c0b78517180a31242a480948a2f07fc0fe8e33005a0c8c144819302de2fcc315862d04d62fdc2d3830503ea127c23b80eb0a2e302c14d8b3107ca0f9c6958bfe8a2f0c8c0fe828115ca169c0ff8201126a302445a851716ae28fe6018245007621da45ac1fd0502301423b805904d630242108bf301d628fc1938193116a2cde1b38bfa96633c044138736916b07f45fb808103fe07d40168bfd062e2cc414c816d1e1622d45f84a3f83fa3bcc14044c1803a07f41408e3b17ee3dbc67b8c0517f605240a38bf317de158c02a81991de62fcc0758c09025a0d5c26081d70e2e0d9c5f980eb01022ff414c85d90b921eec4e4c47b18151c7e01481fd003a383420b8c09040210442d0866715963d4c5ff8049082a2fdc0fa8b3704d6085c38f8ed7139206bc0d58bfd049a2fc24e4cc0517e6158c51f89c8966f07f400e8e0d082e302410084110b42199c7bc8acb97ee2fe4140826d048625ba01acacb17ea0a4402c853117fe0e0c5fd81491c3601e401a841f03ee08d4602847701da334c36f87810f0e2fc476187211cd208841778bfd042a0da46818bf6959715f460582b30b7e08b400e8b368afb3ab45f78acb17f22d1c2be4acb8a622ffc242884f0f0e39a456582a5169d2b2e5fa829f0b6207dc1138bfb05de0dcc6b28bfc8afb38ec5ad8bff090a016c00f8acb17ea01e41f2841f109e30143c08eb901da3b0c3cd84ab095e11242288559180e06c4249857d19a22d462fb8d4317ed2b2e11a8aca969f0b545a5c37317f52cee073806a884317541e0849f167610845a4c079168f05245fd4b3b809a2cde70d8bfa966703b42574b31833606940d08bf3165f2fbc3828bf09653169c11747c987e612141e845e38b522ffc33383eb1a7e1f242f14b2598d2383258ec24500d92c661c4838518022ffc20884b8916302044584b179a062fc258ac08101062fdc601848916c12c4e413879a961f16c42428eb91daa0f3400a883a960f03b414f823b16030fcc5d04af988b6321a578c0e9033a099a44ec89d17ee22ac39887db0c6a17dc2fd8c0315df145471c489d892e06f402d8b608c6702d42d5823d11561cc43ed86330bf62bbc60146338b560a4431942678b5608f414888a5010201fc0068bf717e22f641118315055a09ac39882670fb617dc31a41cf8b56073c44e4aef832a12440308b6117ee07ec1368bd895d706a40d08c070a2a2fc2570cbef09d6301a56ecbf303362b5e5968bfc839f000400681ce957713ac5f74ab797de037c7a6469b83621454592875b0d36208254fc4e717f52a1e1ac8bfc94f70a542d483f108ee0f447a18786904f3ae41e8482583722094095801b07de0fdc1fa8c0516ae2da4604482597f6051c395c3f716ad139e2738bf30dca051407d8bf103423cc45fe44e7832e06740cd8bf1180e2ff42738ae50e5620945fa472b89d6209c5fb8c011646051c5ab83f7025a1cac34e8c0a8e5729ec2bd80070e5529ee24281fb046e319a2f8c5f1047230222f8ca67082e17c46004a6793ba01e22f8c53117fe020414f80570b6212141c18ead17e62fec251814717fa01e41f2841f079a17c46024a3d803e385a51cc2a108f60f8c27585a7180e06a44fcc63907161ebc3ec49dd828e2fea4dfc5b1070612141e9421583f209b410a8f0118ba32a24cfc40f16f123be342899e898b131447784fd09ee23da4c2c4fb155d0d864c28360827f139472d4139827204fc0a08c6291a323444ff499f8d0e1a24533494781f232f2228c94719821144602494788aa112c60148af860e094a41bc0e7106e22ba48cc4770ac60fbc25748c7803e0f8a45acec304991f7e0cc812281b7036c3ef48b3889622bc2fd87998f321e3421848af889633a244ec29f047e3d5244bc0e7080e12bc7968068911300dc57c487b890e2012435c66f05fa2cf2430c29b0c6d21166ad809900260f2a0e6c1e10add071e4228861039a071c4884861933e071448c48459192231c0e588b4906b04040b6482d90d6090c12282391761) (ReplayFast.packedGroup 6 0x38341f2803517e6335c5fb80810462169c0ca8c01072e16fc604824317f62fe42e58c0501d611dc1e888450f0a0a647168bfd1d9e06d42d745cb81a63a4400e82311c1a0f9466b8bf7010207d42d3805501aa37fc5ff82d51ef20e0c0248b9106ce0db43c082890d7218b42d784bd036e2e1a1cbcc0101a63a4400e81c71c1a335c5fb8081040208c40ca8c0b090a0a6c2e583e5006a2fcc20f8c0501d621120e3c0d30462071c6048b5700a606542d385bf0b82302c6008485072e2fbc0dc81b3035a2ff45f88bf3054201fc07186ea872f2d5c069824117f20b545ab8bfb04822fe41b98367072e2fca0e3c24516ad06fe0dc8a22818b2d5c0ca803b038e03145fe81af037206d45f98bef0b5e038c76340c596ae071c0fe8bf703fe0cbc0628bf303562fc418f8a58818b07f45fb832f16ae071c01d80e300ce1b5c3a38b8f17f21b1c0628c07181206ec0df8bee8d8f156c62c88c8838f09141208c09018a2fe20e1c0d3025a13045ab8e3b003a070c7488bf4838713045ab803517e604dc5f781b317e201fc0c5812d1c7601340ca829d03ee1b1c60486670472071c71a81c31236115c48e41c789822d5c096803517e604dc5f781b317e20a743638c090472062c03c852f01aa033406385ad180210542b68c85038d20163d787848d8f05045ab812d16b62ffc03c8417083e300460280eb0d8d130606f8141035a2fca057c63101a63a4466b823117ee020414d8805098202bc5ab480599ae2fdc14d808101a63a44100801d046218c40ca80d5100a383438f83e51802121442280eb180a107c2e5480596ae06fc4028c09090a17046004397837e30245ab80e317fa0654069805319ae08c45fb85c10b7e3004605848517623b441fb8d1e818b035406985bf06820b543248233064e03120dfcb57048a06fc6058b5701c62ff40ca80d501a6014c572803b19d63a4466b80670b4e17240fa8bf70d9e3b4472d8c0105322ec476b88770906300c6038397036e17dc4578bf084573a5c5f841bf96ae038c0df8bf1036e213c1228c07090e201466b808117ed06fe427819516ae01fc0df8c010b5212141fc82450d7906fe0e0811702aa06fc572813f0455213e069829b17ee07f4748463380c20c2406c8b6105620a9c5fb8bf517f202040fd8ca901ca18cc42c45a1853e11cc31c458d95ca17242e08c0b015e302472d8b570b1a13a45f7458d807609140fe8bf70536020415880290046130406c8473092e122c6038c05034e10240738cd8898306bc0de8bf310f6301a057c1fd05621634014801d006a38ec706884f180217041ec841118120f0c2d08667029e13040578aca909f007470683e5006a2fcc71d81fd17ee302c14d80810b1a169c57283c1090a0f444278bef028e172c20f8e5b180a37d40758c07033a2af2427c12d006a2fcc1588117033202640748bf905aa0d9c0a747d98b4e3cea3d8c9190f3e1c022f1c4171811169601a8bf301d610745ff89190afb11dc3cd8eb9109d14de5ff83830bc51086005811c806b2fec70d801d006a302429b8c01084230146ff866702920ea466b8bd1045e115c5654537875200d4604853717f605241218bd117f114de756803518120ea402d8537180e06c418484971ea62fe46688b4e8a6f2fbc2be85370b4e0ea442d8bfd034a16943d8838b180a1f2e20a8c831bf916961d4823317ee15f460584870f6616942488861180516961d4871f045d15f61d484990e3e2f0a29bcc0b090e0ea442d8bfd05422fbc0d2857d0a6e122c4fc8c048a6f121c1d4885b17fa0a8401a8c090612016c7a98cd10c721f643d7838b0a6e30142ab84151bfe39cc33385a5159515f61d480d301aa1c7c74843a997ea00d460483a918162d1c03c8e3b07ca013411c86670f950ea65fa8035181215f45fc823d169230041d48b4f97ee0a041368974969300d4604823d084230146ff8bff07060fd42d6829103ee3e3a2bec2a9169d00d65a48c010afa302c66080351d5a2fba42dcbfb0562216c70d4b49882e2d2240ac3e508060f8c1c68bfe8753126402d808907520abc5fe80d9102a0a740d58bef17e20bbc40986ff1cd207dc110823519832fec5e28bf8997b0ad45bc849900560362654c3090b5a16ac6008f85181528e6183816287bf302c23d80ed0b4e0a3406b83db07be2fbc02a81a500222fd41558bf71e861b6a008c1a500aa0bbc4368ebb1d423b54008822690db002c006886c87bf0f7c51c4abd8b4e0f941ed8c0100b23ca204fcc0b01ae11ec2428487090230146008c0718060f7c1ed8ca90b122af404f4ca987b638e429d8e12990f08dc67c4c73850209b4120896898d30a3c633c26d0589318e0fc8297046e088a62ec12b17dd30b65f9814d0ac613ac6038479033a14da382c1a7034606745f78bf117e61c1428bc51716ad2ba618a8513037a0ab457283551a3a08145058268947b018424b81bd16c11c862fb8268842b0a7c5748c010916085442385a70b5637f451e8c08842b016c394872d1d861c8471681231d9e0bbc00180f70b5e2ff404381b516c203645fb82a7042a2fe2009c013002a3b3c37e822295d330b414f85b1090a312432b89bf07a6300c5ff838108b601345744c498f0a1e1c7168e691d9e00441114c2d87ca105420d8c0117fe0e0c24289bf18ce1e140088f7c983b016c5f7819917ba))))) (q (q (q (ReplayFast.packedGroup 6 0x31aa073c0e701d60e5a062c03517e5002e2d381111802033460280af17ea002c5ab803517e6031420b841118122ffc2d58563181605ac0888c01019a30140578bf500ae065408e81291eea1eec3d787970952112470285010a9a14cc6034129822230041c880af17ea0a7414b8bfd17ee06d40de8b6a823b03346028c0308a20e14254879b0efa24aa062c03517e6044460080cd180a02bc5fa80d507c60efc00f838d0726300c2368077010603e4096812917de220c5fe81b5037a2fc42908c070a0a2a02005c00b015e2fd414e821f04362ff42e686c70189002e2d38111180202bc5fa80d50982002c5ff84a1181208fc23580010805002e26080cd180a02bc5fa8057032a00f463084030d9e087474d87bb00fe002c5f8811d03662fba0b5c08101062fdc5c68c0282230334602847702222fbc0d98bf100fe06540578bf500ae06b45f980eb03722ff414e8f750f5e06ec1c58c06822303346028477015e2fd40888bf3075206ac0d78b5717e22ff407387f28223033460280eb0f6208aa066c0af17ea05ac604823902222d5c01a8bf3019a1c040e38bef045704dc0578bf50fbe08ac37541c782222d5c5fd83a302d630240578bf50372051c5fe8e3b053a07dc00f81c704450e8e39880cd8f1203340b58c0902222d5c0578bf507ca105420d8c0117fe16b45c841c78b4e16b46fe8c00819b04445ab8e0d003e006c0b58c091bfe199c06680c71a160e8c4e7416b82222d5c01a8bf3015e2fd457281c717f20a44074816a838f107c06a80d305a20b5425f86f71a1505ae0888b57083e05ac0c2c12d00f105ae0888b57083e02bc5fa86b9180e05ac0e3807f00162fc40d981b517de2ff40c282ef0d151ae635c81bb17dd1ae60db8bf1037a2ff40578bf505de3c0c345c6fd0d1505ae241816b18011a2e5fe80af17ea04445ab81f7083e034c5be8227046a169c5fd807917f2229c16a8bdb0be5071e0888b57083e02bc5fa8057032a3dd47168a67038e2fba252c14700f1071e0888b57006a2fcc0578bf5030a16bc0da888317f906160ca8ece82d7121c23f8c0b0d16300a088c11117fa06d40d78bf301c606f460381b917de16bc2e680af17ea2d9c57a4111822230240578bf5032a034c14e816b17de06cc0dd81ad17e2301c5f9807f01c613040c28bf9038e129438b8702894b02bc5fa8057032a12943dd8c03090e120c6058c0108261a2e1c88b78838f0d5c16a4185898205ac5f781ad17e6038c0dd8c07015e2fd40ca823b06b21c0c0b58bef035a2fcc07181b317e201fc0dd8c07015e2fd414e8057032a1c6438b8ec30f76213c2418c0b0d1630020b5c4c1015e2fd41778195024602bc5fa82ef053a065406986ff0ed639a40b5823b17f20b541ab834282d702bc5fa82ef16f904460578bf5047e05ac0718bf3035a06ac0d78bef17e22ff417784c1030a044437f8e2d000a39a436a81c70b4e08920b5c6b9015e2fd411f819502d630042d683f919ea0a745fe85cd04561b1e738806e82d713040b545cd835e06e45f9813517dd05ae0b58c0301061ae4235c0af17ea08fc3638c07081601bc3678ed11d3611ac1158bfc82d702bc5fa823f0d7206540b583e5081a2ffc01e82051816100c14b829117ee2fe430483db0e45100e26080af17ea015c0ca8e9500fe2fc40d981b50fc1081611f829f039d05ae1c880af17ea08fc36385d501aa034c57283bf0b4e21645ff803d080601ac3678e8711562fdc2e68e39096e134c0b5820504d117362c486090b99216606a845a8d7302bc5fa823f01aa02e43638c0708fe300c35c83e508062ffc22dc45b09751ae64278c0b01721b1c603848318021ae436784c100dd1b1e0578bf5032a06ec0de81b117de1b1c5fe484f8172030c0578bf5032a121c60381bb037a1f8655b8bfc8dd70bbc5fe46b99d363b5c05c80af17ea065435c8bfd0d16301c0dd81b117de1b1e4458bf28d7306bc0dc81b517e62fbc2d787e08d1702e406180af17ea065406a852f08fe300c1c88ab703662fc425b8b6b0bee2fdc0fd88ae8b1b03a4072839797e600d45ab422b832a06e40da858d17dd071e033806d01ce100c1fc8c0517fe38046004185835a06ac5f78de117e103160d781b9036a2fcc1158bee815f02bc1cb8b56815f130401d80af035a2fcc07181b317e206e45fe81c701a6019c36786d71dae1d1c7488cd703ea2fdc5c7824d1e6e2fe2057c1c717de0314605839716ae1304057818484e7170411640c581a6031474841ff97de078601a81df826e2fca062c39703be2d5c5f781c1026a053406241df83fa2fdc0ff81c717e606ac0d78bf1063e2ff45fd8307178a07665fb8bf9050209b44b2418581a63a445f981af17fa06ac5f881c701aa034c06680c715c62b9c0ff81fd17ee0c7c18388c503c207640ef8995121e264429581850e2a1c4c345877504e6259461b82808b1b16bc7674397838e034c5728e9119ae08040ff8bf7072e06f40db8bfd17e20c7c1838caf13250e5e0e380d31d22007471d80d50e3e04a427941c781a60e5c5f7858d038e3a4400e85cb93ba38ea2c6c0d3025a130442f8b56872f034c748801d072e04b471d84c116ad0e5e66b8bf70102034c748801d046201540e380351c1a2fcc1f283970b9210542c68c0b180a2ff414d847b01d6158c62b8c98872f034c748801d038e) (q (ReplayFast.packedGroup 6 0x16ee07e80fb090e12146038e3d18010c5603f80bb01de1ce47618e8f1e16058c24284810a02300471c8c0284cb09a44288264818b171c33240c3886a0c1439040bd95ca02f460584850b4e01fc33285bb18120fe454f86bc817702ec14680bf805a3a4205ec5c50cc902ee0058027051a02ec01080d881772fd414f8c0b092a300c24c8c010712126c60380210b9a301414b8bf7053a2ff406180bf017a02ec14680ef005a19041348305062a2fc40fb8505103e1c1c38686bb0f6a00ec29a8b570aba03122e6c29f1816002c2478b528b43181c33244b7892a181425b457d825a05045fd8f3117e515361f2855908f21e7c59944c1834e068c0d48bef17e22ff4260812d1245130601e855908f2225a100c0530ab211e407387bb0f2e1ffc1d184491c0a1404374413f95ca04fc60382010ab2302c0fe8bf70062007426083e319aa0f945ff85371826134c72d453788f6127c6018451074617ec1c287988983302c5fb849107ae300c30985fb098214ce7068b56898315642038edd151d11ae2d5829f047e088c39887db0b41108e2f685d91811108623d8485090230146008c0301161f9a150c47b05423aea20dc05717ee020436787bb17f610165fe81a509ce2fba201c23b19950fd660083e50afa1faa1e5cbff18020e0c23b805901160f94073800b09260f2c60583f517e6100c02d8bd91ea63d5c1538bf517ee2ff42d8819b0bfa2ec2201c49f08450fd624f803508450f2e249849f00160aa45ec842287531ed43c48bff072e334c600439787ca158c0738397180e11e40ce84a90892087e10f8e04872f0f942b18b3308f60e5c60543a381ce127c601845108ea12a21cbc49f0932018415c83a3082e16f42508bff072e022404586d1050211b42288848872f070456e839687473024121830900c22b5c2b180e706b20a4c3a2871d11462aea1cbcb57048205045968a870ec90e4e24c800b05522f6400c830900ea30221a1c13700ae020c0ce84790ac6039c00582911cfe1bb44408d5b02ea1ed468c8bf0843f140429941d397ea07dc600883b0e621e244df84b917fd06ae01a8bf3083e01e40968157180e0674005805b17ba093c60584871c1a14c45ff85a706862fd40fb829f035630046fc8c150aae088c0e9872c835700d45f9812d02ae301c0ce821f14ce06aa10fc21f10750d0e20f8b24849f0aa4770422b81c60504034421b806a2d5c5fa82370435087e75b89be843718c45fa85a717f6382415f82a304d634d45fb87dd13ae17ec5ff8af9180507d60fa81a917fa085659b8d6483eb121414d808103ea08542d881b8842b020414d848500b2039c37341f580b2039c37687890fb1071e23b8493032a300c79f87870f66335c5fb829b038717ec31d41bd97ee07d40ddc29b049d06562d3819503732e5c5fa4195832a2d5c2d3847701ce016400585b11816126c15486490d3a17dc5fe81351eae03645fb808703f601cc5f84135853a01745f781a505de2fec5e2886717e60d5c09a83430ece1da475484211ee90656005803517e62f743d18c0309263d4c5ec8bf5055216c46054157891a0444600803517e6016c005819518120c241fa80d903722fe407481bb0d3a0acc1578bfd17ea2fdc0cd8359047216b4455872d0e3a055c0eb41bb97f230246008c0b1bfe090c29b41b980b612340058c09061203646008f5305522fd461a85d10472269a0cac48d0222300401a8bf300b6002c0ca8bf91eae14c45fb8bdd17fe03647a98d7f07060fa41548bf517fa302c0cd8cb50be206ae60f8bee832b37fc24681111802016c0058bff07060fa40d58c03011603645fd8b31006a2fcc07482b9094a2fbc0cc81ad090a302c15982af17ea2fdc1408235032906b604c83ca835704446008bff07d22cc401a8bf301d2020c23e8bfb094a2fbc0cc8844832b09b44b44129803e01d2088cc83092e00d45f98a8509d62fbc0888bf50b9217046058c09061205ac09181291809048e23d812282d7002c0b5412998120c2402d800b1bfe33447a984570cce2b2a091c19900aa039c2b18405153212ba088c49709d62fbc2728a850b4e002c5728111180a048c0738129181216f470c8c0b053e30ac0088bf116062ff2094c1230222301424b803517e6002c1848239025205ae1468bd882532a142d384eb17de066408e8bfd01ce22c451e8bf682470444602803517e613ac5f78199150a169c23d8c0b16f2302411c811d0d3a2ff208ec2ef16fe0892088c03517e6125c2758bef03322a142d3805b001603346058b790d3a30245fe830905de036409182af0dfe2fdc73487b8819b00d45f98bef0332307410a400b82222d5c00583e5019a301425c83fb17fd044600580cd080e3012057cc6117fd002e0578bf5019a30140058479180e06f45fe81bb17de0bbc0d88bf3036e16bc0738563026e06ac680400b819a30140ca811117e6002c5fe81b9036a06f45f785af180e04dc76787010f3e1faa005c0cd180a039c005811d02222fcc0578bf500ae065414e8f750e3a04a45f781bb180e15740d5816b03ad06ae069835706b20b545fc416b8376070c6034129815e2fd40668c0501ce0a74008411d819a301407380af17ea01fc05d8bf1036606d45f7801117f904460668c0501ce02bc5fa8195075206b40d581af16ae2fbc5f885af17fa01fc14e82ef0982) (ReplayFast.packedGroup 6 0x121c2408c071806304c3308e3c80cb00545f781a50492020402a80bb005e1c1c7478ed11eea11cc0328bf501860acc605847b180a03ec1f18e011bfa104c5ff8b570e82302207dc2b3013d030e23980bd8042009c00580d880cb1c2c3b58f110e0e3b540fd82ef049a088415d8de8802b00540328c0b05662fd41578bf700360aa45fc80bd01f62fc415a8bfd060e03f418f81d8817b08ec2e58b5680cb030c00a80fb17e201fc07f80fd01762b9405e8bf905460a945fb8bf502d21ca403285a7115617c45ab823f181208547148c00842b2fd402b84851e16039c0718c0504362fca032c1690e52005405e8bf9054a2fd402b80fb17e20a9c5fe82a317ee0c1c0fd80fd063e030c03f80bb0b763c2c10a8c010b6220ec2f88bfb16ae038c0328bf3028a23aa10ac015017a2fe407d82a701fa18c471e86a682d303ec5f88015017a2fe41538bfd05462fdc18382a517ea07ec06180d7017603bc0178ec31d0a094c0b185f70bf614042238c02817b03fc07e802d15ca05a45fa80bd1802031411740bd82d22fd42c6821516ae00b407e80ff050a03ec5f880fd01fe02ec01680bd045d0a1657282471812345411742158036172a0b4c2350b1a030c00a80d701f62fc403f80bb005e05a46038487042a2d5c1428c0105a6169c2d585e307c50b4e01a8bf300ae1634774874711622fdc15682cf85262ff2142c58d0b62229210ac0c300ae03ec5f8807f01763aec75c8ee91cd2085460085b110c620ea10ac0c301f62fc403f80bb002a035c07f80fd005e2b940d0820587ca38642058c0883433d5466c82050b4e00f460484a117fd05a62dd80570b1a030c00a80fb17e201fc05d8ee90e8e39a40b48bfd03422d5c01a829317e50686061805701f62fc403f80bb1d7613ac60083f7161d05a61568bf703f620ec2e640c3802a035c07d8bf10176008401380b50346065c0d08c0717e62ff45968035179e0ac46058b5717f22fd411d84eb18020fdc5d04015804e008400580d902d22ff405f8bf501f603f40618015042a08d45fc8bfb18b60d9c71982ce842b02fc5fa80c3002a2fdc0b48bfd01f62fc407f82151802125c2488499180e14846018c0b034614142fd82851389085610a8c05017e2fd4061801517ee11cc02b80fb17e201fc05d82d31816126c24a8c071806068c59742d383f611cc07d8bf1017620ec2d8873111621e240d18315180e0e242498c02842b030c00a8bf708e605a45fe80bf17ea03ec5f880bb004e122c08f848d1802302c60385b1034622c2061c16917fa02fc5fa80fb17e203fc07384b1180a302c245848d091230046038521180616c428280c3042a2d5c07280e317f22fcc1fb821b151a049c25a82d2842b2fc40738c050912300c2468c070a0a122c605803517e603a45fc82150356174210acbf501ce30142458c010b62270a061c235042a2fe200aca9f08e605a45fe80bf17ea015c07d8bf100fe02ec7ba8ee91d761bb47478e691d721e4c0618c0b05e212442448c01180a16c418a8015107608d45fc8b3705a90c5623983ef07990bc607d8bf100fe02ec23980bf17ea015c7ba8e8f0dda1e4c0618c0b1d763ae40b48bfd01de00b4601828504d20c1440f8c07092e30042d88389104a0f32142cc03181611cc03f80bb00ae1bb43c98ebb1da23ba43d985f7177e0a142828c07092e30042d88634850b11cc017801b086a10cc1c48385089230045ff83bb07ca10442078b57181215f411f806e818711cc077802d0932126c24a8c01180e300c282881f0712030a0b4c0bf17ea015c07d8bf100fe03f405d80ef005a0cbc0d0831509621814747816908e6126424d84950dda30046038c030f26141440f8389060e15ec21a41698c0a3a3c18a84b101f62fc419780bf17ea03fc07e8027005a2b940b485a7050a16dc6008c0905da16840d080bb01de00bc0fd8307116222ac0b1847d0e5214046018ec3088e17dc12942ed801608fc5ec8b5682d318147478315096203ec5f881a1065e02fc5fa80ff01fa03bc017802d096e146c0b48c030b8a09947118bf70a0228e20b4c02f062a12c407d8bf100fe02ec0d080bf17ea015c07e80ff096e3ba478886050ed23a3c19780ef005a2b8c572816904ca2fdc0fd830716120934332807302c60bc417685750c36140a0b4c05715ca17dc332860702d1146e18a84b101f62fc405f8bf5005e03f407f84b70c0a3a3c19780ef005a2b94603851b1806207c18385a197ee1684132451b97e2171428d84468b8b015c2fb860902d305a45fb44b795ca1714603847f180612dc33245c595ca13ac60085c508fa300a302c315096203ec5f881a1017e2fd402b807f01760084013800b1eea11cc06c45cd89d630022e2c6490c0a1992258c021004e002c07380d9091e301218ac0fb17e202fc5fa8021004e002c605831501ce0364602848b091a12246008c0718061414258457b8bee09945fb44b18cae201429c4315981603ec5f881a1017e2fd402b807f01760c542dd8f751d761ebc75c8127096230044df857b17fe0f945cf872a896303ec5f881a1005e0084013800b09d6301c29c838b0a0214146028c03056e12c47024315981603ec5f881a1065e02fc5fa805700fe03fc07e80bb01de00bc0168ae50cca16241328bf703f60c1c18a82530bf6300c2dd8f751d1e058c2808e230d4d))) (q (q (ReplayFast.packedGroup 6 0x37c5f7830901ce3014005806301a21f9c60083f9017202d405b8029180e3dac246805f17ea0bb42d6801318920f32014c0df17de0c240738c050016018c06887e718020fe405c810500520f4402f85ad17e904161fc87850f1238b436c8af500062c72081cb4b17e503465ab80e317e603445b480e58002002c09540d197de037c2c68bf9054a2fd41538bfd047e0aa460585ab016a0472014c00b01ce3014184858d17f2093c60587e701b2300424480bf0712300a010c63100160ac40108bf701a230042e0822d005204fc3f38c0480431204119877f0b4e17040108c0081a33b5c2fd8d4309020e243bf8bf90c162e5a061c75b17e102fe1fc8d3e817b156c05dc35903ad02be0008029003200ac04583091806302423e8c010b7a104c06840719866340a032c5b1046a00565a08cf307a5000600a800119c500861c483d2800302bc5ab80010b4e01c400a8bef017600bc010802715ca01945fa82ef17fa2fec05e80b5034e06640cf8119180e2fcc5f8849706d204040818d03179e2fdc5fc81fb0476088c74386cf040a01ba05ec06517ea02bc5ab8237005e009c010801b002a2fbc03882ef17fa02ec00085a7017a02bc5ab80bf00162fec0618bf906ce0d5464d87e7180a039c4588bf71a060412061c0bb0b1a02f400085a7015e2d5c11d88b117ee00545f7807105de2ff445280c300fe0d5c58b40c38b1a2294164800d11521d0a05fc2a7055a2fe45fb858d047622c2032c0af16ae02f40008071002a2fbc02a802d0b8223ec66b8e9118122fe45fb82b10b1a091c5fe81a500ca1b6c198874719f502be00083db015e005408884d709dd02f605f80bd17f902fe0008071002a2fbc01682ef17ea172466b809f1d2102f623980010042009c00580d916c20ad404f40af802a07fa039cbfd16c22fda000c01517de03bc01780af07c601cc602841516ae037c00080c101723b3c7388124800300bc05783e300e6301420a8b57081a2ffc01e801501be104c60483e517de03bc0108027001602f460381a71d9e000471680e50daa03645fc806d054a08fc5fa40bd80e630140578071002a2fbc0108027001602f45fc8d7f17fa3d4c1778bf4817b00bc05783e300e6301420a8b570826302400a8bef0042009c005858d048e00040d28bfd165a18cc6054073805e02bc1f183e5002a2fbc05d8021004e127c07380bd180e02fc5ab80df00e603040cc81a5033e2fcc5fe8bf1179e2fe45748bf70186103c5ff8c610db21e7c25584490fc61142062c03d01ce20dc2558c0308921f8a061cb5701ce0f945718ae71812348412386d70db21d1c3cf8cc9058a12bc25586210abe3c22039c02f015e005405f8b5701be039c1f183e517de03bc76780011c5a11ec36a8c0b00e631840378bf517fe08fc4cf8c08817f00bc05783e307ca00545f780bb01de00d420b841103c22fcc6048bff0332158c0918ecf18161c041c9879f0f6a2fe41cb83a2817b039c01780af07c60f9400a8bef00aa02ec0d3847900022d5c01a81e117e62a643f54001805e02bc1f183e5002a2fbc05d80ef017a3b3c6ad8e2d0002331a05ec01501bd02be00a8bef017603bc23984970922122c6038c03180a069c04180e71ab62fbc0f080df16ad01c600a8bef017603bc0388473092e12442458c07180630140d3808301ce3a82038c01b015e14cc0388bf90b1a00bc05783e30b4e005405d80df018638b436a8c4d17ea1704604840b1a4101c60388c05005e02bc1f18021004e002c05e87e7049e3d5c04f4071805e02bc1f185a7002a2fbc05d80e7017e301c07d8b57018a030c06f840717f21bfc71680711cd21b545fa8069000a089a07dc03503be0442062c0150176030c37f8e2d01be39a420386d502d204845fa40bf81ce00bc05783e30b4e135c00a8bef017603bc57281a708f23a8403f886d17e22fd408080c4815f00541f280bf1c5a1b5407d8b57015e2fd40388bf90b1a049460280df02d316346308d2117fe335460441258826103406f8c091e3a2ffa039c02d08f601ca038c02d001602f41528070815f03ec5ab80bf1c5a1b5437f8e6907ca02ec09080af17f202e405e40fb817e1c043cf83e5006a10542088bf3180a2ffc2b183a307522fe405e8393139102be1f28015017603ec11f8c090826103c06f80af180903ee07d806a824308ec20180fb800a088205fc01517de02fc0cc8bf3006a2d5c061c01517de03bc06f8120817f00545f780ef024902f600a8bef00aa02ec077802f017a0aa415282a70546302c5fa8bfd17ee06940408e751d76039c60280bf082630242d587b91cd2105437f8b5701be141a05fc3e30b4e1e9c37e87b880cb01945fc80c3017e2fd2038c42100e2302a05fc2a5017d030e00a8bef05de069405d80ef1cea1d9c1a240739786302a032c06517e2040c0808ae500e62fd4062816880e700545f781a5017603bc0fd82ef1cea1cdc3b38f01067e0aec6f2872d1c5a1e9a032c01517de0694197824900aa03bc017815500ca058c28080fb17ea07ec0e18c031c7217dc1b18073047608f40618b571812105c5bc41c381de00545f781a500ca058c05d80810a0203ec5fa82ef03f63a84409842f123d03ee05d801517de069402a824902aa03ec36d87b3005a2f0c60581690b4e171c60981c3180505a6016822e81f700b45e180c39816) (ReplayFast.packedGroup 6 0x302a02bc05518160e4c5fc8499001e3024184803517e6016c00580d9051a0acc15782b517ea2fdc5fe823d03f6015c2d3822300eb3b543a1829280af00d45f9805518160ad45fe819b055e2fdc040839317f2003c60482b317ea08f402b828d0b1a1f2c60282930e861cfc76a87bb1bca11e41778ae080ab003c60480550b4e16a460087cb180a11ec07385ab17ea08cc5fb829b061200d45f9800b00ea0f942088bff0ac612bc29b879d09221d1c7a98bf90486319a03ace0d1a7a231a02ac00f1812015403a8c051bfe01fc5fa8239159d01fe03f823317ee003c6048b9717f20a04121826d12e101fe318800f00aa174403a8c051bfe115c66b800f181201d46028dff0cce0154600848517fe0fac1c183cd0f023b0c184800b17ee2b2c0fc8f53054a122460182d104d606ea03ac0551802003c60483f101ce121401a8bf31626246202ac00f181201542458491180a300c03a83d909722ffc23680f908ae199c1fe8a8280eb01542458c05006a2fcc24b8c070aba15b45644055801e302402a807504862fe203ac055001e3024184800b1ea608e45fa4055801e3024184800b00aa2fd403a8f5317f101d602a8bf50e3e00d45f98075180e3a4c5fe819b06b20264602847b00fd026620a8079025a055a03fcc05108621045884075801e3024184816b006a2fcc03a8e9317f901d624382930c721e2c39f4055806a2fcc02a8c0700ea2ff404c8bf900fe0a4a04cc055180e00d45f9819d090e003c604830902d6016c0058f5717ee22ac458872d01ce1ebc60284151e8a12fa03ac487001e3024184803517e6002c5788bf9054e2f6202ac00f18120c240b5803517e60154060819b032e2ff444e8bf080ab003c604803517e601d45fc858d00fe0a4c02a8bfd17de099c23d8c05082a03ea03fc7431daa211a03ac00f18120c240b5805b00163d5c5ec8bf7054e2ff403a82ef17f6074c5f7407591561cb43b487290f1a00040058801068a2fc4182875b0a021454601848116321fda02ac03517e600041498bfd17f6051c76f400f80aa302c0078c01082e04a45bc400f81322fe45988075180a039c01a8bf303b22fbc23b8199026e0fbc066800f1089015604c8bf9166201d460280e7006a2fcc0ec8bef0332015423d807f180204dc54c8918819b04dc1f781c280ff01d4602847b0c6202645fc8b3101ce07645f78417019a2fd40888081010601fc5fb8c0317e20efc2d3801117fa28f40384111882e07645f7811101f6301a088c075180a039c23d81d917de015404c8bf9166200d45f981990dda1ed431880cd17ea157425684490222087c601411181322fe403a8c0503b22fbc01a834317e5033603a8c050b8204fc1174099806a2fcc5ee80cd0132302a066c075180a00d45f9800b0726077c60087a3180502662988bff006a2fcc5ee8075180a03347068185003e158c1fd8099180204445f6856d03c1026603a8c0507f611ec073803517e607645f7819907821e8c1c181ad013213ca066c53117fe01d4602803517e6105c60083f50f46301c1e58c028133300c249816a80eb076420f818502ae02645fc807509e5026604c85d50052302c0ec841f030a383400f8bed01990266598858d0baa00a4605841f03b22fbc01a8bf3030a055c60384870332300470b801d009a02645ff89bf07062fd459483d280eb122c20f81ab118e01d20f0c9a5182a2fd20efc49505522f620eccbfb03a700040058147025505b60b68bf0838706640d64169806a2fcc23b849b180e0fbc2ae8b32824730045fa812318162c1c53d8b57181216940e94125825a04aa091c2b9126a145a02cc2b918161254601849b180e0fbc1c4808300b2039c23981fd17ee0a3c3828e8280fb2fe42c684990922302c601822d03fa2fdc121807c824304fc13940c584761634000800b1da201bc096812b01bd018e2c684ae80132ffc01e8407093e08ec03188371806002421383be80131b643cf86cf1d36101c11d82910b1a00045728491077e12845ff83a90a9a2fcc60384eb09ca2fbc06f811d17fa03142158ecf17f600242d7866515de180c34d40c58182067c0628bf0823b2fbc0d28ab6820b0fdc2008c0117fe122c25040cd819a2fd205dc5830b4502e601d82950b1a2e840358bf50d9e017c76b800b052a350c5d08bf719a22fd2014c48f1812002c08e8c0917f600a45fc810502462d5c148805701722fcc2c6848f00160504090806f0daa1b5c38e8747017610645ff803d024a0a4c5fe81c301b205a4043819717e1070e02e814d102105a6247800b01b22c540578e94824b0ad416740bb8b1a123c00584bf106621cc2ab80d9056a2ff40cd80ba8247385c20f8079003e12940968b7902ae13ca082c48f0016041411a8bf48173123c005803516ae02e411d811d97ea041615985bf0dc102e62c6848f020a048c5fb86cf1dae04745fa82b30171048e01a8b57091e0004090806f0dca037a090c40107ee2ffc60085bd09410476000800b1d0e22ac6f285a70dca2fbc1778bfd056a0da432485f71131041600588731a1102e6005805f0b7e33445a88648816b0e344cf40299812123c57282a9005202d425d80b797f60b541ba862d05a102d62df8bf503562d5c2d383e508322ffc01e8bfb178a366c5f98bfd04560a743678e87190d00a61548ae50e460b5450582d08027)) (q (ReplayFast.packedGroup 6 0x302c048805b097602fc05b8449090a003c5ab82a317ee01fc22e846318062ffc2fd83ed08623d641e640bf87120e0c60180cd17fd016e20c8bff0706003c5ab841917fe00f41f28485079a1e2436c805a812303440098c09004601a4600800f16ae024460180cd17fe0fb46008013181201a40118091180603345ff83830052302c05f8cb4819b106422d40bf801e08dc5ab40919802004c0118029181612140268389006a0f343c08ec305aa0b5c151826b17ee07ec0dd4035801e1caa011c069180201340058c050046300c0668bf701123d5c7a98bf5012201745f7800f16ae00d4403829d017d00d60cc81a500690336600804d001e2d5c60280231806039c06780e317ea0a5c0668807153e2fba071c0690016017c1528094819f008c6018c01180a033c068cef317e9033e026800f16ae3cfc3c08ec301ce07ec14b88070f062fec605840503760a9c78a40239802301423b800f16ae0fcc0738069009a014c011809117ee0b545fd82a717fa10144138bb08123002c4338f56804701a4005808b1ea62fd4600847701ce01340078b5700a6024460582a901b2008c02e8bef019a2fdc3048269069604d45fe40cd88ee003c5ab80e700a62fec1b38bfd080a0bbc5d88ed50f7102460078b57053e08dc04840bf966e2ff2048c00f16ae039c58040699802035c03482d108e6035c0078b5700a60004005826b01221a5c16a827b17ee02040fc823717ea2fec704836717e6064c5fe80e303360a647748b9711f63c44114824d02d9024606b82d500ff2b940484069809a30040078b5700d2301403f849518063cfc3c486d9013300ec02b407f88e630040078b57009a01a460280e707e61adc43f80d715ca302c41d8bf500fe300c2498c0703ea2fdc41582d501230dd45fd407f88e63004026800f16ae01a460283f301ce21fc35b8c0b10762fd421481c7093901a6009804d08e6035c604800f16ae00a42448c0b05a2300c01d826b05aa01fc5fa8847073e01a203fc38907a61e0476188fb19ae06f2034c38904d6211c0fb8cb50e52085c1f28ec30b2a17d40dd8c1704f62fda02bc3f3167500d601a8bfc809b01345fa85a70026302402b8783181616c46008069077e01fc60282511c021b8c16b407f80ae30340098c0900ae1e0c605804d17ea16c460085a700d20efc601800f16ae2fdc03a8bff0942035c16a40758bf6127c240803d07fe11441d085950bdd01a61f2804d17ea004c60480570f06302c14f800b00c2104c2078c0517fe01d47ab806917ee301c040809080d3002c0308f5717ee003c5ab803d180a039c0268bf508f601fc04580d909d60a9c06f841b00d101fe602847b01ce003c5ab800b1806114429b83850bf6155c2b1843117e61e3c0f88ed1025a318203ac4970922301c60180830121015e0268bf50b4e004c604800f16ae015c1a082d11816035c14682a7054616c45fb8c0109422ffc01e80750bde0f8c1df8381180601fc60282510c5211ba03fc481001e2d5c07383ff116501d60098c09001e2d5c1f28413180a039c23d841b00b708ac0814057809a2fd40098c09001e2d5c029800b059a016c60280e700ae01d46008061081e2ffc01e807f17ee020414b81fb0122301c24b80d9010e022c5f88c0309d611d41c286df17dd02462078bff07ca003c5ab84c1040101fe030800b07ae3d5a03ac057002601345fa82cd00b630142d3819500fe01d4211407f980a0f94135800f16ae16540364057802601345fa82cd00b630142d38c090be6015c600819500eb2cdc621406d846e07dc01d8b3b042e1c9436b4057802630242d385f30016015c24b806d0932302a036c63118fd015e030805701b1016e2d38c09001600a460585b11802122c3f3841300af00ac1f1404d8b4e2e5a009c0130b4e06e40098309001616ac2d68c0b18020aa4341401397f6013400980cf1e19004e0078b5700be2fd411f805d00262ff414e811c809b003c5ab8245009a302c184800f16ae002c0368bf500ae3d5c06c8bf701a222ac74386cf00b6003c2058b5680db01d40268c0b0612003c5ab800100163d4c1f08c0107f20244602848918060e2405f87890db200ec03f806d024a004a048c0e700fd01d603a81b880ff003c5ab83f9007611cc0484075809a302c184800f16ae002c14f80571eae03645fb80d111563a1c36780751802121402a4075801e2d5c40a800f16ae016e037812d01ca037a02bc00f16ae07dc235405587f22152026c309001e2d5c005824f0552301406c80e70932125451f8c00806b0dac5f9400f806a169c007809917f1003e01a85a700ae300402a8c0b001e3024184805b00160134602848f1bfe03645ff82b3055e0fac1c18bf517ee08f46ec88aa809b00d42d3805718020154605800f18120c2402d800b08ee0fc403a82b301b212540b48c030f360e242fe403580ae30040078c0900fe2fd42d6805518160c2401a8bf300b6002c03a804d17f101d65fa805700aa302c0078c090612016c005823d00ea03642478123180901d60078c09047a015c60085ad00aa302c01a8bf3055e0ad45fb8bfd00ea22aa04cc05718020154605800f18120c2401a8bf300b6002c026c24f0552077c16a8c0501b2300c1ab80e708ee0fc424d8389180e0f340ce855d0f0a3ae438e879b03ae12a409680f9009a38ea03fc05519d6) (ReplayFast.packedGroup 6 0x302c01a8bfd000e2fd4148858d00222fbc27586a6806b000c600848b000e01840078b57002600845fa823b00162d843198bf71812104c1df85a7019a22ac5ff8e87007a1b3c2008402800f000c6008061002600845fa8291001e2d5c11d858d001611cc003811d01be2ff45b08bf7006a301401d8055181638042408bff180600f41df806708261b3c6048e870b5622aa01ac035180e004c0108bf5052216340078b570476001c08e8bfd00063004030847b08ea302c601808b1659015600580031802018401d8c0b0902300c7558473002600845fa82910b1a003c5ab823b000e04745fe8b61013d00ee01a8c07002600845fa82910b1a003c5ab823b000e04745fe8003180201840578b2c806b004c0108bf5052216340078b570476001c08e8bfd00063004030800b08f2121c23f8c051816300c15a8eaa800f0004005812b0182000c600800f16ae004c0108bf50b1a04b42758c0708f2121c6028c0b005202bc205811f018a2ff438d8bfb028a02f45f94003800e0304001400780422fd401a8c05000e004c148800f16ae08ec2c683f710a90056000800b025a046462e40078b6200ea001c00300ba005423e80071805005601a8c05002600845fa8291001e2d5c11d858d002a019401dc5ad0052302a003c035180a003c5ab800b1d560fdc01a8c05002600845fa8291001e2d5c11d858d1742302c01482af0b5a2fdc45587311d0e1e2436783cf000e100a001c035180a0f04009802117ea0a440078b57047616345f7803b0b4e015c60580290baa0c241fc80550906301c0018bfd165a2234448400384760bbc112872d1d0e38b436787a70006100a02bc01300422fd4148858d00ad00ee009802117ea0a442c6803b1816015e2428064807700d4602801300422fd4148800f16ae08ec2c680290b5a0fe44048c03171a2fdc4558e870d9e037c03740358782004c0108bf50522003c5ab823b0b1a002c583812307e611dc605803517ee022415780d900ba2fbc02b880b0075015e0d2805b17f900d60108bf5001e2d5c009823b160e302c1e08123006a2ff415a805700b62fbc1e1808717e2068c02c405b834e016634e8c0680af00845fa808108ee003c5ab83f300260a4411d858d0077014c6d6403580422fd40408477001e2d5c1f98013052208ec2c680531b5a008e0d28bef0026163454f4021802616340078b5700420aac5fb8023180a00ec60083f3006900ee01d8023180a00841558bf70566302c06b800f16ae015c66a85c117fe0efc03a8c0280af00ec0098023180a003c5ab8c09048e10244d4403b8042004c1558bf70b1a003c01d8b56804700841558bf7002616340078b57004600ee1f280358076090403586d70e8e31a2011c02105562fdc1598c0b002616340078b5700463024123837118d217dc2fd874318063b4457c874117fd008e01082ab17ee0acc6058013004630042e082b7077e0e5460186130bf62fdc15c8056804700841558bf701020ac45fe82b318160a34009858d001e2d5c029848500b2008c6018af91bf617dc5758ee91e22350a011c02105562fdc1598c0b0bf6035c009800f16ae008c01a80b880b3003c5ab8bff07da00841558bf700260ae4639405780460a0413689728047003c1208b568043017c009800f16ae002c0118c051d56300c02b8c010482008202bc023180a017c005848b01b200ac1848c090b82104c15b40218046301402f8013001e2d5c0058021180e123466880d917ee0c240148c0b0bf6015c1f280b880af003c5ab83f7106500860078b5707ee11f40418023180a017c009858d001e2d5c02b8c090052302c14a802100763362010c00f16ae000400581a9034e2ff45f7802102561b3c096806e80af004c2c6800f16ae002c18480d9091e302c2d482951012013602d8bfa8047017c00982b90016008c604830901b2013403e8c0114f60164116404d801e2d5c60484090026091c0268c0107b226a2026c5a708e6003c5ab84090026091c2c6800b14f6302c24d84950c7e301c6018f3f0f0e3ae43c487470f361b6459987eb1a42155c5f9812d03e20d5c66482cb17ee09ac39a40238026003c5ab8023180201342d385bf1816015c120800f01322d5a02bc00f16ae1b3c3bf87c8809b008c60080130572003c5ab800b0076090402b86d70e8e22d411680590dc1008e2e081210b82002c24c86e080272fe40098c09004601345fa85c1172d016e27381a717dd01360078b57046e016c60280e717f2008c030804d00162fec0348f5708e6125c2488499180e300c60581f70106211c14f8e69012238d2034cbfb00b630140738bf90046018402680131812003c5ab805300162fdc040829711563b54734807f00d2036423984971dd2301c048c4e7101e2fba034cbf7011620f40348c0280ff2fdc04080e7001e2d5c02982a9054e302c5fe8405054101a62dc85bd0c26302c2fd883e80b72fe400580131812008c245806917ea016c0308f5717ee07ec20980291816013416a82d7054e09ac5fe807f0e521cb476187af037609346018bf1077e302c2dc8d3518262bbc2808539180d01fe0078c6316ad01a615285c10dc1016e0098c090046122c0148c0b001601847ab8bf705360944224804d00fe11742318c0317fe12042fd838508621e443d9863a804701340098c0915ca300403480230052)))) (q (q (q (ReplayFast.packedGroup 6 0xc8c08e4035864600d47128a1c806b02cc52180dd14821a4419380e30166048406e832b126600d40e58110806b0564344866902fe00d438787150e261ea476587bd0eea020c51380ed0a5e283c03286a281db14342b284f7089a2522041c15906ba0d7c197833506661a8c29784f70a1a1594041844d08ea03b442e8f3c82430cac49c411f8c7a1cf2089c429049217e41e28a7681c738940718a5682072b0430c8aa081ef0cac712895881c73894071810281e715e42d940e3864e038c074ce2514f1038e19882e10cee0cac193826b1c4a038c3af830b01d22f1c1ae87730eb20bcc11c80dd01e605644da40f386562452074c2e10cee0cc4071875f061603cc6ef867b027a05dc45d80f705ea1b2c3ac87f50ee619f41ad80e9051e090c16287430de6011408940f78382045c17e814e81c70cc417086770eae1dc43f78c7105e60bd41ae835b025e03a407140df8cee0cc41708b6505d61d243a9874b0eaa3b2c3fa8771198a0c2c638835d06b60a4442980f7026e03a406f8ece823b389453241198a821a8c3fc81af00a504461938a28820b05642168ee682070c8c53240fb8a823e72059c0b30d2215040e68323064e3e7462c40b386560c9c34885410ade07ac0d78d26800f1a8c05980070ff103e626984ee81cf0cc418540dd86460c9c34880dc81cb2abc30b8ab281af134c06b40e38522037e75a86fe81bb152c5c486a3036a014a06cc3990a31035e2a58b890dde13ba049c553012502de0cb80b680e7162403940d187e22032067c323148d03362958b44818f1acc26440c5818e3562061c5891a45016e355805a818306cc0b940bf86a22f7a05ec3e7079102ee190857e8173154463240b781ba0742057c5350f5a1c5a04fc2b10461026635686a3140a13b41a6865480af1ab402b40918cf23252040c5c309e101fe2c08c5e80fb18b45f24007891e001a03ac07501b2154464240758a9e190461940738c7a1cf430986270e5d01be16f809c80af015c351406b8c4a2082034c67700cf19a47774065865e0c2a031c623017501862a584d3187d017e004865f19dd01762df8cea80b7151402cc6450d3d015e356837b06f20af4350405585623a2a029cf9d0d4501360d781ee807b1e843288598807714fc2b6848b09e500d661c817e8053184414484951051008e0118bab046e352a011c241046a2ea2010c62704ba0c8c144401586560632009cdb51b160c1c69c401192b2043451d400f95461874563400d8d660ca4623400b8c4e09743084009887a32fa003c2b5061d0016194837c800709e41374001802616340018c010002001424b804d180d00160028c0500063004030800f16ae004c0108bf504761634005800d17fa2d845fb80070b4e22ac74386cf0afa3e1a003c00d17fa00040028c05000e000c6008061001e2d5c009802117ea08ec2c6800b00222fbc0cf81a717e2301c0438b2d01be302c203863300de30242508008802300146028007000630040108bf50026003c5ab84eb180e101c2ac80c50f36018a006c02300030014602800700063004030801300422fd4148800f16ae08ec2c68001001600a45fb801517fe00f41ff801119b21b3c041800d1d0e1eb4601822109222d845fe82ef17f62fbc09586e5185900560148bf701120014602800700063004030801300422fd4148800f16ae1634029800b071a005475d8083180612445b080d917fa0abc60583df000630040418c03092200845fa84a1115a16ac604401580522fdc0448005180a000c60080610026002c00a803507c62d8406c8bfd055e0f7a01ac01300422fd4148858d001e2d5c0298007000630042488c0301061bb43da8497180e00141c58c0480530014602800700063004009802117ea0a440078b5704761634029808111621b6c75d85a70f663b440088bff071a00541df882f180618dc6054015801e2d5c009802117ea0f940624011807a0ffc59d4005800e000c6008061002600845fa8291001e2d5c11d858d00a6002c245800500520c2406c82af17ee02040088ebb11623b442d387411c022ffa008c00500063004030848b001600a418480d9056a00ea002c0031802122c030800f16ae004c0108bf504761634005800500762d845fb80550b4e38045ff803d00221e3c7688ed500ce00546f24011806a000c600848b00aa169c1f183810022300c605800b00c2001401d8b6117ee17ec0038f5f086101560088c031816000c600848b0016018401a800500762d845fb85fb00422fd40fd800700260a440078b570476000445587291d861e34129830509761124219850102b6030a002c0111806020c0018c010916001c030801300422fd4148800f16ae08ec2c6800b00aa22c4002807280ab004c0108bf5052216340088c030106003c5ab80071816000c600848b0476068402a8c090b4e0412002c007002600845fa8291001e2d5c11d858d00a600040058e351c5600141778e95024a2fba02ac0111806302c0018c010916001c009802117ea0a440078b5704761634029800b0b5618cc40c803b97fa06940d48ae0806b302c0018c01000e004c0108bf50522003c5ab83e50826031460487d70b5618e2008cc0b000e000c600801300422fd4148800f16ae08ec2c6803517fa00441df83e50826302408e81cf09d606a460340118b4e00840018c010026) (ReplayFast.packedGroup 6 0x23da084c677045219f43fa87770fda1d543f7875f0f7e1fc433488db06560b6c0f28afd09be138c65b839b0b3a241c31583b51a62042447388e90c3205aa084c1b30cc6081c12c8219187a04d2024c0490ce218ac19580e90cee08a433e87f10fea1ddc71281370da613ec3348a6303ca04ec30c816b04be2aaa024c0e91c4a042402441378cee19f43f6875505c20cc417a8137178d042619580e595fa06a2024c4fb0cee08a433e87f50eee1fbc3a586850cd2094c51b80e5112a224c2bb815f05b620740f28069009208243f281090276149400b42b3801e07a2053c169181a029a158c67106560abe31586d2855b335c14142ab8512310414542a59c921992151ca3100d1004600888fc83f315540fc42078366096410341f5869607d20eac0eb03a909c62f3827080170c8c00540298052183201ec66b007902fe06980be8543134426f41158c4e045214ec66d0d8907560ce81d483a332c40e8429b8a4e28ba090c663024233b214cc3db09960f1a0abc64502ad046e1a9835102350a5e1148068851b35342a981cc84e727f44728a64849b150462c83690ad908a614682290f9a0932114ca3b04520a3412685d5137a09cc14ac20b13f90a36712828c852724bc2968a2c852328ec4fd8ab8851f1a941be428d9572177c4de428592b214ac55a427387b6161c2c08459061909be550852d12b109b65688c190ef63412134c6890d0a2662133c677142d0896112895484a7261447c4125824a26bc2958912803f007c054417d82fa2aba090c53d02410936712824c824304845c341e1836e0782128c4fd09ee240a127c6dd0d862f5c1fe8be0849b2a242f089bc848f19c431486d2848b1a243428a6c8347073462c40d98cbe14f406c81a2847f0cac0f4423d999a0f143208440847724bc2958a3684731acc6f8423191ba2ad2116c4b30ae108ae4d5852d122908a64de85db157d089e27b8ab4844b14b454e421b8d12086a111c32918dd088626584f4820b149c082421f8d56150c3e9421b8d0a29aa10bc3231851077e26a81de842b1acc0f38004840b19cc6f842018a56019a0ffc76f0d4107f631e86a682cb05940e741f98aa61f4a088c6ad06d604420fbc1f7089e112c62741f79b6e115462841f58ec60732006c81b08ce2e6c2a281cd05fe003202cc55300b107c65828d270eb507be2a28547069a1f4a0f2c869154a05a2053c32b014d05b654d84df03ca138c2b9856f009e1194289816c83d706dc2a581e18b8605bc172873a80fb031c03e8547037104be439812e822321cc088407590e601d202bc87300ad077e439858a83bb21cc65e41d990e6093a0ebc8731849074e4398c8483a321cc63a409590e602520e7c873184d07364398bb2838f21cc1a341c390e6326a0e0c873196506f643983a4823721cc08d41bb90e62c820dcc8731ed500ce4398032836721cc26741a990e615040d441ad952228ac10789a88137163c25340078a823b744398887000d01f643986ab03b901ae03e806b0135062e4398b9b049e062a0d5c62d1c61016e439805b1909029e31680a705110466355811882af21cc0ab41a9800e3b72005c25d18f6002a0d3c873058d0696439853d1072001c0d1c53d1a9d06862a0819a833f189430a419b8c7a1a7a0ccc54b1885065e3138698832b162431e8ba30c19062e35983291d81061611a8ad882ff04343db417b994208dc5ba41798ce61b4a0b9c62b1a5d05c629d851c82db063435a818a82d71a1c5f440df85b6037a0b4c32b014e18b4145415d86620d720adc63d0ba5055e5d9805681a303445f58c931bb9054e33a8677131903465c080d117c505160a2817b02f232720a2c00102ee30ea09fc6650a22124c545413586460c5a097c4db09b200ca003c6ab000d04a6005849517a904962948c768247189c2c8825b0c1904860da83131069044e190831682231a8415e86a281ef1ab41a5800481db097466640dd8c3e18744f940b397260eac2f9400f8646389453281131c4a003c05980f70396056408840b39c4a0374556400f81ba02cc1958323001e044c0768ac51c4a29a44ad81591562294465c8761136e1d646484113864e03a2076c32714520c8c05980dd0242288452181131481038e335884c80cb06dc0b8400f801e05740598e25156a0c9c07180ed00ca03a40ac81cb1c4a04460888a56822705640e58a1902230cc43ae80e681db1a4406e8a410cfe1794563820f138d038e19589390656003c4b08691065619fc2f289210656083c4af400f801e13dc07640df8cee1eda01ac38d01260f8a007c03500ca0b7434480e301ba0cac13580ed0222037c089800f12761f346bc81230a4614a44a841239af21d3449e861d127d003e77387510e260b74344852b06ee1d3452687cd1af2003a089c0e3006a03b408880dd0656019477387510e2625641bb8aac822303b4193811114de29e401a80e300ca02cc06e83270656054c6bc8ee70ea21c4c3a487a905ba1a243a6832b064e044c4a58a7d14e205640bf81830ab6114c28641138c3a29ca088c0b301ba0c9c195815301da00d403280e302221f34537411194ea3b9c3a887130e923b2c3d482dd0d121d344a2815902fe2ee4089855b0a1903b6059832714fe00d407180651dce1d2476580b301ba0cac4ad80ed02b22b12076ccb914b5020e334864e80cb)) (q (ReplayFast.packedGroup 6 0x4ee0de840f00fd0456118818103c606f4093814c8217011c3158671021638c400b410b808e03dc5c980630302040e2078b8a81ef0ac400440478206042c02380f70489042e004804710de005a081c047027503de0048047002e19c433d80a303ce08e407b8f4f0205011e33d8b9300c6081c02382fd05ae0ccc25c88fe8207206c0f38bad05fe0ec410f40478012188c33883290d5a1a62004ce2514ae3894137800904522b0408180468013018c5c9813f081e0ebc3118583028638940048671147626f410589fd064e0454085415b8df2287209fce25030219ec5c985f300c6389472083b9001219c4359812f009e0b9c09f412f898e389414a89bc823f18ac3388e3081af32b44e2406d8c560a2a02ac34b183607ac6a6402982b22902004c67b002e01b402a80631726188c1d5800f074e160c64081430ce2002401482570be6047c22f82d50515002621e800904b600cc0978e510a3d015600b806300da013c06b801700c62e4c02a840f00da160c0a18671047a045612d81bd00ff135c1434055802e018c036804f01ae005c031806d00aa013e08a804f004101565c9867b0be6188c2c1805480db005c0368b93040e01fc058c671062a134c2a5830b03fa0c4417a407f802e02c4036807f1726179c31e8edd030102c603680171726081c2c1831f02b501b617080b1002e018c31181430ce201b41d583a70766070c19686d3030101b6170806c8163005c031833506820eac0584341866a01b603680b186820602036c01700c602c45c982290b2a19ec1f28419083a0bf410382d7066608ac176815300ce2cac5768b1f15be01b459c4341802e0cfe0a181a8866b005c2c18671195d01b613b806c85c3005c5c980630cf60b8218fc5bd1c0a2efa06ec0dd063d0cce5c98063083a0b5c47f4325994608dc5bb431f92de18844d8431d84b600a20efc62703bd0c5e2c4863d1a6d0c5631e8ccc8627050c179430f8de230bc277430d90fa2edc11a8bca8617162431e80c31c52174a0cac5d501862792038c19503fa18f403842f5832a345c0fe42f38c8619043e942f183f2074a16ec2dd118509165548471048a295a177c5890c4e015631e8055023e38142e942c785de273a14bc2c700cd01ce2c4863d00e634da122c245052d04262c4863d1a6e015631e8cd71a6a015206cc4cd01b20422059c0b300c50bbe30e89b285db25d431089b285c30eb42f942dd8a4614a44d642d3922a149c4da42cf80ce1a1c3448a60827f189c2c4819b027e047a11ec23d071e0f12152c4d705490b2e6118c3100010b26493852713e901562c4863d0e5e06543068055191d017e073805f1bbd0b1e33a867714a90b162c28ab480bf09240aa805e836b0c5c0da831c857b01a452942b59a8e2b0a157ca8519c90a6e32089a2852310ec65f428f887e1522139c0dd140e188455341df86de077a136ccfd1b660bbc6b740d1876e034210cc8df043a23d2070c21901c1077e2c481de84bf10040704259843a22fa0efcc2103be00ca129c451128e32ea127c23516e1091e0e6828e843308dc136420799ae017466641e5976e0fa45da40d181a206b20e2c21d04d9036e22a80da81a3093c06841c184821c9a0d9c2a90c9106061138a88826f04dc296829a82ff05fc2968525125105fe492852713d905f649785271469046608c803c82ef083c4c440179c4a005c52b415f8cfa00f63f787f10f7e00f20aec68900d103965d3828a802f03940bb815f110a005c022c89f0351005e022815f02ee005c442867704521a144f3815c808b05fc0af8177110a005c07480a3008905de00b80c482bb0a1403340c59c4a0a42022c677045219f43f7875f04e5005e0bb815f002e003c0748229048e2214316800f008a19dc33e87f50eee05f44ac815d14c90116442800f0c5a19dc33e87f50eee1fbc3888285156a25640e58e5512ae0cbc15c828b011a02940c0815510a2070433083a71a89005e0bb815f0452011400b862d001e1b4c62c80c50351005e0968e250d0a2f9c00b806882bb072c0ae417d8cee19f43fa87770fde1d7c6988a62802f08ec00b817c82ef029c0afc1770d0a08a4554815f00d23894137415f82be05fe500804482ef05dc3158671001e1b4c0af417784521a140228b851c4a05fc0bb806882ff01140af800f16b206a20bbc12d0452089400b829282bf08a471286770cfa1fbc3428669027611c408187d082771bec6228b8a826f24b42928930826b24e42938a4082430cc40738177178d04661cd8cac8213048433240f58a5a01a2022c04501cb38945604045808a01267128a56808f19dc3428066808b011411480471c4a012407481090cee19f43fa877709f627dc4a981c51dfe26da024c22901d2011c71284fb026e012408c832501c901260518a62808f0124022ce2511f9005e33b867d0fde1d2c40e80450fda1d5416d8cf10f9e1a1433486170aee2d0c0af8209008e01a43f2803f0a4e005a024c049045203d471281098212215c0d441098cee0b6c3db8817035103d627d80490cee08a47128953146e0b6c0bf40498092236c11480e90092042409a86770cfa1fb43aa87ef0e960cac0ba82db103a33c402388f90ce20aba023c0450cfa1fbc3e786850cd215dc5a1815f04121f9407a83870dea011a09ac6770cfa1fd43bb868503ca23cc30c80690a52) (ReplayFast.packedGroup 6 0x1a244ce804f132101ce039852d121501ce30e803d073625e44bf80690d0e32b44c04057865e085a01fc6770cfa1fd43bb87ef0e961c4401f8957175e395436086bf06720cdc3a38e8f02c63af4066404b8d0e28ec6568a40807b19a40af864d0c961f0a018c129148900ae041864b0ca61eda00ac6731ed9004e2c78290801708a401e803100160d2c01580150312004c31e8645010d004e3568009045200f4194803100160d2c00a81890cf600ac009807d06ce1a741a7833b05e6062c03a401386ce1a741a6834f065205d41ab8501002609d404381d902ae11cc2f68dc31aaa37040ce855d015e075200ac00b005600c441180150c8a073200ac009045200f4018867b1046002c015869d06960d3c2f68ceb0096074c179848f170a23bc5cd8057001600ac34e8009045200f4018867b10460d2c0e9848f069e12642f6801500e610940684073894613ca025c34d00261924020c4950df500ae114803d0062002c1a5804b03121ab4020834f0d3e01cc015808786960d3c19481cd010e02140c7818680e7189c3f48d25039d01063568009045200f4194803100160d2c06b804b031201f41b3834d069e05d433d85ed013e0cec6b88d55167a073c039804100e901f6697827f032501d65c282290cf617b459f8471052d01ce5bd827f047101062398dc5053e09ac2fb86270d3e124c0dc84970c1e370466f827901d618ec62987d50082025a02bcc9701ed00561b482a10029012e005803110460734015c5531865009e356829a8027189c43c8074801700c40048229007a0ca4356867b000a0b340058d4d009601cc04c807d0d4619140158d2f04f609fc11182ff00ae021c013887500260a642fa402b888a12f43568d2703f2025400c802b010a0644087888f10e20ef40fb826c813319ec114803d00621ab400282cd0ac207e4351407d8cf608a401e80310d5a0014166800b0ede3532039c3290d5a1dbc35186450aa22bf43e9404b8d5a0014023c2cd103601f2005c031045200f4356800b1a9a18f419d8d2705e500c60048229007a012c01880ad0c5e009404c834b008e01cc4de40998c5e009411486ad0cf600145258f3303b227bc05180a08063012c0048229007a1ab433d80ad0c5e37c432d865901b20d3434e8519188a1254221864900623a4c2e780990be903663568bd2815b08a401e804b0c8207d433d86430d5a0b44002404b801208a401e80d7009618bc0128d4d06963b74050c47101b20374039c62f004a11c4477827304520282025c0d7001208a401e867b1a9a0d341a580ad1866012c17f8073001209cc33d85ed01c62cfc07bc2dd02a6019a025c67b001208a401e80d71a9a30cc056834b069a09cc712847100e6012c0a982ce80e716240398d371a52339a025c1e3065217b404f80e306ce20b4025819281c7027c2f682d1192d02b61a5804796f602b4023801b1609036623887ab0a16083c0a840d78d5a041a01ec0d9001219a407b8115024a0b1c093803d01ae1e8403480670f8219344c486010b31035e344899a807b0494356834b01ea00f44c780e30c02262201ec2c7024a19dc33e87ef027601a401e86870d0a0e6c06b413b824a19a428789ba824f0494004898b00d226e43448685132e013c4e64115824e083c50c80f7024e045409d8a1f02520a8a08ac13b01b203dc09383270d5a19ec0048167022a048c749813f062e099a09fc627027d059e313813f1142099a09fc129146219a433e87ef1916056a09dc127041e002406c80f70d5a0d2c07a8a490d0a28c45c280691431049e00481199c4a2ae207bc0d90012046416389f101ee09a4712822b00d2262207bc2c713e20c9c356862701ee08ac09381a102a5049e33d82cf024e14f40cd85ec82330464107811913e204ec50f8e25027d059637c8a1a827f01c409f815d8cee284a09fc12900cd04ee76e89f1022a3162094c61d1465049e0338ad50d31046676e800913e2389462c8225022a2e1410d82bc822b18f4320833b039903d606786a281b3045400480d904e603d410781250422258c33b867d024e04644b540f58276260a06cc115001227c413980f50252057433980d9042205fc09f415d84560546108813f92ca05744b140f5801209cc4f8813f12f625e44be890b0d1203d209fc115027708344ef4129841e0452093c21100ce1a1c4b641158012045206ec0dd132e05744c54115939e29141058a06820719cc06c40a180d22762005cb5d00420214050800b038e04a433081a702ce3152027c04f09c503de33985fe8017097400584ff042e12540b240b18ad6281a038c20f05250016194800503920de2023c1e706520632012c6ad040900267128a57008e002408f8016801319ec0048047004a01c42c1862b00c60cac058831d02862e4c33882ef027617ca038c06317262e2c147854b171201c425040b1823e011e00480b101ee011c11486771552028c1348067139614a44d9409989a6152c04c81068163011c33b8229022a018c5c9867b040e02c408185f2822b19a4176811481ef03dc19f81a5008e08a455486770cd2045633e87f1138e05ac4d940479c4a011a085c05905e1011e0858017023e011a085c10b008e18ac004832b0cf62e4c0a180630b060c74158811505fa08c40c081bd083a049c0a841158c560cac2c18063063a050c5c985310229))) (q (q (ReplayFast.packedGroup 6 0x3067128abe8093030426380cd04160122066c5a70d6219fc11f85ee818f0b6c33c87550eda0a7417b85b50986045c26e40c39956000465380bd19490306263833d0bd638941078ab88177050464640b983ca10041fb8d7681470c0c05140b382f6090412740b1973a08d45cc404b8552012a057c905117a071447140ad83f2310a053c20f0141029627c8ab4814723fc050ce251379025e04b8bba80cb0784032409799c2316476e824d13e2025a04dc2df013502662a08c7e812f0d3c337854118b2025c04c8edf01fe00bc5bc84ec813313cc67285bd1729025e35789eb01f5025616482d3041605f2048c34910c9005600a8090812719ec0598008810f3d3c043409191a6236410588ca810f1ab416881cd13a901b6007806c810b0a34619408395fe1a62030ca5701060244030824b010a1b3415d89bc80c3021c0308a48810f021c0414091850a020c135806101462992030c50900c20b12043c20b1379021653c8509137a021455c820f147502160358284810714244fe800d050a2ae403ec0a70ce206aa039c6af0ada2ef40398ef900eb13b427984d70dc901ce5bc8681005e135437284ee80e325dc0388a15138101c64e88a15141101ae19486710d5a0b02003c00700d62a5c712818080d728ac03589e9041626a2035c66f00d6297c35481ad0c562f92035ca4f035a2ef42f28a930baa26a451586a900d623c46618a6f19221d5c3ac820b0ebe1dcc4f4862b001e34c2035c1ad00d61d3c3a487c70eaa024419786a10d4618c42aa80f306262a52035ca8904163b9c4f4810d02e6253a034cb63046a2d7a033c6291821018e33882c080bf06bc0d88c4280b704e402d8133027a2e0a02dc13910622dba02cc1c1061a0fa45e4405784b222da02accd7172e0a02025c2a7174900f604f8ceb174900a6014803c808f0514689814515e6322201ec62b00c60aaa014c62b18d9009633786a90f89005600a88c1041e233a00ac211109500367128030800b002c0148673035600a4339800b002619ec356802500d600140b6800d16f5001600980290ce6002c356806b00f619ec01e80150222001200ac013007a078c0ed80290ce6002c356806b00f60ca400a8595069a07340fc80930096088201ec013005219cc00586ad00d60ca4023837d0cf63ccc19486ad06f6009401e82fe808f004c014867300161ab403580250b2a0d3c01e8d7904a206b201ec3290446063423484d109c100a6009800b005218b443c8169022221a2014c013008e078c014803c809704ac07e804a808f1ab4009800b0652015434c867b00ae0dfc17f804706961d8c1a7834d00b207d42a9843701260304586405986521ab41bf81bb0d1e07e40498b0c80ab004c194819300161894349801306521ab4023834b069e165423081f500aa063202bc569008d015637d805903e22354152404b80b20a92023c6ad00260ca41be82d10552353201ec67b11a2084446b84fb146d00a6009800b0052004c01e8541008d00f640d803d0a8a151c0fa82f31a99011e40d81e70d660ca45cd805b0966091a01ec81b173612cc0e94029808e206c06381ef042900866998cd70185004e00985dd0b2a06b4015803d002e1894027867b0b2a35e415a4013805600f400b80290042004c3fe40499c4a27f2014c0490cee19f43f7875f0052008406f803d01d2048408e4029804200f410880170bee012410782090cee19f43f7875f0cee25344a18ddf06622f1c76986c88043012433b803d0cfa1fd43f7802b002e19ac010893900c200a409a89a1148100a63bb86250c3e28a44ef832304ba00a40258a428053187c4ef83230c4a05e451d4021807a012400b802b127219dc33e87ef0ebe28a4510805f0052039a009c6250646097401080a5002602140e181d1036a046c17984390c1d012e0e58c4b06bd00f6114803c807f0c8402a80ba807b389401f803d0096185c342806902ed012e01f86850c2e012c01ec9f1007e185c342803d00ae019c034c67712b2080410789b680cf05dc02bc03d00ae00fa01ec03d005618b443c81a8807b00fc30b8685007a019c034821113c619dc10089f680d308444934067807e00f402bc6170d0a012e11d804a807f00fc0188673035600aa027c5890c7a34cc1ed8d2c80970574033403f9c4a27ec4ef803f04762924015861f0096284c33b80670d0e28d4190834b19621ab405c8c1b033e153c32e89e10fa5012e11d866b142619dc33e815b0fdd00fe4f8803d80f606a2018ca3b041e26f2015ce250056002455c402b805600c4107803e8063012c01e802b0bbe002c00b804f0cee19f43f787f50eee083c018806916ba0ae43c1805706b501a610689da80630024334803102c9013e1078a10809700f4015800b041e289201ec02b041e00f401fc0711462040c09b403d8c3a00ac2ef803d0736083c01f804b00d100fe0058017001219ec4ec8a13009e283434480670212099a015c9b30016005c004802b0bae00fc4e982110c7a06540588cd71a6900fe0048cfe805700ac712822a805701cc30e80750412084c108800b0cf60bf400b803d00560e6c1ce82e900fa020c33b80690cfa1a1c3448ad30fda1d54678803f09c6264c4db896b0d56189c5f2408389c6262203ec915121a32b40348687122d01d60058073002e261c00589110a5a1874108806912ce) (ReplayFast.packedGroup 6 0x1677c8017029200140d44017977a2c2c70b80190351004e009804b00060b52009c8230351002e05c823500b100060008196800b006471d4001806e00040028889002e196c00984171d1a005c00586710d2a19bc3498d9f0035004e349800b0d2a00741458012803b00746cf8016803b00040028889002e002c33886950d1a19bc349865b028e2bdc041824313a2165c0788afa8003005c00586950d26039400b8ba7000a007401b800b15ee09dc000401d8cde19cc4ff401b851601c200bc0170142006c12081848037002c56d82371635005e00586950d260ab4009c6710189002e0098039002e002c166868d0215005e0098039010d004e6b2800b0d1a191c16a400b8ce219bc2f686710cde17640098b3d06ce1a346938013000a005c59e836700161a3402140178ce219bc03840138ce219bc2ec886a800b19cc002400b8cb219cc34980890116032406583090c222c9c5a6864916aa17ec44d40099c4a001600580051572002400940058126005c3388581001618f43d28623062a2efc1618391000a098401781d6800b005c005863d062a0b0c00f801b001219c402280050cf61cbc16b82fd003a1ccc13181fd1c1e13ac0a784c4803b007466e820318fa07f4274804d1c1a00f200dc00b0c7a048c00b8581005a03b400f800500120c54124867b008a188c5df87a50ce2026c17e8021001e077c01980fd020200ac2d1802908be01b415c8e110296006a00fc63d04e1005e0228017044e06b200bc01f0015002600b802700fa0022013c0311571005e06280450016160c01381808017005c002c005023e002a008cd070e11002e002800b007e01ec023888503020014005803f00820044477806b011e35e404a822913ce0a5a023c6ad00c6068c2a08c5906ca08b201fc011000a002c0358671007d004600281430021010e0e786a309361a82002c005023101062a586ad0d4630cc0208275039900f60a680a2805314c45d380288077150401ac0731db900be6078008805b3204004402780ce002200fc04f0c4e031200dc30103e601dc098836111da22e436688b6802b000c17d4011804e074c042864303f1000e05084c70006083c71286b10cfe179455c40038022007c3588cdb0cfe012446682f9007a005459180031b3e2d6c20f84170036007c358867f0006105c20f88cd05f22d6c6cf8015164600f4024801119b600ea00dc0350001000e46682f9002a2c8c01e80030092004400f86b119b619bc0b0804301660d9c7998325025600b400d802f01de135c07e8b350cca011c2c980570bee07ec028880301520382028c23716d9010e46682f9002a004401e800303221ac4007804306ce0b34056404798f2327c023830711d9011e05d8b7080870df40238ede802b00f4466804905f20044358801f0cfe336c1f2804300b6236c00a826b00ca000402a8051081e104c107890511c608745b88ca501b632aa028c05b00a2083c0574065801e019413f8c1680af08dc5b9401580b60052021c03d119a012417c80110d62007c33f8cdb1b3e2d6c20f84170002014401d8035806a242201dc00104d60154061803b008608744a0403d919a012417c801f0d6219fc01e841700ea06c402b403d802223341b9803c80cb02cc119822f00aa3e2c00e80aa80af15040f6403d807a02ca023c02d045e02ca001c0490022000c00f404392ba083c49b403b8ef20b2c05e8046806b1de41658043008d000e466803b06421ac433f82f90cde0d2c60d80350ac206645d280650636000c5e040519646020427940038cc6198417282e3078e105c20783d50166075c0018050807708cc5e6809f022500d600786b1069603d40cc80bf03fd00460248010803f012400f8011919a0be47128010803f00f40248097003e00d446682f900f202cc1b6837306ce00ec1e384c30cc6134c03784f300b614bc2e188db00ae0c644768105014901be05988cd06da1ac433f82f90256034c2f781e905a100ee358866f003602ac054862d04f900d6358867f0bde233417c8079006a0d9c1b9836d0d6219bc037862b059a0a2403f8d27007501fe0168ce301fa01fc591858304c901be46682f900f200d41b986b10cfe19bc799803b00fe166c1ba403b878e04ac26986f100b6038402b4035919a0be403c80b2803f233417c8079119a007c01a800f119a1ac433f80350d6207a42f7403585f21ac4337803502561b9406a83e3012201ba01ac02f07c63d3c059401f919a007c01a805a803f233400f803586e602ca00fc8cd05f2236c024809700ae00d427183bf0cde00ec068802f09aa0f7404e84ef05b20bac3a88713019a023406b80b306420d9c00f40d782aa06dc0c1816f02e20182066c8cd05f2015c00380cd01ae06dc0b78171097d035e12f82ca81a319bc46682f9006a015c01d832107c62a1415780d509de03e4378831906ce02ca01dc4e3077e00ec046806f056e0336129846d0431007e18c84ff055e09e400f403b91b623b477387510e2601bc1f18a85007603e4030818302b20296480821d11c100d63588034812f025c0528e01119a0be45cf8b711956101c00340a5919a0be45cf8b71194e0fdc0034097919a0be403c8007194a10045b84049812e0122048cf330121025e35885e9012e1ac42f48007119a0be471280a511fa17a427c8006814b029448140498092)) (q (ReplayFast.packedGroup 3 0x28453c8a5714761aa40028ab50396082c4fe800f00160cbc19886a30d421e5453280cf001218ac2cf81b30ede0954141400b8006002453c820b13fa18ac1ae87730eb2167c0058abe8003003c000400380060022005c6791ca5002671280091585001e33687fa800b3b740058007177a001400a805d0026000c16b8017025a3be40d286af0aae15045008c5900ea13cc0df8053006a0c3c0a383051406028418680b300460fdc03480b1002202da00bc005177a02d404c4005800a002e0098bbd0bd60312002cc59000a1abc76e869d0add001601d8007000a2ef477c801300be0afc2b38b8718fe01740ee800b0141) (ReplayFast.packedGroup 2 0xc008800b00020302001c4c7014e0462000c12f00120014001800d12be003426380a1025e2974712801300221754030821d00022e1456686850af2031c0034001801e0002001ce2502ea000a004c00f056500160028008802700940044011977a0022007c6a90011002e2f28008800700c455c80030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29020 : (runProg 6 (evenMask 217) (s29020,get4 s29020 0) p29020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [57] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 54] [57] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h18 h28 h30 h42 h44 h56 h64 h72 h74 h84 h90 h91 h107 h108 h110 h120 h127
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u82 := (R u18 Z864 18)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29020 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R (R Z5289 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u44 Z1833 44),(R Z6894 u74 74),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2744⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4464,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u82 82),Z5655,(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨(R u7 Z1993 7),(R Z7059 u74 74),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3120 u108 108) u123 123)⟩,⟨⟨(R u65 Z430 65),Z4878,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1445 u84 84) u91 91),Z6189,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2295,Z7272,Z2295,Z2295⟩,Z3430⟩,⟨⟨(R Z676 u30 30),(R (R Z5080 u84 84) u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1659,Z6748,Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z7622,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4072,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,(R (R (R Z5337 u56 56) u90 90) u120 120),Z938,Z938⟩,⟨(R Z1865 u108 108),Z6923,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u62 Z2792 62)⟩,⟨⟨Z290,Z4628,Z290,Z290⟩,⟨(R u7 Z1149 7),(R (R (R Z5714 u42 42) u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2031,(R Z7096 u74 74),Z2031,Z2031⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨(R Z517 u43 43),(R (R (R Z4918 u56 56) u84 84) u120 120),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u126 Z1530 126),Z6426,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2347 u125 125),Z7332,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3489⟩,⟨⟨(R u7 Z719 7),(R Z5123 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,Z6771,Z1735,Z1735⟩,⟨(R Z2610 u82 82),Z7705,(R Z2610 u82 82),(R Z2610 u82 82)⟩,Z3706⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z982 18),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z1919,Z6966,Z1919,Z1919⟩,(R u127 Z2865 127)⟩,⟨⟨(R u7 Z315 7),(R Z4751 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1199,(R (R (R Z5783 u42 42) u56 56) u120 120),Z1199,Z1199⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z7158 u74 74),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z3325⟩,⟨⟨(R u44 Z564 44),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R Z1577 u63 63),Z6577,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z7383,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3546⟩,⟨⟨Z758,(R Z5165 u84 84),Z758,Z758⟩,⟨Z1765,Z6823,Z1765,Z1765⟩,⟨Z2649,(R Z7761 u28 28),Z2649,Z2649⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4320 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1067,(R Z5543 u42 42),Z1067,Z1067⟩,⟨Z1960,(R Z7037 u74 74),Z1960,Z1960⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z338 7),(R Z4805 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),Z6022,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2187 u74 74) u110 110),Z7222,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3378⟩,⟨⟨Z623,(R (R Z5054 u56 56) u120 120),Z623,Z623⟩,⟨Z1633,Z6719,Z1633,Z1633⟩,⟨(R u44 Z2467 44),(R Z7578 u28 28),(R u44 Z2467 44),(R u44 Z2467 44)⟩,Z3593⟩,⟨⟨Z791,(R Z5206 u90 90),Z791,Z791⟩,⟨(R u107 Z1808 107),Z6864,(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2686,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u18 Z873 18),Z5301,(R u18 Z873 18),(R u18 Z873 18)⟩,⟨Z1837,(R Z6899 u74 74),Z1837,Z1837⟩,Z2761⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4524,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u82 82),(R (R (R Z5669 u42 42) u56 56) u120 120),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u71 Z2007 71),(R Z7063 u74 74),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z443,(R Z4904 u84 84),Z443,Z443⟩,⟨(R Z1469 u30 30),Z6229,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2316,(R Z7297 u28 28),Z2316,Z2316⟩,Z3446⟩,⟨⟨Z692,(R (R (R Z5092 u42 42) u84 84) u91 91),Z692,Z692⟩,⟨(R u1 Z1672 1),Z6753,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),(R Z7646 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4112 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z956,(R (R (R Z5349 u56 56) u90 90) u120 120),Z956,Z956⟩,⟨Z1871,Z6927,Z1871,Z1871⟩,(R u126 Z2815 126)⟩,⟨⟨(R Z294 u72 72),(R (R Z4664 u56 56) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u71 Z1165 71),(R (R Z5747 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2052,(R Z7101 u74 74),Z2052,Z2052⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u107 Z526 107),Z4929,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u126 Z1542 126),(R Z6494 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2362 62),Z7338,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3500⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1749,Z6780,Z1749,Z1749⟩,⟨Z2619,Z7718,Z2619,Z2619⟩,Z3733⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4212,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1023,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1023,Z1023⟩,⟨Z1924,Z6986,Z1924,Z1924⟩,(R Z2874 u120 120)⟩,⟨⟨(R u71 Z325 71),(R Z4761 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1207 u56 56),(R (R Z5844 u56 56) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2105 u42 42) u43 43),(R Z7172 u74 74),(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,Z3333⟩,⟨⟨Z589,Z4984,Z589,Z589⟩,⟨Z1582,Z6594,Z1582,Z1582⟩,⟨(R u107 Z2438 107),Z7391,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3563⟩,⟨⟨Z773,(R Z5172 u84 84),Z773,Z773⟩,⟨Z1777,Z6831,Z1777,Z1777⟩,⟨Z2658,Z7776,Z2658,Z2658⟩,Z3799⟩⟩,⟨⟨⟨Z163,(R Z4340 u91 91),Z163,Z163⟩,⟨Z1075,(R (R Z5569 u56 56) u120 120),Z1075,Z1075⟩,⟨Z1969,(R Z7042 u74 74),Z1969,Z1969⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z342 7),Z4818,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u18 Z1296 18),Z6038,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u107 Z2230 107),Z7230,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3386⟩,⟨⟨Z635,(R Z5061 u84 84),Z635,Z635⟩,⟨Z1638,Z6730,Z1638,Z1638⟩,⟨Z2500,Z7586,Z2500,Z2500⟩,Z3610⟩,⟨⟨Z803,(R (R Z5255 u56 56) u120 120),Z803,Z803⟩,⟨(R u44 Z1820 44),Z6873,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2700,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3978 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u18 Z882 18),(R (R Z5316 u90 90) u91 91),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨Z1848,Z6905,Z1848,Z1848⟩,(R Z2770 u125 125)⟩,⟨⟨Z263,(R Z4560 u42 42),Z263,Z263⟩,⟨(R u7 Z1135 7),(R (R Z5695 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),(R Z7071 u74 74),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3203 126)⟩,⟨⟨Z461,(R Z4908 u84 84),Z461,Z461⟩,⟨Z1484,Z6270,Z1484,Z1484⟩,⟨Z2332,Z7301,Z2332,Z2332⟩,Z3452⟩,⟨⟨(R (R Z703 u74 74) u110 110),(R Z5102 u84 84),(R (R Z703 u74 74) u110 110),(R (R Z703 u74 74) u110 110)⟩,⟨(R u65 Z1698 65),Z6759,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),Z7667,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4140 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5366 u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1894,(R Z6936 u28 28),Z1894,Z1894⟩,Z2825⟩,⟨⟨Z298,(R (R Z4712 u56 56) u120 120),Z298,Z298⟩,⟨(R u71 Z1172 71),(R Z5769 u42 42),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2057,(R Z7122 u74 74),Z2057,Z2057⟩,(R u126 Z3303 126)⟩,⟨⟨Z548,(R Z4944 u90 90),Z548,Z548⟩,⟨Z1554,(R Z6538 u28 28),Z1554,Z1554⟩,⟨Z2403,Z7352,Z2403,Z2403⟩,Z3506⟩,⟨⟨(R u71 Z740 71),(R Z5142 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,Z6807,Z1755,Z1755⟩,⟨Z2632,(R Z7735 u28 28),Z2632,Z2632⟩,Z3755⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4248,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1047,(R (R Z5466 u42 42) u91 91),Z1047,Z1047⟩,⟨Z1931,(R Z6995 u28 28),Z1931,Z1931⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 Z329 71),(R Z4774 u42 42),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R Z5866 u56 56) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R u121 Z2119 121),Z7177,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3352⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z5004,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨(R u127 Z1594 127),Z6682,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2443 127),Z7438,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3569⟩,⟨⟨Z780,(R Z5181 u84 84),Z780,Z780⟩,⟨(R Z1790 u43 43),Z6838,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2664 u123 123),Z7798,(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3806⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R (R Z4360 u56 56) u91 91) u120 120),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u18 Z1082 18),Z5602,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R Z1976 u110 110),(R Z7048 u74 74),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z4846 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1359,(R Z6101 u74 74),Z1359,Z1359⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z7240,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3413⟩,⟨⟨Z649,(R Z5068 u84 84),Z649,Z649⟩,⟨Z1646,(R Z6735 u74 74),Z1646,Z1646⟩,⟨(R Z2504 u110 110),(R Z7595 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3615⟩,⟨⟨(R Z809 u72 72),Z5264,(R Z809 u72 72),(R Z809 u72 72)⟩,⟨Z1824,(R Z6885 u74 74),Z1824,Z1824⟩,(R Z2716 u84 84),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4052 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z917,Z917⟩,⟨Z1856,Z6919,Z1856,Z1856⟩,(R u62 Z2780 62)⟩,⟨⟨Z269,(R Z4568 u42 42),Z269,Z269⟩,⟨(R u7 Z1143 7),(R Z5709 u42 42),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),(R Z7075 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨Z499,(R Z4914 u84 84),Z499,Z499⟩,⟨(R Z1496 u125 125),Z6342,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7322 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3470⟩,⟨⟨(R u7 Z710 7),(R Z5111 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z6766,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2581,Z7677,Z2581,Z2581⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4160 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u18 Z974 18),(R (R Z5376 u42 42) u90 90),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1900,Z6940,Z1900,Z1900⟩,(R (R Z2850 u56 56) u63 63)⟩,⟨⟨(R u7 Z306 7),Z4738,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,(R (R (R Z5776 u42 42) u56 56) u120 120),Z1182,Z1182⟩,⟨(R Z2078 u72 72),(R Z7139 u74 74),(R Z2078 u72 72),(R Z2078 u72 72)⟩,Z3319⟩,⟨⟨(R u44 Z555 44),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1559,(R Z6551 u28 28),Z1559,Z1559⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z7360 u28 28),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3522⟩,⟨⟨(R u71 Z748 71),(R (R Z5151 u42 42) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1760,Z6812,Z1760,Z1760⟩,⟨Z2642,(R Z7748 u28 28),Z2642,Z2642⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4284 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,(R Z5484 u91 91),Z1054,Z1054⟩,⟨Z1949,Z7016,Z1949,Z1949⟩,(R u121 Z2951 121)⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4793 u90 90),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1235,Z5978,Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R Z7192 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3359⟩,⟨⟨Z609,(R (R (R Z5018 u42 42) u56 56) u120 120),Z609,Z609⟩,⟨Z1614,Z6714,Z1614,Z1614⟩,⟨(R u44 Z2459 44),Z7468,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3575⟩,⟨⟨Z785,(R (R Z5193 u90 90) u91 91),Z785,Z785⟩,⟨Z1797,Z6857,Z1797,Z1797⟩,⟨Z2670,Z7821,Z2670,Z2670⟩,Z3822⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z4440,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1105,(R (R (R Z5614 u42 42) u56 56) u120 120),Z1105,Z1105⟩,⟨(R u7 Z1986 7),(R Z7055 u74 74),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z405 1),(R Z4862 u42 42),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1439,(R (R Z6130 u28 28) u74 74),Z1439,Z1439⟩,⟨(R u44 Z2260 44),Z7247,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3424⟩,⟨⟨Z654,(R (R (R Z5073 u84 84) u90 90) u91 91),Z654,Z654⟩,⟨Z1654,(R Z6740 u74 74),Z1654,Z1654⟩,⟨(R u57 Z2518 57),Z7606,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3620⟩,⟨⟨(R u18 (R u1 Z817 1) 18),(R Z5271 u42 42),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨Z1828,(R Z6890 u74 74),Z1828,Z1828⟩,Z2729,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R Z5295 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,(R Z6895 u74 74),Z1834,Z1834⟩,Z2751⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4492,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u82 82),Z5657,(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨(R u7 Z1995 7),(R Z7060 u74 74),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3123 u108 108)⟩,⟨⟨(R u65 Z431 65),(R (R Z4886 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6191,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2304,Z7278,Z2304,Z2304⟩,Z3441⟩,⟨⟨(R Z677 u30 30),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u1 Z1663 1),Z6749,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),Z7637,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4080,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,(R Z5340 u90 90),Z940,Z940⟩,⟨(R Z1866 u108 108),Z6924,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u126 Z2803 126)⟩,⟨⟨Z291,Z4636,Z291,Z291⟩,⟨(R u71 Z1158 71),(R (R Z5729 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2032,(R Z7098 u74 74),Z2032,Z2032⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨(R Z518 u43 43),(R Z4921 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u126 Z1535 126),Z6431,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2351 62),(R Z7333 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3491⟩,⟨⟨(R u7 Z720 7),(R (R Z5128 u42 42) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1736 u42 42),Z6773,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2611 u82 82),Z7706,(R Z2611 u82 82),(R Z2611 u82 82)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 Z983 18),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1920,(R Z6972 u28 28),Z1920,Z1920⟩,(R u127 Z2866 127)⟩,⟨⟨(R u7 Z316 7),(R (R Z4752 u84 84) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1203,(R (R (R Z5786 u42 42) u56 56) u120 120),Z1203,Z1203⟩,⟨Z2083,(R Z7160 u74 74),Z2083,Z2083⟩,Z3326⟩,⟨⟨Z577,(R (R Z4976 u56 56) u120 120),Z577,Z577⟩,⟨(R Z1578 u63 63),Z6578,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u107 Z2434 107),Z7385,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3547⟩,⟨⟨Z769,(R Z5167 u84 84),Z769,Z769⟩,⟨Z1766,Z6824,Z1766,Z1766⟩,⟨Z2651,(R Z7766 u28 28),Z2651,Z2651⟩,Z3780⟩⟩,⟨⟨⟨Z141,(R Z4324 u91 91),Z141,Z141⟩,⟨Z1070,(R Z5544 u42 42),Z1070,Z1070⟩,⟨Z1962,(R Z7038 u74 74),Z1962,Z1962⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z339 7),(R Z4807 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),(R Z6029 u74 74),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),Z7226,(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,Z3382⟩,⟨⟨Z625,(R (R Z5058 u84 84) u91 91),Z625,Z625⟩,⟨Z1634,Z6720,Z1634,Z1634⟩,⟨(R u44 Z2472 44),Z7581,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3596⟩,⟨⟨Z796,(R (R Z5212 u42 42) u91 91),Z796,Z796⟩,⟨Z1814,Z6867,Z1814,Z1814⟩,(R Z2689 u56 56),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3903 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u18 Z875 18),(R (R Z5307 u56 56) u120 120),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R u44 Z1838 44),(R Z6900 u74 74),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R Z2766 u125 125)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4532,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u82 82),(R Z5670 u42 42),(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨(R u71 Z2010 71),(R Z7067 u74 74),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨Z446,(R (R Z4905 u84 84) u90 90),Z446,Z446⟩,⟨(R Z1470 u30 30),Z6234,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2318,Z7298,Z2318,Z2318⟩,Z3447⟩,⟨⟨(R (R Z700 u74 74) u110 110),(R (R Z5096 u84 84) u91 91),(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨(R u1 Z1677 1),(R Z6754 u28 28),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2547 121),(R Z7650 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4116,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5360 u56 56) u90 90) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1873,Z6931,Z1873,Z1873⟩,(R u126 Z2816 126)⟩,⟨⟨(R Z295 u72 72),(R (R Z4684 u56 56) u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u71 Z1167 71),(R Z5761 u42 42),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2053 u56 56),(R Z7102 u74 74),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R Z540 u91 91),Z4931,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u126 Z1546 126),(R Z6495 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2364 62),Z7342,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3501⟩,⟨⟨(R u71 Z733 71),(R (R Z5138 u42 42) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1750,Z6782,Z1750,Z1750⟩,⟨Z2620,Z7720,Z2620,Z2620⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4213 u42 42),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,(R Z5427 u91 91),Z1032,Z1032⟩,⟨Z1925,Z6987,Z1925,Z1925⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z326 71),(R Z4762 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1208 u56 56),(R (R Z5854 u56 56) u120 120),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7173,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3339⟩,⟨⟨(R Z593 u74 74),Z4985,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R u127 Z1583 127),Z6646,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z7412,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3564⟩,⟨⟨Z774,(R (R (R Z5175 u56 56) u84 84) u120 120),Z774,Z774⟩,⟨(R Z1787 u43 43),Z6832,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2660 u123 123),Z7782,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3800⟩⟩,⟨⟨⟨Z164,(R Z4344 u91 91),Z164,Z164⟩,⟨Z1076,Z5573,Z1076,Z1076⟩,⟨(R Z1971 u110 110),(R (R Z7043 u28 28) u74 74),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z343 7),Z4821,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6062 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2233 107),Z7232,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3388⟩,⟨⟨Z641,(R (R Z5063 u42 42) u84 84),Z641,Z641⟩,⟨Z1640,(R Z6731 u74 74),Z1640,Z1640⟩,⟨(R (R Z2501 u108 108) u110 110),Z7587,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3611⟩,⟨⟨(R Z805 u72 72),(R Z5258 u42 42),(R Z805 u72 72),(R Z805 u72 72)⟩,⟨Z1821,Z6876,Z1821,Z1821⟩,Z2706,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3992 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u18 Z884 18),(R (R (R Z5317 u42 42) u90 90) u91 91),(R u18 Z884 18),(R u18 Z884 18)⟩,⟨Z1850,Z6906,Z1850,Z1850⟩,(R Z2771 u125 125)⟩,⟨⟨Z266,(R Z4561 u42 42),Z266,Z266⟩,⟨(R u7 Z1137 7),(R (R Z5699 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),(R (R Z7072 u28 28) u74 74),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z462 u42 42),(R Z4910 u84 84),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1485,(R Z6310 u28 28),Z1485,Z1485⟩,⟨Z2334,Z7302,Z2334,Z2334⟩,Z3456⟩,⟨⟨(R (R Z704 u74 74) u110 110),(R (R Z5105 u42 42) u84 84),(R (R Z704 u74 74) u110 110),(R (R Z704 u74 74) u110 110)⟩,⟨(R u65 Z1700 65),Z6762,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2556,Z7673,Z2556,Z2556⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4144 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z969 u91 91),(R (R (R Z5370 u56 56) u90 90) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1895,Z6937,Z1895,Z1895⟩,(R (R Z2847 u56 56) u63 63)⟩,⟨⟨(R u7 Z302 7),(R (R Z4724 u56 56) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),(R Z5770 u42 42),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,(R Z7123 u74 74),Z2058,Z2058⟩,(R u126 Z3306 126)⟩,⟨⟨(R u44 Z550 44),(R Z4945 u90 90),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1555,(R Z6542 u28 28),Z1555,Z1555⟩,⟨(R Z2423 u43 43),(R Z7353 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3517⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1757,(R Z6808 u28 28),Z1757,Z1757⟩,⟨Z2635,(R Z7736 u28 28),Z2635,Z2635⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4256 u90 90) u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R (R Z5467 u42 42) u91 91),Z1049,Z1049⟩,⟨Z1934,(R Z6999 u28 28),Z1934,Z1934⟩,(R u57 Z2944 57)⟩,⟨⟨(R u71 Z330 71),Z4778,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1232 u72 72) u120 120),(R Z5915 u28 28),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7178 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3353⟩,⟨⟨(R (R Z598 u74 74) u108 108),(R Z5014 u42 42),(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨(R u127 Z1595 127),Z6702,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z7447 u28 28),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3570⟩,⟨⟨Z781,(R (R (R Z5184 u56 56) u84 84) u120 120),Z781,Z781⟩,⟨(R Z1791 u43 43),(R Z6842 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2665 u123 123),Z7801,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3818⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4364 u91 91),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u18 Z1083 18),(R (R Z5605 u56 56) u120 120),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1977,(R Z7051 u74 74),Z1977,Z1977⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u1 Z392 1),(R Z4849 u42 42),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R Z6103 u74 74),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z7242,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3415⟩,⟨⟨Z651,(R Z5069 u84 84),Z651,Z651⟩,⟨Z1649,(R Z6736 u74 74),Z1649,Z1649⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7596 u28 28),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3616⟩,⟨⟨(R Z810 u72 72),(R (R Z5265 u56 56) u120 120),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1825,(R Z6886 u74 74),Z1825,Z1825⟩,(R (R Z2717 u84 84) u120 120),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4056,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,(R Z5329 u90 90),Z924,Z924⟩,⟨Z1857,Z6920,Z1857,Z1857⟩,(R u62 Z2781 62)⟩,⟨⟨Z270,(R Z4576 u42 42),Z270,Z270⟩,⟨(R u7 Z1145 7),(R Z5710 u42 42),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R Z7076 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 Z3247 127)⟩,⟨⟨Z505,(R Z4915 u84 84),Z505,Z505⟩,⟨(R Z1497 u125 125),Z6406,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7324,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3471⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z6767,Z1712,Z1712⟩,⟨Z2587,(R Z7691 u28 28),Z2587,Z2587⟩,Z3691⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4168 u84 84),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z976,(R (R (R (R Z5379 u42 42) u56 56) u90 90) u120 120),Z976,Z976⟩,⟨Z1903,Z6941,Z1903,Z1903⟩,(R Z2851 u63 63)⟩,⟨⟨(R u7 Z309 7),(R Z4741 u42 42),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1193,(R Z5777 u42 42),Z1193,Z1193⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z7146 u74 74),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,Z3321⟩,⟨⟨Z557,(R Z4954 u91 91),Z557,Z557⟩,⟨Z1564,(R Z6558 u28 28),Z1564,Z1564⟩,⟨(R u107 Z2428 107),Z7364,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3524⟩,⟨⟨(R u71 Z749 71),(R (R Z5153 u42 42) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1761,Z6813,Z1761,Z1761⟩,⟨Z2643,(R Z7752 u28 28),Z2643,Z2643⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4292 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1056,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1056,Z1056⟩,⟨Z1951,Z7022,Z1951,Z1951⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),Z5986,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z7196,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3372⟩,⟨⟨Z615,(R (R Z5039 u56 56) u120 120),Z615,Z615⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6715,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2461 44),Z7474,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3579⟩,⟨⟨Z787,(R Z5197 u90 90),Z787,Z787⟩,⟨(R u107 Z1799 107),Z6858,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2675,Z7822,Z2675,Z2675⟩,Z3823⟩⟩,⟨⟨⟨Z194,Z4444,Z194,Z194⟩,⟨Z1106,Z5625,Z1106,Z1106⟩,⟨(R u7 Z1987 7),(R Z7056 u74 74),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3071⟩,⟨⟨(R u65 Z424 65),(R Z4864 u42 42),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z6138 u74 74),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2261 44),(R Z7251 u28 28),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3425⟩,⟨⟨Z657,(R (R Z5074 u84 84) u90 90),Z657,Z657⟩,⟨Z1655,(R Z6742 u74 74),Z1655,Z1655⟩,⟨(R u57 Z2521 57),Z7612,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3633⟩,⟨⟨(R u1 Z823 1),(R Z5273 u42 42),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u44 Z1829 44),(R (R Z6891 u28 28) u74 74),(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2735,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z5299,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u44 Z1835 44),(R Z6896 u74 74),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2757⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4500,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1125 u82 82),(R Z5665 u42 42),(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨(R u7 Z1996 7),(R Z7061 u74 74),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R Z436 u74 74),Z4889,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1447,Z6215,Z1447,Z1447⟩,⟨Z2310,Z7294,Z2310,Z2310⟩,Z3443⟩,⟨⟨(R Z678 u30 30),(R (R Z5086 u84 84) u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1666 1),Z6751,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z7638,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4084 u42 42),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z942,(R Z5341 u90 90),Z942,Z942⟩,⟨(R Z1869 u108 108),Z6925,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u126 Z2806 126)⟩,⟨⟨Z292,(R (R Z4640 u56 56) u120 120),Z292,Z292⟩,⟨(R u71 Z1161 71),Z5739,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2035,(R Z7099 u74 74),Z2035,Z2035⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R Z519 u43 43),Z4926,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 Z1536 126),Z6470,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2356 62),Z7334,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3495⟩,⟨⟨(R u7 Z722 7),(R Z5131 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1741,Z6774,Z1741,Z1741⟩,⟨(R Z2612 u82 82),Z7707,(R Z2612 u82 82),(R Z2612 u82 82)⟩,Z3729⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z986 18),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1921,Z6973,Z1921,Z1921⟩,(R u127 Z2868 127)⟩,⟨⟨(R u7 Z317 7),(R Z4754 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1205 u56 56),(R (R Z5820 u56 56) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2100 57),(R Z7161 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3327⟩,⟨⟨Z578,(R Z4981 u42 42),Z578,Z578⟩,⟨(R Z1579 u63 63),Z6579,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2435 127),Z7386,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3548⟩,⟨⟨Z770,(R Z5168 u84 84),Z770,Z770⟩,⟨Z1768,Z6828,Z1768,Z1768⟩,⟨Z2652,(R Z7768 u28 28),Z2652,Z2652⟩,Z3784⟩⟩,⟨⟨⟨Z158,(R Z4328 u91 91),Z158,Z158⟩,⟨Z1072,(R (R (R Z5548 u42 42) u56 56) u120 120),Z1072,Z1072⟩,⟨Z1963,(R Z7040 u74 74),Z1963,Z1963⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R u7 Z340 7),(R Z4809 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R Z6030 u74 74),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2226 107),Z7227,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3384⟩,⟨⟨Z628,(R Z5059 u84 84),Z628,Z628⟩,⟨Z1635,Z6725,Z1635,Z1635⟩,⟨(R Z2478 u64 64),Z7582,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3608⟩,⟨⟨Z797,(R Z5216 u91 91),Z797,Z797⟩,⟨Z1818,Z6869,Z1818,Z1818⟩,Z2694,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3934 u42 42),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u18 Z877 18),(R (R Z5313 u90 90) u91 91),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z1845,Z6901,Z1845,Z1845⟩,(R Z2767 u125 125)⟩,⟨⟨Z247,Z4540,Z247,Z247⟩,⟨Z1129,Z5682,Z1129,Z1129⟩,⟨(R u71 Z2012 71),(R Z7069 u74 74),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3200 126)⟩,⟨⟨Z452,(R (R Z4906 u84 84) u91 91),Z452,Z452⟩,⟨(R Z1472 u30 30),Z6245,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2319,Z7299,Z2319,Z2319⟩,Z3449⟩,⟨⟨(R (R Z701 u74 74) u110 110),(R (R Z5097 u84 84) u91 91),(R (R Z701 u74 74) u110 110),(R (R Z701 u74 74) u110 110)⟩,⟨(R u65 Z1689 65),Z6756,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z7654,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4128 u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R (R Z5363 u42 42) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,Z6933,Z1879,Z1879⟩,(R u126 Z2818 126)⟩,⟨⟨(R Z296 u72 72),(R (R Z4699 u56 56) u120 120),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u71 Z1169 71),(R (R (R Z5765 u42 42) u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2054 u56 56),(R Z7112 u74 74),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z546,(R Z4941 u90 90),Z546,Z546⟩,⟨(R Z1547 u90 90),Z6510,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u62 Z2368 62),Z7345,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3503⟩,⟨⟨(R u71 Z736 71),(R Z5140 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1752,(R Z6783 u28 28),Z1752,Z1752⟩,⟨Z2623,Z7722,Z2623,Z2623⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4215 u42 42),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,(R Z5446 u91 91),Z1044,Z1044⟩,⟨Z1927,(R Z6992 u28 28),Z1927,Z1927⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z327 71),(R Z4764 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1210,(R (R Z5857 u56 56) u120 120),Z1210,Z1210⟩,⟨(R u121 Z2115 121),Z7175,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3341⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R (R Z4988 u56 56) u120 120),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨(R u127 Z1588 127),Z6666,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u107 Z2440 107),Z7417,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3566⟩,⟨⟨Z777,(R Z5179 u84 84),Z777,Z777⟩,⟨Z1788,Z6833,Z1788,Z1788⟩,⟨(R Z2661 u123 123),Z7784,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3801⟩⟩,⟨⟨⟨Z165,(R Z4348 u91 91),Z165,Z165⟩,⟨(R u18 Z1077 18),(R (R Z5581 u56 56) u120 120),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R Z1972 u110 110),(R Z7045 u74 74),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z344 7),(R (R Z4823 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1352,(R Z6063 u28 28),Z1352,Z1352⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z7233,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3390⟩,⟨⟨Z646,(R Z5065 u84 84),Z646,Z646⟩,⟨Z1643,(R Z6732 u74 74),Z1643,Z1643⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7591 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3613⟩,⟨⟨(R Z806 u72 72),Z5260,(R Z806 u72 72),(R Z806 u72 72)⟩,⟨Z1822,Z6877,Z1822,Z1822⟩,(R (R Z2714 u84 84) u120 120),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3996,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u18 Z885 18),(R (R Z5321 u90 90) u91 91),(R u18 Z885 18),(R u18 Z885 18)⟩,⟨Z1851,Z6911,Z1851,Z1851⟩,Z2772⟩,⟨⟨Z267,(R Z4563 u42 42),Z267,Z267⟩,⟨(R u7 Z1139 7),(R (R Z5702 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),(R Z7073 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3206 126)⟩,⟨⟨(R Z466 u42 42),(R (R Z4911 u42 42) u84 84),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1487,Z6330,Z1487,Z1487⟩,⟨Z2336,Z7320,Z2336,Z2336⟩,Z3458⟩,⟨⟨Z705,(R Z5108 u84 84),Z705,Z705⟩,⟨(R u65 Z1701 65),Z6763,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z7675,Z2560,Z2560⟩,Z3677⟩⟩,⟨⟨⟨Z35,(R Z4148 u84 84),Z35,Z35⟩,⟨(R u18 Z971 18),(R (R Z5374 u42 42) u90 90),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1897,Z6938,Z1897,Z1897⟩,(R Z2848 u56 56)⟩,⟨⟨(R u7 Z304 7),(R Z4733 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5771 u42 42) u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2061,(R (R Z7128 u28 28) u74 74),Z2061,Z2061⟩,Z3317⟩,⟨⟨Z551,(R Z4946 u90 90),Z551,Z551⟩,⟨Z1556,(R Z6545 u28 28),Z1556,Z1556⟩,⟨(R Z2425 u63 63),(R Z7355 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3519⟩,⟨⟨(R u71 Z745 71),(R (R Z5149 u42 42) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,Z6810,Z1758,Z1758⟩,⟨Z2637,(R Z7739 u28 28),Z2637,Z2637⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4272 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,(R (R Z5468 u42 42) u91 91),Z1051,Z1051⟩,⟨Z1937,Z7003,Z1937,Z1937⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z331 71),(R (R Z4781 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),Z5947,(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7182,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3355⟩,⟨⟨Z599,(R Z5015 u42 42),Z599,Z599⟩,⟨(R Z1600 u91 91),Z6710,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z7451 u28 28),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3572⟩,⟨⟨Z782,(R (R (R Z5187 u56 56) u84 84) u120 120),Z782,Z782⟩,⟨(R u107 Z1793 107),Z6850,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2666,Z7806,Z2666,Z2666⟩,Z3820⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4412 u56 56) u120 120),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1086,(R Z5609 u42 42),Z1086,Z1086⟩,⟨(R u7 Z1981 7),(R Z7052 u74 74),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u1 Z396 1),Z4854,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1364 u28 28),(R Z6106 u74 74),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 Z2241 107) u123 123),Z7243,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3417⟩,⟨⟨Z652,(R (R (R Z5070 u56 56) u84 84) u120 120),Z652,Z652⟩,⟨Z1650,(R Z6737 u74 74),Z1650,Z1650⟩,⟨Z2507,Z7599,Z2507,Z2507⟩,Z3618⟩,⟨⟨Z811,(R Z5269 u42 42),Z811,Z811⟩,⟨(R u44 Z1826 44),(R Z6888 u74 74),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R (R Z2718 u84 84) u120 120),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4060 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R (R Z5330 u42 42) u90 90),Z926,Z926⟩,⟨Z1860,Z6921,Z1860,Z1860⟩,(R u62 Z2789 62)⟩,⟨⟨Z271,(R (R (R Z4578 u42 42) u56 56) u120 120),Z271,Z271⟩,⟨(R u7 Z1146 7),(R Z5711 u42 42),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2024,(R Z7077 u74 74),Z2024,Z2024⟩,(R u127 Z3257 127)⟩,⟨⟨Z514,(R Z4916 u84 84),Z514,Z514⟩,⟨(R Z1498 u125 125),(R Z6410 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7326,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3472⟩,⟨⟨(R u7 Z714 7),(R (R Z5117 u42 42) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1718,Z6768,Z1718,Z1718⟩,⟨Z2607,(R Z7695 u28 28),Z2607,Z2607⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4172 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z977,(R (R Z5380 u42 42) u90 90),Z977,Z977⟩,⟨Z1905,Z6959,Z1905,Z1905⟩,(R u127 Z2862 127)⟩,⟨⟨(R u7 Z312 7),Z4745,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1194,(R Z5779 u42 42),Z1194,Z1194⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z7147 u74 74),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,Z3322⟩,⟨⟨(R u44 Z559 44),(R Z4955 u91 91),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1565,(R Z6562 u28 28),Z1565,Z1565⟩,⟨(R u127 Z2430 127),Z7371,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3525⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z5154 u42 42) u56 56) u84 84) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1763,Z6816,Z1763,Z1763⟩,⟨Z2645,(R Z7754 u28 28),Z2645,Z2645⟩,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4301 u56 56) u90 90) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1058,(R (R (R Z5496 u56 56) u91 91) u120 120),Z1058,Z1058⟩,⟨Z1953,Z7024,Z1953,Z1953⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z336 7),(R Z4800 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),(R Z5990 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2183 u108 108) u110 110),Z7216,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3373⟩,⟨⟨Z620,Z5042,Z620,Z620⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6716,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2463,(R Z7568 u28 28),Z2463,Z2463⟩,Z3589⟩,⟨⟨Z788,(R (R Z5198 u42 42) u90 90),Z788,Z788⟩,⟨(R u107 Z1802 107),Z6861,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2680,Z7825,Z2680,Z2680⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4452,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1116,Z5626,Z1116,Z1116⟩,⟨(R u7 Z1990 7),(R Z7057 u74 74),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4865 u42 42) u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6146 u74 74),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2262 44),(R Z7252 u28 28),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3427⟩,⟨⟨Z663,(R (R Z5077 u84 84) u90 90),Z663,Z663⟩,⟨Z1656,(R Z6743 u74 74),Z1656,Z1656⟩,⟨(R u57 Z2524 57),Z7618,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3635⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5274 u42 42) u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,(R Z6892 u74 74),Z1830,Z1830⟩,Z2740,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z859 u82 82),(R (R Z5300 u56 56) u120 120),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u44 Z1836 44),(R Z6898 u74 74),(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2758⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4504 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,(R Z5668 u42 42),Z1126,Z1126⟩,⟨(R u7 Z1997 7),(R Z7062 u74 74),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z441,(R (R Z4891 u56 56) u120 120),Z441,Z441⟩,⟨Z1461,Z6226,Z1461,Z1461⟩,⟨Z2313,Z7295,Z2313,Z2313⟩,Z3445⟩,⟨⟨Z680,(R (R Z5089 u84 84) u91 91),Z680,Z680⟩,⟨(R u1 Z1668 1),Z6752,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2542 121),(R Z7643 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4108,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,(R (R Z5342 u42 42) u90 90),Z943,Z943⟩,⟨(R Z1870 u108 108),Z6926,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u126 Z2807 126)⟩,⟨⟨Z293,Z4644,Z293,Z293⟩,⟨(R u71 Z1163 71),(R (R Z5740 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2041,(R Z7100 u74 74),Z2041,Z2041⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R u107 Z523 107),(R Z4927 u42 42),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u126 Z1541 126),Z6486,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2358 62),Z7337,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3498⟩,⟨⟨(R u7 Z723 7),(R Z5133 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,Z6778,Z1744,Z1744⟩,⟨Z2613,Z7712,Z2613,Z2613⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4184 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,(R Z5406 u90 90),Z989,Z989⟩,⟨Z1923,Z6976,Z1923,Z1923⟩,(R u127 Z2869 127)⟩,⟨⟨(R u71 Z324 71),(R Z4755 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1206 u56 56),(R (R Z5825 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2102 57),(R Z7162 u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3328⟩,⟨⟨Z580,Z4983,Z580,Z580⟩,⟨Z1581,Z6583,Z1581,Z1581⟩,⟨(R u127 Z2437 127),Z7387,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3550⟩,⟨⟨Z771,(R (R (R Z5169 u56 56) u84 84) u120 120),Z771,Z771⟩,⟨Z1771,(R Z6829 u28 28),Z1771,Z1771⟩,⟨Z2655,Z7770,Z2655,Z2655⟩,Z3789⟩⟩,⟨⟨⟨Z162,(R (R Z4332 u42 42) u91 91),Z162,Z162⟩,⟨Z1073,Z5562,Z1073,Z1073⟩,⟨Z1966,(R Z7041 u74 74),Z1966,Z1966⟩,Z2965⟩,⟨⟨(R u7 Z341 7),Z4815,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z6031 u74 74),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u107 Z2228 107),(R Z7228 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3385⟩,⟨⟨Z631,(R Z5060 u84 84),Z631,Z631⟩,⟨Z1637,Z6726,Z1637,Z1637⟩,⟨Z2489,Z7583,Z2489,Z2489⟩,Z3609⟩,⟨⟨Z800,(R Z5248 u42 42),Z800,Z800⟩,⟨Z1819,Z6871,Z1819,Z1819⟩,Z2695,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3976,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u18 Z879 18),(R (R Z5314 u90 90) u91 91),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z1847,Z6904,Z1847,Z1847⟩,(R Z2769 u125 125)⟩,⟨⟨Z261,(R (R Z4544 u56 56) u120 120),Z261,Z261⟩,⟨(R u7 Z1132 7),Z5689,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),(R Z7070 u74 74),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3201 126)⟩,⟨⟨Z457,(R Z4907 u84 84),Z457,Z457⟩,⟨Z1474,(R Z6254 u28 28),Z1474,Z1474⟩,⟨Z2320,Z7300,Z2320,Z2320⟩,Z3451⟩,⟨⟨(R Z702 u110 110),(R (R Z5098 u84 84) u91 91),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1692 65),Z6758,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z7661,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4132 u84 84) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5365 u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1885,Z6934,Z1885,Z1885⟩,(R Z2821 u120 120)⟩,⟨⟨(R Z297 u72 72),(R (R Z4700 u56 56) u120 120),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u71 Z1171 71),(R Z5768 u42 42),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2055 u56 56),(R Z7117 u74 74),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 Z3302 126)⟩,⟨⟨Z547,(R (R Z4942 u42 42) u90 90),Z547,Z547⟩,⟨Z1553,Z6526,Z1553,Z1553⟩,⟨Z2401,Z7347,Z2401,Z2401⟩,Z3505⟩,⟨⟨(R u71 Z739 71),(R Z5141 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1754,Z6787,Z1754,Z1754⟩,⟨Z2626,Z7726,Z2626,Z2626⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4244 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,(R (R (R Z5451 u56 56) u91 91) u120 120),Z1046,Z1046⟩,⟨Z1928,(R Z6993 u28 28),Z1928,Z1928⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z328 71),(R Z4768 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5860 u56 56) u120 120),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u121 Z2117 121),Z7176,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3351⟩,⟨⟨(R (R Z595 u74 74) u108 108),(R (R Z4999 u56 56) u120 120),(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨(R u127 Z1589 127),Z6678,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2441 127),Z7428,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3568⟩,⟨⟨Z779,(R (R (R Z5180 u56 56) u84 84) u120 120),Z779,Z779⟩,⟨(R Z1789 u43 43),Z6837,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2663 u123 123),Z7786,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3803⟩⟩,⟨⟨⟨Z166,(R Z4356 u91 91),Z166,Z166⟩,⟨Z1079,(R (R Z5595 u56 56) u120 120),Z1079,Z1079⟩,⟨(R Z1975 u110 110),(R Z7047 u74 74),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z387,(R Z4839 u42 42),Z387,Z387⟩,⟨Z1358,Z6094,Z1358,Z1358⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z7237,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3412⟩,⟨⟨Z647,(R Z5067 u84 84),Z647,Z647⟩,⟨Z1644,(R Z6733 u74 74),Z1644,Z1644⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7592 u28 28),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3614⟩,⟨⟨(R Z808 u72 72),Z5262,(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R u44 Z1823 44),(R Z6884 u74 74),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R (R Z2715 u84 84) u120 120),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4012 u42 42),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u18 Z887 18),(R (R Z5322 u90 90) u91 91),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1854,Z6917,Z1854,Z1854⟩,(R u62 Z2777 62)⟩,⟨⟨Z268,(R Z4564 u42 42),Z268,Z268⟩,⟨(R u7 Z1141 7),(R (R Z5705 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),(R Z7074 u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3208 126)⟩,⟨⟨Z493,(R Z4913 u84 84),Z493,Z493⟩,⟨(R Z1495 u125 125),Z6338,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2339,Z7321,Z2339,Z2339⟩,Z3469⟩,⟨⟨(R u7 Z707 7),(R Z5109 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),Z6764,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u18 Z2576 18),Z7676,(R u18 Z2576 18),(R u18 Z2576 18)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4152 u42 42) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 Z973 18),(R (R Z5375 u42 42) u90 90),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1899,Z6939,Z1899,Z1899⟩,(R (R Z2849 u56 56) u63 63)⟩,⟨⟨(R u7 Z305 7),(R Z4736 u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1177,(R Z5772 u42 42),Z1177,Z1177⟩,⟨Z2067,(R (R Z7131 u28 28) u74 74),Z2067,Z2067⟩,Z3318⟩,⟨⟨(R u44 Z553 44),(R Z4947 u90 90),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1558,(R Z6550 u28 28),Z1558,Z1558⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z7356 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3521⟩,⟨⟨(R u71 Z746 71),(R (R Z5150 u42 42) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1759,Z6811,Z1759,Z1759⟩,⟨Z2640,(R Z7742 u28 28),Z2640,Z2640⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4276 u42 42) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1053,(R (R (R (R Z5470 u42 42) u56 56) u91 91) u120 120),Z1053,Z1053⟩,⟨Z1945,Z7010,Z1945,Z1945⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z332 71),(R (R Z4789 u42 42) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5970,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7187,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3357⟩,⟨⟨Z602,(R Z5017 u42 42),Z602,Z602⟩,⟨Z1606,(R Z6713 u74 74),Z1606,Z1606⟩,⟨Z2454,Z7455,Z2454,Z2454⟩,Z3574⟩,⟨⟨Z783,(R (R (R Z5190 u56 56) u84 84) u120 120),Z783,Z783⟩,⟨(R u107 Z1796 107),Z6856,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2668,Z7810,Z2668,Z2668⟩,Z3821⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4432 u42 42),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u18 Z1088 18),(R Z5613 u42 42),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R u7 Z1984 7),(R Z7053 u74 74),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u1 Z398 1),(R Z4861 u42 42),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),(R Z6126 u74 74),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2259 44),Z7246,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3422⟩,⟨⟨Z653,(R Z5071 u84 84),Z653,Z653⟩,⟨Z1651,(R Z6739 u74 74),Z1651,Z1651⟩,⟨(R u57 Z2512 57),Z7605,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3619⟩,⟨⟨(R u18 (R u1 Z814 1) 18),(R Z5270 u42 42),(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨(R u44 Z1827 44),(R Z6889 u74 74),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2719,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4064 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,(R Z5336 u90 90),Z935,Z935⟩,⟨Z1863,(R Z6922 u28 28),Z1863,Z1863⟩,(R u62 Z2790 62)⟩,⟨⟨Z272,(R (R (R Z4580 u42 42) u56 56) u120 120),Z272,Z272⟩,⟨(R u7 Z1148 7),(R Z5713 u42 42),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,(R Z7095 u74 74),Z2030,Z2030⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R Z515 u43 43),(R Z4917 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1499 u125 125),(R Z6411 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7331,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3488⟩,⟨⟨(R u7 Z716 7),(R Z5120 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1734 u42 42),(R Z6769 u28 28),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2608 u82 82),Z7699,(R Z2608 u82 82),(R Z2608 u82 82)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4176 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R Z5390 u90 90),Z980,Z980⟩,⟨Z1911,Z6965,Z1911,Z1911⟩,Z2863⟩,⟨⟨(R u7 Z314 7),Z4746,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1196,(R (R (R Z5780 u42 42) u56 56) u120 120),Z1196,Z1196⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z7152 u74 74),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,Z3323⟩,⟨⟨(R u44 Z561 44),(R Z4960 u91 91),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1574,(R Z6563 u28 28),Z1574,Z1574⟩,⟨(R u107 Z2432 107),Z7377,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3545⟩,⟨⟨Z754,(R (R Z5155 u42 42) u84 84),Z754,Z754⟩,⟨Z1764,Z6818,Z1764,Z1764⟩,⟨Z2646,(R Z7756 u28 28),Z2646,Z2646⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4308 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1060,(R (R Z5529 u56 56) u120 120),Z1060,Z1060⟩,⟨Z1957,Z7026,Z1957,Z1957⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z337 7),(R Z4802 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),(R Z5991 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),Z7221,(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,Z3375⟩,⟨⟨Z621,(R (R Z5044 u56 56) u120 120),Z621,Z621⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6718,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2465 44),Z7572,(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3591⟩,⟨⟨Z790,(R (R (R Z5205 u56 56) u90 90) u120 120),Z790,Z790⟩,⟨(R u107 Z1805 107),Z6863,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2681,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4460 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,(R (R Z5635 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u7 Z1992 7),(R (R Z7058 u28 28) u74 74),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3118 u108 108) u123 123)⟩,⟨⟨(R u65 Z428 65),(R Z4866 u42 42),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z6162 u74 74),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u44 (R (R Z2264 u42 42) u43 43) 44),Z7259,(R u44 (R (R Z2264 u42 42) u43 43) 44),(R u44 (R (R Z2264 u42 42) u43 43) 44)⟩,Z3428⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5078 u42 42) u84 84) u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1658,(R Z6747 u74 74),Z1658,Z1658⟩,⟨(R u57 Z2525 57),Z7620,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3642⟩,⟨⟨(R u65 Z851 65),(R Z5275 u42 42),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,(R Z6893 u74 74),Z1831,Z1831⟩,Z2741,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29020 ok29020)
