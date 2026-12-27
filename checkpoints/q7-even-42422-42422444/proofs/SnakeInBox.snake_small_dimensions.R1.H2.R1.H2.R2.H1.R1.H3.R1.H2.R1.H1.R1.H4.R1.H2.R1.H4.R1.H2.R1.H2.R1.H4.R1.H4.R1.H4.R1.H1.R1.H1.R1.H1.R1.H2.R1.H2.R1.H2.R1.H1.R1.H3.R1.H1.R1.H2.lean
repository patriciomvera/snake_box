import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s28188 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064886702108) (lf 90117) (lf 90117)) (node (lf 129204361732267) (lf 1035922479140667432) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206509478091) (lf 1103496267042521096) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 1071971072872398928) (lf 1957999) (lf 1957999))) (node (node (lf 42333143932933) (lf 123151745187851) (lf 42333143932933) (lf 42333143932933)) (node (lf 105564995961004) (lf 8486322023603420708908) (lf 105564995961004) (lf 105564995961004)) (node (lf 101553310987325458780586000) (lf 7305631303900850290696) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1941725)) (node (node (lf 10805780629) (lf 981901273039798283) (lf 10805780629) (lf 10805780629)) (node (lf 11732417495893667069982) (lf 9150422830154240180278) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245066907) (lf 7453277316283856453644) (lf 122610245066907) (lf 122610245066907)) (lf 3326247)) (node (node (lf 123156108132504) (lf 9150449835259330035736) (lf 123156108132504) (lf 123156108132504)) (node (lf 125908377215173) (lf 8486529200181396406336) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772442819) (lf 7453232291282698944544) (lf 15772442819) (lf 15772442819)) (lf 3342673))) (node (node (node (lf 1597587) (lf 100059182333963) (lf 1597587) (lf 1597587)) (node (lf 1351106279510458404) (lf 1026920777309929512) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 42336231399437) (lf 134701181468708) (lf 42336231399437) (lf 42336231399437)) (lf 958563)) (node (node (lf 81605370723245044590002182) (lf 981884780365135883) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169332575739940) (lf 981884780365135924) (lf 169332575739940) (lf 169332575739940)) (node (lf 14295916739) (lf 7674638242969750470664) (lf 14295916739) (lf 14295916739)) (lf 17249018049)) (node (node (lf 50031738740763) (lf 1035951068926492768) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292319) (lf 8486484158687564480566) (lf 12819292319) (lf 12819292319)) (node (lf 12913153249393756454942) (lf 855771900063236128) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391797)) (node (node (lf 12013887651) (lf 3489988636) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 9150611991234194735176) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449927719) (lf 7305658340891777351716) (lf 7449927719) (lf 7449927719)) (lf 3162463))) (node (node (node (lf 13221601413) (lf 136347495235591) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 918844280247222312) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 792723702625468452) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1859795)) (node (node (lf 5436088337) (lf 981886982677020730) (lf 5436088337) (lf 5436088337)) (node (lf 105565532897432) (lf 1008911876090232884) (lf 105565532897432) (lf 105565532897432)) (node (lf 1098995421161226388) (lf 738671712144752652) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293449)) (node (node (lf 1302559) (lf 1035911484024258584) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545776) (lf 8043681238323460374586) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843297) (lf 104465953882174) (lf 1843297) (lf 1843297)) (lf 3277119)) (node (node (lf 1368103) (lf 126450682724380) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 8634103163766457532500) (lf 5436416071) (lf 5436416071)) (node (lf 8121016361) (lf 882806693175001126) (lf 8121016361) (lf 8121016361)) (lf 3408241))) (node (node (node (lf 110511187370117) (lf 1053936877918584843) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819226795) (lf 1026943867054456872) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 130854232744046) (lf 7449862223) (lf 7449862223)) (lf 1693419988264583256)) (node (node (lf 116558434312338) (lf 1035933476740448320) (lf 116558434312338) (lf 116558434312338)) (node (lf 105015911211163) (lf 1026937269984591924) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769369) (lf 828747003226963980) (lf 66526963769369) (lf 66526963769369)) (lf 3326235)) (node (node (lf 14966841503) (lf 981868287690702872) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 9150611983537613340730) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714698912) (lf 7453232287984164061210) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3293511)) (node (node (lf 3288670247) (lf 1026930672914726940) (lf 3288670247) (lf 3288670247)) (node (lf 110514274869385) (lf 8634112177562782056544) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407546245291) (lf 101166478983210) (lf 131407546245291) (lf 131407546245291)) (lf 3441021)))) (node (node (node (node (lf 286731) (lf 116557561364508) (lf 286731) (lf 286731)) (node (lf 129205167055019) (lf 109955995041832) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410416439491) (lf 747674511809495052) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040943847) (lf 8781560015069509140550) (lf 16040943847) (lf 16040943847))) (node (node (lf 112711552835717) (lf 128649974415371) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 9150449846254446313516) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556937) (lf 6272631650169745866760) (lf 123709085556937) (lf 123709085556937)) (lf 17248936127)) (node (node (lf 12416458905) (lf 1053958868151468043) (lf 12416458905) (lf 12416458905)) (node (lf 106115691405471) (lf 7822320307239519846454) (lf 106115691405471) (lf 106115691405471)) (node (lf 999920078253867162) (lf 909828289194442764) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260715)) (node (node (lf 1335331) (lf 9150485864056349065240) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 9150503904843137646664) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 909828290536620064) (lf 6778560549) (lf 6778560549)) (lf 3490133))) (node (node (node (lf 872488965) (lf 112155286634507) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 900822184887795752) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495239061920104460) (lf 96766956363824) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 974947)) (node (node (lf 1433759) (lf 1035927976698888203) (lf 1433759) (lf 1433759)) (node (lf 12416639155) (lf 1116992771199516724) (lf 12416639155) (lf 12416639155)) (node (lf 1728659) (lf 936849886690279432) (lf 1728659) (lf 1728659)) (lf 3195139)) (node (node (lf 120409073868947) (lf 1035953265466703883) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028272) (lf 9150593966940080570422) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321435) (lf 87970863054880) (lf 15101321435) (lf 15101321435)) (lf 3522869)) (node (node (lf 55528357437477) (lf 123151745089564) (lf 55528357437477) (lf 55528357437477)) (node (lf 127007486189767) (lf 9150566957436944203852) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143297191) (lf 7674611236765148987428) (lf 131407143297191) (lf 131407143297191)) (lf 3408225))) (node (node (node (lf 73735) (lf 819749693805658123) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 1026930672914726952) (lf 7449485359) (lf 7449485359)) (node (lf 8707854107422429315212) (lf 134702523793446) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007157)) (node (node (lf 10403094675) (lf 1053944574500093963) (lf 10403094675) (lf 10403094675)) (node (lf 1116998273120780440) (lf 954873077803057204) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1827027) (lf 101165003014156) (lf 1827027) (lf 1827027)) (lf 3244301)) (node (node (lf 4228112411) (lf 864774695634141208) (lf 4228112411) (lf 4228112411)) (node (lf 9445602263833815416992) (lf 9150503897146556252218) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 53332287299617) (lf 104463537471550) (lf 53332287299617) (lf 53332287299617)) (lf 3440961)) (node (node (lf 88859811120685952419553286) (lf 1035927976698888220) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4899528713) (lf 9150639019429028773972) (lf 4899528713) (lf 4899528713)) (node (lf 8120999977) (lf 101166210547750) (lf 8120999977) (lf 8120999977)) (lf 3252619))) (node (node (node (lf 13423018121) (lf 100059182432267) (lf 13423018121) (lf 13423018121)) (node (lf 16040583343) (lf 1053967664244621352) (lf 16040583343) (lf 16040583343)) (node (lf 16040730831) (lf 1103512764549021776) (lf 16040730831) (lf 16040730831)) (lf 140754200461496)) (node (node (lf 12282175635) (lf 918844284475113544) (lf 12282175635) (lf 12282175635)) (node (lf 855787295844155546) (lf 1026940568519524404) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12691900407449987383320) (lf 828750301761896460) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3473693)) (node (node (lf 35736342732825) (lf 1116976278525083672) (lf 35736342732825) (lf 35736342732825)) (node (lf 46734412161093) (lf 8265042170506912530496) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214430625952) (lf 828755800259641370) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3244363)) (node (node (lf 2751766537) (lf 1117012562409111580) (lf 2751766537) (lf 2751766537)) (node (lf 936859236700815496) (lf 9150621013826612281444) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407411765419) (lf 891813893100847152) (lf 131407411765419) (lf 131407411765419)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 126450682527755) (lf 1138821) (lf 1138821)) (node (lf 8633913991695816810634) (lf 123151745187880) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8043708269824413548682) (lf 792710508485935116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040911023)) (node (node (lf 112161729912970) (lf 136348770959412) (lf 112161729912970) (lf 112161729912970)) (node (lf 12550856883) (lf 9150566939844758159404) (lf 12550856883) (lf 12550856883)) (node (lf 123159329751240) (lf 6494001586253917896712) (lf 123159329751240) (lf 123159329751240)) (lf 17181819070)) (node (node (lf 101715094446217) (lf 1026940568519524363) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575599) (lf 8633977046484216512566) (lf 12953575599) (lf 12953575599)) (node (lf 15101305051) (lf 747682210471264282) (lf 15101305051) (lf 15101305051)) (lf 3440941)) (node (node (lf 2886000675) (lf 9150539907251877609496) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 9150539933640156676168) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497435301) (lf 1071957877122252832) (lf 130307497435301) (lf 130307497435301)) (lf 3277145))) (node (node (node (lf 4630618117) (lf 119856096297000) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 1026922976333217832) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 765696606900404250) (lf 114912724082829) (lf 114912724082829)) (lf 1007667)) (node (node (lf 1140957193) (lf 864793387331960843) (lf 1140957193) (lf 1140957193)) (node (lf 12819292339) (lf 981886979388424244) (lf 12819292339) (lf 12819292339)) (node (lf 12544308436063486623812) (lf 7674728314962298044424) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3416479)) (node (node (lf 981886983751221386) (lf 1053968763756265483) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115691421857) (lf 9150620988537844842550) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101321423) (lf 101166211039270) (lf 15101321423) (lf 15101321423)) (lf 3522871)) (node (node (lf 125905692565667) (lf 1116987273641295900) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503843527) (lf 9150611993433217990732) (lf 15503843527) (lf 15503843527)) (node (lf 130857387475110) (lf 1071957877390688292) (lf 130857387475110) (lf 130857387475110)) (lf 3424613))) (node (node (node (lf 22541129293829) (lf 864785695783780396) (lf 22541129293829) (lf 22541129293829)) (node (lf 4228243495) (lf 1008922871206674472) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 101166881923120) (lf 5436465223) (lf 5436465223)) (lf 958517)) (node (node (lf 1466515) (lf 918839886428602432) (lf 1466515) (lf 1466515)) (node (lf 11585104751532957909034) (lf 1035937872303685684) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332287332425) (lf 909808497985142796) (lf 53332287332425) (lf 53332287332425)) (lf 3244303)) (node (node (lf 1319071) (lf 1008889885857480728) (lf 1319071) (lf 1319071)) (node (lf 5033746499) (lf 8486457139288823463994) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401054597152) (lf 720660608680460314) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3547567)) (node (node (lf 126455515504802) (lf 1008908577555300380) (lf 126455515504802) (lf 126455515504802)) (node (lf 5973286981) (lf 8486529214475047567450) (lf 5973286981) (lf 5973286981)) (node (lf 8120770601) (lf 7674737338654227218470) (lf 8120770601) (lf 8120770601)) (lf 3449251))) (node (node (node (lf 352267) (lf 105557411659787) (lf 352267) (lf 352267)) (node (lf 35737416605737) (lf 1117021358502264872) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966972615) (lf 6493884492663606050824) (lf 14966972615) (lf 14966972615)) (lf 25502367860)) (node (node (lf 12282224787) (lf 1117002668079775816) (lf 12282224787) (lf 12282224787)) (node (lf 12685107373) (lf 1035951066443415604) (lf 12685107373) (lf 12685107373)) (node (lf 12765696389844703002650) (lf 6494001588452941152268) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3244321)) (node (node (lf 53330676293657) (lf 9150404799263056248856) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926681079912863791333380) (lf 8265096213702441074752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 909828290133966874) (lf 7181492323) (lf 7181492323)) (lf 3391821)) (node (node (lf 58827831877675) (lf 1035953265466703900) (lf 58827831877675) (lf 58827831877675)) (node (lf 114362699776136) (lf 1103458883646619656) (lf 114362699776136) (lf 114362699776136)) (node (lf 1062978719843958954) (lf 891817192172601406) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 1008889888743620632)))) (node (node (node (node (lf 1204363) (lf 94560953106443) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 136347495333928) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478159274122) (lf 936825696159399948) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7449747505)) (node (node (lf 385031) (lf 864791193341919286) (lf 385031) (lf 385031)) (node (lf 12550824083) (lf 9150620983040286703660) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 6494019600652427411464) (lf 6107586627) (lf 6107586627)) (lf 2105593)) (node (node (lf 32437673631771) (lf 1117012563684425818) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325111) (lf 8265096208204882935862) (lf 12819325111) (lf 12819325111)) (node (lf 15101305037) (lf 891797398547382298) (lf 15101305037) (lf 15101305037)) (lf 3178801)) (node (node (lf 15235063971) (lf 9150593950447406153752) (lf 15235063971) (lf 15235063971)) (node (lf 12027628456416746422278) (lf 9150566955237920948296) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9003074083391570215076) (lf 936836689329520672) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440987))) (node (node (node (lf 11074084997) (lf 125353654517800) (lf 11074084997) (lf 11074084997)) (node (lf 8707655931444491223180) (lf 1008911876090232872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301325) (lf 134702523744288) (lf 121510062301325) (lf 121510062301325)) (lf 111830139851395718072385586)) (node (node (lf 2214731785) (lf 918836587893719098) (lf 2214731785) (lf 2214731785)) (node (lf 106115288719513) (lf 1116994970222805044) (lf 106115288719513) (lf 106115288719513)) (node (lf 117112149942421) (lf 8781541966586139164680) (lf 117112149942421) (lf 117112149942421)) (lf 3178761)) (node (node (lf 156132798865434) (lf 1117021359777448042) (lf 156132798865434) (lf 156132798865434)) (node (lf 106115557171377) (lf 8412580091001303466042) (lf 106115557171377) (lf 106115557171377)) (node (lf 1827035) (lf 101166479474730) (lf 1827035) (lf 1827035)) (lf 3473723)) (node (node (lf 1026915284114751620) (lf 109955995041820) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 9150566961834990714964) (lf 48933166964805) (lf 48933166964805)) (node (lf 6913040425) (lf 828759099599880230) (lf 6913040425) (lf 6913040425)) (lf 3457387))) (node (node (node (lf 79791760533807327459983364) (lf 1008900880973791243) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702695) (lf 1026940568519524392) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 1103496269726875696) (lf 6375989323) (lf 6375989323)) (lf 8121147495)) (node (node (lf 117108257235091) (lf 1008911878976176192) (lf 117108257235091) (lf 117108257235091)) (node (lf 105016045559979) (lf 1035940071326974004) (lf 105016045559979) (lf 105016045559979)) (node (lf 48933972287513) (lf 1071938084570775564) (lf 48933972287513) (lf 48933972287513)) (lf 3424537)) (node (node (lf 12819095707) (lf 9150359763266782461976) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 9150566947541339553850) (lf 15235326147) (lf 15235326147)) (node (lf 123710025113761) (lf 6494001596149522546714) (lf 123710025113761) (lf 123710025113761)) (lf 3162439)) (node (node (lf 26940786663461) (lf 1026926274868150300) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933703852041) (lf 9150639022727563657306) (lf 48933703852041) (lf 48933703852041)) (node (lf 13355992209000575549482) (lf 7231916403891613597738) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3219847))) (node (node (node (lf 1400971) (lf 112159514787892) (lf 1400971) (lf 1400971)) (node (lf 91880723694654925561987088) (lf 1026915279751774252) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750395977) (lf 891794099207192584) (lf 53331750395977) (lf 53331750395977)) (lf 2105533)) (node (node (lf 100066162573458) (lf 1035940073810214988) (lf 100066162573458) (lf 100066162573458)) (node (lf 35738356244535) (lf 1117019159478976564) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610379350219) (lf 7453232280287582666764) (lf 122610379350219) (lf 122610379350219)) (lf 3211559)) (node (node (lf 123705863954585) (lf 8486340027006813945880) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747289283) (lf 9150566950839874437184) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789603) (lf 909811793030365210) (lf 15369789603) (lf 15369789603)) (lf 3178833)) (node (node (lf 90068884478223274941366282) (lf 94561490010152) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 1103478674856214536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726061) (lf 936856486981271620) (lf 15906726061) (lf 15906726061)) (lf 1116976279800709144))))) (node (node (node (node (node (lf 286725) (lf 102258473926667) (lf 286725) (lf 286725)) (node (lf 102815948431523) (lf 1116987273641295912) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 1103512759717183496) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449960551) (lf 7674737355146901635140) (lf 7449960551) (lf 7449960551))) (node (node (lf 42334217805837) (lf 123154631229492) (lf 42334217805837) (lf 42334217805837)) (node (lf 12886352046) (lf 9150404810258172526636) (lf 12886352046) (lf 12886352046)) (node (lf 114912858317001) (lf 7674566185375712411656) (lf 114912858317001) (lf 114912858317001)) (lf 1941693)) (node (node (lf 10268876937) (lf 981901276328181844) (lf 10268876937) (lf 10268876937)) (node (lf 11732412989545260630046) (lf 7379562420672666271798) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245001371) (lf 855785093665898508) (lf 122610245001371) (lf 122610245001371)) (lf 3457321)) (node (node (lf 123158188531870) (lf 7822320290746845429784) (lf 123158188531870) (lf 123158188531870)) (node (lf 117111478853765) (lf 9150611986836148224064) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772442787) (lf 828759099197227040) (lf 15772442787) (lf 15772442787)) (lf 3391829))) (node (node (node (lf 1597603) (lf 102258474024971) (lf 1597603) (lf 1597603)) (node (lf 1351106279510458380) (lf 1035927976698888232) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388872717) (lf 91269398224934) (lf 44535388872717) (lf 44535388872717)) (lf 958547)) (node (node (lf 1302667) (lf 981884783653765174) (lf 1302667) (lf 1302667)) (node (lf 1499191) (lf 1008906378532012084) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 8781442887394336833544) (lf 14295916691) (lf 14295916691)) (lf 17248821441)) (node (node (lf 85232590957989897410068490) (lf 1053965465221333003) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7084410014100092207262) (lf 9150566945342316298294) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12913153249393756454942) (lf 891800697082265632) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3424565)) (node (node (lf 15235113123) (lf 105557411561500) (lf 15235113123) (lf 15235113123)) (node (lf 13490512067) (lf 9150620998433449492552) (lf 13490512067) (lf 13490512067)) (node (lf 6912794663) (lf 7453232293481722200100) (lf 6912794663) (lf 6912794663)) (lf 3277151))) (node (node (node (lf 11074183301) (lf 136348770959400) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 954873077803057192) (lf 3288719403) (lf 3288719403)) (node (lf 8117504253868195217548) (lf 1103490771363348516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1859763)) (node (node (lf 5436219409) (lf 1008908580441292858) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261814) (lf 1026926274868150324) (lf 136352328261814) (lf 136352328261814)) (node (lf 9003002017000365523092) (lf 747678911399510028) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326217)) (node (node (lf 2214846491) (lf 1053925882802176024) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595545760) (lf 8265042167208377647162) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 53332690018385) (lf 111063023648842) (lf 53332690018385) (lf 53332690018385)) (lf 3350935)) (node (node (lf 56628540153895) (lf 136347495333916) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453641) (lf 9150611997831264501844) (lf 44535120453641) (lf 44535120453641)) (node (lf 991333) (lf 891813892429758502) (lf 991333) (lf 991333)) (lf 3457393))) (node (node (node (lf 10201669764) (lf 1116987273641295879) (lf 10201669764) (lf 10201669764)) (node (lf 16040452267) (lf 1035951066443415592) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 1103496271203270726) (lf 14027448523) (lf 14027448523)) (lf 17181909236)) (node (node (lf 954846693886673028) (lf 1053947873035026443) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 102816351084699) (lf 1035944469373550644) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426767385) (lf 7453178237092054122508) (lf 66526426767385) (lf 66526426767385)) (lf 3375389)) (node (node (lf 1318945) (lf 1008889885857579032) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 9150620990736868098106) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564941984) (lf 7674593216869081333786) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3342663)) (node (node (lf 2751782921) (lf 1117002666804314140) (lf 2751782921) (lf 2751782921)) (node (lf 114912455614601) (lf 9150621011627589025888) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307900137643) (lf 1071957877793341482) (lf 130307900137643) (lf 130307900137643)) (lf 3473789)))) (node (node (node (node (lf 548875) (lf 119856096296988) (lf 548875) (lf 548875)) (node (lf 129205167022243) (lf 112155286732840) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206509461699) (lf 1103475376589717516) (lf 129206509461699) (lf 129206509461699)) (node (lf 16040943823) (lf 936857580050448454) (lf 16040943823) (lf 16040943823))) (node (node (lf 94567463469188) (lf 128652189450292) (lf 94567463469188) (lf 94567463469188)) (node (lf 3959857203) (lf 9150485875051465343020) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322191048) (lf 6493992579054663139336) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17248805055)) (node (node (lf 12416393353) (lf 1117009263874179083) (lf 12416393353) (lf 12416393353)) (node (lf 12953575611) (lf 8043681236124437119030) (lf 12953575611) (lf 12953575611)) (node (lf 999920078253801626) (lf 936849886958714892) (lf 999920078253801626) (lf 999920078253801626)) (lf 3309867)) (node (node (lf 2617548835) (lf 8265060162915189489688) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 8043735289215570313288) (lf 125907840311429) (lf 125907840311429)) (node (lf 13134604253569890156580) (lf 936849888300892192) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3539285))) (node (node (node (lf 2483101701) (lf 112159514787880) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 954865381221548072) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495237412451287052) (lf 16443179156) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 974931)) (node (node (lf 1695903) (lf 1035927979182309430) (lf 1695903) (lf 1695903)) (node (lf 105015777091751) (lf 864793387331960884) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569923) (lf 1071957875511640072) (lf 14698569923) (lf 14698569923)) (lf 3227907)) (node (node (lf 837756402512576650) (lf 1053967664244621323) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 175926223028256) (lf 8486529194683838267446) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025195727) (lf 765702106538917924) (lf 123710025195727) (lf 123710025195727)) (lf 3359031)) (node (node (lf 55528894308389) (lf 125351036780572) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503794375) (lf 8412724216084984234060) (lf 15503794375) (lf 15503794375)) (node (lf 130857387704518) (lf 828759099465662500) (lf 130857387704518) (lf 130857387704518)) (lf 3440993))) (node (node (node (lf 319495) (lf 819749699509993516) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 1035937872303685672) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898083468) (lf 101166210834470) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 991349)) (node (node (lf 12013707411) (lf 1116994970222805003) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261784) (lf 981894675969933364) (lf 136352328261784) (lf 136352328261784)) (node (lf 1728711) (lf 855765302456598540) (lf 1728711) (lf 1728711)) (lf 3326221)) (node (node (lf 6375596059) (lf 900803493189976088) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 8043735281518988918842) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 936859783100235850) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473729)) (node (node (lf 88859811120685952352403462) (lf 1116992771199516700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 8412724223781565628506) (lf 48933703852101) (lf 48933703852101)) (node (lf 991305) (lf 999900283486847014) (lf 991305) (lf 991305)) (lf 3375481))) (node (node (node (lf 1138699) (lf 100064886702132) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 1117018059967332392) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 666609719791681544) (lf 13893198023) (lf 13893198023)) (lf 1007723)) (node (node (lf 1253523) (lf 1008916277022687304) (lf 1253523) (lf 1253523)) (node (lf 846779546229620890) (lf 1035947767908483124) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1794139) (lf 7674566187574735667212) (lf 1794139) (lf 1794139)) (lf 3490077)) (node (node (lf 53328528777241) (lf 7379517368183718068248) (lf 53328528777241) (lf 53328528777241)) (node (lf 55530505183301) (lf 9150485886046581620800) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 765696604954247194) (lf 1859683) (lf 1859683)) (lf 3293515)) (node (node (lf 3288670217) (lf 1035951066443415580) (lf 3288670217) (lf 3288670217)) (node (lf 936859236700815496) (lf 9150639028225121796196) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071986469458690250) (lf 909828291610361904) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 102263909990407)))) (node (node (node (node (lf 1204357) (lf 128649974218763) (lf 1204357) (lf 1204357)) (node (lf 8633913990596238000266) (lf 125351036878888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634004080183119200394) (lf 1103490769752735756) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1076488969238724782)) (node (node (lf 253969) (lf 837769590141796363) (lf 253969) (lf 253969)) (node (lf 12282388643) (lf 9150593961442522431532) (lf 12282388643) (lf 12282388643)) (node (lf 123159329734856) (lf 828753600028393480) (lf 123159329734856) (lf 123159329734856)) (lf 17181687998)) (node (node (lf 101715631349897) (lf 1035947767908483083) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953575583) (lf 9150485880549023481910) (lf 12953575583) (lf 12953575583)) (node (lf 14832853205) (lf 765696608980779034) (lf 14832853205) (lf 14832853205)) (lf 3457325)) (node (node (lf 11208532131) (lf 9150566928849641881624) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 8265123239698251857992) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099008066820260036) (lf 7674728328156437577760) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3342681))) (node (node (node (lf 4630814725) (lf 123151745089547) (lf 4630814725) (lf 4630814725)) (node (lf 103915460010125) (lf 1116994970222805032) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849541) (lf 765696607303057434) (lf 121509793849541) (lf 121509793849541)) (lf 811091)) (node (node (lf 2214731789) (lf 864793392365174842) (lf 2214731789) (lf 2214731789)) (node (lf 12282388647) (lf 1008908577555300404) (lf 12282388647) (lf 12282388647)) (node (lf 1531287650886656082) (lf 882780299661443080) (lf 1531287650886656082) (lf 1531287650886656082)) (lf 3449251)) (node (node (lf 8043618172539877081226) (lf 1117019159478976523) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691389105) (lf 9150639002936354357302) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843423) (lf 891803995617148966) (lf 1843423) (lf 1843423)) (lf 3359035)) (node (node (lf 125905692565637) (lf 100059182432284) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177416278210) (lf 9150621000632472748108) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1071983720075411622) (lf 828755801064947750) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506533))) (node (node (node (lf 22541666230281) (lf 918828887084204043) (lf 22541666230281) (lf 22541666230281)) (node (lf 7449468967) (lf 1026937269984591912) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 1103490772168654896) (lf 6376005711) (lf 6376005711)) (lf 2040053)) (node (node (lf 1728659) (lf 954868683447631936) (lf 1728659) (lf 1728659)) (node (lf 11585104751532957909018) (lf 1117002666804314164) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526963769429) (lf 936830095749414924) (lf 66526963769429) (lf 66526963769429)) (lf 3260687)) (node (node (lf 12819112095) (lf 1026904284635398168) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 9150539925943575281722) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212113) (lf 6125057707475405668378) (lf 123710025212113) (lf 123710025212113)) (lf 3178821)) (node (node (lf 126456052375714) (lf 1026922976333217820) (lf 126456052375714) (lf 126456052375714)) (node (lf 48933166948361) (lf 9150612001129799385178) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 8781541983078813581350) (lf 1925227) (lf 1925227)) (lf 3506553))) (node (node (node (lf 614411) (lf 105562444922932) (lf 614411) (lf 614411)) (node (lf 3288703017) (lf 900814488306352172) (lf 3288703017) (lf 3288703017)) (node (lf 16040714439) (lf 693635715602530312) (lf 16040714439) (lf 16040714439)) (lf 2105589)) (node (node (lf 1302675) (lf 981896878281670732) (lf 1302675) (lf 1302675)) (node (lf 12953559213) (lf 1117015860944044084) (lf 12953559213) (lf 12953559213)) (node (lf 12765696389844702937114) (lf 828753600296828940) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3277089)) (node (node (lf 53330676293649) (lf 7084387477402337886232) (lf 53330676293649) (lf 53330676293649)) (node (lf 112713432342723) (lf 8412670166292385923136) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504023779) (lf 936849887898239002) (lf 15504023779) (lf 15504023779)) (lf 3457357)) (node (node (lf 58827831894059) (lf 1117018059967332380) (lf 58827831894059) (lf 58827831894059)) (node (lf 1663051) (lf 134700107628552) (lf 1663051) (lf 1663051)) (node (lf 1071985919098699946) (lf 104465953390654) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1026904287253135384)))) (node (node (node (node (lf 1335435) (lf 94567328481320) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 900819985864507432) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 1103496267310956556) (lf 1679437) (lf 1679437)) (lf 663601)) (node (node (lf 385055) (lf 918834388870463542) (lf 385055) (lf 385055)) (node (lf 837769598262853778) (lf 9150638997438796218412) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6107586579) (lf 828755799051681800) (lf 6107586579) (lf 6107586579)) (lf 2105569)) (node (node (lf 50029859676187) (lf 1026943867054456843) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325103) (lf 8412670160794827784246) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 84672328171546) (lf 14832804045) (lf 14832804045)) (lf 3244337)) (node (node (lf 11476983971) (lf 8486529178191163850776) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 8634085142770878251080) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099008066820014244) (lf 6272640672762163413028) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3473755))) (node (node (node (lf 13221568645) (lf 126450682626059) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488486540) (lf 1026926274868150312) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 101165808181280) (lf 130306155323533) (lf 130306155323533)) (lf 2007267)) (node (node (lf 3288473609) (lf 954865381221548043) (lf 3288473609) (lf 3288473609)) (node (lf 136902151184567) (lf 900825483422728244) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510330671253) (lf 936823495189987336) (lf 121510330671253) (lf 121510330671253)) (lf 3211529)) (node (node (lf 1279039888305635340) (lf 83565568294936) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115288670369) (lf 8486367067296275890234) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967070927) (lf 93468421193770) (lf 14967070927) (lf 14967070927)) (lf 3506491)) (node (node (lf 125355399856260) (lf 116553870114844) (lf 125355399856260) (lf 125355399856260)) (node (lf 4899528773) (lf 8634085149367948017748) (lf 4899528773) (lf 4899528773)) (node (lf 991335) (lf 7305703377987562766374) (lf 991335) (lf 991335)) (lf 3506539))) (node (node (node (lf 79791760605864921497911300) (lf 1026915279751708683) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819243183) (lf 1035947767908483112) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 1103512762401538096) (lf 7449731147) (lf 7449731147)) (lf 8121147447)) (node (node (lf 117108257235077) (lf 1026926274868150283) (lf 117108257235077) (lf 117108257235077)) (node (lf 105016045559963) (lf 1117004865827602484) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426865689) (lf 6051225687487578062860) (lf 66526426865689) (lf 66526426865689)) (lf 3195163)) (node (node (lf 14966579355) (lf 837753097467363352) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 8412724206189379584058) (lf 13624729795) (lf 13624729795)) (node (lf 123709890896033) (lf 828753601236353050) (lf 123709890896033) (lf 123709890896033)) (lf 3211591)) (node (node (lf 22542605918217) (lf 1035933474257109020) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436416009) (lf 8486529217773582450784) (lf 5436416009) (lf 5436416009)) (node (lf 13355992209000575352874) (lf 7453277332776530870314) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3375485))) (node (node (node (lf 1663115) (lf 116553870114827) (lf 1663115) (lf 1663115)) (node (lf 106114751783085) (lf 1035922479140732972) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436448841) (lf 828747002958528520) (lf 5436448841) (lf 5436448841)) (lf 2007277)) (node (node (lf 1253401) (lf 1053954470104891403) (lf 1253401) (lf 1253401)) (node (lf 35738356244511) (lf 1117021358502264884) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610379350171) (lf 6494019602851450667020) (lf 122610379350171) (lf 122610379350171)) (lf 3227943)) (node (node (lf 123708011454623) (lf 9150422813661565763608) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182403) (lf 8412724209487914467392) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772475619) (lf 6272640670563140157472) (lf 15772475619) (lf 15772475619)) (lf 3211601)) (node (node (lf 90068884532267570048622602) (lf 900814488306286632) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385855918090) (lf 891787500862357512) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676941) (lf 936857586492899398) (lf 15906676941) (lf 15906676941)) (lf 9328459804))))) (node (node (node (node (node (lf 548869) (lf 102263909990428) (lf 548869) (lf 548869)) (node (lf 129204227498147) (lf 100059182432296) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206375243971) (lf 134700107661324) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449960527) (lf 891820484265033796) (lf 7449960527) (lf 7449960527))) (node (node (lf 81000833945388945089052676) (lf 125351036878859) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12886352044) (lf 9150422824656682041388) (lf 12886352044) (lf 12886352044)) (node (lf 123709085573325) (lf 720650713075810312) (lf 123709085573325) (lf 123709085573325)) (lf 1810621)) (node (node (lf 12416393365) (lf 1008922874092453972) (lf 12416393365) (lf 12416393365)) (node (lf 106115691405495) (lf 8412580088802280210486) (lf 106115691405495) (lf 106115691405495)) (node (lf 120410684874907) (lf 882806691430170636) (lf 120410684874907) (lf 120410684874907)) (lf 3162411)) (node (node (lf 1008911880453079192) (lf 8265042148516679974936) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125907571875973) (lf 9150620994035402981440) (lf 125907571875973) (lf 125907571875973)) (node (lf 8634112179769926238370) (lf 855785095008075808) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424597))) (node (node (node (lf 873787397950750852) (lf 102263909990440) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1351104630041640972) (lf 1053942375476805672) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495239061920104516) (lf 134701584121898) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 958515)) (node (node (lf 1433739) (lf 1008906381418037302) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578662) (lf 1026920777309929524) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794259) (lf 882806691161735176) (lf 1794259) (lf 1794259)) (lf 3162371)) (node (node (lf 102815008776339) (lf 1117015860944044043) (lf 102815008776339) (lf 102815008776339)) (node (lf 1581121) (lf 8412724203990356328502) (lf 1581121) (lf 1581121)) (node (lf 1576312652513787934) (lf 909815095591780384) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3473717)) (node (node (lf 1351717) (lf 109955994943516) (lf 1351717) (lf 1351717)) (node (lf 127007083520195) (lf 9150639012831959007304) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029808136231) (lf 8781397866791225835556) (lf 61029808136231) (lf 61029808136231)) (lf 3318163))) (node (node (node (lf 13221666949) (lf 94561490010123) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 981894675969933352) (lf 3288719399) (lf 3288719399)) (node (lf 8707800064226900869260) (lf 1103492970386636836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1728691)) (node (node (lf 1204243) (lf 1026922976333217803) (lf 1204243) (lf 1204243)) (node (lf 1116998273120780440) (lf 1116998268757737524) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1098999269653250196) (lf 765693309909024780) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3178765)) (node (node (lf 4228128799) (lf 1116976278524887064) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595480224) (lf 8633977048683239768122) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53332690018337) (lf 114361558532176) (lf 53332690018337) (lf 53332690018337)) (lf 3375425)) (node (node (lf 88858040197222780681601030) (lf 837769590141796380) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286983) (lf 8634112170965712289876) (lf 5973286983) (lf 5973286983)) (node (lf 827465) (lf 909828290939273254) (lf 827465) (lf 827465)) (lf 3482023))) (node (node (node (lf 13422895236) (lf 1116987273641295883) (lf 13422895236) (lf 13422895236)) (node (lf 12819226791) (lf 1117015860944044072) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 936859781019861066) (lf 14027448519) (lf 14027448519)) (lf 140754200461496)) (node (node (lf 116558232961156) (lf 1116998268757737483) (lf 116558232961156) (lf 116558232961156)) (node (lf 855787295844221098) (lf 1117009263874179124) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12691792317210304249880) (lf 7674539165976971395084) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3391773)) (node (node (lf 53330676293663) (lf 1026904284635496472) (lf 53330676293663) (lf 53330676293663)) (node (lf 8338874188302428700867) (lf 9150639005135377612858) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746397716005126304) (lf 8781397861293667696666) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3162443)) (node (node (lf 26940786647049) (lf 1117004865827602460) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455598217) (lf 9150639026026098540640) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411962059) (lf 8781541985277836836906) (lf 131407411962059) (lf 131407411962059)) (lf 3506557)))) (node (node (node (node (lf 548899) (lf 123154631229468) (lf 548899) (lf 548899)) (node (lf 6862972516324592599178) (lf 116553870114856) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129207314800843) (lf 792710508083281932) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 8781587038866296668234) (lf 16040943791) (lf 16040943791))) (node (node (lf 112159649513604) (lf 136347495333895) (lf 112159649513604) (lf 112159649513604)) (node (lf 3557187603) (lf 9150503889449974857772) (lf 3557187603) (lf 3557187603)) (node (lf 114912791199944) (lf 828752500516749320) (lf 114912791199944) (lf 114912791199944)) (lf 16040845503)) (node (node (lf 88520954912905) (lf 1117009265149542484) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691372719) (lf 8265042165009354391606) (lf 106115691372719) (lf 106115691372719)) (node (lf 990912328639266970) (lf 1071957875780075532) (lf 990912328639266970) (lf 990912328639266970)) (lf 3375405)) (node (node (lf 2885984291) (lf 9150503878454858579992) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 8265096218100487585864) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497681093) (lf 101165807894560) (lf 130307497681093) (lf 130307497681093)) (lf 3178841))) (node (node (node (lf 4630585349) (lf 116553870016523) (lf 4630585349) (lf 4630585349)) (node (lf 103915460059301) (lf 981886979388424232) (lf 103915460059301) (lf 103915460059301)) (node (lf 1495239061920055308) (lf 12349243515) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 974899)) (node (node (lf 1695919) (lf 1053942375476805643) (lf 1695919) (lf 1695919)) (node (lf 12819308727) (lf 900822184887795764) (lf 12819308727) (lf 12819308727)) (node (lf 14698569875) (lf 7305766411889671651336) (lf 14698569875) (lf 14698569875)) (lf 3252619)) (node (node (lf 981871590588432522) (lf 1117018059967332363) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1441187619047604256) (lf 9150611981338590085174) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321435) (lf 792723704303190052) (lf 15101321435) (lf 15101321435)) (lf 3408183)) (node (node (lf 55528894341157) (lf 126450682626076) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893165251) (lf 9150593979034708475980) (lf 13893165251) (lf 13893165251)) (node (lf 130857387704486) (lf 8781442902787499622436) (lf 130857387704486) (lf 130857387704486)) (lf 3490145))) (node (node (node (lf 581639) (lf 837764092583575563) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 1117002666804314152) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 792727000757698602) (lf 1695823) (lf 1695823)) (lf 958565)) (node (node (lf 14161191059) (lf 1116994971498381370) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 1008916274136809524) (lf 1531963) (lf 1531963)) (node (lf 1827015) (lf 882786900220870668) (lf 1827015) (lf 1827015)) (lf 3162383)) (node (node (lf 6375858207) (lf 954846689523728408) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 8265096210403906191418) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315872) (lf 828750302701420570) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3506497)) (node (node (lf 127005875298467) (lf 900822184887795740) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436416069) (lf 8634085152666482901082) (lf 5436416069) (lf 5436416069)) (node (lf 991273) (lf 1071957877524906022) (lf 991273) (lf 991273)) (lf 3408249))) (node (node (node (lf 106507) (lf 102258474123275) (lf 106507) (lf 106507)) (node (lf 35737416622121) (lf 1053968763756265512) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972619) (lf 6051162634893771505672) (lf 14966972619) (lf 14966972619)) (lf 1007707)) (node (node (lf 1302681) (lf 1035937872303685643) (lf 1302681) (lf 1302681)) (node (lf 855786745484361882) (lf 1117012562409111604) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909840411) (lf 828752500785184780) (lf 52232909840411) (lf 52232909840411)) (lf 3522845)) (node (node (lf 53328528777233) (lf 7822239225953552613400) (lf 53328528777233) (lf 53328528777233)) (node (lf 55531042086981) (lf 8412634137495366893632) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 792718202718519322) (lf 6913040483) (lf 6913040483)) (lf 3342667)) (node (node (lf 10920688686960707141640) (lf 1053965465221333020) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 110514207752328) (lf 9150639029324633423974) (lf 110514207752328) (lf 110514207752328)) (node (lf 1071986469458690218) (lf 936849889374634032) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 83572212170776)))) (node (node (node (node (lf 1335429) (lf 136347495137291) (lf 1335429) (lf 1335429)) (node (lf 8633913991695749628042) (lf 126450682724392) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478226456714) (lf 1103492968776024076) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 909393)) (node (node (lf 647185) (lf 837769595577647158) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 8486529189186280128556) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 7010510420318724866056) (lf 1728595) (lf 1728595)) (lf 140753462083774)) (node (node (lf 828750302635262088) (lf 1053962166686400523) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105015911309487) (lf 8486421108292781178934) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853197) (lf 101165405732890) (lf 14832853197) (lf 14832853197)) (lf 3506477)) (node (node (lf 11476967587) (lf 8486511163792654336024) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 8486484168583169130568) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820260004) (lf 7674737335355692335136) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3359067))) (node (node (node (lf 9463472261) (lf 123154631229480) (lf 9463472261) (lf 9463472261)) (node (lf 6936768500368374268044) (lf 900825483422728232) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 909811794976522266) (lf 112713566560397) (lf 112713566560397)) (lf 811059)) (node (node (lf 3288473613) (lf 900822189384204346) (lf 3288473613) (lf 3288473613)) (node (lf 12819292327) (lf 1026922976333217844) (lf 12819292327) (lf 12819292327)) (node (lf 1531287650685304900) (lf 7674737322161552801800) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3482023)) (node (node (lf 18143888236557) (lf 1117019160754192486) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389089) (lf 7379562422871689527354) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321423) (lf 909818394126663718) (lf 15101321423) (lf 15101321423)) (lf 3391803)) (node (node (lf 94569074278532) (lf 102258474123292) (lf 94569074278532) (lf 94569074278532)) (node (lf 1646665) (lf 8412697198885266473044) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 7305676356389798494246) (lf 843877) (lf 843877)) (lf 3539301))) (node (node (node (lf 40134926082057) (lf 981879282806915083) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449600047) (lf 1035944469373550632) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 909823889604427824) (lf 7449747535) (lf 7449747535)) (lf 2007269)) (node (node (lf 12013756563) (lf 981890277923356683) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 954875276826345524) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332287332377) (lf 81373256417292) (lf 53332287332377) (lf 53332287332377)) (lf 3293455)) (node (node (lf 14966595743) (lf 1035911484024356888) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 8265123232001670463546) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212065) (lf 828752501724708890) (lf 123710025212065) (lf 123710025212065)) (lf 3195205)) (node (node (lf 126456052433063) (lf 1035930175722176540) (lf 126456052433063) (lf 126456052433063)) (node (lf 4899512329) (lf 8634112174264247173210) (lf 4899512329) (lf 4899512329)) (node (lf 61030076604459) (lf 8781559997477323096102) (lf 61030076604459) (lf 61030076604459)) (lf 3539321))) (node (node (node (lf 1155211) (lf 109955995041803) (lf 1155211) (lf 1155211)) (node (lf 4362477613) (lf 954857684640104492) (lf 4362477613) (lf 4362477613)) (node (lf 16040845519) (lf 720657313366802440) (lf 16040845519) (lf 16040845519)) (lf 2105581)) (node (node (lf 1499283) (lf 1026932871938015243) (lf 1499283) (lf 1499283)) (node (lf 105565801365676) (lf 1035953265466703924) (lf 105565801365676) (lf 105565801365676)) (node (lf 12765696388194831515674) (lf 7010510422517748121612) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3309861)) (node (node (lf 87046200935750735069642768) (lf 7379535382582227583000) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111478853827) (lf 9150539929242110165056) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772459235) (lf 101165405241370) (lf 15772459235) (lf 15772459235)) (lf 3490125)) (node (node (lf 58827831861283) (lf 1117019159478976540) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829174317131) (lf 1103472077786349576) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906726117) (lf 891820490707484740) (lf 15906726117) (lf 15906726117)) (lf 1035911484024225803)))) (node (node (node (node (lf 1597579) (lf 3489988619) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 954863182198259752) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 1103512759985618956) (lf 44535388921925) (lf 44535388921925)) (lf 202317522141232)) (node (node (lf 647199) (lf 954863182198259723) (lf 647199) (lf 647199)) (node (lf 1387172460461703204) (lf 837769590141796404) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1745107) (lf 7305676339897124077576) (lf 1745107) (lf 1745107)) (lf 2105537)) (node (node (lf 32437539397651) (lf 1026943869671735392) (lf 32437539397651) (lf 32437539397651)) (node (lf 12819325087) (lf 9150539923744552026166) (lf 12819325087) (lf 12819325087)) (node (lf 1008927827197329612) (lf 747685509006147616) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3309873)) (node (node (lf 12013854883) (lf 9150611964845915668504) (lf 12013854883) (lf 12013854883)) (node (lf 12027736542807803314182) (lf 9150593976835685220424) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 6494001601647080685604) (lf 1892455) (lf 1892455)) (lf 3490139))) (node (node (node (lf 10000375941) (lf 126453166161960) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 1035933474257109032) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 936836691275677728) (lf 121509793800333) (lf 121509793800333)) (lf 2007251)) (node (node (lf 5435957257) (lf 954865384912748602) (lf 5435957257) (lf 5435957257)) (node (lf 136901614297241) (lf 954868679756480564) (lf 136901614297241) (lf 136901614297241)) (node (lf 1098999269653364932) (lf 693635715870965772) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3227913)) (node (node (lf 156132597514252) (lf 83566373601304) (lf 156132597514252) (lf 156132597514252)) (node (lf 141300197695665) (lf 9150449853951027707962) (lf 141300197695665) (lf 141300197695665)) (node (lf 1827023) (lf 101166882127920) (lf 1827023) (lf 1827023)) (lf 3522875)) (node (node (lf 1026915284114751620) (lf 123151745187868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 9150593983432754987092) (lf 40136939708425) (lf 40136939708425)) (node (lf 843849) (lf 7674638259462424887334) (lf 843849) (lf 843849)) (lf 3539307))) (node (node (node (lf 79791760605869319544422404) (lf 1035922479140667403) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040468655) (lf 1053962166686400552) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 114361558327376) (lf 6375989319) (lf 6375989319)) (lf 7986798647)) (node (node (lf 83572884127876) (lf 1026926277485690944) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015911276715) (lf 981901273039798324) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769417) (lf 6125012663782550487052) (lf 66526963769417) (lf 66526963769417)) (lf 3244315)) (node (node (lf 1564831) (lf 864774695634239512) (lf 1564831) (lf 1564831)) (node (lf 14161600707) (lf 9150593969139103825978) (lf 14161600707) (lf 14161600707)) (node (lf 141302345375905) (lf 7231871359099246788634) (lf 141302345375905) (lf 141302345375905)) (lf 3227975)) (node (node (lf 2751782949) (lf 1053947873035026460) (lf 2751782949) (lf 2751782949)) (node (lf 5973286921) (lf 8634103170363527299168) (lf 5973286921) (lf 5973286921)) (node (lf 13355992207350703931434) (lf 7674638261661448142890) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3391869))) (node (node (node (lf 1155085) (lf 119852807651339) (lf 1155085) (lf 1155085)) (node (lf 105564995961004) (lf 1116987273641361452) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223437) (lf 7305604282303086018568) (lf 6510223437) (lf 6510223437)) (lf 2007261)) (node (node (lf 48930482233353) (lf 1117004865827602443) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356211759) (lf 7084387493895012302902) (lf 35738356211759) (lf 35738356211759)) (node (lf 121510733439131) (lf 828755799320117260) (lf 121510733439131) (lf 121510733439131)) (lf 3260711)) (node (node (lf 123708011454617) (lf 8412580072309605793816) (lf 123708011454617) (lf 123708011454617)) (node (lf 117111747322053) (lf 8634085138372831739968) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007363) (lf 828753601639006240) (lf 15504007363) (lf 15504007363)) (lf 3244369)) (node (node (lf 90068884532267569981440010) (lf 954857684640038952) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 1103490769484300296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 936859785516154954) (lf 15906676909) (lf 15906676909)) (lf 94560953008139))))) (node (node (node (node (node (lf 548871) (lf 105562444922908) (lf 548871) (lf 548871)) (node (lf 129205167038635) (lf 102258474123304) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314784459) (lf 1103472078054785036) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960495) (lf 936856480538820676) (lf 7449960495) (lf 7449960495))) (node (node (lf 81000834017446539126980612) (lf 126450682724363) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 8412580083304722071596) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 6125057697579801018376) (lf 123709085573321) (lf 123709085573321)) (lf 1153055660864929980)) (node (node (lf 10805780617) (lf 1035944469373550603) (lf 10805780617) (lf 10805780617)) (node (lf 106115691405487) (lf 9150449851752004452406) (lf 106115691405487) (lf 106115691405487)) (node (lf 999920078253867210) (lf 891813890684928012) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195179)) (node (node (lf 123158188531864) (lf 8486403077401597247512) (lf 123158188531864) (lf 123158188531864)) (node (lf 125908377247941) (lf 9150639008433912496192) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 891813892027105312) (lf 1876069) (lf 1876069)) (lf 3473749))) (node (node (node (lf 1089541) (lf 109960491499560) (lf 1089541) (lf 1089541)) (node (lf 1351106279510409228) (lf 1116992771199516712) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12248998395249496195084) (lf 134701986775088) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1007735)) (node (node (lf 1695883) (lf 1026920777309929483) (lf 1695883) (lf 1695883)) (node (lf 1396180759832092722) (lf 1035927976698888244) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1728707) (lf 891813890416492552) (lf 1728707) (lf 1728707)) (lf 3187075)) (node (node (lf 120409073901723) (lf 1117015862219309152) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356162593) (lf 8486511180285328752694) (lf 35738356162593) (lf 35738356162593)) (node (lf 1576312102422429726) (lf 936836693356052512) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3506485)) (node (node (lf 29140078370853) (lf 116553870016540) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893181639) (lf 9150539935839179931724) (lf 13893181639) (lf 13893181639)) (node (lf 131407143526599) (lf 828755800930730020) (lf 131407143526599) (lf 131407143526599)) (lf 3342687))) (node (node (node (lf 13221798021) (lf 94567328546860) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 1008916274136809512) (lf 4228259887) (lf 4228259887)) (node (lf 8707854109071898132620) (lf 1103496268921569316) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 134155586912434)) (node (node (lf 1220755) (lf 1035930175722176523) (lf 1220755) (lf 1220755)) (node (lf 136351858475160) (lf 918844280247222324) (lf 136351858475160) (lf 136351858475160)) (node (lf 14967005383) (lf 792714907673296908) (lf 14967005383) (lf 14967005383)) (lf 3195149)) (node (node (lf 6375612447) (lf 83566373699608) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933327044768) (lf 9150485882748046737466) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 53332689952801) (lf 122058139926622) (lf 53332689952801) (lf 53332689952801)) (lf 3408193)) (node (node (lf 88859811084653856798556166) (lf 1026920777309929500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964745) (lf 9150621005030519259220) (lf 48933166964745) (lf 48933166964745)) (node (lf 827433) (lf 936849888703545382) (lf 827433) (lf 827433)) (lf 3359091))) (node (node (node (lf 109961364447364) (lf 1116987274916986924) (lf 109961364447364) (lf 109961364447364)) (node (lf 16040452263) (lf 1035953265466703912) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 1103496271471706186) (lf 14966989007) (lf 14966989007)) (lf 16712106168)) (node (node (lf 116558434312324) (lf 1116998270033264704) (lf 116558434312324) (lf 116558434312324)) (node (lf 855787295844221082) (lf 1008926169741606964) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12691900403601361141784) (lf 693631314334793740) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3440925)) (node (node (lf 18143888220177) (lf 1035911484024455192) (lf 18143888220177) (lf 18143888220177)) (node (lf 1613893) (lf 7822320312737077985344) (lf 1613893) (lf 1613893)) (node (lf 1153045214564843680) (lf 6494019610548032061466) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3195211)) (node (node (lf 3288670245) (lf 1117009263874179100) (lf 3288670245) (lf 3288670245)) (node (lf 114362699792580) (lf 8634112179761805312100) (lf 114362699792580) (lf 114362699792580)) (node (lf 131407411962027) (lf 7674755355251759988778) (lf 131407411962027) (lf 131407411962027)) (lf 3539325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125351036682251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 119852807651368) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314768067) (lf 1103478675124649996) (lf 129207314768067) (lf 129207314768067)) (lf 16040911055)) (node (node (lf 918828891447050372) (lf 136347495333899) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959873587) (lf 9150539918246993887276) (lf 3959873587) (lf 3959873587)) (node (lf 123159329751244) (lf 8781388844198808289288) (lf 123159329751244) (lf 123159329751244)) (lf 17181819102)) (node (node (lf 101715631349909) (lf 1008926172627337306) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953575607) (lf 8412616117599299239990) (lf 12953575607) (lf 12953575607)) (node (lf 999919527894007962) (lf 720660612706992154) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391789)) (node (node (lf 3422855203) (lf 8265096191712208519192) (lf 3422855203) (lf 3422855203)) (node (lf 7822338331541218279556) (lf 8634031099575349706824) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 125909316706469) (lf 999900283084193824) (lf 125909316706469) (lf 125909316706469)) (lf 3227993))) (node (node (node (lf 2483134469) (lf 116557561364520) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 1008908577555300392) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 720660610626617370) (lf 114912724082885) (lf 114912724082885)) (lf 1007699)) (node (node (lf 113261375897738) (lf 1116992772475125814) (lf 113261375897738) (lf 113261375897738)) (node (lf 12416639143) (lf 954865381221548084) (lf 12416639143) (lf 12416639143)) (node (lf 1744981) (lf 7305793433487435923464) (lf 1744981) (lf 1744981)) (lf 3318163)) (node (node (lf 981886983952621706) (lf 1117018061242564708) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 175926222913568) (lf 8634112154473037873206) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025195679) (lf 765703206050545702) (lf 123710025195679) (lf 123710025195679)) (lf 3424567)) (node (node (lf 88253503491431971867082756) (lf 136347495235612) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503777987) (lf 8486529206778466173004) (lf 15503777987) (lf 15503777987)) (node (lf 127008761233574) (lf 909828290805055524) (lf 127008761233574) (lf 127008761233574)) (lf 3514795))) (node (node (node (lf 1122313) (lf 864785690750451723) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 1117004865827602472) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 909820591472197674) (lf 5436465227) (lf 5436465227)) (lf 958549)) (node (node (lf 1269907) (lf 918839882200645643) (lf 1269907) (lf 1269907)) (node (lf 34638576050203) (lf 1026930672914726964) (lf 34638576050203) (lf 34638576050203)) (node (lf 14899888326) (lf 891794099475628044) (lf 14899888326) (lf 14899888326)) (lf 3211535)) (node (node (lf 10805829787) (lf 981868287690604568) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 8412670162993851039802) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457250336) (lf 7453205266386399789082) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3522881)) (node (node (lf 100067236438178) (lf 981886979388424220) (lf 100067236438178) (lf 100067236438178)) (node (lf 44535120437257) (lf 9150593986731289870426) (lf 44535120437257) (lf 44535120437257)) (node (lf 598057) (lf 7453376409769309945894) (lf 598057) (lf 598057)) (lf 3424633))) (node (node (node (lf 221195) (lf 102263909990452) (lf 221195) (lf 221195)) (node (lf 4362477615) (lf 1117019159478976552) (lf 4362477615) (lf 4362477615)) (node (lf 16040714443) (lf 6272523563778688778248) (lf 16040714443) (lf 16040714443)) (lf 1007675)) (node (node (lf 1499289) (lf 1035937874786959432) (lf 1499289) (lf 1499289)) (node (lf 12953559227) (lf 1026943867054456884) (lf 12953559227) (lf 12953559227)) (node (lf 12765696389844703002698) (lf 6272640659568023879692) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3178785)) (node (node (lf 53330676293661) (lf 8264961083723387158552) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926090784102505085681668) (lf 9150503900445091135552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181475939) (lf 855785094605422618) (lf 7181475939) (lf 7181475939)) (lf 3375437)) (node (node (lf 1400875) (lf 1117015860944044060) (lf 1400875) (lf 1400875)) (node (lf 114362699792520) (lf 16443179131) (lf 114362699792520) (lf 114362699792520)) (node (lf 1071986469458493610) (lf 1071957878195994672) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 900803497686532120)))) (node (node (node (node (lf 1597573) (lf 136348770959388) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 128649974415400) (lf 1417261) (lf 1417261)) (node (lf 8634058123378647646346) (lf 909804098797781004) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 909361)) (node (node (lf 385035) (lf 864791188308672523) (lf 385035) (lf 385035)) (node (lf 12550824099) (lf 9150611975841031946284) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 8781397851398063046664) (lf 6107603027) (lf 6107603027)) (lf 15973728446)) (node (node (lf 1269787) (lf 1117012562409111563) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 9150503894947532996662) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305045) (lf 855768601528352794) (lf 15101305045) (lf 15101305045)) (lf 3522861)) (node (node (lf 12013838499) (lf 8634085116382599184408) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 8634058121173113978952) (lf 1630279) (lf 1630279)) (node (lf 1099004218327990436) (lf 891800693055733792) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391835))) (node (node (node (lf 10000343173) (lf 125351036780555) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486564) (lf 954868679756480552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 909811795379175450) (lf 114912724033677) (lf 114912724033677)) (lf 679987)) (node (node (lf 5435957261) (lf 918836583665713163) (lf 5435957261) (lf 5435957261)) (node (lf 855785096552530086) (lf 1035930175722176564) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1531287650886656068) (lf 891787498916200456) (lf 1531287650886656068) (lf 1531287650886656068)) (lf 3547567)) (node (node (lf 1279039888305635340) (lf 1117021358502264843) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691323553) (lf 8043645209526441345082) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321375) (lf 792727002838073386) (lf 15101321375) (lf 15101321375)) (lf 3440955)) (node (node (lf 125355869642914) (lf 105557411659804) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453701) (lf 8634058127770183745620) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121016421) (lf 8781415882289246978086) (lf 8121016421) (lf 8121016421)) (lf 3359083))) (node (node (node (lf 79790579942186610048679940) (lf 981879286095626284) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879702699) (lf 1117009263874179112) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 1103492971191943216) (lf 5302214727) (lf 5302214727)) (lf 2007253)) (node (node (lf 14161240211) (lf 981890281211904064) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 1026932871938015284) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66526426865737) (lf 999880490532716556) (lf 66526426865737) (lf 66526426865737)) (lf 3326223)) (node (node (lf 1302683) (lf 1116976278524985368) (lf 1302683) (lf 1302683)) (node (lf 14161584323) (lf 8412697184591615311930) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490641) (lf 6272640667264605274138) (lf 141302345490641) (lf 141302345490641)) (lf 3342661)) (node (node (lf 1035927981531652258) (lf 1116994970222805020) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5973352521) (lf 9150621008329054142554) (lf 5973352521) (lf 5973352521)) (node (lf 13355992209000575549514) (lf 828759099868315690) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3187075))) (node (node (node (lf 1269899) (lf 112155286732811) (lf 1269899) (lf 1269899)) (node (lf 4362477609) (lf 1008900880973856812) (lf 4362477609) (lf 4362477609)) (node (lf 1712209) (lf 747678911131074568) (lf 1712209) (lf 1712209)) (lf 2105565)) (node (node (lf 1499295) (lf 1035940071326973963) (lf 1499295) (lf 1499295)) (node (lf 1564735) (lf 1117018059967332404) (lf 1564735) (lf 1564735)) (node (lf 104576584825607806998102042) (lf 7305658327697637818380) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162407)) (node (node (lf 87046201075363972919787536) (lf 8412553050711841521688) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907571876035) (lf 8412697187890150195264) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789635) (lf 7674755346455666966554) (lf 15369789635) (lf 15369789635)) (lf 3539277)) (node (node (lf 90067113590792198824411146) (lf 1117021358502264860) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979623499) (lf 747672312786239496) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726093) (lf 909834889216999492) (lf 15906726093) (lf 15906726093)) (lf 1116976278524854279)))) (node (node (node (node (lf 1335443) (lf 9328558120) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 1008906378532012072) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 87970863341600) (lf 44535388921869) (lf 44535388921869)) (lf 974965)) (node (node (lf 647215) (lf 954863185889493046) (lf 647215) (lf 647215)) (node (lf 169332575739954) (lf 900819985864507444) (lf 169332575739954) (lf 169332575739954)) (node (lf 14698586323) (lf 828759097586614280) (lf 14698586323) (lf 14698586323)) (lf 17249018081)) (node (node (lf 50031738724379) (lf 1035951066443415563) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292335) (lf 8412697182392592056374) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 101165808386080) (lf 1826911) (lf 1826911)) (lf 3375413)) (node (node (lf 15235080355) (lf 9150638986443679940632) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106405347334) (lf 8486529204579442917448) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7449927751) (lf 828753601907441700) (lf 7449927751) (lf 7449927751)) (lf 3539291))) (node (node (node (lf 11074117765) (lf 128652189450280) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 1116998268757737512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 1103478676735262756) (lf 130305886822541) (lf 130305886822541)) (lf 2007219)) (node (node (lf 3288604689) (lf 981886979388424203) (lf 3288604689) (lf 3288604689)) (node (lf 136902151184537) (lf 981890277923356724) (lf 136902151184537) (lf 136902151184537)) (node (lf 1098999269653364884) (lf 720657313635237900) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3260681)) (node (node (lf 156132798865420) (lf 837753097467166744) (lf 156132798865420) (lf 156132798865420)) (node (lf 7121298999747529801888) (lf 7822320309438543102010) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1826975) (lf 909823891684802608) (lf 1826975) (lf 1826975)) (lf 3244351)) (node (node (lf 125355869642884) (lf 125351036878876) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852103) (lf 8486529211176512684116) (lf 48933703852103) (lf 48933703852103)) (node (lf 843817) (lf 855785095410728998) (lf 843817) (lf 843817)) (lf 3285391))) (node (node (node (lf 79791760605869320014209030) (lf 1035922481624170540) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11745452199) (lf 1117012562409111592) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 12349038680) (lf 7449731143) (lf 7449731143)) (lf 2039929)) (node (node (lf 954846693886673028) (lf 1035933474257109003) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911276699) (lf 1008922871206674484) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287234073) (lf 6272586616372495335436) (lf 53332287234073) (lf 53332287234073)) (lf 3277083)) (node (node (lf 1826975) (lf 900803493190074392) (lf 1826975) (lf 1826975)) (node (lf 15235342531) (lf 8486529196882861523002) (lf 15235342531) (lf 15235342531)) (node (lf 1153045214564942032) (lf 7305658335394219212826) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3260743)) (node (node (lf 26940786663433) (lf 1116998268757737500) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614661) (lf 9150612004428334268512) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407546245323) (lf 891813892698193962) (lf 131407546245323) (lf 131407546245323)) (lf 3416479))) (node (node (node (lf 42333143965709) (lf 119856096297012) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879694508) (lf 7379517379178834346028) (lf 11879694508) (lf 11879694508)) (node (lf 6510223433) (lf 828750301493461000) (lf 6510223433) (lf 6510223433)) (lf 2007229)) (node (node (lf 153937533730841) (lf 1117004867103031372) (lf 153937533730841) (lf 153937533730841)) (node (lf 34638576148511) (lf 7822257256844736544822) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245066955) (lf 828759097855049740) (lf 122610245066955) (lf 122610245066955)) (lf 3309863)) (node (node (lf 105563922088088) (lf 8633941001194523066392) (lf 105563922088088) (lf 105563922088088)) (node (lf 125907840344261) (lf 9150593972437638709312) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007331) (lf 7305658338692754096160) (lf 15504007331) (lf 15504007331)) (lf 3260753)) (node (node (lf 102816082665643) (lf 1026915279751708712) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 1103492968507588616) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906480301) (lf 999913478834339920) (lf 15906480301) (lf 15906480301)) (lf 9328558108))))))
set_option maxRecDepth 524288 in
private def p28188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa43db47438e861e9a3c9c7430f251e063a187808eaf1d0c3ab46f58f4a1bd23d1c7bf0f451e463df87908de71efc37946a98fb21aa23aac7d90ea919c63f386708fc31f9433847c78fc619c2355c7e10ce118e63e38638801f1aac00746a98d52003a352c6a5001d3bde0258ef6821f010c0874f21806a018a765c6511d9539e603c8e789ceb01e473a4e7780f239da334c6530cd139ae0218e6a845b01e41164e518ca63942208c07b0821023e03a808e8b2b19542ca441380f6104a20bc07b082d085603c8214841b01e4106420f80f2083a108c079042138ae03c8e2a842701e410944bf8cae12fa046c0750119022e03a808a812301d404845938caa164a2cdc6550b35165e32a85968b3319542cc44c58cae1312260c657098112f632b84bc8987195c26146678ca6199a70dc0771c3504b603b812c825701dc095413180ee04c278fc69b0d0d3c761348ec69e37054408480f89e3305440808eae9e2f160401247138e4a155e3e28712887710ec2ab4f0582a2041c07c4d259a4a04d46684279848e02fc19382789d9305440838ec89d4f00d4782473f85e20ba237dc6770d0a0d021a3c25102920b3c75383030df61f2439f433f868e19e419f476d8e861db278ac03900c53bfe01b8efe9e2700841ca4f1181920092787c151055e03e2786c25904fd1b4e0a880ae8a43064c0dd40a181421b4c3df87a30a4138b603c8e2c9e1700e40324f0988e216ca38cc21f016a1c62783c6d301413c1608580629e0711940574f0188ce02ba764c0f900263b2277fc10300c53bf612e82829df70d4475a4ef98eb21ae237bc6f701413bde1258ea68ecf1f643b34ef580f2095c057441580f61052366c04901421b343eb86b900b6000c754441980f61062779c259015d3bc61e784809d773aec0bb4eef815a09fa776c029010d1ab605d84570d593bae227804906a20f0c1cd46d78dae0282774c21704fd3b9e054827e8d5b07ac1e480490d593b9636680a09d533aa40e346f78dee07223a0c7bf0e813b8e05482829d63003c0508eb10d511c2e3d2870a9dc3065411d47638e861d8a76fc19503691b3e36780a09dbb3b4c1974edb8d7a1b220fbc2cf03ed3b6612d82369daf09c419747358fbe1cd2383c259050508c603a82310e0d3b560be85689da71f3c3a447dd8ce21f343ef87dc8e071c943e287029da309643e147978fbe1e5a767c1e106511f3e3e887ce8dab1b5405047838fbe1e0a766c65105160a7a765c28b05393b2608380629d8f11a4057475d8ca21d72760c15d055a03e23aec28b0eb91c163eb8704839706442d281ca9d7b1f2437d4ebb8de21af63e486bc8ebb0a7474882d28e671fa439946c78fb21b1a383c03f01151bfe3ec87068def3af437d46af80963b02353c6f70dfe1a9c35786b90ec23aea368c6d101411ab605086cd0da21a9c35686b90eba3aee75d805a9d8b1f243ae4ec38dfe1e943b04ec18322071a75fc07b08c602ba75ec7c90da11c76357871c9d7700141cd4ea380ea3a8a75cc0fb00c53a9602b80a11d4a1ae236fc7bf0dbd3ab675686f69d6f1f5c37b46db8fb21b6a3acc7d70eb13ad605086d10d5a1d741cc4eb381421b6c758c7d90d9d04be03b812e9d5f031c07c4ead8fae1ae20dfc079037d395603d8e549d571abc37f4ea98dfe028435786d4837f098410841b7836e00540df4ea78322071238cc27901421c64752c7d70d993a8e01e808a8f87064c0e746b58d6a1f0a750c017004606d271cc03b1c711f6e3ed8670826701dc09947318cae0df428d84bc8d6f1adc3984e919d221cca332c6570cc9067e0ce819f0c8d198e32986629d3f05ac2a64e9d823e04e274dc47f0a951c863ef87209d3309ac19447238ce2153c39187dc9d2f194c35082bb0cc93a560cc80249d2705c4195474586560a9c3a2872b8fd21caa391c7df0f511ace391832b0d661d22748c7e90e3d3a3e14f8e578ce2395c3914e8d86563a2e3a386b18d621f7433846618c9619823c2c7d10f093a2606a86469d0f010c0dc47958fd21e52742c6b30e5e0a9a741c2e705d20a5c1074e819cf6191a73fc6e71cfb1f443914e7b803e00842c24e798346098c1074e7784c2083273ac25f041d39ce28d85fb070e1102738c2e705d639be03c819504c2083a116c195045a0832736c30b05cd39ae06580dc9c830d6c7204e6980f611ac1ad84189ccf0404732c0c701b92ebe5d78e638b6a170c5d94baf976216ec5d746698d3e19a2730c2f105d5397e34e8e5d85e61a1a72dc0a70049396633887b11caf1f443f04199832e06643234e5588da1062087c10f01b9394e23a80ae9ca31a843344e4f8226018a3d0c7d70f41393608080c701bd392e28c844a9c932a241788b3c9c8f194c3324e4588ce1242721c4810eb21f5c3bc4e4180f611ac20845578aba156c34345538aae154c3434e3f82aa05fc0c086a30aaa1a1a71ec46507be38ee1a983b29c730f940324e3788ca0f8c1d94e358ce20ca43ee87df0e8d38ce33683f71c6313bc717c6710f2a1fa43ed4e2d84c60842715c19b041938a633683f70bb5389e1108e258ce21c4c3e287e29c4718f42ff8e218a321a1a70fc66d07ee13d270ec487015d386e06b812c9c3316ac70bc267039d3856325865b0cc1128e25084a30049384e337828f05f20b42708c2750441383e23d847f1759) (ReplayFast.packedGroup 6 0x1f843758775085211dc408856502c604ea7f5c4770abd3fa62e6883a9fcf1ddc38b82249fcb1a3c237861304d21a4a1ffc2d5123e14b4349868f04d23f9420383ff0c253f9616a891f0a5a1a4c347826900d6142c7f2861308d2157a7f2c69302b21a3c1348fe38c1602ba7f0c7a70f8d0b6e16d88c69fbf0b5448f852d093e142428386570d261a3c0ac826908de184c2f286471fbb0b7c06a812a9faf0b5448f8fd500de01cc7db84f309ea241c28f8495099e157c71e84bc9fab01bc03985110a2e244c7db89069f870bdc1954887840e17b2324c2d7118d0b567e182d51faa237c7eb88c7110e1a1c32486570ca6241c49984d31f7a1b9c37687cf1fb719c43138660910f01b40388fbd05e21ba442e88870aae08940d3883a9faf3f5c337806f00e23f727eac06f00e23f54463866f110e19447ed4fdd910e3f6e3ed828b0e660b5a7eacfd512260c2c7ecc5390d253f5616a8fc3102219b403780731faa1a1c32486570fb6241c3ca8fb69fab19b403780731faa13d43ce87e11faf19444434fd580de01c431186370fb619c439986ed05ae3efc46382ef11bd3f4e10382e4986b19243f042d590220b5446f806f00e63efc37486e30dda1dcc3ca8fd5122619b427a86230ce10b56037807305aa231c18586930a3e3f4c489851509f613e447b8c37186a1f5c7e54fd380de01cc33684f30f361e743b987e11f96193c47b851b120d0b56337806f00e601c47e982d505ae0bdc31286930f8e1f6c28f87730f2a13cc4898fd59f96145447b4fd380de01cc39d873d0f3a19c43278623120e13d428989129fa30bbc7e7c8c7110e3f3614582d69f9306541074fc39f863f247e588f70bee17ec4988fb912513f2e039806d1f813f2603980710ee63f2449485f5126219ac2ee86210f8d3f263bb871700da01c47dc89310bf23f1e7e3885c9f7301cc0388fb89f8701cc03687bb0f4e1dd47e185f70bf624c4494866b0c9a1f1a7e3c225035220ea7e2c7dd0cc13f0e47b8fc188fa10a27dfc06f00da3eea7dec06f00da20447ddc16f02753ee62b785dc9f6f125c27a4fb5826e10a47d9c7730dd13ec602587611d8a3aac3688009038d3ebe039845b0ec93eb600981b49f5714542864fa9808202327d3c1eb1f4b0d441e48fa387363e8677c805a9f3f05547804f9d8caa06ea7cdc02d017607ac1ea805a9f3315ec2f54f97805a0ef41cd8f959df201627c9c03501193e4612e84690c253e3e0678f049f1b12942834f8b82ae033c09545678a02386a2b0c5670cee15827c4c10501f13e1e25285110a52141a7c2c0c9029f053c0954f83816e00c421180869e8317d47a04f81825604bc06b85069eff05547be47b983321ee278bc5831e2d169e2d386469efb09740574f7b8b0a191a7bcc5330abd3dde3b183989d5b3ab40e34f7588ca0eca7b9c49d09793dc624b84ee9edf114c3b24f6d82ba02ba7b5c25d0d213da634d85330d253d9e01483cf08463d9602c8f639db602127b0c0431ebf031c08280dc9e6b054479a4f5d82be03e279ac33b1e693d6e2fb85f09eb3182c3474f578aea164a7aac15d04b60ccc15683228fcf00dc3f34f5382163c527a8c151020205fa7a7c69d0d210cde12d833705053d3628d86869e970ccc7a4c25b05050c2618480ae9ca705847294f47893a1cc27a2c54909013d0e1a683989e3b057478e41c985460722729c2691ca53d062ba85f09e7f0a2c1684f3d8a3612fa79dc29d0e421d1c1944f39833206ea79bc46509153cd6084817e887310e40464f33851e3cc61698f2f8e661f6a796c7650dae1ae43b1805b000a0e62795c1c71e531c043b1839c9e4f06640de4f259d5a3bda71dc4731c753c8e19182690d1d3c3e1a6839a9de31a242f7443b811a10ec0c14eed866a0b02772c15d1d5d08e623980ae846b08e434182349d8717dc3434ea99cb2162a3f4c0cd0c8d1f9e08880628fcb10dc04743598bf208ea1abc35906ae191a3f1c69b0a661a3a3efc72b0e3d1f6601b80628a971f843d6854a8faf1dd43f047d19d860e6a38cc06d0e311f260258ea88def012c37b46ad80e61ab2353c04d0d4d0d1e025834683ef01c40fb47c5817a3bc2293c4610a4d072e02681ca8f7f01b4776475d8cde1d723dcc0430369016e024805a80af012402b405d8092017202cc04900b1017e024805e8bb719ac2ed45dd8cd617722ecc66b0bb1175e33585d689ef19b427b44f38cda13ca277c66d09dd162e326858a838b012c0e2408780da021a0fcc07103f1048e0378122873b01341ce439b809a0e6a1fcc07307f10e660268398874301341d0439f809a0e7a0e3c04b038d072602581c887f701cc1fd408580da02123dbc47d08490a7e328829e8543194415044b78c9e12da25ac64f096912ce32784b2853b194414e41fd80e207f21fec07307f90b4633782d089eb19b427a44f18cda13c216bc66f05ad0b5633782d485a719bc16944b18c9e12c20fdc07103f51ec60848f0e8e5f1f4439746d98fa21b623d7c7d10f611dc63ef87708e1f1f7c38746e58fbe1b92007c7c9001d1e3e3e4878e8ecb1f5c77246a58fae1a923a8c7d70ec91d3e3a8874e8e7b1d4439e47298ea21ca238bc7510e2d1bb63a886ec8f5b1ebc3d6479d8f5e1e723c4c7af0f111dd63d787748dd71ebc37547a78f8a1ee23b9c7c50ee518e63f486388f4b)) (q (ReplayFast.packedGroup 6 0xa3c6c7c11f05a63a1439b4d69892e134c259411ba0ae1fac08d82f71ad2192c3378d8f100221ac08f828b1e61363e325866f051e240c3ff811f1e6135a6451890310fd338629985628237415c32587eb0cde046c451828f1d1e21fa08dc11b20ba1faa08dc0a300321fac07c810520c2047c6708f1902353386051801901f204143f5828f1b1e192c337801105e6039424e84bd1d1e01dc03c8d6900ea3384008801b108e020c10e88791aaa0e1c0de50638922111a830c28f0c9619bc74787fe9b1f363c78c8019014603e408287eb0686417408d905f8ffe201c17c890282370a3c82b864b0cde046c7478872a0bb192c337886b20b70a2c74750599e32006405180f9020a228c405811b11ad378617c8de0a0af01ec03b9055894a1432829c69d100d37ce40484d31b19363e03d8f190032028c07c8105002201dc072849d0a1a363c43587ff02361a744394d8f9b1e1faa6f0c69d11ad363e145864b0cde3a3a487c02900b23b6c3df49038cb60a3c3efc29f0fbe0a9a452c90309a6243a44fc89f09a62292469c8d909a6234c17c889e91b3236417c88a49b1b01e403b8d751bc20b3c6f947458cb60a3c17c874498eb0be474647eb8fd620123eec4d30fb91fae63a87eb1ca2361646685cd10493536052827e8f9f1f3c3554d039fde12c263ac019014603e4082810b0212029400d8825039e340c63a81e31a39340e41280751a0604d463581e31985340e412807719d331cc0f18d10918704d466548958d32198a3f5c7eb0cce23323f5c8b3112a006405180f9014a0c8c03d80770fd6046c460c4a50a72143a3f5c0a3014a0c8c7b48182823701d46a682fd05f2046c46042fd9a0604d46c2411b9a9a046c3f5807b00ea01ac17e8f69118605bc6748d8909da347c6c78103099a31fc6c68d87016213741a884571d69353603b8d4d1ade05bc17c8f691185414612f819b03a1413e12c9046a09b0104047504b83e21f6c39982d0834706840d18646a093191c0d182eaa08f064c0e8504588b60d442d283a0a08716941cf50418826106481fc51505b540f603984590ec935766b084211ab940ee128814d0da106be0ed818b035d40e62a18524a06f054c057503582aa02ba819c465091940c612b8229205f0654106502d892e13c2815c56f0b1540a680c80af00ee0baa813c41f083a3332812c64b0fbb1f7470a502384ea38d2810c5f30bee10423c9c4e90f261b0a80fc4730d1d3e867d0839ea03b00a420f80849f5f17541fc412184b60c8a003c45b0baa093c05b841f010a1b14382875107f20fec003800d1f5e04840fe501b8f5a1f8280cc07904c202ba80bc5f70bd90b7e06a82df202b14e409950138e8e0caa808c0470049403e34d868ea01b117c2cf839a91db11ac476500b82b20b841308322a01339f43a45007860a0a441725005a00628642e38af6a00717342e18a12a003145c25e40e7819204aa070c0e7002603827ffc6410b253ff624f84bc9ff7098c1164ff98c9e1f1a7fbc2bf1c8d23b61ad83b2884f1bb409e436b86d611ec7dc88ed084d3fd6476842a9fe70d541c74ff185121ca414e4fef8f121f827f6c513093e12fa7f4c49f09853f9603680711fa93f461c384c29f9f1f6c3d285da9f8f0e047dec49d098135c61c084c4986b1f1c3d385dc9267127425f4931870e1662494c7371cfa3b3248fc2071cc1244e2ba85ea920f1454203850691ef1bac3f048ed8f4a1dba46fc5790049231e3c487d30cc120ee3cc87cf8f0a12ca324c7a90f561e0c1ffc7cf096618ac33042d585aa1a7446f869b123e19241ff873a8feb15e42bb80248c9319243fa853912251fd616a86490a3e1a64499864b00de01cc3368e2f09e5192616a869912661a6c48f806f00e620ec48987f5120e3edc26987990f9e19223fac83b122623dc16a869912661a6c48f867700de01cc46387cd0c92138426e84bd097e1fd447680d9099e0df407681051c8204b46b848c785aa19b434c89331153192c35846499076244c47b82d50cda1a64499864b0cf219cc70a88a90c92191c49488c706321a5c17286010bce24c47f08fde925301bc03882d70c5a1982324c06f00e20a1c148864891ef0b5433686991266192c0378073092a38bc27a483b907624c425282d50d36247c34e88df0cee01cc0368507080e23dc23e84290eee1bb47de485d893e141a41dc2d50cd61a64499864b0d36247c34e88df0fc20ffe3758fbc85b7129428442d592520b5448f885d122614441ff879f0e7a0b6c3438fcf10750b6e16a891f10ba244c288852d0c7a0b6c283492987fe1e6c2ab806d00e230d449885f50bf23f1c4944c3587fe1e6c3d382d5123e2174489852d00e601c42ed86010d1d21767f283ff0f3e1cf43cd87a70aae1e747e889311f7224a461a85fd107720ec42e4c358cda30d27f2c66d07fe1e7416a891f0a2e241c32787e09fa30ffc3cd866d0f3e1cf42ab879d186a20ec2fc885c986b01bc0368071186a1a1c7e7885d044609d47e888de9f9f01bc03882f11f9d20ee1ff879b0aae01b4038822304e620ea7efc07300e2176a7ebc2f10d0d3b4e769832a9fab09d4111481184d2184a1ffc2d5123e3f547eb89131f0e0b6e1ff88f71fbe241c32782d5123e14b47f286930d1e177c2f48fe91266194c343881100de01c433782db18652046037807300da) (ReplayFast.packedGroup 6 0x127428d8fd0a1331f34390829ca12f37d46534fa3801a000c7d15095805a01641b887550d7537d61e183cf1be9424e35c8759073142462fe868685830b04333508f857a199a79dc2891e7542363908747211709dc19750899d160cba7cbc34d1f2d421e1778344a10b015463f508383be076c6d550818bfa166a83fc5730b5d41f634883330ccd41ee35f875f07860e6400280588d4f1a9c0e35079842a083c83bc29120eb0bc41735073869a0ee41cc507184a6071a837ce5b076541b62bd85f2a0d710d4834c355082114062808132a02b0c2c80a5067833e073a832c4ed02450c0e0a682550605418625383630c8d417e1c680430b31417623785e506c6104a158c5330fc63da434d88d719c2157c78c82b1093a195c26784bd0b4e38f282cc7c70f4e175a82bc7a70f35401e1779006a0a7074400d80aea0970bbc3434ffb893a191a72ec6a31cb93fde01b80668d6f18ac31686b69fe70c3c42b4fa58aea3d047fd85ea9e63101c2244f2f8ae6164a789c5950b26011c7f94ead81063a163e38773085939463eb87b69be7180c2b885d69bc30ddc1c280249b1f004c7894d8d834a231e32888c69af336cc6e285d51b9935de49a85bf108535be2e685bb107935b62b98d51875616ba6a4cead00b5350628f854e9a770bdc3484cfd843e33f2690c0a70921346e0528ce78036073a1c9c07b00f23d0403a801d002217dc1c94ce5810604f2482cd1f1a2a04d466448a38a22228a223c2f71ed10e4e224844709120e4a479c29f0e521f5433048d985120a7a46bc517126520e62e685c31071234e2138670918f395c76548318b9a20c240fc5cd103d22962e6883e914701ec03b852d0a150ffe32584d30fc21aac3c483fe91370fdc2eb48998e5219b4338488387ee13ba3f5c4d50fbb125c259461f80f601dc289861e8ebb1a8433146b789660a7c394878a8c3f127c28642fd80220afe00d81b48237395c14e4105814601d400c807901f21fac08d86b70fba041444f82fd1eaa0afc4218891102e246408f875d034a069c11a886685fb1f743f5811b0d6e227c3378e51102e22bc48c828f023e0b4c39e82fd0c3e19c217ec7eb0d6e046c3ee8e51102e22bc147889f1b1e2462082c019014603e40828e5105fa205a42bc69d0d2521463d6854e85fb01d403b8d411ade3c6417e4105857e041440b47dd8d6e046c3f58019014603e405283230fba041444a8816901b0a0c11a47dd8cce1f7440b4801913e24623eec077113e246408f8d6e8df719444484105821204143ee46b782361fac35b8895115e0be447346b78d3a1fac051801901f2046c44f86b70df6047c17b807b00f23fdc457828f1ed21a44400880d10ce21440f889390c1224d47a085b5125d2146337807900ee0b5c6188f2e901b249c053807b00ee203449c884b0bfe23fc24783f708fa35da425c2f300ea004403c801b1cbe3e7411e480d80f601e42fc85f10c76397a403c7a70e712006051801901f23fdc17b86910d26132408d89050ff7210c3a2c5c7125d1bee400881705f2201c8298ff68d6f24644518de105f2391c15f88d682371fac3378019014603e4325811b0d6e0bdc3fd88c710960b3c08f8851113e3da43a2880d0df6220c13587c7114a155c28d8223010623ca428c89f10ad212e05187fb05ee19dc32580a500ea01e403b8f690d22180468d82810306212c28d88d31ada35ac6738d5104360c9c428484b91b219bc053807500ee123c44d884b05f2214423e808319c9212e425889904ea11f44054d1b8146006417b80f9014a09fc37dc6850cee1bec084834491a31e9c2ec489b91a20be444d4d1780f601dc6bc8d4f0a9235da687c23b19d302941414c7388ae3e92463c11b0cee1adc17b86910d261324463890580f219f405380a500f6006400d8f410c260a6c481c5730c8d231e340807900ea1a1411e88c38022006c0dd48c19fc2176235bc6b70ff717343fd480b8f8e1ad430e46b78fd61adc44f864b0cde1ac4338872d0e7a0b4c08f880b1145227e03d8077118121ae33786b0901b1a1433b81051e320d0a405c65b054d2026337904a8fbb01d403b87dd1a2d1d1682c87448d6f0a3c145886a85ff0bdc349411b8146006482b87eb01f2046c49982ff1146202c1478745101a0bdc40488a50cb61ada406c0a30032415c49980f9101a3da44528d1b110701e41678d3a901b01d440687dd02fa22946a447dd918634823a2c7eb1016228c32d828f014a028c03a832311ae0be43a282a711860b4c39a872c85ff028c08d89330fd6029417f83230fba3da444147dd8fba227c7b488d2913f417c08f880d80ee345a3eec65b051e1f7440382f90d6d0bfe051801901f20bfc404c6a302fa338217fc11b0fd60bfc00c89331e36202408f807700323c6c68a48099002203440484d3113e0bdc6c6489f8cb60a3c35b42ff823624cc3f582ff1107200444f87dd823e346a17fc3250146006449980f901f6029403a801b00ee37cc08581cf0fba047c68d88c7120a220c26b8cbd18e6240c68780290162016417f8eba918f047c03b865b1266231c674882e9a3701dc68d48c789a6231c6b447dd8c9619bc40687dd101137ce74282f71e6237cc08f80771a293cc603b880d023e3452742c65b051e3a146c7880c9d0b0a3c742865b1012134c35bc2a70cc21adc3ea4e858cb6))) (q (q (ReplayFast.packedGroup 6 0x11dc2f18ed50bf2106c07088748bc701cc036836b085211dc21583670bb63f2c42c85f90d0219d403780710ad2131480081551d46127c70d8ce30bc6337a2f0c36b0ca2178439885f90f7a19c43f087171fca214a3dec5db06d6178439885f90ffa21642fa868100e601b4336870d105210ac1b3815b0ace14b43de812d06da0324261890090531ddc38b8fe510511ff67e587770dda1c5c7df8fe50ff91cc62f085db06d6204c398866d122a14b447a47318bb60dac32886810cea01bc039806d0ce21f1c376877302763efc21481630e6221622efcfcb0bbd1c36037807300e230dc2f18c328bc3176c28f836b00de01cc47185f90bea246c38687150f2a1dd42798fcb11aa177e2968858826f0aec09b836b0d0219d4039806d109a232446786510cea01cc03887730f8e1a3c2ef85e1189d246e0368071109e220446d484d919e176c1b5841b0cea216423e884c919f176c1b5881311c6233c47ac8591f963ecc7df48cf86d61a0433a806f00e601b42af856308ee058c7da48c99fd610a2444c6750d1d213634785e100e601c42ef860b091e379a09bc2bb0bb60dac33a813710b23f2c3bb87730e2e222445b884d0bf2232245bc6510cde1f1a426c6510f8e19bc46485f5109922261858692909b01b403888c51102213209bc2bb0bb60dac340867500de01cc036855f0ac611dc0b184290eee1bb409b880f8276204a09bc07300da0dac23b84290eee1c5c376806f00e217e42fa8137101e1ff4440c1ad044921d6048807300da01c466285e319a1218643a885b0bea218243ac5fd0bf224aa42cc06d00e2248c2fc85f510b221d448d48779cfa0a82429c51f00de01cc3ba879d1f9613cc42c88298a5a21523dec8291235176e1b587bd0ca219d4039807110a63ee42ed85dd0c0218cc34788770a3e19ac3e38e330ee624447e5852d123521de33a868f0a3e19ac2fe87c71c661dcc42a8fcb0a5a2162429c66b0ca23f823dec66b0ca201cc0388fcf00e601b40388e25044618643e3877308510dae328867500e601b403887bd0bea17f42fd88fb10a619ac7f085db0bba180431a869106d62026712822286d70bdc13a88cf10120daa3dec7bd0ca219d4036807111ea17fc2fb885b125619ac43b822304ea236c7f0866b00de01cc03885db0bba180431a87db0e661a4416b830b118921de3358e24905314b448847bd90ee1ef42ff85c7105121de038806d10eb06b411287111cfa1c5c3288819853a18c433847bd8b8e206227bc291056d0dae18588b685770aec3de84f710ea01cc03685fd0bf217fc442888906d621da398c4770ad113de15d84f710ee17fc3de44f789ee34ec44282bb00e601b4214876f0f4a3ee444485f90f7913de69d88850e6221dc23e84f711011cc615d86190c9a01cc03885f7111219ac7e744f788ee13dc34086750e6134ee15d85fd0f7b2114139881c8e6314a42af44f7857601cc036807110fa13dc43b87bd0f361dcc21486190e621e9c83e473190fa19b432687310fc11ef643e8d67110234ec43d86810cea01bc03984f509e6125428f90010abe0f7c267473189ee21dc340807300da1dd43ce87bd085513de6b3888110fa34ec43d86810cea01bc03985fb0bee1cc42448885111212542af8fb90a3e1eec3ce84f69a7701bc0398fb70f361e9c69d806f00e63edc3cd87a70ee60aec0368071085610a41b6861920fb221471485f51111359e43e806f00e6359c3cd84f30a3e19d427a8495099e0eac33182d50b76223a6b3c7730f4e3f2c69dc8770bf617dc4428fb911111ef6037807306ce0db443d87bd09790aee40e82bb111217d487347bd892a127c27a887c8577207415d90e910890aee3de888f0576199a3dec5cd10390aee40e82bb0b9a223a280c30f0d210aee10b806d00e234ec15d85010f7a1c5c11145018ba619ec33a806f00e601c42ed8df30bba180416a856b0d1e41f434885ad02c20c2c1888e75039e067c6b3801f0a0134ee33a806d00e221c411190eb0aae1d2c69d8328a1d72074039806d00e21804874884504461c343d285db111217842ef82851bb543a62fe90e78b8e2212872c25903a9438e17382ed05e239e2870c19303a5437e2ba85f50b29408681085ec9f470d341ce4279843209e2353cfa30d4d43762528539099d436e29c82daa1b31a6c34950d7808603925afc5c30b762d7a5f3c5c30b762f9a815c36d2055433e2e290cea1ab17142de85cb17d1434e2b985aa97472e8c868c5bb0b9a292a5d1ca4d0b7e2e8a738c2eb045239c25d0d0cf1742173452450cf8b9e172c53550cd978e0db45d950cb8b6a17142e18ba2973f2e842dd8b9e81af035c28050c9806e031c08180de837306540dc50c7893e1422862c15b01cd430e3238357218315fc01250bf8bd2410273ac19b1ce940560ac82e104c20ab406783230266129480a84cea17b005c06e4f89818e0aa47c450bb840e08da85cc1811cba05fa838c5a520e1406e28d84c28aa3406c2a842d98a0604b2116c2d904593de634d8f78a16f09d419746a980e2064435450b58c82130a850c3c1214142ce10f8086a16307c470950af8e520a82856c3c507a232ba855c3d507ba3812854c1910f911abe12586aea14f127480050a58c121a42851c51b1ee51a7e34f8662a1430eec658509f8ae6165284ec51b1265426e1de8df89fa3) (ReplayFast.packedGroup 6 0x46e613a880aa36f1e5427851b588fa18728d9cde10b2543e614390f8a36309cc50c517b861645ea8d7c4a50c8d46b62368412a35719ac35851a98ae6467a8d3c1a714bd46961d583eea3470a2474751a189b61ada352c6a50ea60dc28cfc3ab0b554676278919b8a3e1a4a8ccc289054d46160b8832e8f0f461427744b1892e0fdc268836908f212c421287730f0d38be717902c9f8b125c70f4bcd8cda19ac5e649038caa240a627cfdb0e520a74318862d1f89136626c9194976f134c26b84db13092dc6336866b176d136626a84d917392d9e139822095bf2ca42688b12959b2d9c5b84ac995922b4c57984d115c92b265668c4f09ba2b22566cacd09ae2b7a5b3c4dd16cd465e58c84d7161946564cc898909a22642831c07500f6029c8315193a3020b928c8c47d08fe2b1a8c7c5710c0617628c6c5cb0b7a2be28c5c5cb0b9a28228c4c5cb1599461e17382e900f246028c2c51f10ad460e03b807905d1460614b8299004945ee174807922f53a3e3288e8ea0cb419420a517f8cda19ac5ec4fdb8faa3f6a859d0b3089145f612b820ea2f71a741858e8305d245e61318690a2ef0b943988646a2eb1f6c3ca8e1ea2e711f42a55171870e45be1aa8412a2af19548ab516d9e8e1242670cce109e141be2bc857320dd3fee2fd8ffaa2d706640da5169822e459e148831905cd4596148831905c9458e0d3910ea2c3196c87651238cda448a8afc16f22bb452409f51478e42451c358442988fa020c214515b8ae6165a8acc025052e430a8abc2970af2191a7fec5131ff9455610f82a0a2a71274267515184ea06b479d4d679ace189c31888f285ff19dc17f514f82de15328a6c16b0271206637386ed1cfa20628a5c6310539452632886e70dda39f433891478c620a7a8a2c57f0c8d450e0d681ab140544ee320913aa2830e24225513f85d60b9c130820e9acf192c6b3513d8c963f1289dc1cd0b6544e632182e4a26f01141c84fbb81063eea6b3d0ed0d5618b46b351358a26127c899c0472263010c261512f8ca23fc2896ce7d221d44ae32886b0a2530a441764f3f9e7e133a893c1cf0b5d44963278e2ea247125c681512186da3f2a88fc11705d1447600f820ea23718dc14e46398512197431c4aa78cb22a9a578c4d315e1237e76b8a568717166c2ca838b11bd3a6617b8e98a23305bc1975117834a165288ac5050c8d340e3278d02a133426470a511385420a7c31b8589096944461d584cea21f0a2414e50afa15e19c2886c1ad05413fc67f88670860b0bbc148830505cd442e7128224a213020c3f087750855441e01f808ca20b0a2487c47b582de3a323d9c7b30f6a1ca43c490fd0539440e1358236a203134c35b4fe788c6157a35bc6b71fcd43fe1b687e10c5e0a7c3c490fd8c6e12d287dc07d047943e60d2829ca1ef12b40948508a1eb118c20950f380fa08fa317c7270e521e24338862f096943c618c8692a1df338425a50ed8ca23f1225bcfef096d43ae1ad846b082543a61f3803b07dd439e3009058a1c739841728159025942661449098a0b319ac2b79058a17f2d944fb811f17b142ee2318490a1671064231844aa15705ac2a8494382de250a788c07b097a12fc1aa8f10a143032406e507d8c96193457b507b9f0a158a832c0ab01f1410e12b82149e7f19042d54edd9dba1982748c69d0d1d30d67488f3e8c4319bc2eec65120b50dae1b586210c46177482b84f486d71f6c61a879506d540ee1b183550b252e6e26984d7173540e632084ce9ff70dfc7974feb82ae033c0964fe78cc21f34259c7210f0612ca7f0c6b311b1215e18588569f9f05bc09f4fcb9fde12d27dcc02505323ed625486469f67011c0dd4fa782de23647d2d009065d3d9e00b81ba9e630eac86e4e8b9d160cb2769cfcd1d223b2a73cced31c2939b61c58e2b836616626f3c671186a1ca431a829e9acf39f414f4d3b8c96193c5724c358cd630d266fc64d19bd338e0b7813899bf19ac66f44b38966338631b829e99bf15bc61a48d38c9e234a627c4d109a62b4a61bc4d309aa25a2619c16f0aa1305e22b8fa6923711bc85f4913817a41ea488c04b20750b7e229903882c3058416f49018c86438a47ac5f92175238e01790b28d53012c35448cf87924282464c3c9215521d63418fa490b3052c83248558a2a3cc2429c6571ff506be01581ae909b117c821482984b640da409c69b19c1203e05b8f6683ef09340fb4527829a149a0e5c24f03951ff60ad82d8872714641c947bf81621efa3ebc2ef1cd9140634e85008eef17d448940d782b6035a116c2610459159e0ad8566887300f421c47318bce39e2386c6990d21178e12f8e2a8bc31054209849f06aa130a2efc015002e083c05684128bb71694353436b8c6613d215dc06f00e23f3209bc2bb026e17841b587770dda176c409806f00da04f21b5c5db00de01cc28f85e309e624542ef836a8bc7176c1b586810cea01bc039806d0f361e7c3b986ed1f9610a442c84770ad2058c40745e1826e0aec1b5807300da01c42fc85f50bc219b438688551222178c0d6836d044a1cc4215470d857604dc2f0870d0bf20dac20d807300da140c0488c168f7b0b841a245e38bea17e4036807110aa244448081ad1fce178a398c7170eed178615d86510fae19d434082bb06d604dc2f0806d00e6176c7e588590852)) (q (ReplayFast.packedGroup 6 0x80c73052c38c1216aa960c68109794afe01e808ea5574aac49952bd8bfa3a8295dc6090a014ae633686aaa56f17f42ca52b58a360e1c25e48eb91d600927bfc4751efd374e29f86929ba318242d64dbb894a0d82152c1c30549001e6e88dd31b76001c67b49f18b8627c2959c6570a261a1a958c51102594abe3408685047500d601a808e9ebf127449984bd008a3d7a956c8d70a2e4aae02284bca22b445417540d58bf2081c17482e50c8603543fe85f0a55317ec2cd52a7819203342844df19be2168c6df45db88be176a77ec33b1df94a96058805aa3a7474c30952a384c60852950c1ef022e0b3c1748b529c1338240f381dd1b7138266d581e11b3d375634e8b9b0d250dae335836a9b9f193c3584d239a46373c2cf8dd49a47168c2d08e089a3334646674d119a22330a68ec01700c9346669181351a31344668881351a394a7e6668cc3199e117c0c5834d07721f4294bca67252e29ac2da8a6ea53b29ac50c81ad14054a6e0d381a915ed299e2e685c30b76299a94cc03922d54a5e2e385bf17d1339e67380aea52b00ac02c529384ca419a948c01f01b94a3e3f480dc841b068c106450388da140c8344f8182b20b847c0528d88da41a2945c4eb025939de0d18e76a5130d4422b839aa50f00a402c5285815612328b7c46322dd4a0e0418958a5030a3c169527f82b604aa93ec047004a0dec7cf52098046008490449eb807206ec0da89db8bfa164a4a0c9eb128205c44ed425f8336097c0e74fb1806e038a005cfb10736002c00687c89e8b0efc7a2527b86c614342848597235b0d548d6526f8bea49ba93cc4071f5549de288852d0a1149d613381d49fcf14ac7f38506a157144c86d4f9f808e06f21b1c6410a1214341b191ac91a311b4208476b8c9a2342385c66f215507ee0278ab683f33e7c23284ce800f1754124845b083e001c10d800500060fe40fc870b0ed5001e20f821b0baa0924061845b000e021c36287050ea207ec08f83faa4e71174839439988ae0d441cc4f6587a610847b25271819e1ff2937c5750bd949b623e8722a4bf497c3a350c78a26431a935c30f058d49a617b919aa4cf02ec02d52658702498e2fe8f2ea4c315ec443525f8e6a497614582d291e71384479525b8ba6184a152c28f0549496639a82d2a4af0a3c17c82a49fa70bc47e9523d86163d3a443c5f9110d41e61c08f2e9cdb098c0d190789227114448949318bfe39b247ac5fb1261238e17888f4816b02d447148558bee215291dc511247541f62fe923c888b194483e4443888a1a0422147d18b4a1f448385255879e00b402c4fa59f4a3b328aac6b10d561d1c73e9155065d12de32784b6a4a709ec05742b18a2e0ac2928c5330ac1493e3088690a49b01141c7524b9d3a492673f8ecca2f31a44131917905d20354096524784ea0cb25ddc2f71d192e6e1898311015d2e3e5cd8b8f09ba2eea922c22906660ba2921c03b00cd49062f685e30b6548fe03a807b08914876464921d196523ae5c88fb48fe315dc1bd85928fdf1fc426e84e10fdd1fc63f884e311d52c2624b84b495bf2c2456f523d8af206c42ca422183e2088291dc52905b548e624e90c2a46f0e1c225523586f612842614da780ee01e41754cfd9bae33f46d3522580f64892919c2b701de0b2a918c25704ba17b2917c1f105a1482e2ba8595241648b60238592a45702a413e51c78c86065c8e3522982ae033c07c522782b204ca7d6c01f1f5948961aa8024a43348645a184d7169948662699218a447098410a5221a42a29f28cbc5d503f10d861b084109613465c26e8b088d671acc14e4d3b8ca234ea90fc26503a148761dd8cb6961b46b42864b0996122c342698b12a437293452b84d114c911e65268a6508f2293a841cb910c8d07660ec8c8d2106367a90cc4dd167d485e0d38ecaa42b2ae40f88afaa4270f041ed8ca6a41715d42f88edf0b292e461498b908fcb01043f2519581560eca0ecc1d924152e4614a8024971b099c0e849839722260c2708b8c9723136c269898489b313648ca8b91177907660f281d9192548466f0920f89520a54323520d899e2da632282b695bf2b7c58e4acd959a2dac5ba84d116fd2b3656684d709a62da2905cdb92106327a904c29b06ad481e02280e28fd3032c3f452058156061255bcab71b72078c64f4365894e0d92901cb270b7e287a900c0d10c8d2ade0f081eb1925281e55b8a0703862a728ffcac504ee2862184c30706113d767ae84cea3fb2a640d68af8a3f736bc2c48df6a3f315bc2eb51f786323da28fac3f721cf193487387e29077125c41d84f0a36f46dc3ed5179863645e417251f3890a02ba82bd0571c3d046e326811aa2eb19ac8ba50c18c8e15f486051f186f2130a8f7c89515e547b631b84f0a3d7011c79351e987560f9a8f3c6430b55479629e868ea3c707bc70851e1a36e1c7a896c1ad2259477e17b9022a30b09d48c251dd8d62476e3a390b6a3b315bc2ec5049a09244fa8ebc2890cd63a3a468c7c70ade23428eace9320120a7a8e9c4750d25474624180aea39f0e9c309411b835a046a8e6c3671ee53f0e7e18692a3970fdc2124e598cd6193c72c902aa393099c83351c78b26011c0da4b9189be2e423a5c6b50e95471624780ad0501470e1318f4ea383173450d51bf894e0e8c1b251bd894e191a8ddc4630829) (ReplayFast.packedGroup 6 0x225437d4007912a16e400387030ff6200447f861f123219b449388f107ee22ba478c07b08fa31948e68e50907b0e047b948019e6e0f7c7b947fb8e0616e4053916d112a01ec03a84431ce60df449785c511e116e644a8703000e243408789210ff6225440086fb112a001c5fb83ab125e16e449a48018e06348408788950e06001c05380a5075624d430985b50d1e24bc33b883c8ff724e405380a517f6184c47f89270ff620025fdc8ff124e01ec03b8bfb0d1e19dc28589190ff712c43fd4bfb91fe249c053807b126a227c48c83f7091e180c23e8e0c97ef01ec03a837f088524862668006821f22540874901843a086c69647038d3e1c0a47cc2ef1b4d23861878f68915f043c49c47fb875623c23a2c64d20b1043e08788428e0735dc00383ab0df723c42e7884283f701ec03c906c83db1ed440b4007912a001a043c1e303d607a46ce4007800e210c0f481eb03c602940088079003601dc04388cd03da07ec8948bf704fa06d46ce82ab1b5507ee0038843010e23340f680a7014a028c67382c3050607ea0f6c30b2621021e40b8843021e24e400381e903d6078c02780a50036021c0e881cf0ff615cc86981ed0e061d1443382210e2239f437d47458caa007400885fd05e639742c985190a2e3fcc1c7855307dd1c0e47388911d961c7c39087330e8e1c0c3a2844724b91d1616783288e073b4c08f88a3123107b642181ed124d1bee765889083db1bec300866f0b9e23c43e38ffb0d6a46d447f411d8cde05bc844410fa6021d12043c817000e07b408e8703010e01d400c807900ee355c6778d9b026a35ec0878d2e8e0701ec03a801900ee368c67c8d61026a36040878d34823b01d400c807719ee357c6d081351afe043c6994087800e07b403a80770792021c6788cdd18120b3c67a83332592239a043c35108ae17540fa81f103e601240358077016200a408e8d651ab2354c38180870d92217e76283988e07174c03d80770836107c6ae8d63261e163c2d78f90823b046408e8eb083db012403d807500d601e403b8dc519e6356c6e18db3016200a408c811d08ae0d440f981f51d61001e0f68703115e32246bb869f262e3a5c05380a52602184c00d81d100ea00640088079000e20f4957851b036a03944808bfb10bd20f62fd8c6e800f006c05281d1014e123c003883d11c2248447c827708fa3282003c00718da325a637d06306fe48fa003c07918de01ec691807500ee16842cf80071abd31be63785a10b3e36d2637cde50b4636da636c5a319711c0e0f68703115d2fde03c807705223982381c0a505063a5c6bb41ed915e322405280770ae616bc0e08bf704d609fc14185fd1d2e0c1484f8843112223340d281ed0e063b2a5fbcbf7260201e49898c6d112a24e442188cd10ce09cc0f88c9898db4c4c980807500f217f411a823b034a19e43318939119a224433588c697ef4c0403a801100f2019498b8ffb1272210c47f866b17ee4c4c4668c6d10ce08d46c6889098db01ec03a807904e607c467d8ddb0842107c6ec8e391bb92fde98b801100ca3fec47f8063260224e433580a504fe0a0c1798ff305720c3c34e88910a3e0d0c328816302fa49b449348af915e2fdc6a64bfb98ee168c63c4bf797ee0414185873e97ef33a4457cc89115e2fdc0828bfb014a006c0eb8011036a0c2c44a8843058638225fdc07500f217f498d4bf7a63a3222480c07500f231bc4808c6d043231c2480c21b043a322a457cc89253237c45fd88af020a4c04052807900ee0ba44808683263d22be6449301127219ac47388af014a01e400d8077126a075c5fb8c7d119a0bb417488910c861a0c2ca81a51fe131f663e82f90b4632525fdcc89014a006c5fd8573224d2fee3869301014e02943094bf797f6168c5fb4c7d80f201dc64e8cad18f94c7e3e1909e9be3225494c8df111cd4a6698881049be3210c4578655064a4a6446682f91be14a6605180a7014a339c03c807705da1cfc1618645253238226f8c3250146029c0528ce7263a24d41618df0a63b028c05380a519ce41fa98dc2f1047524062d88077120216ba98cccc10b12333298bc011211e018a98ac4d512194c4e03c8077063244a20bac13502e94c4603c807726211cfe03c80770e7d4c4617782e8991322543fd4c6f98de322410f8c98a58715ec9614cad859e32b22dcc5b910854c3e00e801111fe0e541fb861f12314c36252850e871717ec1c5530b8046008414d53098bf6164a85ac51b070e42d447a527f804212ac7d5927f0a0d4c1e178822b04b60bac0ac80aea60b0bc4982820323254c160128129230d1ef617887bd04754c0e2ba8021040e0a644438f411cc211bc0948410a60301e403d8f409c5717f41c68e2aa5ff081c17892fd811a08f297dc579036223d297cc2e30c8d4bde29c868ea5e74bcc57252f58b8616ec57a52f386da2b6a978c63f0cfe369c08252ef817a02ec62c52ed899a0fa277cc5cd14210e7e77c839ea5d706ac4d752e99df20e62973c207200d390e7218398a5cb10d41ca52e387da0fbc970c4371f51495605e9254a5bf25a40d6899ca5bb170c4a952db87564b6632a8653252d4b5e0f882d6a5ab17e4969c57b0bd94b4681d8412a59f0b8c2b39176a59b15ec965c6090bd9440e17c8e13065207bc88152c98cde38d22d9c25f0b654b1e8628506a58b)))) (q (q (q (ReplayFast.packedGroup 6 0x1f2613f8cc68f8731ac05481e91982332415787c282cf02a407d8c9518d6018c00a8cc902ce330c15781ce82cf32546358113197e055c65e806f01f6018c01c8cc100760504128818b2632077464e87c902ce26ac8ad89ac993b325463580fb00c600e46608113197e0774034851f0156028c2d18ccf07c615846ea86fa99331e8c3af4c9599aa03f4646c151197d322e114827e921b001c6458ccb191a24346624c91921e097a645c24704aa322a646c243049e322e6638cd908d23bca644c44f069e0fe2643c4510efa3b1483941138226243c7644c7d87c6347471b4c7988ca31de30a8cd298e33bcc637c617198d0f1638087631f45044e66183c519b2044c78a806900c6330401d81dd19aa185494f8c6d87c6334a1e2ccc318da331c1e28ccf022601a41f189298c36334a1e2c11303c233544948cd31c7233341a683c50b46091478a8cc103163caa636c25d13460a0a604c3b507aa0ecc1a98ccc97f705145fbc2b519952ede2e9821494730514123876492930424664483f848a092c6638ef519891c1e1ab90108337066c0c9823519a611440268217129232fc060870705e608f433a883f123b0ccc664483f83363314038819d0312007c66582e506862474126812b0d9e20fc65e47078336064c3838234935333146608cc7046a08640f389fe93470cec664498f8c36331a4c1c0bd00b525266648efd1277185466c4929872e11dc49483e700d2044e0898cc8925300ec7278cc892430efc66a491d828a052465f8cbd055e3e3a487c2af1991243612f82ab199123c603890a88187030c12981df0786176a366c42f22dd00262d080090d991f462668cd6801300040048d488d53014466441db878a33520e5cc6b02c30f1c66a405180a232fc78d8109019e32f40a48eed199501460a18147028a32f466b8ccb099230140289293198501462669015198a333c914810b18d633541e380fb00a21a3466c405180a221340028f9480a3117c2d2819100e2094c0258c050fa20e6c0ef81db0eb61d847628763198e330475586c303960a8c02886d111e203ec0848f9700b232fc66680270286051c0a28cbd19ae332c03b80cf099206640b083570049014605c8051197e1aa40628f1a91e348a465e81431e6a32fa477c1dd19823d4c66448af821633221d0c5a5069a117c1d048ab925249721dec3bd19660f0c70343bd876e0ef465d44d989b2260c5db84e309ba263a452cb7b09a62dca412c2f11049222e4458d4b0842334a445c423083a334243cc2cf03f9212e77f8c2a908f1954290483f8dfe07da41cd10114c120d6058890e906300f4072482b8082195432b882a905f0114072482b86aa4b92366c25303c61b32413c82703c6077464648279b3e07a464948259cc20564172481f82b613ec097481ba38e06da3f6c1dd03c6323a37dc6fb0fda05c40b589a28fdb28e40b489a88df725444a4816f1275021e3f680870df61fb40438c8a8fdb079c0f481dd19211bee0f08c868b7300ec0324433886613e49464425a1fa3a3a1c7c16f1d390a061ef8592800f001c41c85b92602109440f80a5105e1fb440d828126261bec980841b104a001c336864b0d5639f42dd85cd104e15cc68d838e904f2364455438f8cda192c3558e7d0fb61e943ca83f70836007400885ad20fe18042eb86330c6a13bc14e851f034a16542cb86750d020d9c1c783df1ca2157c41a4825908e21cc13a8878903701dc3fdc2ef22f51fb637d866d000e10942dc864b0fb61e9441785cd014a209413f80070b9a1fb40f8881a8fdb1bec1fb807b00f238a430b8dda8b73109400380110036172c2dd85b9036a17ec954909f06fe23ba212c0070fda20fc2fe881f26021bec336864b014a0a0c3fd8ffb1e5e0d9c2dc882707ee1f1c3b9842500220064072807b0c3634fa413c8a5000d16e62dc80068fdb20fc40f86fb0fda1fec7fd85fd00ea01e4179823b047a209c2b984eb10561a747f9830f10960d0c2aa851c9057029400d81cf1aa1209e179807705724914082481f8fda029c03c801b00ee1c0c41385fd107e1fbc1c0848f103e190c73080ef0209209e41880070b9a004400d81b51ade20ac413487980f601d444588790ffe0fdc0418d00907f001c41885cd104d20c62e58006905f001c2e69301107d1bee44f86fa903f165c4f583f08fdb001c3f6881e90570e048ad47038bf61c0a400c1690fc21bac09c47fb9ade001a3f9c3811e5e1a047b947ef87023ffc80047ed8fda359c00347ed800e17343f787ed09b620ba3f7c0070b86006400880dd0fde1fcc27088d712391fbe49985171f8e1fba381c51b070e48fa071c27501c51bee41880068b731734415410f8a2e35c2071c64b2111001e0518703112a249c003810f123206043fc861f121a13540718d2902d6205a071c61f00320044071410f912a043c40b411180ea01e41ac410f912a22bc44a80070ff21c0c493816b0146060408783f711fe1fe4493816b0146060400c801101ba427498a8d28821f01ec03a8019002201dc6a780dd1a49001e44a810f1272001c05387030ff6123a003c5b90df622543fd88ff0e06249c30f89190cda0fdc0038fbd06ce0e04497864d1ca1001e2dc86fb112a001c40b86850d02187c48c8703124e01ec00d84bb07e204440868d17023e23346d386430b2627ac8fd892e8df7) (ReplayFast.packedGroup 6 0x3430b8cc704b6332c12b8cc5059e0964661819100a202b400780c500421bfc36d81fd0246174c2ea809789d61064668409387ba3352028c00d015a033c65e800f0032024c0a581430292335c65f8ccb1ca6044c414826519b231ac6638cc303be133466781610bb5003600c8009015e025c665809b1986033c0688051001a02640f08cc719923d541998e6104f9026604d8cc300a2003466280971996033c65e80d30132333c238846b08e6335c2878cd119b2052c27685d50316297204cc09919a6026c6618051001a3314226804b019e32f4037800f0396336423a846f19ae33440a589211df5072e0c8844d019e32f400790710b4a1c0447887630296092c66b835108da334204cc051001a331422680971996026c66180cf197a003c00c84651e3a119c6678cd919ae16940a588f080a3025c665809b1986033c06980f10396334c23384630a1e014465e80f119a6118c668846719ae13b42328cd90b62330c0788cd308ca333c2d28a5a80a307846638f4b1991003604b8ccb001a33241568050801b113404b8ccb0136330c02580cf197a01bc0078f070daa1b4436b86df1d563b143b6809919b2076c2358463199e334c2d2824b001a41c40f08cc7123a0a0a125c44d12420e6a0edc0cf197a01bc007844d0136330c0258f070dbe1b5c3b6809919b21b4476280971996031400f8cd103160854166885919ae11c466785a506a2076c1cd418b99a23364226806f001e012c36b876d0da21af476285d30eee062c2768cd708e2119c6678cd30b4a0d441cd847b07f1062e226802100260ff41fd8351069e106c6678ccd07220ed41f08c6b0f86078c02f4099889a031400f847308ea11bc6678cd719a213b442c83510131025e04d8cc30096033c65e806f01a2003c062801f05ee05240c581cb04aa1b7c04b844d08e611d423786d7199e335c668876d09da21641a882cf04960ff216fc8790c8d09560c581cb019e32f40a4809b1986012c037800f00320024783844d015d072e00c800901e202bc2348cd28317033c65e809b198600640048cd9031603c40578cd308ca119c2318ccf19ae334427681ca8497174c04f8cc48397411464c8526831733640678cbd0292026c661804b00de003c0c581d71e0e1b443d18ec501d6092c66783a1109a33341da92430395092e0678cbd0292008400c8009099a335c66a852705be13ac2768cd319a23dd48e88e40831733640678cbd02920bdc04d8cc3009601bc06980d1001e0314010801f180a191c2bd809f198a0644167818b03fa175466881d71e0e1b7c09184eb1caa1a5a0ebc46108be335c2668cce831701bc00780c50e121bfc36f86cf0246117c22d84eb199e39a4668409f842a41d4107409b921e026a04cc3fd059a2eda007c00f013e2fdc14a8099180a09541268cd9198a179c7da409f801e090404dc01f039d02660078241003e073c007809919b209545fb4099803e003c120809903ae301406780d3056a332c73687048133183c120809780320024057400f8012006412080af1986094c66c846f19a211cc667835108ea335c41f8cd3049633141228cc704a2332c04f809b0132025c12080c5003e182c107821504520b341708cc1197a062c27688590dba1b8400787430056148c6358547060120fe1298cd9001211a441f487988de179482047c381f6335407e8cc9197e0ab477647b1829a01441568cca8e3b0a4c89d91448e0b0934662452583be499a22ec473001209741c5c007015d07de12e8ec682cf02e407e805882831ec46644057849e465a004c00919a6015c229871c80af07dc0048cd301e211740a88cbf00ae330c025814104a23c1c379815f19ae151c1c5816702ed0e2e0548325064e0a0c663416782be059c66b40f1817a03040784301822632fa04ac5470a49002602b8cc3001231ac477800918d6332404a8057198605747a9810b1996330403182510316005c18081c6812b1c043b18095001231ac02b8cc3076a0f8c1f28ccf199a168c7d143018b3a168c71b8cce812b00246358065002e004c7858e39263233340519285071629241e88cd480170c941804009801202e46464009812a015c66181e30282002466785a30792002c12881f6801332540048cd100e6025466a80571986078c0af8cd707ba017c35e891103ef0574665400980ae330c0f18095028207dc1da83df199a00b40048cd90e0a092c1228cc5198e17a41d58f908e0b325402b8cc300960504752845d80de055c65e400983c6094c00441f786b6015c66181e302be02ac0548c0511da16740fb8ccd005a0f5402d86b91d6e1abc662845d1cd2410425281270346085222ec57b0bd216b20fbc0ab03ed025602b8cc303c602ac0af8cd708b2334404a83b507aa33340fbc42f091902563828cd9012a057c66b845d199e07dc35c8c9500bd1c16230871c83ef1c140ae8ccb03ee1c760af8cd683ef027c02b8cc30156147c22c8cd106b6055c65e90411236174c662819110f1062605f80bb01e332fc0898c6a80af015c635890f1355015e64a80f102a232fc05c8157197a057466587c30152015c35c86c10e0a1c7448781cf04be06240c98cc5198209e40fb8ee9198d03c605480a3180a00ac0168cc1199a064c0e782b301e21c1a4d5c0a9039e005407680628f8702a43e1890f039e0054457c8af00c5)) (q (ReplayFast.packedGroup 6 0x24c133809999b2185c0054093801201746698ebf19a202640498cce81330174669800908ca0e2a049c05d19a600240498cd708ce0e2a049c05d19a6002c0c4804d18d6002400380af08d233642cf82490d5a1ec4664405d801609ac4c7400b8016331a02dc25f1da208f202bc02b009f4ba402d404b8dea1b02005c04d18d6001c005859d00ae013c66181d7209e0504660802b0096333c2cf83c919b2016c23786b9018a3342025c25903b6012a027c00b000e00242d085a319b2333c12e823880170134635800b03c607a46618cc119920abc768400b82263364003804d18d60024069800b198616c40278ef5015e3314091825b0d5e332c37e8eb70e821e8c35c809b009a024c635400b81a6044c66c8007009a31ac00680091de60ec466791e7079203c4669846308ce24346688cd706a202643b186c300163b44660802b00ba03ec07c400b809a31ac1a880990ebe1d0412c82a303fa0ad4005828281e3013463583c9000e003460280f1031a33040c98707199a072c01687630d86260a069c0070012034c66181d704b2413c6608141031a333c78181db19a505060268c6b001a02e40a08cbe831b013463583c9005611347d040d382263364003804d18d60024129804f1dea02bc662812304b61abc66586fd1d6e1d043d186b9031a333c22f80d2831b01346358c09009a31ac04dc05f01f6026a027c253000e01346358009015a113402780d3199e3c0c63b40d387921a9a027c04d18d6003400480d3009e1d8407d8eab039203e2089c007009a31ac00481f704ba334c05780f1089a11cc2378475199e334466b8eeb00e61d847628eab0c1e015c639802b1982413c66189110d5e332c662860b206208b417082dd1ce1015e0268c6b03c607a4661904f198101360c6859d009a044c663404d831a167402b8ccf009a336400380090c36334c2348e39015e3334133826307760d346618cc503c23ca4357418d80ae333c0c68cc30b46013466c80070012044c663861b03c2334c2348e39015e333413183bb198a0f14357411380ae333c0268cd9000e044c65f800903ee0974125828319a602bc668832501e211441e0847506a2335c1cd81470a8e1d7c76286f30efa05dc24080fb204e066e01d8062831b015c667804d19b2001c0048267171a02bc2348cd30336186c3e44057809a336422e8cc708e6001c0898cbf001202bc120826704c609a46618cc5199607840c880570b3a071c75e871b04f2330430d8c6d1e15015e0268cd908ba331c63e8928809b01342ce859f199e31f463b404d84aa18546698e3919aa013466180571982077494f40578c2a334c12a8ccf08be38e466683bb069a0e6c3b08eab009a330c30b8cc700ae331447786ae80af095c645404d831a0b5412a8ccf08be18546698e39199a0eec1a6839b0ec601340898cbf20a23314127827d17f61b5c0c48cc704b2413c0e8805720fa09fa13ed051198a43948708cc7046a33040f382191401063612a8601000e00342d8818d0072064c012857d0b55063630082550b6218546698e3922b6324402bc61519a638e498c8cc104aa333c22f8ccd07760d341cd875b0dfe001c0048cc513520634779825908c6334413f821700ad095663c8007001a095413e8cc703c2079c6618cc10072064c012835306be27aa13ec255000e002477988ef19850956003800904aa31c4661425598de001c0048ef5015e331412d86af19961bf43a087a31992042c04d424b88de3df20e5c451076e3c3a001cccf1986091402680f1089a186466c846f08ea334466b807306a2248475a800d0012051c65f811318d60e643b087631d561b0c02f81cb000507f60a68bf683b7076c239893a83b7002482941d780123bca007c1df048a062400680090d7a3af402f800f039703ec15180f8831715d42cc400b8016332a027c0b9197e25240038189198e03c46698009009e048c7818ccf079207dc66c859f1e0202e465f86d3031648142678e1d0c8216ac4c3418b8312331c05c89a3197d048e6358189198e097412c825719b2330c66285a103c61abc38087630246333c1e4884c824731ac0c48cc704b2330c0f1825d19b2168412b8cc50d5e1bf43d1874104b6332c05c8cbf1292026e006800901f213341518cd70606149c1a382cd09d6026a069c00901e2334c0038189198e07dc66c8f03015e333c231809906a23342062c7590731026e0998cbc81330f248064097828e40f2029c545064e05da028ce912015012e2328cd28007000c02d400f83be1494001c0030389003600780c50042301406780d101a632f4037800d00a2014c66c825d04d2098c1338cc7199633146618189059e012c04b8ccf099a335c16f8cd110b211647594097801a014c66c82671986025c1318cc50322003c009825d198e02642d181c68133077c4578c6a812f00340298cd904ce330c02580cf197a09a46658263198a0b3c0c8825d198e062402880ad00de003c06280210df23af437f86db0da207f409184570ba6025a029c00d0c2e331c12b8259198a330c04c86f900a6167435788ef03c631aa029c0990df2003430b8cc704b2330c02580cf197a096c6658257198a0b3c0c880d105da0144037800f03ae1b3c04d8ccf0b4a41c44778cc918d602e40298cbf021225e204dc00d0c2e331c12d8601099a1a5a04cc0cf197a) (ReplayFast.packedGroup 6 0x2164179864b05e203fc4ad896112c62574337816f03c503fe2e882f3123a0bc433c870b15662aac41f84e101fe1d243d5832b24d23a7a07fc2f1123a1c2c55984e105e62aac41f86d901fd1c2e2e8891d10b20bcc325866f0e162b04573816903c51c2e2e8885905e6192c27087cb157e1c2c30d811c8f9705ac382c66f0c96078a2e8c91d05e6192c17886850cfe26dc4da89bd0ffe19bc2e884e109ba134c49e89b9137624cc06c8f73107a0dd44df87b10d621cb424e85b10ffe16dc4e086e10e0a26cc143865b05f20a9a2e8c2f1136a0bcc4d087ff0f9617442e089b91352400a3e5c9b7134226cc32d82f91c2a1f2c3ea872b0e9e3b3c92b49d18c123e624d5cacb0ba2283a4d4c98f1381268e33788c6932f05bc845454d8f521d1c0b8854d1d25263e33f868320fa3cbc2b992108a9b49a42a64987a4be0caa4c1c5cd146d247648e82f105e61a1433c897f8a661a4c409815382a6092a4a4c277135d250e5768e9d138524ee070870701b924a62e18ba09243008400b80e4923b03dc07782f30d0a19e4299817e923703bc06e4911a0fa46ca22cc11f23c23b32050c06f09da11640504115822a03ac418490f82721b9c3718e7d0f2a33820bfc17f0ac524360a98dd2809b1a4c7bc804d102523c68a481388fa31f4446b48ef8cde31d2457ce7d115d233e03e826b046922be7668ac490f30be494044b786d2134425b485985e2216242ecaef137e05bc56148598d0a0942426d249027120fe0b8816913a11fb60b78fe084a314e43f6424d84a209346d948298f6224ca403cfa904691ab63568b7d13da05a44cb47ed9f160b6a3e8d23b0a5241ea3e7cf8b21551f2655a8b4f16b644045b047c38a7a407a12ac2550a191ec606c80db0049050e8c18e828167050c05943c18af60f02201c40324fd035617880d48edb14447f34763883a322236ac3db0da91d8628d91f08e8715ec6e8474181624a1a38dc02925490c0634d83008e1b144c42e47098bea3d5a383c49d25591c1632b92388e030c6c8bc46ff8ca2313a37ec64b1fb518be327862e8df30c448e146f58176305a378c57720dd1b8614991448dbf192c3288aec8dbb0f7c79b417580863a52059c0b302e91b6e06e80e1008a3ff236bc07702ae387236ac02b03d2260a062c15b01920312360c2630bd23f22091c8cf02461b041e983cb19691b0670183d9195d048e0918e048d5f425c6fd44418a3217ec244837f0881099613281d48d5b1ab40b5817113b91ab64a1897e8d5319bc74546a78a72144c86e90eb10b9197628a90da8bcf1a743499111099e0c448e7427d8d3a09f2152c65d0549176e0e8904f0af21652113c557044d16c606d8383098116961ba84bc8a8f146478f4527823e46da292c57311e9148e1d58f3e89f70eac8a944718a2e157a22fc5ff1fad117632a9090809b11a4026445b912a2bec2e68a168247048c705444da26a3c9a20cc46909210ff615b80f887f714ec3058e90878b020c7128226878318247cc85f30bf2178a1dec0d105350eee28d84bc87633eb486b43a1818e3d721cec30b0c121c321cdc3f720ae175a1cbc64f0f9d09f613e86928717067c5c6435f861609f442b418b8bea062a1a3c53910ad0d0630086191a821a5a181c539094a241a180c53505bf183c34742ad86fe4aa213ec69d06860d047bf869084f31cd43cb91ed05a50956095813102b6141a006c45b0019094e03e821b19f9093e351904a84973c8c34942499c820fa4122c463082108e617882072606438a116c5d9100e0b420fed2c720a9078e47b8e9c83bf00f404641dd8be208f4237906a8017435400541db8fea165a0ebc5f9040e0bc411e41cb8ca238d20e4c7ed192e07a46d240cf819e0c120e3c389203507162b081631d1906467b483210a663fcc2b080ef02fd063601090bc83132a4c23e8a8c82c301ec2369034829b19d43418340828312247254123877a0f3c65b41138b0246f2084c49d256903c6041910a81a71c4c14e40c38bfa166204ed0df24f5026e72b9162813317e410385f08127101c7ad405d8cda193c717405388a605343b2404d84d240da013c0c90259003e0608f6e801b0d3c7d7400ba1962e7a004c6630585000e001805d19a5000e0068003199e002c0498cc3048a013463581df0312012400484650132001c0578263198a01c400786d111e21af42ce8f9b1c7a3332007c0990006333c2328009000e02bc1348ccb029a1f42006c003199e0134635800b0126330c0ef800d0012301400780f90546132c2668cd519ae114c230845919a63364668800706b63afc1ee8263198a3bdc75b86b90a4a3e6c0138ccd1722430c71e400f813a000c667804d18d6002c0498cc3031203ec2668cd519ae114c2308cd319b2001c1ee8f1d001e332c3788cc90212014c65f40038006024c66185a3001609140268c6b03be06240b086a68007115c668800319a6013463580091d7e05840058093198609140268c6b03be06242ed8cd904c6168c66286af0e023adc3b186b9073a00142924003872e002c0498cc3009a31ac0ef80090186000c66c809b198a01e413180ae818b13ec096409b8126330c0c8807108a2013463583c3001609140ef818900923cb4228804d18d60f0c0058093198609140ef809b038a1c0475b86b90a4a00147bb409b8016062415186a88127))) (q (q (ReplayFast.packedGroup 6 0xd7e177830b23060d7a47bcb9b04f923ae32186450b5e47248f348cf86fe4c22463c62f053e18c431b8fca917b19548ab8fb8916715e40c98594915f29dc2698a7490ff00dc03248739252433c5d085c7149921be04180028433086467640e9807203a403244ff89fe11b41b0476385e20b922eac5d50ec5216625184c2900b0db47424521a37a23aa074c52103263c544028193007243840e880e9037602943fa89ea907f1ec4260483b8d36493a255c4ad09560092402c039037615cc4f541418bfe0502290cf15000e0f840c980391076073c8708267100a148241dc1bb01d2378240cca0304ea28fa402c58f0b551ffe1aa837f24de104a3eec56902aa157a026c69b00991f5686b882f0b311f4e21e8fa88f97026423788868f9300fc0dd47ab8bf2160c10285ec86b30bc410383588f171944857478382b23f72385c0ab09211c162c085830f611b9e32b8f4c8db30c2c354c2ef05c9189648080028ba30a146f6447f943e289c2698a1c87ff194440c813e865b23dc67140d781ae431440f84be85a7190c2d6427988de41a20b6d2b50c8223d202ec1a50d65012e02583ff00ba05b44fa80ff8b7e26ba02ec91d00960ffc02e82f101fe18845ae40ff809621641ff827900ba0bc40b780ff08fe423452f40ff81fe047c13c816f00960ffc1788a33211a017413c82f101fe047c02583ff14660b4c257816f123a19e446c82a1160206940d587c90ba21e2c3c1874f0f520cac17b832d09aa03bc4bd45d1892e1a0c25a83670b3503fe02e82d304f205bc025885907fe0bc433c81390dce1b8c3758e7d0f2a1d3419582f701fe11fe7668b58865b466c8a742d384f205bc48e804b10b20ffc02e82f105e61a14169832d16b219b423f81870596347c7478289160203d406e80451ee511fe17883ff0096017423f828901de2c022a7c2f70f6911fe42c82f107fe012c5ac866d1d1e0172196c62100b90b4e13c816f009621641ff805d05e219e45dc8b53023e261c17b86930a3e243a13cc04b123a0bcc33c82790cc62dfa13cc27910b20bcc33c804b0cc62de213cc2f300960ffc0b68b8504f216d45c142798d0a0bcc025816d04f20ffc5ba8b85107a16f45b542798cf2198c179804b042e392402e89df023e1b6492e82f70cf2466c81688af0f31078e326886a80bb0ffc48e885900960bc417981e31572270c576811f158a2bcc0b782790f52153c23f847d15a62b6c7a3805d15c909e655c89c3158a2bcc0b786e51285078e179891d0a3e19e4025885915da2bcc34982f713862b140b7901305e22ae44e1811f0e6a0b4c312886a82db012c48e885905e20bcc33c816d07fe17445798ac515da2ae40b7811f03c6147c34982f704f21aa4196862524b21d1a13cc2f323fd078e02583ff05e2174455c816d10b22bb408f82f3158a2474579816f03c609e480941e395722bb408f866d158a2bcc0b7867905ee0be45548dd3025e03bc0c38c2f03c51b6639b873b0f0a1bac3ce87dd0272151481645d185e6012c1ff82170ba239240b6885916f2047c145866f11ce194433c87db0e660b4c17b8693249e374c324c53d015d174648e804b10b20ffc0b682f10c422d745ac816f0ba21d1c197827714651746336912a82db21640b6804b07fe27a20b6c67905e2012c0b685d10cda192433189d7102e263c4f992eb118d192602583ff13c6173c4d7416d8cf2012c0b685d18cc6270a0b6c67905e60bc4025816d07fe275c4e582f90ca219b44a48e3487ff19e4331416d8cc6277a07fc4972339012e025862102da0bc448e80ff0d0a0ffc2e58b4287ff20f42e18b5a82db012c178891d01fe21645aa866d0d0605b45a641af86fe1c220b6c64b0d5639f43c282a1084a444c0d283670b362d6a07fc85905e2012c07f8d6709a62d2c336816d23462bfa0b6c2f101fe012c6b384d302da2d442e08a2a82db0bc407f804b123a359c26988bd2432197c4c78a2b0b921f2207fc85905e2012c33f868505e603fc59b866d1ace22cc24e84e109ba24cc25e8973166a20f41ba8b390f6216dc8d18b3b0dc22bf207fc49d10b20bc402586850cfe03fc40289cf0cda359c27084dd126612f449f89cd107a0dd44e987b10b6e468c4ea86e1138903fe003816f0096192c07f826b065e451c3a340ff8d0a05b40b780fe82db127425e8933008a399207fc49d0d0a12f4499804b01de452409f807d01b20bc433f920902ea1ec40d182348097192c48e885905e20bcc342867f0cf2174407f804b15662aac558886f02de19b40b68aaf093a24cc06c84bd035e137455683750f621ac433887470dda0cbc09f81750346233a0d7c16f035e39e40778a9c835f0bdc0778a9d1c2a1f4c34987ad0a3e453a0b6c16f09a635a4324914f0f16147c3a78fc28097192c33787db10b2247417985d101fe012c5608ae7023e1ccc43c80ef1545012e07f85d110b20bcc342867f00962afc0b7816d1356127425e893310fe19bc325883d06ea2ba43d885b715d63a3437082f9154105b642c804b0cde0ffc56e404b81fe174417982f10cf2047c382816f0db2012c55e84d31075012e17982f10ba203fc42c870502de21cc0b6811f01f61a1433f8217093a24cc06c84bd026203bc90487b102ea067c7af8eff1aea35546ad8c7b09ba06bc02592948db3147c34980ef01da3c8a07fc5d1123a) (ReplayFast.packedGroup 6 0x18ae0d2915b06ce109226bcb510c56135c8c581150c961aac3c28e7d182e06948ad836721dd18ae2e5811516a206443159025153d18ae08a8bb7034a18ac1b3915a98df03840014c6d97363da2635c1912381305e08a878a976f045432586710e52446c1cb4b9787ee44225c0c0af024e48ea5a8c65f10e52bce9378f4114ab182c20841d1a0a20742119cb5120fd05062fe865506fe151c1198140942b069437f4941804a0ad63fa91bc8323064415a89a08df71bec2e089409343173450a42b5976e0ad218fc5cd13410ad68c58191856a2bcc0c883811f8e20f43408b81172d0646579800714aa1a6c7b48b55063e38740c84a55982e2d2c2e686b714a930162e68c0498c317345ca4c1795e62ede15a8655000e15cc1d5920f20fe07346f0915b13d60fb2579cbef056a19540038573241e305c24e86e115e60dec5db4af38ae6456c2c992bd15e5317e1c39308982f172c2e68a4301de468460b4c4f8a723e32604c1a5181130ce2fe8e5c85030a0483f4a558b762952617c4850ac903360669206982f172c4a54a158b7628525fdc02317f530262cb859b0c824b025a5c5cd0b762d2c53149118bfa24424aac5bb12a930162dd8a3c97f7008400b8ea10bfa2e7a0e8c1d104b208da5cac5bb172a298a5fbc0ad091d2fbe2e590d095e7195400385930d022bca5dbc573071a2cd2297c52f0ac929ce5398ac71d5a26e25d0c6550aea483a5cfc0071bc21fd42c9499587022e024a0c94102d205bc4ca4b97818e03740218b7c972b28548808a54971f2e444294b818fe2001c2c986410af220fa5bec0070b3616541c687f496d7190c8e3859496b739ec3f44b55864214dc3494b5181d20fb25a6c5110d0d2d2e2698a54968b2e042e08a3a968729842e08bda967f19042834b3b9f164c32588c38316220fc259bd2ab00492cd632b84a3210513161c183f1006e1312588c03709812c0e18f80ae862f00f411f4315862a0c5c0574afd809608f257dd2ab1e210de628d8389097e12f41bc87b08713146c25084a30f620e24262457d8afe19042be87b1097d1f2611b87c904752bce0ba84c2889b127c22642b58b860ad2577c0c902612af67f984750a010ad632f92970cbe21cc55e83ab1ed214cc81c82b50b5d2b9e0e685ae8c231844573427d861e09f2226c65708992b9e30780ae957b2b9c55e4aeb98be43b23b1c1ef0ec52b9e2e6865f200a03bc4a98ad189c2359a560c4e10df92ace5598bbe957f0eac9614abd8b9a298255dc5cd14a52ace8808af4894f129c8604ab188fa3ab2557c6750bd92ab60d1821295570c2c1778ff30a024b3c8034aa3822a468c5394aa183e247623e1c7c3099d09f615c827c953b474c3484a7f893a43023e8c5170d361f4253bd2a70db529d68bb86908dfb05bc32586fd18661d3c30d832e948b19e43484a2b8c121a5a50fca1f1456107c20e8d04945737dc2118d08943f342c6fe84211bf1285e29e82de8267489c6e98132940314dc05749eda01242da4eed209072120ee18f883a93ab0a0c11b49d38a7214724e7c1170659273628c804c938b06b43c549b78bfe397a315cd030c5644f24dac5391fe50836263820c842b085495182610d2126ce2bd924092ff17dc9654907912a21ca480d2c30e8639041e048a38af618242f9404d8a6601343f1489f85e224023efc6430d1a17b23a4c207227202621fdc38d20be130a1cec08f209a00fc0c5435786ae0b8493c43578bee101c34685ee85c7241c32082e2822b225408a42e38a2a101c0498f810a1504561ab897f0cd604545d282e3054e2e3a171c39d022b25fc171853902290b8e4bf85390e9215d432a897f07f6129486e864711da143c1718f408e9325fc29c800b022b182408a8696854f144415346279e2e191a1abc3571fda25fa1abc97f06ae0fea1cec66b08b6359c5d243578a2614e487b870d0c3e127c32b84bd21ba01141aa89b2854f14b4451804d131d04561ce83fb06320b0c3ef83fb06320bdc33586310c4e04545698a9f08b60a9c3978749065216ec30b8ad10c12318208ac97f07f60c7418c8115094a317c75792291fda49dc26c411592fe227c29c84a507f62fbc3ef831905ee18c4616829f0e3e1c84395874706520cac135816304ea045428990ab097a036406d870d21ba1e0c1ab89b3a2b223b208ac66b0c62189c08a82a7162104561fd86310c4e040c153811506b229fa409c51110251f7e1ce8abb073a0fec18c8b0305ee18c431387de935709d44fd49a98c1249824c7c52d201d261e28a8ec292ff19b444a8b990b9a29124bac5351eb125ce18d860d0d210e763368973073a2e643358b9707f60c2c34e86910c1216ec5ca439d8cda19ac5cb83fb073a2e542df8a4492e714e442b83fa92c3182434748b58a2a101c483850b095a04aa1fdc66f12c22cd44b988b50cda2d043358b4507f637524b9c66f0cda14e45a049618cde258455649638bf21a1a4b0c66f12c222545a3496192c219bc4b191011685258e336866f1682144434d91a112ea0c94077897e92c319b43378b410f9e2cfa2ecc6930d1e0bdc30082d10c6a1762444c57b0c1222242f6495d8cda38c24adc379077525260e685ac92870c3c1a2493f8cae145c78f493d8a263fa2494c4eb0821247634d8690921f19b48d149018bf2081c48f82e90c7e190c3438689110d)) (q (ReplayFast.packedGroup 6 0x138e1849222894f3ed4253802489bf15ec42940ab81563aba26ec4bd0d0216621eac3d512ae13744a843d589c6137c53243cd94c20f341ea8cba94db2e2423e8b9c94d317144ce4a638a361122530ce0707b632ca52ecd9f19e608746d940df8042005c06f4a3981520602357cee7030102e605c8176876f1abc1db909b195128de1c38492944b17ec3734a21949e0fdc52f4a1d83e22a3a1dbcdf5076e3292508c25d0c2521663fa8b8e811742d438183870a3617ec91a90b3007e216497d808a938f127c4e383550a1928361b39108941701d46874a058a223c7a4fec633096927e603c8075047927c628a825084070bc46d382030f610e2638192fb07124ad24ecc2f1040527261c3893c84070a5c10182eb104a009a4e3c49f161a431a292c1a50a4926f62b98852937708f4821823e935b27645438ce516d923b686e88ed189d19261f98c4e85db14fc324409f813e0bb20fcc0ad03f1176e05885da8a5f1444297409588a60252457c0c1115d033625c80cc929315fc4a4474985e21d224d0c66b08b5100e28a840292db1a6c5aa476189421d824aac65122a9149e3378526918319ac46041dd83ba17b24a9c075260d251e17b92a083f3029c0fc470181521c022edc0311ec9096612c85da8ed719ac3b5425384d6094a0fec4a503f902fe05f8a38801f051c0074095828e0252479c5f925fd18e63288638915f11447a248838bea482a39fc73f260920e68c191928fe7005c044804521651fbe1d5849d1eb915a618e831b2051054e0a990d889af3d3c29e8b9a898b0c2c54e447f8b9a288218fc1911441078628b8b50839f35b470b91a8820f204455283a707de041c928410f83c226840f0847f039e135c32f90050ae60c7c32a8517021e15a4262928e863f078418f845b0cd606443f785cd140a28344a384db20491fbe26b81e10cbe40147fd845b0caa19ac0e781910c9617345058b4523d22a8c4fc8367172e283a37ec5bb0b9a26b2315c5bb13e1078631584d70322197c2dd85cd0dfa078494b46fd8c5611fc26b851703222d4423f85cd09ae18ac3f985c3039e06442b486fba34628822b4c5170fde043c1c0867507e204342b4462b8c5617342dd819114da475c511462b8322197c37d80e1058e18ac1448c2d1d1d1bee37d857308fe073c32585cd0c561fcc33886ab0e9e1ca43c2910f034a427c8ad92b70cea1a041b386fd0ad2058c21289fd216e28da3f9c66d0cd60a9c52e462b8df617340c8864b143a28943358fef0c551bf63518ed48df706442e685c314d2475c510447f8df6268426b847f0fe6400c37dc47f0b9a16ec26b81910df6078453386fb8df6135c23f90790d0220f426b46fb8322135c23f85c30b9a2884530865b051223cc563895288ff11fc37d847f0b9a28442698a0c8503220c26984e112d907861c08a2314da19ac0f041cf85020ac437e89a10dfa0a040e784d7032216ec457838102123ff441c866d0cd62f5241cc64b03c21f844e48b27162a2a045978b210eea20e2457c5bb0b86064458d8be68dfb0a0426b8f470dfa0a0241cc3f708510a0626b8281000e2a9441c462b8c561e2a41cc5cd0b76073c26b847f08b620e457188af12aa26ec26989bc92ab19ac32587e10eea28442698ad508523cc41fb8adc907311fc37dc45b0cd617340c89025140911fe2dd84d708fe1bec3358b711e622f1237dc1910b9a468c50e447f8b9a16ec26b81911ace134c37d91a308fd1bee3358bcd1e622f8223fc65f08fd0786325867105121ca4604829c839f135c0f08487039e001c63641e189ae06440f085fd168a31844ca849d1e8e3f1c1d082c5874e123a0f0c1cf09ae197c0f092970d3a3d1c50b848e83c3197c2e685c3200a20e455d41cf839e0ac40e784d71e8e197c0e784d703222fdc4e3907d0bfa49944ca81d3180a0b140c386fb050635f461d8d8303c225542dd8a63158226b24e3c191138e16ec2e18be715ea2c6e8eb8b2a938f073c37ec4d709f6119c24741cf89ae073c140c48905023fec63042818b862d3c32f81910c96271c3558e7d11b240120e7c1cf000e2a920e7c19109ae2fdc37e907d0bfa073c2e68b950ae60a0237ec65f0322401437e85cd0b862d3c8d1847e90233da440887e2954b3da478e87e2938f2c9458d910115491bf60c885c3169e44f432d8b25160a1bf44e34b4f8cd6116c5e0910117b92d161d5907d0ae638646b642d38c8a419c16945a5897e16943d84b1982ba1a4a578c65b0cb22caa475c63f11d52a9e68c85a31a2128f62698b4e92df196c553488392de136c58c46cd892e220a2e4d0eb0d9a0fb22dbcb450b6e172451e4ae395e22b8a5a8c3ab093a0e844994aa3800e0eac25288eb21d22a8a297c17b0a5d148e28f8522959719ac3384ac78cae001c24e83ab0b6223ac551c0eb2181135e26b8bee9373195c3f8c5171cb9135e26b89b916a215cc2fe907d0fe2001c71584a3004a195c9004a73858e0d7a4dcc9b90562135a4dcc5cb18d62a8c2e584d7120e31dc08a864b0ce21ca43f0877514e60694887845b23122b1c4dc84290d4e0fdc5654a73920e31dc08a864b22b60d9c63d9189232229ca63dc115234531ae2e58c6a98f317fc3734c778ae6317a53fc65714fd31d69098ca9079237ea638cff11435135e26b85cb0b9a290a5dbc6550bf6151a54fc4472045) (ReplayFast.packedGroup 6 0x2af624f8657226a45aa290c5930b2a011c2904ab3837a3e7c8984a95822e29d6178916694b3147c2934a1d943a124a312c0030c4a087c69b4a31823e2bb219fc11f24b90c86280830f157a0c845088181067d27862c3837d001526b633a868306910e4679e8391098125f62da8af892a7068c97e432d957642fc196490185220c647e9423b80f201d411d48f38c8a4aaa2d2c4a30b4914ee76d871a85bf14ec16f48e382ea17be0118f668ad34b3412f874283af17dc178820703ae02242028075230220e456a8569192e10042f748dd83de4b32452c2870d6f069453a45ad8c1216b2315c57b0b67182496683ab0b650e4e1c989cc8b6f0bcc3518e2320010b8e20380990e9219041714535804204b20accb2b02b2043c32f8baf0af618248cf890688ff173452c41fd87e607bc2f84159821e07f429a85b7032205642e18b2b0c9611fc02583f10bf21adc31585cd146118ae3378b1488ff05642e18b2b0c5611fc45285bb120e2afc54a447f8c56170c595816f0b7611fc48348a58106457235bc2510b9615ec304919f161d18ae59585c30c56172c2bd8609233e27822dbc5c316564bd42bd86090b96467c5674535856207f608781fd1656170c2dd890708fe2afc559447f957e2f6a0fecb2b0b8606440fe847f0512001c747866f1ed21f8c66a8b5f063a325a0feccd525e90566087853502b213fc59586b707e207f448085b683fb17e41f8804b093a144c7f68ffd03fa4aac06c8b5724491ade59585c309fe2b0c0ac8191160a45248d189ad0cda045c8558b768a6b2cac27f85c3158625f429a8ad116f514d61588159821e14d459584ff0b862dcc56188dd0d6e22944a988f30bf2238c0ac80170c86334c3e592311701254e27f8b2b0b8645244d68191022e2c1491d91a30cda2dda29ac4ff1656170c29a8b38896b1a6c25a45358c422b0a295c1df137512d64b68c970d1e1a4429a8b02881b0db425a415983ae23cc48f8fd311c6254c0098159025a4ac43e5852b081a2cfa53acfd31d32238a062c31905223dcc53a8fbd0cee031253ac65706320a4424e8f730cee1a1453a49c789d63902191c9a90645256e18d869484a3064412848059f263ea41f447df8a26271a205c581081514be351852e880b160420244a18942256a1abc2f311ed052e32788048143052c05042dd85ba1f7a171c35705c529de2898a771fd913fe59584fe993b1a7456044ff8d3a197c0c8810f252e3274304857b04be1a4427f85ed0cf64a4a556c30f05222ab206ac0d50d25335e13983c499ab18243f14c998c1224721f8c20711e632dc1f88013002e24f466986431932247a669c0990f9610423f8c6570fe133467e2845a8fe317e43f84ccf8b8617344ff4ccda6164182474c3b711d12e86980818b1742216241fc49d107d332e7778a110a01332607a8859871a0dec42c47e98fd21f52556c9b519691c761098e2d155a132c38e4cc78a0225b464b4aab95560c1237cc5fd0caa397a108c6f90421331614782d69923285c6484cc382fa1582660c5fd213d263e180860913a2263c8344227844e1c9265fc5fd047d32f6179845c83bb0bc410381dc9977101c0498205004a12ac7448faa895312a49004cb98d0a08fa65bc8f30082075a65acfeb20e932ce3518b4c98fb45f419982e49657437c0874a9d8a2214222d3c5a707d6241a4bfc20503b9206663e8818911315ec4bf888891472cac5b448898af613fc323480d80f201d4052880c864302a41908a9c89ff222427f88a2996318249374cafa602325a656cbf7050532964c983f7131932864d78a4f0106280a63ec27718f932763a18a669933209409640c5a0ea03143494a2b83323dea028c889145618240284c978c1a3f8a64ac28f25ad32461768dd4991b171c527421583460852188c69d0622493a645c333153931f61398a8898d707bc1f98f4097ab134c32c8bd498c328cc2e38b6087530e941d449c98ae2047c1cd408b9392022a61dc5f51166074a604cbdf13e605bc5c14be787ce2f86231848e97bb1c240874bd584ee3b725e6c48904892f165de836d17590c8e34d860925aa258448e820106452f0630188c0972f09ac8794b958c9a3aa25c7c3f706d52e2657983551e81295652a85f0955f2b043058aae96e312a47404b6d951e2e9c04189e696af081497e43238a6e0c8a5aac66f0cd62d920dfce2d037e1a425a7c8d10d1d2cbe2f685ef0b021042595c4a909923b043494b27825e05640ad86928817102c592c60b0bd50fc6479803d03ad0b1616283f09633189469542518b762caa125c53904a219dc58c824a95c72b8c592817113dd0cb65c389f7065a2f92013c2eb15aa009a592c98115c6277a590c0a9041e2b5258dcba517120fdc5cc4b158d6219c43a3873d22052b7604188088b5b15ec80b85e30b592b56172815905d529b656e8944943b42ec22448cd979228745a945e190ce07c446644099c1e29b212ac7610a262b5412a84090bc12c3628890f695c705ac0b48b7e95bb26640b7898094d3172c5344ad58042144c2078254958f48a477282e69583182c8f24abb8cda19bc5ac4aa38cda19bc5ab4405880a3d6a1d4c3a90af64082540c48f07cd23a603d8075143e23a21d7c3af11d50f768328021082d0f465108a70879b0f341ee83d107ae32c2464d21d119242b2530c57b094d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31c0a8843d19e602c402480fb1b7e0ff45b4920d049a05de0bb8a9d1c82356c0508dc4887f1d2c6be815101f6060221ec74b1afa34c401e8e6680a7014c3a58d7d1a623a8c01e81df087a03ec0a88f511c9a16dc0c0443d80a61d2c6be8c491a6203ec0ef8ea3087a10fc0a890b88887107c72143cf8c2a3732029cd3100a63704022874b1cce35f2131c8c311c5014e07d8053076a0f3c0348c9280a733cc211836708ee1d2c6be8a0504c6014c052833708860a0a029c74b1afa27f4649842301f6014c10b8f830d961e043e28541029305440c0405381f61d2c6be83371b7e27f46498049084602dc03686190ef61de43b3827f0482095c12e876500a636cc6e681491b9617546ad92711b8918663e285410d5d110e6df807700f201ec9888d5b1b66110c16788b884c728146498db919e629bc21186c90ed21efc05a8619042e086c6cf8dcd1b6606543608263041e37142e98c8894df324c07d86bd0e360764698804301ba031c6984a059d7200dc69849fd88aa114c6e68f7f1b951d2e07d874b19261f6469849f5883e12020bbc0fb245234c41488f8481fb152407e8ebb02cd02fe07e8049028a02fc0bb4935889e3712281c2d91a6101666ad85031b890006024877d0ef21af4007800100b11e863d0809485b304d46ad80c905b123ce41a80b5042e086c6cf86c11b651d2e07e8dc88ddf22cc70b41778dde02ec2a4827702ed0ca6194874b0c39231e0d28b2a8a9b07242a68086913f15c45e047b397220ada0bcccaf0c25033e0678b8519ce2d8c4fa87b302f22f8c0b78af9229223c47e7811700fa29d45988fa7234609ac335835917d91f7e0b7874f0dda0cbc5cb8fce82f32be43d98cb70bfa19540bc8bc70c9e339c5b182f10a8e28145d98bd70cda204c3ed91a317da1e545988a951f8905e615887df1766033c5f189f502f22f5c3368af90ca21ecc5c28ce716c619c43da86ed05ee227c08b8ce2913f128428d82f120ea23cc8c347df819e2e144fa8be302de05e45eb866d15f219446738b630f660bc420d847d0f6a1c8c17b851f093a1a5c26784731c823fac3a482e903fe184a0bccaf90f66033c5c289f519ce2d8c49a8513118e3ff40bc8be32292338c08b889f0fbd231e0678b850f66339c5b18af90ca20bc44fa85ff05c624fc5f68be30cd61ed417b849f0a261284955873e8f672a6457c87b3190a1e2a409c58b16061e2a3d9c0cf170a27d4336863117ae0a7c39087470f66058c0b7881317c51ece06790b717090c9e17b86930d22147c3008723064e18722c5c64f118d033e06787b315f1033e4fe80cf16c6162c3358bed0d3a03524fec0cf06162d8a067caf913fa033c598866f0d5639f446c49e18e26268a2c5c9f51532033c598858b1766020c57c8a6f044f09cc8b181a7044d162e2c58acb17d227848514acb8b16146c54c8657019e2cc42fd869d15f2412c3288ce916c527f63288af88b172be42c58bed0cd61eca2c5c58b17d219544fa8a990bea15d44fe8bb3073a020c3f4800293fb27f43d9c0cf23462cc22c5c0cf16620a245e3864f23fa162c14e8bb30e521ecc5f6867113fb19b41818bd68f67193c565458b88362f1c866829d0f661c9c2c5878913f933a633786ab1cfa458c53740cf819e2d8c673c62115f132de5f485c714dd2d9e0d38b66990b069c5374c818ca219ac4608c358c6a3a3a067c0cf060a055c4da812c9633293c56d81a715192c364be8af68c4b189458c4a87802a4a421e1ca870786320c1df8c8487870f0c1e38d98950f365464083d91b2d29163fa9308947736c46f7821f1a1925b695d8e9712da195494b49ffa53a0ebc94d914314f925b69738aaa875f29ac94d8a96803b00741d784a6928319544a041dd986a3b32049c5fd0aea081c0c581dd012632da4adc30b05de03542fe869110ae284471f83448a9b337450844b389aa12cc2a6483b82d6492a3e8c16f1f491c4e0d290de844309cc0d382210e26485a3b6d16506322912386c9ff147609cc543455f860225b441d80ae8a5b004403341798a2e1a6c296849f1ffa3fb440987d10abe2c34386876d06aa1b6c0bc80af21ea325c4ad43b785520eda670c1b303620092140cce105022c7426a8b28877b065c1de48c9808e01044dd43cd879a3dd446449318d3a0c2c06a456f923e190c04c439b8ade387c1cd879b0ee618548e548258702062a212c36d0849101632a82e30aea081c49884052302247c4128e1b0c8d06a60d48a2699cb1a8c4a84bdba22e389a4a8c65517b525361d583a089b7253427084db14a125364a684d312a133861408970987313240cc44c7898e0662525c1a513451dde3338a4d021e292c43986090eed292e3338a4d14960644087800b165643843bb87091afa38ec2d18d868eef364467087090eee0d5486f926f032a011c2ba800718723ee48184ce18c2e360a100c20104793376056828299b32c84096913e8947128c2604bdb8bf638825d7c61b1c012e0696f8958927311d478445e18bc224e24ffc27704ea27fa138c27107892dee2fe818b13752dde828921f05c92dce2bb8b5781ea009259fc5fd03662ce61c6859a962b17f42bc81b10b312c3e0cc8952839b35b40e691e9160b03d46f04ad595aa2562581c367034a062a56ac98d01c20244437894495a33eb46f043218d3a0c82567c5711181) (ReplayFast.packedGroup 6 0x3732018c46502a21b4c78c81010ab2156c2ae817f061a0ada007c053048d0036000800d000a429a006c00d001e33ca006c0310002017c6e38489000a01f428c800d089217ec483403180ca371422b81df19e600146e0842100620d346e483b9000215040298f430eb61d7c3aa879106e2170c274406583be33cc006c05f1b8e37240028dc10772000402990c919261d0435c875924e6372c2ac815f24e235f4281800c80bf37240028dc1077200042a08451030a02dc6438480800b00146e3805f1b86372471c8c93078e00146e38e3919264b84679804500a61d0435f879100ca12bc06380e480cb3724000854100a61392002c05f1b86372402983bf000a1df435e80a11b8a019467987410129019621a81de800b017c6e18065000a37241df845108ee00042a08eff192602f4240841b07de4932002cdc9077e11441aa80df1b8a02843be80b9192616e408683731afa3ea400288ae817300042a080bd0172001424040a19b920efc42f40659b8637241df8451000215040328355094237147d48cf3016e110a032c4b9095e370c6e483bf08a200042a0805309ca1e343c787590efa0e646e284cf0a5211b4468906b083633cc05b848080bf017c0328c9280bf031c000805f1b8e0f7c334882f0972028495a887280bf017c67980c7000202fc20d841f1b8a01ec2358e41079e11dc30d8db904ba02bc2978ee2817f014c6e483d90e821b0c3c086bf0de61aec36380b100021504240845308aa113c6e58dcd1b8a1ff403d88f31ab636e405989fd1af9017e6e4805325c2371c0328c93017a0f6405c877d0d7a4a5402f8d9f04622ada032c04507c2019205cd2e11b8e077c6e480010a8202f41ec841b086a24d424040a187be40ca006cd5b006200042a0805307a6003440785db0e82106c6e38dc50d7e118c37980b31afa15646dd923b00b33904267400d8e8202c47b14001801a000402c843103bd016602c80959dfe324a02cc0c70002003423181550142435c1da8cf300a61d0435d86c71b3e123c20d8835016a085c52e8db91dce3bd2006cdc9001a33cc050800f818e20c2006c00701423bfc0bb815507da324c6e08dc5069e00041da80530bb61d0405884210d7220d484a8751042e161c2c48d9f008639340dc8d7d1b6604d410d800d1ab636e46e6815704ba3c0a000c0a11b8e372404a8dc1008a00042a4800e800302546e080a1000201147264005883e33ca000ceff1b8e35f406080011b9602546e08dc902aa0ed40298c93000a33cc3a080590d86057c3c082d91b8a113c4fa40058182014c03a8ea303be106c21a8dc500e6113c240877d0ef61af43b3816700be4a540028d9f07f208c41178d791b72394c05f8dbe80b3030402980290e821aec35f86c70de6021480e80b308360162000c0951b8201140508001001f39346be4001828e371c06084531b92150c04a8dc102aa0ed40298eff19260124000848108363ea4679806d00521d0407e86b9064a09340074001828e0304029877d0efe000435e86f30e82017c94a80b919e609b46cf82311b7102566e48dc702aa0ed41378dcb029235f42298543012a03043d1877f030a12020a4c101029109be1b381551dfe4bb20c2c41b08460612126c24104de0a0c6dc4155814205546e48ac9014205546e48c4b09b2468c0778ade82ab093432f8dc902ee37040298e470d4239146e383cb10fe324c92a86bf0f2213a42a48d7d02aa060a126c65f1c8e19d433b86790d42093443f8c92849b372c6e481771b82014c624802d07a609346be83150a86371c50e870b007a10ea18ac0531b92372c0bb8dc1005a0f4c1268d7d02022612126c5450f26059a123c74103f320c467941778142031c41740a19b9202846e383d71b9202846e381f91b8605dc2578053099a372c2a1898509ca04043c687a11af907e66e480a11b8e07e42a485431afa372c0aa8101030107e66e480a11b8e0efc0bb84af00a6261427281030f22244c6494177876a37240508dc7095e014c00381771e8e199c0ef8cf3048e0e8c3d8824d0f221afc3a08c9307c204347fe8f731afa1a042a4899503f109360298c4909ca139c2a18159098e372a123c10307dd07e67c98e41143e2eb42e18baa82ef02847a38177070207e48d28667252d07e60508f47033605de6e48dc700a637047fe83e71c82371420e898b0a92150c6be8dcb02aa0602095c5b50b762672050c12b092602840bb8dc5076a37041a784af00a63dcc21c8cf3006210841b787530eae1d6436183990e82370c1f18c9282ef04ac5f040a182562f840bb83e5192604ac36e8dc31b92371402980a1030b077c6794177892604ae851838706fa241a050c3c706a2115c849874080a703ec3a58d7d00a6371c6e481511a623c64050812b030a3a5c26c849d03f21242095cd3101f6031c49d40a18e9635f46988f19018e05440298dc7087e121c0bb80a100ee0c5409540a1849a36e43a58d7d140a324c0a880531b8e10fc2438177203236cc12185591b961504698843d19e602c402480fb1ab648ec0508dc5031a2f320bbc0531b8e1d2c6be843f0ab2372c2448541049a36e45028c931a623c640638151087a33cc058804901f636fc1fe8b69241a091c0bb424d8e9635f40a880531b8e10fc24484871dea0cdc0298dc70e9635f42ac8dcb0a8228146498d311e32)) (q (ReplayFast.packedGroup 6 0x2fec6708191112a280c00080cf0b46168432a8061194e326c65583a700ca086c5828c9f0e122842030c031000222546b68191019e168c2d080f50012001c5fd8ce1054619541da80611bc6377c1d38065160a1c245088dd7102203bc190881880cb132c0cc403f801e002400380f50caa00fc3fa8911036a066426583ef0fca0fb2031c031001e2adc0038063002a008c83e87b31dde096c7b64063800e03d4004806303662dcc4884063806235b40038b050e12003c55b8ccb05090186792871a8063001c32a80310ae600240c981cf241e0eac6f08232806300240c98895209e41448709047014a018415980f5128200fc02181b3032200c450140618012438444a8191006b16fc0674031800634e410d8d3c80130ab459590df112a00c4538866b00c2033c01a859b0d0220f452b8009144237cc3d38ff880130ab45958895006200d42cd8681107a295c2cb86410012027408b8b2b21be29c43358ca111a626ba01ac895055a2cac86f803114e20184067866b0012280c52783670702295c3278035135e44241f98f871562299201ac36714e215c46508034806300c4030d09f055a001c8d48681001e183c0268049891e4692018c009001e018486f86550062129429c8063050a01240328e9080c7021c1c580628063180497b85390cea1a5c2ca80310af2487c04340618012003c04a8601012e0a140308f4e812f225459580950c0200240078087012e1a4413282ab061e206464f81e91b55025e30090df112a2cac3f180cf0cea19dc33c869d0b2a22cc41e86431a762ddc301832c812b002444a8b2b000e437c0078655012a021c031927504ce2e343098015003e15e4459819d00ca11d40ed86470cea206434980ef0556033469e4095a1be002400782851dde28440e4850121c9018e03181eb03ce323a032c69d24ea099c18791d280c7328c0f48dac80c30a1412d8501066607544134031850a09647a78333104d002644a82ad1656437c007907d0096420495b85fd06ce0e141c08573019e0744004803125f9012641381c90a9a097419e8c8a806b29c45278a210c063fd42eb403180fa07bc115808714e2293c8c787bb0eea10ac21683f3144211f47c38a64801317f483e804b256e15cc0e88b2b0ad6437c029823d137607bc12b800914ae193c5388bc1019d002641380310c02002434e828280131a442628319001100c6413854d067a1312007c0070062042c0cd8031112a003c165810b0061003e018810b001e166c34082ad210200d444a8b2b0d0619d42cb85790c8600c486f80630fce004c03083350676019400982130bbe0122032c1630c860b94312814f14fa26c4542836324962a42030c2c7128609fc12d8f6a80932c8466c8f87030100c6007803100c201242ca80eb0fe901260188061001e012407581da8093225400780651ada17f434186750062437c1f080ef009223dc7778ec90691019600782ad0bfa00d401880611656437c44a86551e1a01941f283e106ee163404b85ab039a099c83384a5082e02840a68094814305743084097801e00c4030806507ca17f478690df1cea0ab401a889501de17f459581d504ca49d4056814d0ffe025640c8dab1bd633fc6f6841f163101962cb915b0af20192018c00f0062066c2cb859b22b615e433a8b8d243e1a42032cb7303a5014e0258cbe80633c840078b2b21be22546b680cf00c6066c2cb859b21021a0c01b80311c1229c4501860314761cc43124031850a3bbc47b400f81d235b401c80310b22003c03c80a3014a029c98082bf02f2012c505802d814a1a7428084c50209003e01885910b1e0ddc1f08f15001e03a46b688951bc233840ca802d0bda014c02fc4d71d2100b6018889506ee003c78a837f19c241346f08195032e163c1f080e91ada017c032815d04d203bc0bc8eff1e0a2abc34e90dd0db204cc087802d019d019602f800f0062378432a869d18721a4a02fc0e900623c541bf8377001e33841f08d6d112a014c44190dd04f1014e0778049850a043c16180cf103200042d18de880633c5400780e91ada00e432a870900921fd452280311222041c0da819900a6123c26583e680a711cc23483e6809300e400d8079057e012c2fe8a0b13d6190c07788f9020900c63848f15001e03a46b680390caa1fd452289110b2619d4083868f036a14f42638a80805b2a9c07f400f807203ac031400d93ce17344d34001800234c2002c7f50b29000600080051b82031c0068dc7030a429c8648c93017e07e2006c0050002003485380c7000a37046e490c919260f4c007400d801a370c06380051b823724000854100a6312435f8791005a00c485384cb2192324c1e984e9000e043c0ba85c30e12209c5244031801a370c002800106ba4004490402d8d761d540068dc3000a370400083b507c6122464981df0cd200b4679803106960d6c1d28dc50842398c1b84031801a370c00380010cd212241f180c7000a370462480310c8a190c0ba8d9f104e165c0ac858914d500c60068dc307c6324c000848903be33cc058800700921afc37986bd0d72150402980311afa02cc6ad8feb0dae09042668dcb00be025c2828dc480bf000436b8241018e055c9588f8b1fd600346e18007006235f41f18c930912077c67980b100da01246e585630a0e051c33c85c90da2082423082e50d12) (ReplayFast.packedGroup 6 0x195c6d3891f040e1ec406480b902ea2bf218bc5f9022206340ba831701b90d260fe8f72867b28fc4d7816f14c90cee5718a6c83db29a4126416d8aee0d92024c8e703da249a004c0070011003e3388e8f0e520a2c1508a33034e2a12004c009001e225418780ef059600c2007c655009219042bb800f1f8e03d40ba400f81de01240b6889506763fcc266800f07d90cee69d8575034a0cec19e815f03b62684358874703222b148c28a7c867b34ec0c380e105421ca4338866b0d5a307a19dc57903662dca024c16d067600540218fbd067a1a7428089b501de22540d2865500922e344518647050e0a440c880cf06920a743948abb066d0d262df8a18867b06cc44a8191050a010c40c80ef059634f219dc8950676195490789111d410cee32a920f172200943238193246613247f9416d912a0024077816c86730e141bb8b910caa0eac2b9822b094d05b61c28377172219542c8858f0a42191c0c9803105961a7418788a280930eac0b68ffb01ea0ddc1c2822b001e396c024432d865a2ee219bcd3b0ce10cce64e8dd500be183417642db8d3a12944da853925ee437442b8693245205741d183a716760b6c81f80f90826179433e9200865b264c26a8bce864f19bc3368bb9068e2d4a190cc2b0d0d0c562b392ab214212fa137c30905cd02ae055826e861b1914068930b061a3d72055c18d01560eca186d19501f10be628c80e484df09bc07042d9803e004c73d8fb8857f194487f42bd8b6a033a15bcecd037109462e18250825704ac4cd82ad8b86033a155c69b0fb909be24e83a084db2254132c97b04ca170c4bb426584ca25ec08785f50aea043c2e585bb049a16cc4bc4265832225ea12ec8c7221d096632592b904af2cac12ace7d220909360af8907112a26243258115049a06943558e7d0322443c4b5424d912a2cac4c44241926619dc3324233912a255c96e82330482255c59581a502be0a9c4a782478cda1e2a120c69f046722544ab823304820f540bf80528483255c0af8a15165508ce4ab84db165606944ab86ff02bd074698081d0826723e409942018bf20802010c49f004108c65fd85ee845715fc573421b8bce3a42106c33918f907362fc897e8043008412a416d8466456a07dc497023e116493488aa803b15cc32a85fd20fa05447dc84a705220072029c0e3022a014c5048e972346286a029c9a5043628d402980fb030e0734523890701c61a64115816d148612cc50441cd948e05bc0718699022a2904249847d187a1ed435881cc80a7014c4a541cd8f820c9a029c20d01c6282415e8a1b0436291c4d28a3502de241c11588d91f4e1c9c13581cd0dd604fc03e80528457069460b8a0884371a7c0714213a0763ee2106c66701c5082649981fd8cee198a0fcd1e324dd038e071810f1499038e52680e3034a2cac48340e381c628220fac291019a08e2071ca4d0322286c887871f0e5621cc526819101c628a459585750bea05445d181cf93523b7c65840e3949a286c32d80e3146a0be48cc40e39412293407184ff034a073c4d18a28839f29340878a4d01c6282427f81a50c9604544b68c7081c72824526890701c6291c88081091485038e0718a09120e17ec32a81150a32093c2ee8a2881c7038c5238907176e012c0e78a4c81c7150407141cf839e043a071c1f5148e293451a8115134a05bc4838a092202038c521838913f507d65238a35129605c40c382cb0eed07ce32886ab034e21da0f3c5711135077e143864683b73be48f74145858602da059c609247a02ca040c0f103fa442203fc3f7023e492c4558ecd028a1c9438f87270f4e1e5439986eb1c3e13cc7e6813d0c66126424d81f303ea020403f85d708c23ac20eac4031975044e985811282c305841e0893883a7159c97c41d1819a024a0e7c063110619542ba85f517ba2cac81d815110363b7c8d78af311120dfc5f741cd935628d20e4ccdd091906e60dc889516b906e62e68a2e8353468c594410d821a2a0a0cdc2f312c5065e4ce81958356255a0c2c64d0cd61d143008e910d2e153c4c0417f87022f720afc15f030a25920afc15f02fd06162e1817f912a25a20bcc855093e24f405c927882ef146422f4167a4620a0a0afcbdd165616442c785cb021e16ec0c8895f0b66259a0abc9f713d20fdc4f24155994a267a0a8d22d0b29053e1488cb4829b1a1417282e905324ac20a4c5770b31051e4c69283128904ce18486a8821b06a4596410789422cda080c67f0c7e0baa07ec17b06220c0405740e997122f72059c69d0caa182418880b312c1039632a8c3281bf46048d740cd8aea02640d881b32606103c01240c1822e0bdc83b40bf8bea263c38440bd81f203445b840b9807a428205bc1c3000102ce2fa8cb1041a26ca051cabd11e90286320858f098500fe777803e813b006c03c801100f606f42fc85f080b336ec02c409ba5ea2c3204bc5f9164902565258b2a810f22545de85cd14a10196328809a80c7018c802819105860a142e1870d18a2170c0c885cd0df5018e1428819036e27fc6209005088a42ba030ca3f0b8e2e0a01fc69d04fe2e6c7b54031806235b400488950caa03d40008007007e06445fd80cf0b46021c03180611a0e019401280430005021e01880f50012001c5fd8ce1032a2c1438482131cde13da030c03101ea0024003800f1ada))) (q (q (ReplayFast.packedGroup 6 0x55e57b89f317a604d69258b60817b00c424e8657004200b41c080b7043614fc05e412196b60372083cee1047d02de15880b70b8602dc03d82bc816f01ec0168031070211141c18375004202dc57b8b83133a2cb45ef8171051223bc5b091d51d1e0bdc336873f17a502de04d8b4315e20b2457584e1025501ee01680210eba0b0202dc01901b901061648187021e055419d8d8880633d1c0168fbd214e1f6416283ec805b3d1c025849d0cae00c47b98fbd1ffa1a0406c8041020e00b411d805b107e2c544ec826300d1016e340804b074605b42f7823f08722012016c07b07560e9c020805b142200b402f405b893a16c47a3808d00623dcc34080210096016c090807b07563ef47fe8041020e043c44a82c3019e287c52780b7162d01ee03d81219e8e00c4853848f195a11a42338e9080f700c403d8fbc820f46ec720807b9dfe0fa2020c0311ffa3d1c03d8023008101ee018804b093a16c47b9803b107e00c48538f4707463ef4025849d0b623dcc01d870517ce46fa01dc01b260200ea018c49d0b623d1c0108375006201ec2898041014d0316338872904a2443c97a40a781d63fac0129225018901062fc8583008101ee4998657009600c44b180a70bf20dd424e85b11e8e008403d8705105208143d5809d0d121cfc125407b804201dc03d80c58ade0412053c0a700620e0424e85b100960ccc00d803a814f00c42fc86571cbd0106102809c806312742d88f470096195c02080c5000e041c018868112a500c64998f5f00963d1c24e85b10082031401880a7000e041c32b81a300964bf433a8e670685041e04485a4818b00c41ba849d0b62012c8c3873f1fd5029e7a380a7003601041c0849d0b62012c32b81a3033e4bf433a86811ebe199494b83ab0afa16ba053c04106ea029c4068828814f01041ba84bb01d604d2044c6810fa626ea020c381093a16c432b8f3880630e0424e85b10cae3ce47a38031074e001c7d48f6d04b6098411a40319e8e1a9c1ba8381093a16c40758feb00620c2c020801b011101060129181258900c624e84cf0d1614f40ae85b11e8e00840258657042a041497e868112663d7c73380310242201a018d253135900860108031008e010c7de4031893a195c0188f39004303bc0538041093a008495581108043029c0208f470042012c24e86570d0212ec062806880833d1c01880410042012c24e8657126609347de88530d020e0c07a89f914fe041a09ac04b12663ef4340838313f20092034c0690a55029e018813510e5029628d87f2806303bc01885fd009627e407a88590b3500c602088530b1e00c42bb849d120617f409a802100960b2c05384c30cee03d467080a5191608ea053cf610061028624e838120020022018c0310082214c2bb8579009603bc07a80a10a2e146c0538b3f16ad029e2fe8011014e14b44fc86f10916163c47440a18082127407a88530bfa012c0ab84c3014227e442c415781ea03bc59f80dc826b04d433a8662826b012c0fe86570d321a1a088c0f501b9041e2c28a2b00d300544a940418c8601044ed8068817304d40ab406980820a5414982910042012c24e865721463ef425e82630d0214aa020c04105260a540348075004a21641ba890680d3010414a80691236235a044c1bb101901a60208293052a041c012835305520acc010829101120dd424980ef017217bc0348c75104e014a083c0b905260a54020804b01de03de06e803b126502e614a800710b10226025849d0a3617fc0838703118626ea020c29305220084020804b093a17fc04481c7008626ea020c0170022012c24e92ab0d02232441f8fbd1cd614aa01dc681037627e2010c0b9052a008448d80210bf2011401e870700763d1c28d8a6308961004248403b804201141a4802101720a4402280430bf2190c01e87cf009608fc3838037002e004424e803b049217ac02083a7091e2c42020c3e901ee07da01dc0b90522008402280430bf2190c82f80db0f9e056455d8707006e005c143817500763904088403b8bf23a3c4e88b0c80433fb401d80b9052200843218e2b093a071c46b85f9009639042f586011f7a011c1c1804102b208fc1048abb081209ac222880a8077008401d80471f7900ee010803b00823ef2088c245076d027652a85ec8077127401081c7017205647f6824111ae012c1008fbd01de0044148849d070600ec0ba84cf01ee0aa47808c74804302e41498295009617e404e89f9004a04441a9824101de190c91285eb049a1d8446b829102b200841a5818702ea0cec18b4241855209021a5c0b905260a5402585f9013a27e4012824d17423a5c43943178832019c1e1411181720a4c02585f9013a27e4251409d8172190c04e8110849b0dd47de409da6020272088c0b90526128c05c8293052a21640dd40b98172214c2c085750b06137c2fc804b1f7a24cc33b80f51f6627e401283830aea198c00540c989be214c2ba800a817302e442985830b0203d406485750bf2012c24e865704c627e4313803d04020a0a064c04b093a195c08887b1062d02e63f88e9701ea214c2c18581017215d426f85f90096127432b80ef01ee03241318ff713f2189c02283bb1ffa0f3427f8175973209345698b47173a20ec4f140c98bf2012c24e865704c627e43138383006e0c5c92983a707d902e62fc804b093a) (ReplayFast.packedGroup 6 0x170c07c8113026e1be4094893102431cd40378071024221a4662886c82531e5c3b8807300da04ec48a82a70a2a04a209dc06f00e63edc0058908826f24ac44282bb12622312094c9231f8223ea090c73505761c8401d825d1125044e33588a90075040609e880281f300ec2e180f910b6212459587cd0e420694887884481f300ec2e187cd0e1e01b40388223044a09cc0d28b2b106d03de43d8fb710f903ce0f1886c8193038432b928e817b064401d40b7807606444388897007601b403880bd109e02dc46d82570e22231c11240bd912e00ec087806b0192236c12b8737017a10140e8825911a903262e1803a816f01b403880b68077225401d40a78c9a19c201dc0c90076239440a806d00e2029c4328fd501f21c52053c0f3126e0324039806d01ee1ba437187730e66029c46582e3054e23f47e0892481ef032401d88e501ee2052079c0c90076239440a866b01e61f8407cc6eb01ef3efc153892481e7194444740c9902a01bc0368917027a00ec472806f00e601b403886e90dc6155c3ca8fd51f6e2194005890a817b22c415d887080771d7405e803b019224dc39d87bb014e3f7c465860106162472064c0c9111d03568928fb681932054037806d026e032417788cb057602e605c873a8193035443280f3102a00ec351806f00e601b43438cb30a2e245c064890a81e701b40388655111e24b405e87151101035601d86a300da01c417987f10bf2242c05e873b014e232c10380d5169a040460581291062309206ac81500de01cc036891701933edc213879e817b2054037806d01731bac09e40b7910244b4388403b80de01cc03680b90eba245c01d890b1f6e1e7c37680b6814f0aec447403b81721d7448b806f00e601b44478815007604ec37187950e6613cc15d851f10ae232a01dc0a701721d7448b869d0cae01bc0398071017a13d427984950a3e151401d88570d262c9c73b8d6a817b029c3ae869d026e223c039806d0f361e7c3b9873d0576232c17786e71f8223f205cc06f00da1d74447834711960aec39d86eb016f04f440a40a78eba2492052c2070bf23bc43a4408d8c5617e4031407b8cbe018a03ac3071472421a02cc15f1d9a09b2024c2b703b500b60d481da804f27945b7816f1759002e0248021004e00b400c80590016195c089849d01560e442ba830d10a5002e32b849d009600b400580270f9e01ec024802100e901ee0cc8583039901d608980a680b3012432b8021005a009c089860903f615ec3d584a90049002e0108019005a225401386570016214c02485f9009612748518fbd161e031c14d400b8aea15ec0054049803222540168021004e0054009829b019100ee016804b0cae17e472f83330063004401d4027805a17e415880190042012c24e8657004e146c18181d70332418c1bc82071fd6247c1748299063a03e2013c657093a00b41f88199004e144c8558afb189d009e01682070032012c24e80310cee12fc25e8027171244dc3218355013100c610385f915820354597868d1fd601642b7402d912a008e08782b1009600c403480230c3e22448c1917f0ca20bdc0244023805a00c401183790d4e008c025849d01da01d495586770e020bb43e180ae80eb012c07680eb004a01d417680af075a133a03ac31b03fe0102034c04b0d3a215c18585392306017e38082ec8047006424e8015003e008c8ab82970722080c53f851311d900c601680190096127432b805f006200545878109120d00c6010808d00f601d402f80190096127432b8379014a3ef40348031120d029603a83791f51023624e865700f2068c10a8677097a4824414407b80be0064010849d0cae2bf40cc807b1f7a427402389dd0b1e214c075829a80bf17fc02f407b81b6127432b8199037600c632b849d004203640cc80db020a00c202fc0190042127432b86810bfa4aac4ee84bc8063195c012829b056900b61588019009600c434e8c790926008424e804b00621a7463c801900f600b400a80130536195c158805f058e10246a2405f8c8e005c008801500960114021803d006e2dec2c285a700bd01ee018802114e500b601082c70059010641c853505d100b602580310d3a31e4158801900420d7c3e78b2707ba00b44868180805b1024249808d1ae637f401680b91a1500c6010922905620cec0c38021059242ac01880410562006401685ff0149010601882b10676061c01082c9003212740e3802c80630ac401082c90cae01040188643251e0ac401080b680cf28c455c4041830e01d402d8905102d00c632b849d0c8e42ac1588021003200c4020800b0116031c3fa40418676061c16483dd0082362458d8067210a0f42018c019137a241a016c4930812362a00cc0210096127432b802d00620e041c1807b0fde07844a68b51003e00643408677245203cc0688a610cc6285c05e810f016d02f63eb9253042a1f2205bc2c90113061c19d8d1e80f703dc05b803107060dd47a3804b093a195c0908681161e009419980b7017a170c03d802d05b645fc09080f7019e15b4018837507020d9c0258657003e0b6404481a51729048605b869d00620e0c1c0802d0096195c4998963024103de0188383070200b4025801b003203da05ec0b7017a1fc403d8031070200b47a382db12622a8c095815d17be27cc0b5815682bb11140ac81a50189)) (q (ReplayFast.packedGroup 6 0x161c01d858b0f163a3c1a780330c6e063c146839709a21a9202cc15f011201cc4cf866b00de260432881550ce21ca41a38058811302240f78073133e19ac0af86511bcd02260af80bd032e01bc4c08089017a069417985fd047a01f44c88073133e19ac0af89451d1e234c3108287022e398413240bd80de26040af89a304ca401c539408992b2057c044809d80e6032c4cf406d817a01b456a806d12b201cc05e82a702aa25144c6899f0cd6057c3288a0d214d01b6037898100da027400c81ec813b145c072406d80760a9c4c980bd131a2514039899f00de26040af87f700da267403f8265013a39f446c89711fd60c12036c991017a2634039899f00da057a05ec51901ee01bc4c086a302be02f413282ef19ca2674080845f18f2038407c410180e6267c05e826500de26041778ce502be19ac5c0878a81f3065461040f780e6267c0d280cb8cd61e2c0af409d80de260417986550d4617f45a689930f3201cc67289b902aa264424b878680e701cc4ce815f013a2784136409d80e626740378981126202cc04e407380e6027606785bf12ad01ce039806f13021a743fc857b0c1225843488b9b127211b41e0407380de260434e830b0b6a4294067406f80de032c4ce406f80de264c336815f0ca21aac73e805900de264c336815f013a01cc4a2878b034a194433885fd0caa0bc43ef8547133101ce04e85fd00e6267c03789930cda057c32881550fb61e946f980cf01e7427c0d2878a813b256403789930cda057c3c5808902bd01ce03789930cda057c3288073131a027413292b91cfa03cc09590df034a0a74143823912b209d41e2894481e701bc039809d04ca057c32889930cda19c438b80cb133a03cc95c8e7d0ff2437c38481a504660a7488785cf050e25c44c4823904562b42079c57b1c82437c7a08099034a07bc7088958813b057c04e899d032a268a039c15f00e609b44d1894500e609b4037899302be0c94079833b249503ce039826d128a01bc4c9815f064a1a6c07980fb05ea2e04512899081e701cc136869b00de264c4a2815f01f6002c4c8407381e6033c03985b5133901ce03989910aea317a079c0731322032c63b899c8197171c4ab407380de264c336815f00e626744e28dcf12b21d1c05bce8f114a1e2a039c15f00de264c336881280df032c181806f133a032c28a8073016e26440af899f01bf19ac066ce8f0c6e0e5a039c0cb00de2674153838702f2267c005866b00e62562065c06f133a19540af86510196267c33586710dda033406f91af050e3a3a06fc9450a262634153899906c6045c0058fbb12b103361538325059601c2065c2a7017a0994037899d064a15d406580cd05220b2403840cd80de267432a91ae819702f4132806f133a17d42ba86550ff2144c24f83fb01be144c0c69234817b18840af40b7854e136486d8009245102764f0815e80df057c04e898d00de26441b6858a80df2514289809d054e26640af858700de3fb453b83150db645247e780cb028e247c310826c813b14541538999189e14e418183f3133e06144a24089834e255a039c15f064a194419d91dc80e30384044406f931a26744cf806f00da2642037c99d0c9a267c33586710e52002c5c082a080db065472c406b95b6270c0418a7c807700ec0c880b70ba600ec03585c30b760b542bd806d10c201bc5958151039d01be036803b0b760b542e1806b016e26a442d406d807602742dd82d5016e0c9432f806d011a241a036c03b013a01cc03680711faa1c440378257103901ce410806f8b9a00ea035c03b00d61734411406b80d61cb405b803b013a01bc32d925703821d0c2dd82d480df21a4038806f1da6069401d8b2b02d901ae03581a5027601cc01d815903ae02da039c06b034a1cd401d8b2b022501ae01d80730e4201ac05e80cd001604ea066c87b221e227205ec13b120202da039c1910e6a1c8404e806f02e221e415d886880d704ec257813700e603cc035407380e601bc3cb8fb7095e04ec39080b701f203dc480910f114101ae03580bd0e4200ec0c8812880d704dc09d8721016e01ac48080cd025102f62c38137095e04ec08080bd024103ce0ab80f2826f04dc0ac803a826f04dc257813b016e075c07980f8827705d4387803b0276170c42d41758e1e027401d806d00e22cac0d28fd50e4200ec422910f032221220b8c86d221e224a094c03b0b8604a20b6c5c3114d05760e882388227170c08940f3816e0b8c08080f31109055e0d980b70aea1954035840503aa03e209dcfe5013904de595803a817b1e5c39a80b700d601bc038888501ee19542ba81b3036207d4255886d03be0b5a05bc10f0075027601d85c30b9a20dc01d85cd0b9616ec16a881d021e02dc03780710276437c0d28ed30076043c2bd815121be014c11888231ff602746698ede816f02dc01d8071026e02f4314862d0cb6196416a85391d221a741a3869312c2180444982f7045a22b205ec03b016e170c05e806f00e217343308837103a172c59586550276014c0d2817f1da620b441184d305de32cc419413b807617d40874137936a02da080c7350dca01bc03682bb020104a6453910f1109044e44282bb118903e63cb873500de01cc07b8113057603e2089c7970e6a22ec15d80f681f33edc45f40f780de01cc07b40bd8f9a1cd405b803b017a) (ReplayFast.packedGroup 6 0x15cc0e94053822a014c3c5401b822a3a3a000c10f011a00042e1801b14a617045df401b8002006c2e1806f011a44045a1406f8036076c02f8001011a170c5098ae110ba2b0c5ea8af48003064432f801b00be023403982c3165630ec00081a5169602fc0378c04817f06e4503909902d901be00d808d16962cac0d2865f017e3b2c84c87210e8e1bf40378997240502fe337801b011a2d2c4b7913c80e702fc105926f0c163d048ab808d1b7615d403940bf8aea17d49808655017e3d040a8821281d33fac17440bf840e17d42ba8137165502360c8810f011a17d42b4408d920e043c0c8865f00be023204bc641192e17aa040c5cb0069006e0878393012e0a9c00d810f01d215d42fa8159034a0a9c3258bdd0b9616ec05f8367006a29ec56c89c10cda0202074c5c302b2069402f864b15d229e456189bf15ae19b413a83c48037025c0ac810f01d2006c0089301037903a6087869b01d225cc5608f69063a02ba074c159034a025c1538f690fc609a4817810f19aa03a44d18b5e812f064404b805f0cbe043c1919296812f043c2fc857500fe017c32f869b05860c8c59593010caa0a9c0398bdd0dfa051c04b80f917122c9c43a822f120a258c2aa815282c305d434e86090d220cd4198830b03f625842bd831102c223da065ccfd0196086467f41758eba4a5c9808332812f182c2058b4f012d05c634e89510a3231b42998f69066230ba0b6d10115fd057e32a8fad05fa12740cc87b924fa1302039c8cf17dd017e0c8810f00be0414199405f90ae0c2c98882ef0d3a01cc02f415786be25b4148820c82ab0c04188830b10ae4c4450040c5818a494a089c301062247cc062c5371ba901ce29c85c302261a740878961068e0a9c3498313116a05640d280c5089a01ca062c69d068e043c3498313116a05640d28113054e170c4b082f30bf24acc039c64b00e603143378a3d0371044e32a869d136a0d1c97b85391676044c595905d077a46ba0a3c5fd0aea4c0c1038f4112223c4a0a0c983112a2dd209bc1511dbd04b619c8f2e8257195c0cc91eb1d0e1302094c5fb246d04860908129010e2dd44f3816f02562f24096812116ea2b9469d90230c621acc0d281ad21be2f0a096c12116ea04a404389e702de34ec10b82f701ee42dc336874717721b9438783031fb22e9c5b686791f76251c7ea412b82422dd4094808702de34ec8d5874711bd04a61538bb90cda3da417b812116ea34ec8114121864e34ec10b87c70aae048409480418d3a0bbc42b87fb06160d1c380853f025a4474020412995ca085c4668b6714ad04860908ae502522d4c90b8a5682530c9c572896d163a019452b41218e520c9c19b4113868e27c203fc6550fd100ee01d807e820300ec36740f380761bda029c053034e2b4a05ec47d23721f1c86f86010aae06940fc409d8d56095486f409581063f3a01ac095006a027405e810101e62e4c880800b171503ce08785cd0b762afc52d40bd912a044c5958141021e17342dd80bf14b5027604a8035013a02f42e18191021e0c8c07940bd8202170c05e810f135203ce2dd8bd0817b002c5518bcb176a134c8b08191163d027604e8101017a170c23f40bd82522caa04ec931021d00d604a8101112a00d405e8b5901e62f3c04e917f05e6246436f89e90d6219c43d4872902423fcc13e851f001600cc1968e9e8243236459140f3813a45fc8fb80f2817b225408089a3034a297c2df81ab019e33045e9409d824217e42ba85951262292c5ac4035912a2e6404a8101013a17e452f85c717a602f483c8034817b2de452f85c717a615d405e81a504ee17e409589a316b20bc4103930322ca1f541618c2d0f1504ae48c840502822d644f487d1179d02f686f8120813b225404a810102422f648bf86df013a033c44f81ef017a2d64178916501e7468c59140bda2fe177204ec5fd22fe03ca04ac101112a1b7c04a80bd15222de4095809d028e45fc09b91df1239051e54882750dbe49bc0f7814721be0694713413b84ea2f6a04ec13b013a033a0a3c631234e034e0698e1082772de454886df0c1245fc54f8137a2fe2a445e780f713d104ae44a8062817b025444a8113050a018c0c8810f16562f74118888305860dfc1228279017904a652585cd1459044e2e680e2812b040444a81131732241c0948095168104a608089070caa22545cc81150dbe2aac58582570d55044e0898129021e17342dd80b314b504a632a8a9114be04a45558b5904422f6405980348253297c5488b23013a089c0678ffb1752020c4f441138226048652f85c717a5044e2e1810f0b762f4434e86090e864b0c34883a90616178a080c89515da173450740f9999a104207bc16f23b9032e67e8253043a36aa05ec0bd175e37ba05ec6150c2e37b204ec5bf14bd02262df8a3280e7192c37f80c50cde2ad2037ca270b76288a036c2a717bd0106097812d00260102019c03300da144c324806f13021a740448073133e19ac0af86510f8e1e9c019806d0a26195c6f980cf05be0d1c62789b5199a104a036c06d133202244c68073133e00cc335815f0ca205543e387731f82008c0a340898066042403789810066146c32b89b71702027202cc367161100ce0af8073133e19ac3288033133a19c43948195054100ce02c841b011201b44c8899900e6267c335815f0fee)))) (q (q (q (ReplayFast.packedGroup 6 0x2345c380fb00d22d9207dc62108b503060d18412811b0004046815106320a440609075022e27dc0bf8be502de04e4375874d01f5030600089f702fe2f940b7832508b6194454d80c101ed05fe0a891f70119053e18c82a7029d0546000845b0ca22ccc46c8e7d02a22f94153917f0d550546000845b13ee2ccc46c87210e8e03ee4cb8a70811b000407d808d17c903ee0008b6508b627dc0b78ecd249621343908035022e1d1c86d853905fe0caa046c00116ca0ac400082a7006a1a6c22d89f701f62f22042c49f0069017e14880f8808f023404240018b9a000201fc0f90f9602641b082f10132081c0a84001808e000402f803f063d00060bf8000838b4c3401a41678bf2059c11b405f8002002c02f40738a36450202fc05f00e506de283803481c74bac4e1409586d2006a045cb5514fa48844e18adb23622b72033c9c3157229f490a89a108b600d41088067192a0dac39e83f7014e19c456d806d1a7630c4577808a80fb0c94031406d838a2f7c0718af7170601b44f98c0911e2452431081171f9e2d840db8a7500fa2fac596835904d63e9a036c9f315ee01b45d881c517be038c5c18a97229202520e2c9f305621a6c57b82a7006a07345b0866d234647dc596406d925e273403680e3181227cc28a8af701d2436a036c0350cda038c03681b717d505e64aa915e81c7038c0e280e3152e2bdc0bc818517622cb45358227010627ca071c1c7068e071c0718035125e2f7c1798af7088a4ae473e878500162f0c3f5899d04fa236459641cd95ee03ec5e141c796c22bdc337844520b507165b08af7075e268a0e0c6510fb506f632e803481c70554071417995ee0614596869d05de06f40bc890f006906f657b8a97030a2cb45f5866b00ca29aa0ddc11703de0daa071c0cf0b7e29aa036cb8300da150457b844513e6302407b8a970376038c7ec8539094a19dc28480e9822e23c2071c04b006a038c10380e8837727cc5c1806d088a153a036caf7088a2f7c03682b11ed21a6c01a8bc305ee19b48118a9713e619c474780fb0f161d3c14386b716c106de5c18445125e19ac0db8bdf1ed214cc55282f7038906de3358af7088a06ec59681b70fc218d4143828b0f5a2d8418c8b83088a46ac3a385410cd627cc60480f7065e0d0454b8763118106ee57b8289036f19ac7478af68247048c1f4801a83571a0465c41a9854e00d2014c02922d5068e0148ccc833f00a48f5419b805212a20ccc029161d065e01481d2832b00a40cd41938052256a0c8c02912c5063e014871c831b00a4169418580522aaa0c0c0290a8d05e6014898682ef00a44db41758052117a0b6c029049d057601490c082b300a4841415380523c7a0a8c0292229051e0149048826f00a4370413580523f5a08ac0292095043e01481a2821700a472f410780520662080c0290aa503e6014864681c727cc604813515ed0306318866b08b62a6c5c380bf93da0a7a05dc29102b902d628a8034805700ac00d40398bea1bbc01c40b18b7a006a046c6c70201020616185d080f711ec00d40358102225401a40738b0e01ea037c1691d1a03044004057805205da029c5cf003500d601a85cf14bd011e2e5801a807f043c53380010e8600fc34085f70bf205640c9849d156500fe151810f0ad2299a001c07f000500e612f92d2805716f42e580ce805300a433d867f0056011c32a81b700723e7401f8ea7020d011e32b804701c219ec01f867f00ae08fc03786550ca6014a02bc0471e4200a2015c02b008f02fc014402b8052195c61580c71f6100a696c808d0caa194c94b803f00562fe40148c5907b6006c2ce861518b616a462983eb07b600fc0238c3f0daa11441cf402b8b3a00a402b86170c3631a42d48c630792006c1f5802b008f011c423402b83d600fc97786550cfe194c33d8c47005631cc633882b183608fc10f8ccf13fd015e014861b180100a6039802925b60fb2027c5b5055900a6014807307be4b8a014c1370176042c07c807307be038c0a383b5007e106c2418437016200a46298c3f03d2015a014c0b103d602d46218c070052013a05ac02b022a1ae435d87510d8e02d460986f508ae0d442ce859f07f2496c60e40bb821601cc1da80f9007e054420d842f086e311462b80bb1829054603983df25c604de32a86571b1e042c01f882f184e03e40ac867b007e19fc11f86550ca604dc4ff8c06826f07ac07c81590ca63282085c10b17fe10bc09b41478c76099c2d592d88217042c09bc6550cae363c4178bf2821701cc1ef8bfd06a2115c08580f917ea00fc5fc80e3076a106c21b8bf1016a1b243628ec50ea2403494483f9180616742e982670c25038e32a863b0ca6038a08ac1e524cd042e31e8467099d02ee0f2853b016902c601f80bb0162303a07cc0f90caa194c94b807307560fb207cc047007e195433f86570cf606dc2f78f9d072a10dc08340e38b5e4a5a01fc03f011a4b6201fc03f055e00fc33e867f0ce6195c33d80ef01c20c8205fc10b1095023632a863b0ca63544439403f811a4bc496c803f04f619cc648403f811a4bc401f408d9e924b64339924f050501ce329865510e501be32b800080a727fc610401b912a038c2e68ad300a60a2c00d4053968e241c63d8b1300a62a2c53a831905e245944808ba500de07bc640406f8caa18043018697019e) (ReplayFast.packedGroup 6 0x47c43c84b50425029e0e780850432026c115845b0182007410a866f0fb61ccc3ca811f10f23f1405340c1803a08540e78085043221ac3a381a90047008c0ed40858136007410a866f0d3a031435587c70ce21ebc39787a70d6a1cf4071808504de065422d80d71fe606dc060829481af09bc04280d7097a46b415d40c19d2206dc30780c081c708ac0d481db08fa1a74192801d042a19bc0e7823b042209b47488ff30d26180410982f70c3a0a3c94082d10486045c08c80e308b604b4307816100da052c81587450b8e0fd438c41618bfa4b440e240e39fe6084c34e8961019e1a7400e82150d260bdc16f40c58d3a026c115801d042a073c11e811f01c6039434085170422094422d8cc705b6033c4ba823d198e084c00e821502c20bcc34e80c5068a0bdc94087370e5e0b7e15281cc85b70c044e881a3834624a2128c2f30d3a007410a823d07ee3f143cd879f0f4e1cf46f980cf060203f4062834505ee0c3c940821281cb007410a811f0d3a0654072845b00da002c115821104a2125c1cd40e3803a08540e7811f0d3a026c115866f0fb61e5400582c504220654668409b803a085433781cf0bfe1f6c3ca80e30d3a0bcc0bb86e7016a084408f902d0a3e3fcc349821305ee026a071c01d042a038c0e7886b0e8e076c10c802382de008a01ac18304da00d2071c5ff0a32038a00dc3bf00350b661e3801a85af0f4c00d405580aa006a16ac3d900350b4e268801a858b13ac28e42c189d61052097c4eb025d04c62758130806b142401a42bd8a1600d215dc50d00690ade2878034856b101c01a4127824e00d2159c40f00690abe27e8034855b13e401a42a7895a00d2137c513006906be28880348307129401a418180f2138a022c045022105ce177826e80630bcc0184039807230ea094c51b0251026e3378f328047422c0e6401d85e200740c081db02e626840c18d3b00d2073c10c816f0482422200ec173003a01b40d781db01360a9c30082ad004608ac046803507ee11f41088251092e12c48e5801b0ede1e5429184ee855b026c0d781db045605cc4d0800b042212dc798801a854f08ac0d781db02e6023400e806d0b8a006c15391f90f761dd43db802304a10a9e04d822b02e602341fb8f3100690a8e0b7926c8137007404d41af845605cc04682a7006a0fdc00e90e700d900760e6823d0039060e0118173935204b60b280ce814f08440108212814717f40968b4480bf15cc02f401d8b7e007406740479dae0732017c047005d019e1818034805f00bc8c6801a805f00bc0d7809a808f00bc10b85ac805f085c10a866f011a0a8c3008603019e00bc34e85010d22084c17b828f245e1ccc3ed84451a7615cc0518066805f0a8c0468603019e181c302821704aa085433781db083608ec10c8275014e34ec3388e2710121d3c017902301ee42dc17d8173008d029e10c8275042e095410a866f014e384c109818f030603dc0e740a78e721cf42ab80a71c22149403642a3842e095404682150cde0abc10c876b055a01b469d85fb05450abe33781db0d3a1dac03682ad1a761f6c3f08acf0e661e943d680cf0bb23fec28f801b15923a6a156c76b00da3d1c00d8c7723190a8e13a88c10ad62f6a12fc47d0455060e1428c4c82cb16fc0e640f38c1248f2040d22b039e01ac10c816f0122060c8e28cea80cb1944358821b237218043e385570e8e08742e98603019e02045fb80f302a2019412f90b681e72524107876c8103194410d91b90c06033c30386050ba6180413a8081054625243b690b703de45f473a816502e62d9c0798dbc8103086c13a8080855319440358c18853701b414bc9a9009d0a561f98df3019d0a4e0d38206851b0a3411340bfa34608ba013c22b044a087c113802702f218c405f428d844a087c145c9cf14e90a0e10d816f03f509ee145828903d509e601a8303011909b629c803483b3048410041d1a3460792065c0cb03b207420c0c5ff030109ae71a822684cf1ed40064265804e3a3411340e38096054a000c00101c5022e000808a80cf0004033426380023232036c00100d90226000808884c3000490d412180020482035c00100d503fe00080fe80e300040384033800200ca12fc0010679009e0008026801f0004007402d800200b2086c00102190976000833a80c3000403040cf8002033a12dc00113fd0966000847884af00042f0425580024882129c00112f9094600092f2849f0004630424d80022f12125c001081109260008b54848b000440c418980020622120c00123fd08fe00088fe847b0004448423b8002223211cc001102d08de0008862846b0004473423380022cf2118c00116fd08be0008b16845b0004546422b80022b6a113c00116dd08960008bac844700044d7421f8002279210ec00113dd086e00089b084330004562421580022ae2109c001155108460008ae4841b0004583420b80022c72103c00114c90816000884284070004420420180022a3a0fec001152507ee0008a8883f3000443341f780022ca20fac001169107b60008a8483d7000458041e980022d4a0f2c0011505078e00089de83c300044eb41df800228ca0eac001149d074e0008a7c83a3000450141cf8002270a0e6c0011431071e0008a3e82ff000451341518002272a07dc00114ad0236000808d170e03ec5b280410002)) (q (ReplayFast.packedGroup 6 0x8540dc80fd03ea33b409780330572077c1388232825f05ac09f8e7f2219044e08f8cdb134601aa07cc55102da07f2058c9331ee603bc02240858d3a1a3c3078dd480fb161c03e402f8b0e074c166823d005e021410c9297060231b2042c1d3059a00bc326866f0fb61e9429982cd005e1a6c3268085154202344b082528123074c166802f0d3602c428f80f91a761a4c17b80908163074c166802f0562074c166802f0162033c2fd869b035219bc11e8d3b029a04ec1f989d1011a09540df81130432157c33882130e7a42c2089c5730bf606a428c82cd047a044c15581cf00fe04bc08f8d128163074c166802f01f206a40a68d3b02760fcc22080b0827725740d440f983a60b34158802e817b002403640bb8432073c023851f0545029e69d86850d0206bc33680a7039e08ac10c8023008e1f6c0e9814d0a3e1e5413a84f10a4e38cc56e8117042a02340f782e905ba0baa053c289035e19b4747404f81020174222806d014e06bc3368671009e1d3c394822d1d9a02dc0fa40a7810e09342c5404f83821aac3ca8785009e1094100404f809e19dc34089d112c226a41f9851f055a05f47b881e881030174222806d044e02041188517035e050433684972241020611381e300ba1114036868108fa02040fd81ad0106029c137866d0b6a03c446e80ce814f05041b6814b0c5e452a040c05d00da0204337829704650206113805d00da002c15f814080bb040402e81e3044e08641188651014e19c486f80810e5207ec01f8a4b0465029e336866f04de02ea040c7c721be1dcc0d2842918d603c202ec10100ba08ac0ed817b01320e740e9806b010209d46068c1101790266011800b1a75017608085750d0a19dc4f080a701f201740f0809902a103e60dc81f7013343c48b3819722c90176053810100ba2784342816f01f202640f681e522d223c204cc67704ea42dc04c874d0a3e214207cc18908fa009a053c10100ba194433b80f9027609bc336912f034a062c41283670496051417b80a702de466c39140a7814e08920a2c7b5014e099209dc10100ba03e433b813b0d260bdc0a282750fda07f20a2c7131e7504ee08089d281f3194433b821d043e086c23e809d04ea19b413680998d1e1a4c30082f7065101764f081010aea4c0400582c500ba024e981809301320acc670405d8202002c16285750d0a19dc0f081b9030205bc0c1826d01f21a3c34982b7050e0bdc2f4805d02cd040628b81af032606ac05d810100b2053205dc6810aea01fc0f18227046602ec1ce886f03f502ee2ba80bb110e26a4377820d019e05140e341018356064c28b81af00b2040201fc575007e43e404940599a7619b435587850ce21ca42ba8e8f05420a1c0d2803f031601640f441018356064c28b8d3b035e19b433887290d0215d403f867702021a4c17b90230cee07b446c90f103c904061ce81af0cda145c2ba86850d02147c080895d07e63d040f7813b045a0804445858a82771a0409d41ab835e19b428b8d3b00460864023814d03a601ac28f8275101231ac4ae41938a2e34ec0d789e10046073c10c8047029a29620c0c677103e0abc349878301f1059e2ba816682fb3dc4279811f001905ee12f81da82c302540b04173845a0754115822103e905b685b8230829b125c0ec412580da19ac326814d024905861699122829b19ac32683f7029a08c40a0836d1ca105361fb866b0e8a185c0e54125824a09aa099c3f70ca219ac95c87e10fb639f43ce87a50bae38a4319863503de387c14e8117034a0ba476c89d4824b089c13b81d48183124c12580c11bf903963019263019d02be0be80e50056001c94b85fd024a06c40d98b9f05f2441c05782f302020582057c6a302da02bc14c82f31b4e04cc0b982290f79049601592970bfa05f417c86a3197a166c86f85fd05e627e41c283771f524bf483e81ab137637840c09253024a461a057c17b061202bc0ff814c81cb039494b85fd05e605f401582f90d46064c299816082fb00ac94b82f90bfa0bcc243853119863fcc53981618d4606a449f8ff3020a1a3c3498269062638740978cc324d6038468a8d4709da350c23781a2827f3a7407e813e824f0794041822e818b008c0e780c51a75046613d829e81fb07b404181f481cb05f492840e38b7e033a03dc07b0455035e1088201034e03ea062c1a90eba145c0bb80e4818337fc2768d728173171c10340a79d5a07f204bc381146d024602382190122025c242823d18d9025e02382190046025c1154091808e08643518023012214642b28f6906623394036823d0b6a03f406740918d4611c4035856102fa024463740979fe6084c0e981cf0106025c42b8214812f06a40e7811f01724a02023c02303a6011c04b9023008e0bdc86c40978cda06a2042c1a90cda1a6c30091df0d29011e0ed81cf014e008c0428215008e025c07b81d2812f08f4336866b016a116c06082b50bee049c04b81b6808f073c0ed816f0046074c1158fbb0dd61d3402340a783b60c9401181d3022e029c336866b08b609d4060822b00d611f404080911821030605a82b50579029e01181d3039e076c0b786b10e8e011a042c1cf0046074c337886b0ce21d1c376866f059a076c0b7802f0456491c13a8add059e3eea011c1cf003a0854042821910d61d1c05380230cde1f6c399823d0352) (ReplayFast.packedGroup 6 0x63417540298cd6007432887e10eea03941b391cb0a86448a013c08704ce0502010c66b0fc21e747b8802d02820a8c006401f8b0e1d1466f860103de049417b82e505d21a5c14c815b2515006e00e808d0cd6053c00d85fd00da47d405f401b829e0bc404681530036007417887e30c0204ca00dc01b045d004e009866d003e00744d486510ce21ca401f9296803f00140fa82150ca2004c95c878503d2125c02c840d00d9004e009829b049d004e2fc801f03be004c15980208027007c0ef85f9002600864e880e28027007c10a8651035206e40fa847d03be4c042ba802100260a9c0ac803903d6009c11982c3013a09dc62e8cad18a1009e10a86510aea17e434e810b04de0ab44b0809d00fe033c0e18c2280434c0467090de803f4c042ba8092803302d40bb4017822e0ada00ac011002a005c00c91f7000a04840318009050a0914031858b06ce025401392a9034a0ec4614878a802f005c00cc1850029005e10d8015002207ec8fb81fd050603a400a91f703fa0014100801122ce19e425980ef0065005600880170ca2007c00a801903ca05440fb820d004218c407b40198022005c00f8019043607f40fd82451f4d0066008801923460096336866b04f100660088017003e00541448021043a078c10f847d004a44bc08d8065034a006403640258022005c00a8289004219b4335826d006a023402880ff019d008600f8e8f229219b4335818304da00d40db808d022e0ad409e8083004d0056008801700420a2400a8e8f0cda19ac05a80810119005633b801f0ca2009410d81fd11b205bc3908e7d0e8e0cac17b80150d2500961448e8f0cee19b4335826d016a0234349805d05ee454403640218022005c00f815103ee08340b780210cda19ac05a808d024e017408683fe8043004400b820d003e07dc0a8816f02f2079200fc651000a3da40d482f70cda007c00d81e52046083200fc1a90cda3da417b8651003e408c0fc804c803f08d4026401b8a32029a00bc011002e07440f991a302fd005e336826d10ad0046005804101e604b2005c005039e074c69d8219008e14cc13681db0cda03da002c895000a005c4394005800a002c0af4005800a0044499868101d62df2008c89500220b1c44a8017000a235c7e8824b0926351200cd0df011900160058019000a3dcc2c8858f16d6214a00ad2b904d9001686f8011000a005406d8109018e006444a808d003e15e43fa80770035007e00c8011000a00547b9837b01b6127400f80771179007e44a808d00320044002801501b60424063849d22ae006e3358f7306f6225424e8829244a01e411f823905760fdc00d81f90bfa012c97e401b847a19445064015818e48a47728eaf01522a1c06e838d0316027c321859901861a0c0a14005800a00543418b38800b004400a8683020a031c002401580220414063801b071a1fd4429849d00360e1c1c68011020a031c1bd8025003e0ac400a401f8bfa066200ac89500360e1c0088105071a0dec06387f5003e3abc0818f89004a06740d092bf002a02b413f80ca802b437c44a801b070e025c0088105071a031c3fa801f1d5e4afc00b824b0552040c7c480e7049245c4010851f099a00b400a854a8043006424e82bb112a005c1c380c0803f03b4064401b9ee6006600b8011093a1a0434284bb003213740a486430af215cc00d81050f6202aa00dc011158e369c41f40199ec2010c06384bb0a3609bc28b8017112a3bfc06e849301da048c94589c7099a030200bc0170022127400c894d01b2036c1d5800711d6057200cc895252e22540678019002220f413781650ca2226415088d903ca069c0bf4017926609bc342849d1f7a3f1c00c8f47112a004400b92970fde13ec914819f03360344219857b058e096c04681471b5e0fdc0b94017912a3f1c00392971f7a0e0c008849d075623ac075815c802b00546fd82d5194d005600d82d91951004600f8011093a423c33182090cee3dcc955805b19910046077801f004212740088015002e00a400b804511ad00a61c3837b0702025c125802b00be15cc09b818f166a06d411e81f904ae08140d38da8802f3ef40088110802b007c010849d00522e82008c707003e002400f838d00221c2400b40118e0e007c1c680150022008424e80750cea19dc899859a802f007c1c680a100864aa43838021007a0234335849304960aa4007808a8023007c010808f002a004400b838d0e0e20fc01980b1006e010c01e818704ba03c4039847702520b2c12c805518fd03c600f808f0e0e0022039c25d030e0e340c5808d0cd603c428d85fb143a01ca078c4930552364c641867105ae1d3c07c40b1811e028600f838d1f79023e00f80a11fa2235c077808f030e0974249824b1a4d028607a891a811f028400fc0b10cee198c010806301fa007c00a849d0162008428d808f020e043c036826f200e04c407840fd8042127409580b100421114036826f0cda145c08981170fc203f4375812f01de097409c412f8cee3e2c03ac0ef200e25b40ab8075041d044e058851b0042044c82692bf1f7903f601080fc822702c4010806d01e303c407ec1cf01fa086a078c02104b603c207ec1ad048e09ba078c0b10a360084137866d0a2e1a14078878b03a503c6222806d0cda044c07e829105ce0c1417582f703de03c413240fd8cda))) (q (q (ReplayFast.packedGroup 5 0xcc043800d0242080402580030c4245240f4914d022e459c10591a30cda06f2009c0030a321a6c08a81550bf64a5a001c01b002618840028d3b042208f41158003002e0bcc34e80130cde1aac3ed872f0f2a007428f826d0a7a14fc8b9926d02c21b349298357186e058c0468345057217e417b8213039a18ac15280ce803b08f400b80850259006e00d81d3002e08f411580050422004c3378d3b0f8e1e9c3ed8733003a0ccc046401d800a34ec009866f0fc21e7400b869d03e2176428f86cd04d9006e3108012802f00140098621002619bc0018d3b002d000e014802b0036000c00e80af0bfa0bcc49f81a900263da447082f7168a3b344558727023e1e2410f800d012a2c22001c0290056006c001808d00da171c1038013035207541118203007500ae0148003011a00740d4802b00da47d4131402b802600ac310822a805706a4009808d07ee00ac0678301058200c401185fd1496427a018c6511a7609049328c5500f60724632402b83520fdc009866f0c0637cc3d388b70f8e073c31189c88053000c04680130052076c0fe8221040d00a6009808d035200a40f8802b0456073c08f8b8e8057004c0f881a9059a3b340ee872505ee1e9c48e86011c5205ca014c1a90026074c11682370076086a013c07d0431008605c806c8007000c00ec0130c42076a001c00301321a6c001801d042e0014025804f03210076001869d032a00c4199401b818a076a001c01b000600740098ecd0e3e00840678733088e06a4009833f01fd00860d482cd0c120c0464c857b25760bdc0ee81ef034617ca001c1db0006335494b400380d60014001401b803608f40ed821900fa01b4080804c803b07f414989a30025006e03189e10025005e05d822a800715d42fa839d0005004e0098015002607d40ef80e3042a07b40ef81a704e6194400b8609049e49bc05981ef0466034c3188e26802f092410a81ed03be069c3288cd703c1004e00980170036004c00b8d8503be093c051805280370224067401780d20014046801b002e0bc48b281ef06320074640860104da1a5a00bc08d0036005c875818304da133a00fc8d902a1005e33581a9005a007432886710e521f84375801d05e2005c0f1820d0512060c136829d036e0adc0d286770d261a0408b82e121f604f200bc8d902a2338c0c1826d002d006e00e8651011a19ac00d801f07ee0a3405f401f803a194433587c70f4e0b14178801f00da117401480bf004e0082014c2f114ea06ec8b240278c021a242eb8e290c6607bc88f9174804319ac016801d0ca2008428f87c70f4e0bc434b82f70636009c06a8117005238a40f381ef019e) (ReplayFast.packedGroup 4 0x9dc07d400b8cde19440e5811d05ee3da404340098422193c011800a8003000c69d80010046009c003c01104290006000800d1a760234335803123561d1c001878b0c4207a407d80d7132e00940434001811a19ac0198d3b011a19ac3388729072e002400f878b000e007400080bc801334ec046866b00620e5c33887290dda46ac3a38007003a00240248017132e0e3c0ef40099a76001c046866b006219c439488d923561d1c004802d132e05fa004c015000e0024145802080630864046866b186a02343358219006200ce31b8e8e806334ec10c8013000e1f6c0a08003072e007401880cf01de18e410640319ff60182013c027012201b2015c015046500a600a81ec804b1a6c02b401d89b2006c00e80ef0059007669d86b10e8e2b34169800d132e098200dc0250005005e00180b51f1600d2003c0030a32001c02640138006005c00d80131ed21f8c4708313020a18440b892968037005c34d80030036015c00a401b802e00cc0d4866d0ca218840f082331ed205a45dd4017803a006c00180170cda02d40ba8014802f006c01980170ca203348d184d50502005410e806f155a08c200ec01b01c200cc00b86790d3a061c038825d183e0b248b38117019a23c426a821c803700cc00b8621000606e426a80df019a02343368066802f)) (q (ReplayFast.packedGroup 3 0x1b2004c001000634ec04d4001800219443108009001607b40068e7d00064ae400c400d80020024310800b03da0bcc6c2811904fa004a005c01500d20002004c2170ca2002400d800e8013085c00a400180160004004862100550006004800b000218841198901041a468c2fc866d0cde08cc00182b5016a029409a400b80020024005858b0c420d9c00d8dcf0f161d1c0d2818b00da27142e38029016e077a005c001001600340d2800303ae035a006c011001600240068001002e082c48082010f1619b431881a9053a021c390816f23b5005e3288ff1221e19b439081a90e8e4464043400b801200340f4800b0023) (ReplayFast.packedGroup 0 0x225400280090002000c0038091005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28188 : (runProg 6 (evenMask 217) (s28188,get4 s28188 0) p28188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h10 h28 h30 h46 h52 h54 h56 h64 h72 h75 h78 h84 h90 h107 h108 h120 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28188 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4064 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1053,(R Z5068 u84 84),Z1053,Z1053⟩,⟨Z1900,Z6010,Z1900,Z1900⟩,⟨Z2825,(R Z7762 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z265,(R Z4287 u90 90),Z265,Z265⟩,⟨(R (R Z1232 u72 72) u120 120),Z5217,(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨Z2052,Z6786,Z2052,Z2052⟩,(R u126 Z3207 126)⟩,⟨⟨(R u75 Z573 75),Z4559,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R Z1578 u63 63),Z5429,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2334,Z6986,Z2334,Z2334⟩,Z3506⟩,⟨⟨(R (R Z806 u72 72) u78 78),Z4836,(R (R Z806 u72 72) u78 78),(R (R Z806 u72 72) u78 78)⟩,⟨Z1752,Z5638,Z1752,Z1752⟩,⟨(R u121 Z2550 121),Z7417,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4131 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5096 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1931,(R Z6114 u10 10),Z1931,Z1931⟩,(R u57 Z2935 57)⟩,⟨⟨(R u7 Z317 7),Z4339,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),(R Z5319 u90 90),(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨(R u121 Z2117 121),Z6834,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3303 126)⟩,⟨⟨Z615,Z4656,Z615,Z615⟩,⟨(R u127 Z1598 127),Z5483,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2423 u43 43),(R Z7073 u10 10),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3564⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1791 u43 43),Z5696,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u52 Z2620 52),Z7494,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4181 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R Z5127 u84 84),Z1129,Z1129⟩,⟨Z1971,Z6359,Z1971,Z1971⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z343 7),Z4392,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5345 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2186 u108 108),(R Z6887 u10 10),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3357⟩,⟨⟨Z705,(R Z4746 u78 78),Z705,Z705⟩,⟨Z1654,Z5524,Z1654,Z1654⟩,⟨Z2454,(R (R Z7128 u10 10) u28 28),Z2454,Z2454⟩,Z3610⟩,⟨⟨Z917,(R (R Z4947 u78 78) u90 90),Z917,Z917⟩,⟨(R u52 Z1824 52),Z5775,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2675 52),(R Z7589 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3827⟩⟩,⟨⟨⟨Z182,Z4239,Z182,Z182⟩,⟨(R u71 Z1169 71),(R Z5172 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),(R Z6567 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4452,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1487,(R Z5376 u90 90),Z1487,Z1487⟩,⟨Z2261,(R Z6922 u28 28),Z2261,Z2261⟩,Z3449⟩,⟨⟨(R u71 Z751 71),(R Z4791 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),Z5575,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2502 u108 108),Z7326,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3649⟩,⟨⟨(R u52 Z977 52),(R Z4996 u78 78),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1848,Z5843,Z1848,Z1848⟩,⟨Z2749,(R (R Z7648 u28 28) u108 108),Z2749,Z2749⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4084 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1064,(R (R Z5076 u84 84) u90 90),Z1064,Z1064⟩,⟨Z1908,Z6049,Z1908,Z1908⟩,⟨(R u127 Z2862 127),Z7822,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z292,(R Z4299 u90 90),Z292,Z292⟩,⟨(R u57 Z1239 57),Z5245,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2067,Z6794,Z2067,Z2067⟩,(R u127 Z3246 127)⟩,⟨⟨(R u75 Z578 75),Z4575,(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1582,Z5444,Z1582,Z1582⟩,⟨(R Z2344 u125 125),(R Z6995 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3522⟩,⟨⟨Z811,Z4847,Z811,Z811⟩,⟨Z1756,Z5661,Z1756,Z1756⟩,⟨(R u52 Z2576 52),(R Z7447 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4147 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,(R Z5103 u84 84),Z1103,Z1103⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6127 u10 10),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z330 71),Z4351,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u75 Z1370 75),(R Z5325 u90 90),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6843 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3319⟩,⟨⟨Z644,Z4675,Z644,Z644⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5492,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2428 107),(R (R Z7078 u10 10) u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3570⟩,⟨⟨Z877,(R (R Z4914 u78 78) u84 84),Z877,Z877⟩,⟨Z1797,Z5730,Z1797,Z1797⟩,⟨Z2658,Z7507,Z2658,Z2658⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4195,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5132 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1975,(R Z6410 u28 28),Z1975,Z1975⟩,Z2965⟩,⟨⟨(R u65 Z418 65),Z4407,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1445 u84 84),(R Z5353 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u107 (R u75 Z2228 75) 107),(R (R Z6891 u10 10) u28 28),(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,Z3375⟩,⟨⟨(R u7 Z719 7),(R Z4755 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1658,Z5540,Z1658,Z1658⟩,⟨Z2472,(R (R Z7141 u10 10) u108 108),Z2472,Z2472⟩,Z3616⟩,⟨⟨Z942,(R Z4961 u78 78),Z942,Z942⟩,⟨(R u52 Z1828 52),Z5784,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2681 52),(R (R Z7593 u28 28) u108 108),(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3854⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),(R Z4255 u90 90),(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,⟨(R u71 Z1175 71),(R Z5179 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2013 71),Z6686,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨(R u75 Z522 75),Z4472,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R Z1497 u125 125),(R Z5391 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2267 u43 43),(R Z6936 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3455⟩,⟨⟨Z770,(R Z4797 u90 90),Z770,Z770⟩,⟨Z1723,Z5591,Z1723,Z1723⟩,⟨(R Z2506 u108 108),(R Z7333 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3665⟩,⟨⟨(R u52 Z986 52),(R Z5034 u78 78),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R Z1866 u108 108),Z5855,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2761,(R Z7690 u28 28),Z2761,Z2761⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4103 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1073,(R (R Z5081 u84 84) u90 90),Z1073,Z1073⟩,⟨Z1919,Z6059,Z1919,Z1919⟩,(R u127 Z2869 127)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4308 u90 90),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u121 Z1274 121),Z5290,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2081 u72 72) u120 120),Z6807,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨Z586,Z4627,Z586,Z586⟩,⟨(R u127 Z1588 127),Z5450,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2377 126),(R Z7055 u10 10),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3530⟩,⟨⟨(R u1 Z823 1),Z4866,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,Z5670,Z1761,Z1761⟩,⟨Z2605,(R Z7452 u28 28),Z2605,Z2605⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4160 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R Z5109 u84 84),Z1114,Z1114⟩,⟨Z1954,Z6245,Z1954,Z1954⟩,(R u57 Z2944 57)⟩,⟨⟨(R u7 Z335 7),Z4371,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u75 Z1379 75),(R Z5332 u90 90),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R Z2157 u46 46),Z6858,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3331⟩,⟨⟨(R Z650 u78 78),Z4695,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1635,Z5501,Z1635,Z1635⟩,⟨(R u107 Z2432 107),(R (R Z7097 u10 10) u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3579⟩,⟨⟨Z897,(R Z4935 u78 78),Z897,Z897⟩,⟨(R u107 Z1808 107),Z5741,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7530 u28 28),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3778⟩⟩,⟨⟨⟨Z153,Z4204,Z153,Z153⟩,⟨(R u7 Z1146 7),(R Z5150 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),(R Z6495 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4428,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R Z1469 u30 30),(R Z5358 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2253,(R Z6895 u10 10),Z2253,Z2253⟩,Z3385⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z4761 u84 84),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u1 Z1672 1),Z5546,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7303 u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3620⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z4972 u78 78),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u52 Z1832 52),Z5823,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2686 52),Z7613,(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4263 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1193,(R Z5188 u84 84),Z1193,Z1193⟩,⟨(R u71 Z2021 71),Z6720,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u75 Z531 75),Z4508,(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u126 Z1535 126),(R Z5398 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2318 u46 46),Z6960,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3471⟩,⟨⟨Z777,Z4811,Z777,Z777⟩,⟨Z1735,Z5610,Z1735,Z1735⟩,⟨(R u57 Z2518 57),(R Z7356 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3672⟩,⟨⟨Z1032,(R Z5042 u78 78),Z1032,Z1032⟩,⟨(R (R Z1870 u108 108) u116 116),Z5954,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2770 u125 125),(R Z7734 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4123 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,(R (R Z5086 u84 84) u90 90),Z1077,Z1077⟩,⟨Z1923,Z6081,Z1923,Z1923⟩,(R u56 Z2888 56)⟩,⟨⟨(R u7 Z312 7),Z4320,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1280 121),Z5305,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),Z6818,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z602,Z4644,Z602,Z602⟩,⟨(R u127 Z1592 127),Z5466,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2388 126),(R Z7061 u10 10),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3545⟩,⟨⟨(R u65 Z847 65),Z4887,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1787 u43 43),Z5685,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2611,(R Z7479 u108 108),Z2611,Z2611⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4168 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1125,(R Z5120 u84 84),Z1125,Z1125⟩,⟨Z1965,(R Z6310 u28 28),Z1965,Z1965⟩,(R u57 Z2948 57)⟩,⟨⟨(R u7 Z339 7),Z4380,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1426,(R Z5338 u90 90),Z1426,Z1426⟩,⟨Z2171,Z6868,Z2171,Z2171⟩,Z3351⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z4716,(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1643,Z5515,Z1643,Z1643⟩,⟨(R u127 (R u107 Z2439 107) 127),(R (R Z7108 u10 10) u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3594⟩,⟨⟨(R Z913 u84 84),(R (R Z4940 u78 78) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1820,Z5766,Z1820,Z1820⟩,⟨(R u52 Z2670 52),(R Z7578 u28 28),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3806⟩⟩,⟨⟨⟨Z163,Z4227,Z163,Z163⟩,⟨(R u71 Z1161 71),(R Z5166 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),Z6514,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z470,Z4444,Z470,Z470⟩,⟨Z1475,(R Z5368 u90 90),Z1475,Z1475⟩,⟨Z2257,(R Z6900 u10 10),Z2257,Z2257⟩,Z3434⟩,⟨⟨(R u71 Z745 71),Z4782,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z5564,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2489,Z7321,Z2489,Z2489⟩,Z3642⟩,⟨⟨Z971,(R Z4985 u78 78),Z971,Z971⟩,⟨Z1836,Z5833,Z1836,Z1836⟩,⟨(R Z2741 u54 54),Z7635,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4272 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1203,(R Z5202 u90 90),Z1203,Z1203⟩,⟨Z2041,(R Z6741 u10 10),Z2041,Z2041⟩,(R u126 Z3203 126)⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z4536,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1554,(R Z5410 u90 90),Z1554,Z1554⟩,⟨Z2323,Z6965,Z2323,Z2323⟩,Z3500⟩,⟨⟨Z791,Z4821,Z791,Z791⟩,⟨Z1743,Z5630,Z1743,Z1743⟩,⟨(R u121 Z2542 121),(R Z7384 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3689⟩,⟨⟨Z1046,(R (R Z5057 u84 84) u90 90),Z1046,Z1046⟩,⟨Z1894,Z5986,Z1894,Z1894⟩,⟨(R u126 Z2807 126),(R Z7743 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4067 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1054,(R Z5071 u84 84),Z1054,Z1054⟩,⟨Z1902,Z6026,Z1902,Z1902⟩,⟨(R u56 Z2826 56),Z7798,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z267,(R Z4288 u90 90),Z267,Z267⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),Z5220,(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨Z2057,Z6788,Z2057,Z2057⟩,(R u126 Z3208 126)⟩,⟨⟨(R u75 Z574 75),Z4560,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R Z1579 u63 63),Z5431,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2336,(R Z6992 u28 28),Z2336,Z2336⟩,Z3512⟩,⟨⟨(R (R Z808 u72 72) u78 78),Z4839,(R (R Z808 u72 72) u78 78),(R (R Z808 u72 72) u78 78)⟩,⟨Z1753,Z5641,Z1753,Z1753⟩,⟨(R u121 Z2551 121),(R Z7434 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4135 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5097 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1937,(R Z6119 u10 10),Z1937,Z1937⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z324 71),Z4340,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1341,(R Z5320 u90 90),Z1341,Z1341⟩,⟨(R u121 Z2119 121),Z6838,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3306 126)⟩,⟨⟨Z625,Z4659,Z625,Z625⟩,⟨Z1600,Z5486,Z1600,Z1600⟩,⟨(R Z2425 u63 63),(R Z7075 u10 10),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3566⟩,⟨⟨(R u65 Z856 65),(R (R Z4908 u78 78) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1793 107),Z5700,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u52 Z2623 52),Z7495,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4184 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R Z5128 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1972,Z6374,Z1972,Z1972⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z344 7),Z4396,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5346 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2187,(R Z6888 u10 10),Z2187,Z2187⟩,Z3359⟩,⟨⟨(R u7 Z707 7),(R Z4747 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1655,Z5525,Z1655,Z1655⟩,⟨Z2459,(R (R Z7131 u10 10) u28 28),Z2459,Z2459⟩,Z3613⟩,⟨⟨Z926,(R (R Z4950 u78 78) u90 90),Z926,Z926⟩,⟨Z1825,Z5777,Z1825,Z1825⟩,⟨(R u56 (R u52 Z2677 52) 56),(R Z7590 u28 28),(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,Z3829⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),Z4245,(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R u71 Z1171 71),(R Z5173 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),Z6634,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3118 u108 108) u116 116) u123 123)⟩,⟨⟨(R Z490 u90 90),Z4455,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1490,(R Z5377 u90 90),Z1490,Z1490⟩,⟨Z2262,Z6926,Z2262,Z2262⟩,Z3451⟩,⟨⟨Z758,(R Z4792 u90 90),Z758,Z758⟩,⟨(R u65 Z1704 65),Z5579,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2503 u108 108),Z7327,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3651⟩,⟨⟨(R u52 Z980 52),(R Z5000 u78 78),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1851,Z5845,Z1851,Z1851⟩,⟨Z2755,(R Z7651 u28 28),Z2755,Z2755⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4092 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1067,(R (R Z5077 u84 84) u90 90),Z1067,Z1067⟩,⟨Z1909,Z6054,Z1909,Z1909⟩,⟨(R u127 Z2865 127),(R Z7823 u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4300 u90 90),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u57 Z1242 57),Z5256,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2078 u72 72),Z6795,(R Z2078 u72 72),(R Z2078 u72 72)⟩,(R u127 Z3247 127)⟩,⟨⟨(R u75 Z580 75),Z4583,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R u127 Z1583 127),Z5446,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2345 u125 125),(R Z6996 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3524⟩,⟨⟨(R u1 Z814 1),Z4852,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,Z5664,Z1757,Z1757⟩,⟨(R Z2585 u54 54),(R Z7448 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4148 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,(R Z5105 u84 84),Z1105,Z1105⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z6130 u10 10) u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z331 71),Z4352,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1372,(R Z5327 u90 90),Z1372,Z1372⟩,⟨(R u121 Z2126 121),(R Z6847 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3321⟩,⟨⟨(R Z646 u78 78),Z4679,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5494,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2429,(R Z7083 u10 10),Z2429,Z2429⟩,Z3572⟩,⟨⟨Z879,(R (R Z4915 u78 78) u84 84),Z879,Z879⟩,⟨(R u107 Z1799 107),Z5732,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7512 u28 28),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4196,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5133 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1976,(R Z6411 u28 28),Z1976,Z1976⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z421 65),Z4415,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5355 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 (R u75 Z2230 75) 107),(R Z6892 u10 10),(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,Z3380⟩,⟨⟨(R u7 Z720 7),(R Z4756 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,Z5543,Z1659,Z1659⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7158 u10 10),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3617⟩,⟨⟨Z943,(R Z4964 u78 78),Z943,Z943⟩,⟨Z1829,Z5817,Z1829,Z1829⟩,⟨(R u56 (R u52 Z2683 52) 56),(R Z7594 u28 28),(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,Z3858⟩⟩,⟨⟨⟨Z194,(R Z4256 u90 90),Z194,Z194⟩,⟨Z1182,(R Z5181 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2016 71),(R Z6713 u10 10),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u107 (R u75 Z523 75) 107),Z4488,(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R Z1498 u125 125),(R Z5392 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2295,Z6941,Z2295,Z2295⟩,Z3456⟩,⟨⟨Z771,Z4801,Z771,Z771⟩,⟨Z1724,Z5596,Z1724,Z1724⟩,⟨Z2507,(R Z7339 u108 108),Z2507,Z2507⟩,Z3668⟩,⟨⟨(R u52 Z989 52),(R Z5037 u78 78),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R Z1867 u116 116),Z5858,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2766 u125 125),(R Z7691 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4107 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1074,(R (R Z5082 u84 84) u90 90),Z1074,Z1074⟩,⟨Z1920,Z6074,Z1920,Z1920⟩,(R Z2874 u120 120)⟩,⟨⟨(R u7 Z304 7),Z4315,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),Z5296,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6808 u28 28),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨Z589,Z4631,Z589,Z589⟩,⟨(R u127 Z1589 127),Z5452,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2380 126),(R Z7056 u10 10),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3531⟩,⟨⟨(R u65 Z840 65),Z4881,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,Z5680,Z1762,Z1762⟩,⟨(R Z2607 u116 116),Z7463,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4163 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1119,(R Z5113 u84 84),Z1119,Z1119⟩,⟨Z1955,Z6247,Z1955,Z1955⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z336 7),Z4372,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u75 Z1381 75),(R Z5333 u90 90),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R (R Z2159 u10 10) u46 46),(R Z6859 u108 108),(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,Z3333⟩,⟨⟨Z651,Z4703,Z651,Z651⟩,⟨Z1637,Z5504,Z1637,Z1637⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z7100 u10 10),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3589⟩,⟨⟨Z909,(R (R Z4937 u78 78) u90 90),Z909,Z909⟩,⟨(R Z1814 u67 67),Z5745,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2665 u123 123),(R Z7568 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3782⟩⟩,⟨⟨⟨Z158,Z4211,Z158,Z158⟩,⟨(R u7 Z1148 7),(R Z5151 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),Z6506,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4432,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R Z1470 u30 30),(R Z5361 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2254,(R Z6896 u10 10),Z2254,Z2254⟩,Z3386⟩,⟨⟨(R u71 Z739 71),(R Z4762 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),Z5549,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2482,Z7307,Z2482,Z2482⟩,Z3632⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z4973 u78 78),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1833,Z5826,Z1833,Z1833⟩,⟨Z2719,Z7617,Z2719,Z2719⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4264 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 Z1195 56),(R Z5196 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u71 Z2022 71),(R Z6732 u10 10),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u107 (R u75 Z532 75) 107),Z4524,(R u107 (R u75 Z532 75) 107),(R u107 (R u75 Z532 75) 107)⟩,⟨(R u126 Z1541 126),(R Z5401 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2319 u46 46),(R Z6961 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3472⟩,⟨⟨Z778,Z4813,Z778,Z778⟩,⟨Z1739,Z5611,Z1739,Z1739⟩,⟨(R u121 Z2535 121),(R Z7357 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3675⟩,⟨⟨Z1038,(R Z5045 u78 78),Z1038,Z1038⟩,⟨Z1871,(R Z5958 u10 10),Z1871,Z1871⟩,⟨(R Z2771 u125 125),(R (R Z7737 u28 28) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4124 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,(R Z5090 u84 84),Z1079,Z1079⟩,⟨Z1924,Z6082,Z1924,Z1924⟩,(R u56 (R u52 Z2897 52) 56)⟩,⟨⟨(R u7 Z314 7),Z4328,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1282 u90 90),Z5308,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2102 57),(R Z6819 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z603,Z4651,Z603,Z603⟩,⟨(R u127 Z1594 127),Z5467,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2391 126),(R (R Z7064 u10 10) u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3547⟩,⟨⟨(R u65 Z849 65),Z4889,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z5689,Z1788,Z1788⟩,⟨(R Z2612 u116 116),Z7489,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4171 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1126,(R Z5121 u84 84),Z1126,Z1126⟩,⟨Z1966,(R Z6311 u28 28),Z1966,Z1966⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z340 7),Z4383,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1427,(R Z5340 u90 90),Z1427,Z1427⟩,⟨Z2180,(R Z6874 u108 108),Z2180,Z2180⟩,Z3352⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4733 u78 78) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1649,Z5516,Z1649,Z1649⟩,⟨(R u127 Z2441 127),(R (R Z7114 u10 10) u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3595⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4942 u78 78) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u52 Z1821 52),Z5770,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u56 (R u52 Z2671 52) 56),Z7581,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,Z3808⟩⟩,⟨⟨⟨Z164,Z4231,Z164,Z164⟩,⟨(R u71 Z1163 71),(R Z5167 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),Z6530,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3022 57)⟩,⟨⟨Z481,Z4447,Z481,Z481⟩,⟨Z1476,(R Z5371 u90 90),Z1476,Z1476⟩,⟨Z2258,Z6918,Z2258,Z2258⟩,Z3443⟩,⟨⟨(R u71 Z746 71),(R Z4785 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),Z5566,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2495,(R Z7322 u28 28),Z2495,Z2495⟩,Z3644⟩,⟨⟨Z973,(R Z4986 u78 78),Z973,Z973⟩,⟨(R u52 Z1837 52),Z5838,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2743 u54 54),Z7637,(R Z2743 u54 54),(R Z2743 u54 54)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4275 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1210,(R Z5203 u90 90),Z1210,Z1210⟩,⟨(R u56 Z2042 56),(R Z6769 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u126 Z3204 126)⟩,⟨⟨Z546,Z4539,Z546,Z546⟩,⟨Z1556,(R Z5413 u90 90),Z1556,Z1556⟩,⟨Z2325,Z6971,Z2325,Z2325⟩,Z3501⟩,⟨⟨Z794,Z4824,Z794,Z794⟩,⟨Z1746,Z5632,Z1746,Z1746⟩,⟨(R u121 Z2544 121),Z7411,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3690⟩,⟨⟨Z1047,(R Z5061 u84 84),Z1047,Z1047⟩,⟨Z1895,Z6001,Z1895,Z1895⟩,⟨(R u126 Z2815 126),(R Z7749 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4052 u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4068 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1056,(R (R Z5073 u84 84) u90 90),Z1056,Z1056⟩,⟨Z1903,(R Z6030 u10 10),Z1903,Z1903⟩,⟨(R u56 Z2828 56),(R Z7799 u108 108),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z269,(R Z4291 u90 90),Z269,Z269⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5233,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2058,(R Z6789 u108 108),Z2058,Z2058⟩,(R u126 Z3209 126)⟩,⟨⟨(R u75 Z575 75),Z4564,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1580,Z5437,Z1580,Z1580⟩,⟨Z2339,(R Z6993 u28 28),Z2339,Z2339⟩,Z3517⟩,⟨⟨(R Z809 u72 72),Z4842,(R Z809 u72 72),(R Z809 u72 72)⟩,⟨Z1754,Z5645,Z1754,Z1754⟩,⟨Z2556,(R Z7444 u28 28),Z2556,Z2556⟩,Z3710⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4136 u84 84),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5098 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6122 u10 10),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z2937 57)⟩,⟨⟨(R u71 Z325 71),Z4344,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1363 u28 28),(R Z5321 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6840 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3317⟩,⟨⟨Z637,Z4667,Z637,Z637⟩,⟨Z1606,Z5488,Z1606,Z1606⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z7076 u10 10),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3568⟩,⟨⟨Z864,(R (R Z4909 u78 78) u84 84),Z864,Z864⟩,⟨Z1794,Z5703,Z1794,Z1794⟩,⟨Z2632,Z7500,Z2632,Z2632⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4191 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R Z5130 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1973,Z6378,Z1973,Z1973⟩,(R u121 Z2963 121)⟩,⟨⟨Z387,Z4399,Z387,Z387⟩,⟨(R Z1443 u90 90),(R Z5350 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2188 u108 108),(R Z6889 u10 10),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3372⟩,⟨⟨(R u7 Z713 7),(R Z4749 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1656,Z5528,Z1656,Z1656⟩,⟨Z2461,(R (R Z7132 u10 10) u28 28),Z2461,Z2461⟩,Z3614⟩,⟨⟨Z938,(R Z4952 u78 78),Z938,Z938⟩,⟨(R u52 Z1826 52),Z5779,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u56 (R u52 Z2678 52) 56),(R Z7591 u28 28),(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,Z3830⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z4247,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u71 Z1172 71),(R Z5176 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),Z6653,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3120 u108 108) u123 123)⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4463,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1495 u125 125),(R Z5380 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2264 u43 43),Z6927,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3452⟩,⟨⟨Z768,(R Z4793 u90 90),Z768,Z768⟩,⟨Z1706,Z5582,Z1706,Z1706⟩,⟨Z2504,Z7331,Z2504,Z2504⟩,Z3661⟩,⟨⟨Z982,(R Z5010 u78 78),Z982,Z982⟩,⟨Z1857,Z5848,Z1857,Z1857⟩,⟨Z2757,Z7672,Z2757,Z2757⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4096 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1070,(R (R Z5078 u84 84) u90 90),Z1070,Z1070⟩,⟨Z1911,Z6057,Z1911,Z1911⟩,⟨(R u127 Z2866 127),Z7836,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4305 u90 90),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u57 Z1245 57),Z5266,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z6796 u28 28),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,(R u127 Z3257 127)⟩,⟨⟨Z583,Z4584,Z583,Z583⟩,⟨Z1584,Z5447,Z1584,Z1584⟩,⟨(R Z2346 u125 125),(R Z7000 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3527⟩,⟨⟨(R u1 Z817 1),Z4857,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,Z5665,Z1758,Z1758⟩,⟨Z2592,(R (R Z7449 u28 28) u108 108),Z2592,Z2592⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4151 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1107,(R Z5107 u84 84),Z1107,Z1107⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z6131 u10 10) u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z332 71),Z4355,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u75 Z1373 75),(R Z5328 u90 90),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u121 Z2128 121),Z6849,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3322⟩,⟨⟨(R Z647 u78 78),Z4687,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5497,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u127 Z2430 127),(R Z7084 u10 10),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3574⟩,⟨⟨Z882,(R (R Z4916 u78 78) u84 84),Z882,Z882⟩,⟨(R u107 Z1802 107),Z5736,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2661 u116 116) u123 123),Z7521,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4199,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5136 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,Z6449,Z1977,Z1977⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z422 65),Z4416,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R Z5356 u90 90),Z1447,Z1447⟩,⟨(R u107 (R u75 Z2233 75) 107),(R Z6893 u10 10),(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,Z3382⟩,⟨⟨(R u7 Z725 7),(R Z4758 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),Z5544,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7297 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3618⟩,⟨⟨Z958,(R Z4967 u78 78),Z958,Z958⟩,⟨(R u52 Z1830 52),Z5819,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u56 (R u52 Z2684 52) 56),(R Z7596 u28 28),(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4259 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1187,(R Z5183 u84 84),Z1187,Z1187⟩,⟨(R u71 Z2018 71),Z6717,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u107 (R u75 Z526 75) 107),Z4495,(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R Z1499 u125 125),(R Z5395 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2310,(R Z6949 u28 28),Z2310,Z2310⟩,Z3458⟩,⟨⟨Z773,Z4803,Z773,Z773⟩,⟨Z1729,Z5602,Z1729,Z1729⟩,⟨(R u57 Z2509 57),(R Z7349 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3670⟩,⟨⟨(R Z991 u28 28),(R Z5038 u78 78),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5864,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2767 u125 125),(R Z7692 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z3980 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4115 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1075,(R (R Z5083 u84 84) u90 90),Z1075,Z1075⟩,⟨Z1921,Z6078,Z1921,Z1921⟩,(R u56 (R u52 Z2884 52) 56)⟩,⟨⟨(R u7 Z306 7),Z4316,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),Z5298,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z6809,Z2083,Z2083⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R Z598 u108 108),Z4635,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1590,Z5459,Z1590,Z1590⟩,⟨(R u126 Z2382 126),(R (R Z7058 u10 10) u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3533⟩,⟨⟨(R u65 Z843 65),Z4884,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,Z5682,Z1763,Z1763⟩,⟨(R Z2608 u116 116),Z7469,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4164 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1123,(R Z5115 u84 84),Z1123,Z1123⟩,⟨Z1957,Z6269,Z1957,Z1957⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z337 7),Z4376,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u75 Z1384 75),(R Z5334 u90 90),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R (R Z2161 u10 10) u46 46),Z6864,(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,Z3335⟩,⟨⟨Z654,Z4704,Z654,Z654⟩,⟨Z1638,Z5509,Z1638,Z1638⟩,⟨(R u127 Z2435 127),(R Z7101 u10 10),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3591⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4938 u78 78) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1818,Z5762,Z1818,Z1818⟩,⟨(R u56 (R u52 Z2667 52) 56),Z7571,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,Z3783⟩⟩,⟨⟨⟨Z161,Z4223,Z161,Z161⟩,⟨(R u7 Z1149 7),(R Z5152 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z6509,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z430 65),Z4439,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),(R Z5363 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2255,(R (R Z6897 u10 10) u108 108),Z2255,Z2255⟩,Z3388⟩,⟨⟨(R u71 Z740 71),(R Z4763 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),Z5559,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2484,(R Z7310 u28 28),Z2484,Z2484⟩,Z3633⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z4974 u78 78),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u52 Z1834 52),Z5828,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2735,Z7622,Z2735,Z2735⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4267 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 Z1197 56),(R Z5198 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2023 71),(R Z6733 u10 10),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u107 (R u75 Z535 75) 107),Z4531,(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5403 u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R Z2320 u46 46),Z6962,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3495⟩,⟨⟨Z780,Z4814,Z780,Z780⟩,⟨Z1740,Z5615,Z1740,Z1740⟩,⟨(R u121 Z2538 121),(R (R Z7358 u28 28) u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3677⟩,⟨⟨Z1041,(R Z5049 u78 78),Z1041,Z1041⟩,⟨Z1874,Z5974,Z1874,Z1874⟩,⟨(R u126 Z2803 126),(R Z7741 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4127 u84 84) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,(R Z5092 u84 84),Z1082,Z1082⟩,⟨Z1925,Z6098,Z1925,Z1925⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,⟨⟨(R u7 Z315 7),Z4331,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5313 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6822,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z605,Z4652,Z605,Z605⟩,⟨(R u127 Z1595 127),Z5471,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2396 u78 78),(R Z7069 u10 10),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3550⟩,⟨⟨(R u65 Z851 65),Z4892,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1789 u43 43),Z5691,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2613,Z7490,Z2613,Z2613⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4172 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1127,(R Z5122 u84 84),Z1127,Z1127⟩,⟨Z1968,Z6329,Z1968,Z1968⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z341 7),Z4384,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1430,(R Z5342 u90 90),Z1430,Z1430⟩,⟨(R Z2183 u108 108),(R Z6885 u10 10),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3353⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R (R Z4735 u78 78) u90 90),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1650,Z5519,Z1650,Z1650⟩,⟨(R u127 (R u107 Z2444 107) 127),(R (R Z7118 u10 10) u28 28),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3596⟩,⟨⟨(R Z915 u90 90),(R (R Z4945 u78 78) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1822,Z5772,Z1822,Z1822⟩,⟨(R u56 (R u52 Z2672 52) 56),Z7583,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,Z3809⟩⟩,⟨⟨⟨Z165,Z4235,Z165,Z165⟩,⟨(R u71 Z1165 71),(R Z5168 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),(R Z6551 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4448,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1484,(R Z5374 u90 90),Z1484,Z1484⟩,⟨Z2259,Z6919,Z2259,Z2259⟩,Z3445⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z4786 u90 90),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u65 Z1700 65),Z5570,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2500,Z7324,Z2500,Z2500⟩,Z3645⟩,⟨⟨(R u52 Z974 52),(R Z4987 u78 78),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u52 Z1838 52),Z5839,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R Z2744 u54 54),Z7638,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3874⟩⟩,⟨⟨⟨Z247,(R Z4283 u90 90),Z247,Z247⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5206 u90 90),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u56 Z2044 56),Z6772,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u126 Z3205 126)⟩,⟨⟨Z564,Z4547,Z564,Z564⟩,⟨Z1558,Z5418,Z1558,Z1558⟩,⟨Z2328,(R Z6972 u28 28),Z2328,Z2328⟩,Z3503⟩,⟨⟨Z803,Z4832,Z803,Z803⟩,⟨Z1749,Z5634,Z1749,Z1749⟩,⟨(R u121 Z2547 121),(R Z7413 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3691⟩,⟨⟨Z1049,(R Z5063 u84 84),Z1049,Z1049⟩,⟨Z1897,Z6002,Z1897,Z1897⟩,⟨(R u126 Z2816 126),(R Z7754 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4055 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4072 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1058,(R (R Z5074 u84 84) u90 90),Z1058,Z1058⟩,⟨Z1905,Z6046,Z1905,Z1905⟩,⟨(R u56 Z2829 56),(R Z7808 u108 108),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z270,(R Z4295 u90 90),Z270,Z270⟩,⟨Z1235,Z5241,Z1235,Z1235⟩,⟨Z2061,Z6793,Z2061,Z2061⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R u75 Z577 75),Z4571,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1581,Z5441,Z1581,Z1581⟩,⟨(R Z2342 u125 125),(R Z6994 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3519⟩,⟨⟨(R (R Z810 u72 72) u78 78),Z4844,(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨Z1755,Z5648,Z1755,Z1755⟩,⟨Z2560,(R Z7446 u28 28),Z2560,Z2560⟩,Z3712⟩⟩,⟨⟨⟨Z35,(R Z4144 u84 84),Z35,Z35⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5100 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1947 u54 54),(R Z6126 u10 10),(R Z1947 u54 54),(R Z1947 u54 54)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z326 71),Z4347,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5322 u90 90),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6841 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3318⟩,⟨⟨Z641,Z4668,Z641,Z641⟩,⟨Z1614,Z5489,Z1614,Z1614⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z7077 u10 10),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3569⟩,⟨⟨Z875,(R (R Z4911 u78 78) u84 84),Z875,Z875⟩,⟨(R u107 Z1796 107),Z5715,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2651,(R Z7502 u28 28),Z2651,Z2651⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4192 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R Z5131 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1974,Z6382,Z1974,Z1974⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4403,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5352 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2226 107),(R Z6890 u10 10),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3373⟩,⟨⟨(R u7 Z714 7),(R (R Z4752 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1657,Z5530,Z1657,Z1657⟩,⟨Z2463,(R (R Z7134 u10 10) u28 28),Z2463,Z2463⟩,Z3615⟩,⟨⟨Z940,(R Z4960 u78 78),Z940,Z940⟩,⟨Z1827,Z5781,Z1827,Z1827⟩,⟨(R u56 (R u52 Z2679 52) 56),(R Z7592 u28 28),(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,Z3833⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4248,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u71 Z1174 71),(R Z5178 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2012 71),Z6654,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3121 u108 108) u116 116) u123 123)⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4464,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1496 u125 125),(R Z5390 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2266 u43 43),(R Z6928 u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3454⟩,⟨⟨Z769,(R Z4794 u90 90),Z769,Z769⟩,⟨Z1712,Z5588,Z1712,Z1712⟩,⟨(R Z2505 u108 108),Z7332,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3663⟩,⟨⟨(R u52 Z983 52),(R Z5019 u78 78),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5853,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2758,Z7673,Z2758,Z2758⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4099 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1072,(R (R Z5080 u84 84) u90 90),Z1072,Z1072⟩,⟨Z1914,Z6058,Z1914,Z1914⟩,(R u127 Z2868 127)⟩,⟨⟨(R Z296 u72 72),(R Z4307 u90 90),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u57 Z1248 57),Z5275,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2080 u72 72) u120 120),Z6805,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z584,Z4624,Z584,Z584⟩,⟨(R u127 Z1586 127),Z5448,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2347 u125 125),(R Z7053 u10 10),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3528⟩,⟨⟨(R u1 Z819 1),Z4861,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1760,Z5668,Z1760,Z1760⟩,⟨Z2596,(R Z7450 u28 28),Z2596,Z2596⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4152 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,(R Z5108 u84 84),Z1108,Z1108⟩,⟨Z1951,Z6233,Z1951,Z1951⟩,(R u57 Z2943 57)⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u72 72),Z4364,(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R u71 (R Z333 u67 67) 71) u72 72)⟩,⟨(R u75 Z1375 75),(R Z5330 u90 90),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2136,Z6856,Z2136,Z2136⟩,Z3326⟩,⟨⟨(R Z649 u78 78),Z4688,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5499,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2431,(R Z7095 u10 10),Z2431,Z2431⟩,Z3575⟩,⟨⟨Z885,(R (R Z4919 u78 78) u84 84),Z885,Z885⟩,⟨(R u107 Z1805 107),Z5738,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7525 u28 28),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3763⟩⟩,⟨⟨⟨Z141,Z4203,Z141,Z141⟩,⟨(R u7 Z1145 7),(R Z5146 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),Z6471,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4427,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1461,(R Z5357 u90 90),Z1461,Z1461⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z6894 u10 10),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3384⟩,⟨⟨(R u71 Z733 71),(R Z4760 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),Z5545,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7301,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3619⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z4971 u78 78),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1831,Z5821,Z1831,Z1831⟩,⟨(R u56 (R u52 Z2685 52) 56),Z7612,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4260 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 Z1191 56),(R Z5185 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2019 71),Z6719,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u107 (R u75 Z529 75) 107),Z4496,(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R u126 Z1530 126),(R Z5397 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2316 u46 46),Z6959,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3469⟩,⟨⟨Z774,Z4806,Z774,Z774⟩,⟨Z1734,Z5606,Z1734,Z1734⟩,⟨(R u57 Z2512 57),(R Z7353 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3671⟩,⟨⟨Z1023,(R Z5040 u78 78),Z1023,Z1023⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5915 u28 28),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2769 u125 125),(R Z7696 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4116 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R (R Z5084 u84 84) u90 90),Z1076,Z1076⟩,⟨Z1922,Z6079,Z1922,Z1922⟩,(R u56 (R u52 Z2885 52) 56)⟩,⟨⟨(R u7 Z309 7),Z4319,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1279 121),Z5301,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),Z6817,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z599,Z4643,Z599,Z599⟩,⟨Z1591,Z5462,Z1591,Z1591⟩,⟨(R u126 Z2386 126),(R Z7059 u10 10),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3534⟩,⟨⟨(R u65 Z845 65),Z4885,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5683,Z1765,Z1765⟩,⟨(R Z2610 u116 116),(R Z7470 u108 108),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4167 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1124,(R Z5117 u84 84),Z1124,Z1124⟩,⟨Z1963,Z6271,Z1963,Z1963⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z338 7),Z4379,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1389 u123 123),(R Z5335 u90 90),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2162 u10 10) u46 46),(R Z6865 u108 108),(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,Z3339⟩,⟨⟨(R (R Z674 u10 10) u46 46),Z4715,(R (R Z674 u10 10) u46 46),(R (R Z674 u10 10) u46 46)⟩,⟨Z1640,Z5513,Z1640,Z1640⟩,⟨(R u127 Z2437 127),(R Z7107 u10 10),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3593⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4939 u78 78) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1819,Z5764,Z1819,Z1819⟩,⟨(R u52 Z2668 52),Z7577,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3801⟩⟩,⟨⟨⟨Z162,Z4224,Z162,Z162⟩,⟨(R u71 Z1158 71),(R Z5155 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),Z6510,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z431 65),Z4440,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),(R Z5367 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2256,(R Z6898 u10 10),Z2256,Z2256⟩,Z3390⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z4766 u84 84),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u65 Z1694 65),Z5560,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2488,Z7320,Z2488,Z2488⟩,Z3641⟩,⟨⟨(R Z969 u67 67),(R Z4977 u78 78),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u52 Z1835 52),Z5830,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R Z2740 u54 54),(R Z7633 u28 28),(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4271 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u56 Z1200 56),(R Z5201 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2030,(R Z6735 u10 10),Z2030,Z2030⟩,(R u126 Z3202 126)⟩,⟨⟨(R u107 (R u75 Z538 75) 107),Z4535,(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨Z1553,(R Z5406 u90 90),Z1553,Z1553⟩,⟨Z2321,Z6964,Z2321,Z2321⟩,Z3498⟩,⟨⟨Z783,Z4820,Z783,Z783⟩,⟨Z1741,Z5626,Z1741,Z1741⟩,⟨(R u121 Z2541 121),Z7383,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3679⟩,⟨⟨Z1044,(R Z5052 u78 78),Z1044,Z1044⟩,⟨Z1879,Z5977,Z1879,Z1879⟩,⟨(R u126 Z2806 126),(R Z7742 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4128 u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R Z5095 u84 84),Z1088,Z1088⟩,⟨Z1928,(R Z6111 u10 10),Z1928,Z1928⟩,(R u57 Z2933 57)⟩,⟨⟨(R u7 Z316 7),Z4332,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),(R Z5315 u90 90),(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨(R u121 Z2115 121),(R Z6829 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3302 126)⟩,⟨⟨Z609,Z4655,Z609,Z609⟩,⟨(R u127 Z1597 127),Z5482,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2401,(R (R Z7072 u10 10) u28 28),Z2401,Z2401⟩,Z3563⟩,⟨⟨(R u65 Z853 65),Z4899,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1790 u43 43),Z5693,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u52 Z2619 52),(R Z7491 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4176 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,(R Z5125 u84 84),Z1128,Z1128⟩,⟨Z1969,Z6358,Z1969,Z1969⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z342 7),Z4391,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1439,(R Z5344 u90 90),Z1439,Z1439⟩,⟨(R Z2185 u108 108),(R Z6886 u10 10),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3355⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R Z4737 u78 78),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1653,Z5522,Z1653,Z1653⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z7122 u10 10),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3609⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4946 u78 78) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1823,Z5774,Z1823,Z1823⟩,⟨(R u56 (R u52 Z2673 52) 56),(R Z7588 u28 28),(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,Z3823⟩⟩,⟨⟨⟨Z166,Z4236,Z166,Z166⟩,⟨(R u71 Z1167 71),(R Z5170 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),(R (R Z6555 u28 28) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3071⟩,⟨⟨(R Z488 u78 78),Z4451,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1485,(R Z5375 u90 90),Z1485,Z1485⟩,⟨Z2260,Z6920,Z2260,Z2260⟩,Z3446⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z4787 u90 90),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u65 Z1701 65),Z5572,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2501 u108 108),Z7325,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3647⟩,⟨⟨Z976,(R Z4989 u78 78),Z976,Z976⟩,⟨Z1845,Z5841,Z1845,Z1845⟩,⟨Z2748,(R Z7645 u28 28),Z2748,Z2748⟩,Z3875⟩⟩,⟨⟨⟨Z262,(R Z4284 u90 90),Z262,Z262⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),Z5210,(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R u56 Z2047 56),(R Z6783 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R (R Z569 u10 10) u11 11) u28 28),Z4548,(R (R (R Z569 u10 10) u11 11) u28 28),(R (R (R Z569 u10 10) u11 11) u28 28)⟩,⟨Z1565,Z5421,Z1565,Z1565⟩,⟨Z2332,(R Z6982 u28 28),Z2332,Z2332⟩,Z3505⟩,⟨⟨(R (R Z805 u72 72) u78 78),Z4834,(R (R Z805 u72 72) u78 78),(R (R Z805 u72 72) u78 78)⟩,⟨Z1750,Z5636,Z1750,Z1750⟩,⟨(R u121 Z2548 121),Z7416,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3692⟩,⟨⟨Z1051,(R Z5067 u84 84),Z1051,Z1051⟩,⟨Z1899,Z6006,Z1899,Z1899⟩,⟨(R u126 Z2818 126),(R Z7760 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4060 u78 78) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28188 ok28188)
