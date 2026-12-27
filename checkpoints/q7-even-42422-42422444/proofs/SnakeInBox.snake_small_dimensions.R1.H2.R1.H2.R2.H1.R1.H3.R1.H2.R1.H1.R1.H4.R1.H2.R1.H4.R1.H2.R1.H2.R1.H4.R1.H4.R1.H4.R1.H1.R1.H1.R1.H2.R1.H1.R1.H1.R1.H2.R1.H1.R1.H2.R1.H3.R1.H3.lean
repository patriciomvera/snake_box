import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s31932 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543085063) (lf 57349) (lf 57349)) (node (lf 11068532865974057410602) (lf 123156845821996) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 5704933443) (lf 1130525561656688652) (lf 5704933443) (lf 5704933443)) (node (lf 679987) (lf 7969687076654419230742) (lf 679987) (lf 679987))) (node (node (lf 80999653353768227677749252) (lf 15435874315) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16577454265) (lf 9150611986836148224064) (lf 16577454265) (lf 16577454265)) (node (lf 8120967257) (lf 1130507971483648042) (lf 8120967257) (lf 8120967257)) (node (lf 3449251) (lf 972878685722574886) (lf 3449251) (lf 3449251))) (node (node (lf 954848892909928580) (lf 8855392004271011168284) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235326147) (lf 8855446073854818779212) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738600517712) (lf 7969669054559328321544) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3547567)) (node (node (lf 6375858207) (lf 1035951066443415592) (lf 6375858207) (lf 6375858207)) (node (lf 14564270217) (lf 1080990361923141722) (lf 14564270217) (lf 14564270217)) (node (lf 61030076604459) (lf 828747003226963980) (lf 61030076604459) (lf 61030076604459)) (lf 3252619))) (node (node (node (lf 1335435) (lf 918839886428602432) (lf 1335435) (lf 1335435)) (node (lf 3288719403) (lf 864793390150582330) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530437) (lf 137998775877654) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130791) (lf 7969876227838769135638) (lf 16712130791) (lf 16712130791))) (node (node (lf 647199) (lf 1116978477548240924) (lf 647199) (lf 647199)) (node (lf 34638710399003) (lf 112163608428616) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454570696) (lf 1130525564072607792) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3293455) (lf 972870984980430890) (lf 3293455) (lf 3293455))) (node (node (lf 1261056276323024916) (lf 1116978477548781596) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 125907840311491) (lf 8265105231896812109908) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789635) (lf 828755799051681800) (lf 15369789635) (lf 15369789635)) (lf 3211601)) (node (node (lf 2886000675) (lf 16107044904) (lf 2886000675) (lf 2886000675)) (node (lf 113263322349706) (lf 126459138850916) (lf 113263322349706) (lf 113263322349706)) (node (lf 7315497005) (lf 882806691430170636) (lf 7315497005) (lf 7315497005)) (lf 3539325))) (node (node (node (lf 13221601413) (lf 1117002668079775816) (lf 13221601413) (lf 13221601413)) (node (lf 16040452267) (lf 123157785346106) (lf 16040452267) (lf 16040452267)) (node (lf 14564384979) (lf 1130507970409906202) (lf 14564384979) (lf 14564384979)) (node (lf 140754200232120) (lf 765696606027989018) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 3288473613) (lf 7527109337371195686940) (lf 3288473613) (lf 3288473613)) (node (lf 11658630518499585654812) (lf 123158724870216) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 6241869853) (lf 138002265931850) (lf 6241869853) (lf 6241869853)) (node (lf 3277089) (lf 972885284000301124) (lf 3277089) (lf 3277089))) (node (node (lf 837755303000948874) (lf 12885426216) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 8412670172895966150788) (lf 123159530176596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616103) (lf 882780300735184904) (lf 61029942616103) (lf 61029942616103)) (lf 3539291)) (node (node (lf 10847144907794660253702) (lf 9150449846254446313516) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1062970472097464516) (lf 138002266234954) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192058063) (lf 828744804740546580) (lf 132507192058063) (lf 132507192058063)) (lf 10469212171))) (node (node (node (lf 109960827576452) (lf 14362435670) (lf 109960827576452) (lf 109960827576452)) (node (lf 132503030849709) (lf 8855392024062220468288) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882133) (lf 138003205521440) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105565) (lf 972885277557686304) (lf 2105565) (lf 2105565))) (node (node (lf 10134659219) (lf 105563585773596) (lf 10134659219) (lf 10134659219)) (node (lf 1441187619047702576) (lf 8412670172889455689804) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 53332690034719) (lf 7231754255613330292744) (lf 53332690034719) (lf 53332690034719)) (node (lf 3522861) (lf 1071964470836330564) (lf 3522861) (lf 3522861))) (node (node (lf 121506572230797) (lf 963886874261880872) (lf 121506572230797) (lf 121506572230797)) (node (lf 1646665) (lf 8855446079352376918102) (lf 1646665) (lf 1646665)) (node (lf 62129454243913) (lf 7010429357724455305228) (lf 62129454243913) (lf 62129454243913)) (lf 3309929)) (node (node (lf 90067113590792198824411146) (lf 8265096202707324796972) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1827023) (lf 1130522262853320712) (lf 1827023) (lf 1827023)) (node (lf 132507192107185) (lf 792714905257377812) (lf 132507192107185) (lf 132507192107185)) (lf 327687)))) (node (node (node (node (lf 286727) (lf 918836587893719098) (lf 286727) (lf 286727)) (node (lf 11068532865974057410572) (lf 125355869110316) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14295916691) (lf 1130488178797658132) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 82470351667222) (lf 2023635) (lf 2023635))) (node (node (lf 112710479126669) (lf 136348770959466) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819161239) (lf 1080969471202246720) (lf 12819161239) (lf 12819161239)) (node (lf 136903762043093) (lf 1130522265135022122) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227913) (lf 882796791798988838) (lf 3227913) (lf 3227913))) (node (node (lf 14429642899) (lf 117658213859356) (lf 14429642899) (lf 14429642899)) (node (lf 14161633475) (lf 8855464088253328293964) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212121) (lf 7969687068957837836296) (lf 123710025212121) (lf 123710025212121)) (lf 3293509)) (node (node (lf 12819095703) (lf 1035953265466703912) (lf 12819095703) (lf 12819095703)) (node (lf 50032947060803) (lf 868442) (lf 50032947060803) (lf 50032947060803)) (node (lf 109412288167125515646877738) (lf 101164465258508) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3449251))) (node (node (node (lf 1597603) (lf 12885426183) (lf 1597603) (lf 1597603)) (node (lf 3154468903) (lf 9150485882748046737466) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237781) (lf 138001058545686) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023655) (lf 82470352060438) (lf 2023655) (lf 2023655))) (node (node (lf 1433745) (lf 7379472334386467536924) (lf 1433745) (lf 1433745)) (node (lf 94905178115550791936065562) (lf 954873079279550536) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909905947) (lf 138001461477438) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293463) (lf 1071957878195994672) (lf 3293463) (lf 3293463))) (node (node (lf 50031738724379) (lf 136349911810076) (lf 50031738724379) (lf 50031738724379)) (node (lf 112713432342661) (lf 9150548947436481200212) (lf 112713432342661) (lf 112713432342661)) (node (lf 1035953273856082082) (lf 8781415865796572561416) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375445)) (node (node (lf 11476983971) (lf 8412553061706957799468) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 9150666049822886068324) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 101164465848332) (lf 15906676941) (lf 15906676941)) (lf 774704907143184412))) (node (node (node (lf 73735) (lf 1008918476045942860) (lf 73735) (lf 73735)) (node (lf 1450033) (lf 131953878499386) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 1130525562596212762) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007675) (lf 972862188887408666) (lf 1007675) (lf 1007675))) (node (node (lf 5435957257) (lf 837755299711893532) (lf 5435957257) (lf 5435957257)) (node (lf 11732417495893935505438) (lf 125357748158536) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6241820749) (lf 138003205521488) (lf 6241820749) (lf 6241820749)) (node (lf 3260711) (lf 12348883024) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236557) (lf 1035937872303685672) (lf 18143888236557) (lf 18143888236557)) (node (lf 15503794371) (lf 126458065109076) (lf 15503794371) (lf 15503794371)) (node (lf 131407143526567) (lf 74773770665992) (lf 131407143526567) (lf 131407143526567)) (lf 3375457)) (node (node (lf 126455515504802) (lf 900814490588217388) (lf 126455515504802) (lf 126455515504802)) (node (lf 8707854107422429315212) (lf 1130485978969063432) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957436039342) (lf 7453178241490100633620) (lf 131957436039342) (lf 131957436039342)) (lf 102263909990440))) (node (node (node (lf 1138699) (lf 136348770959450) (lf 1138699) (lf 1138699)) (node (lf 132503030833297) (lf 9150548936441364922432) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510288983) (lf 1130496976098770982) (lf 6510288983) (lf 6510288983)) (node (lf 17249018081) (lf 999910174259494944) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161207443) (lf 8265042150715703230492) (lf 14161207443) (lf 14161207443)) (node (lf 106115691389105) (lf 116561923440716) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025162959) (lf 666607513789169672) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359035) (lf 111057654382666) (lf 3359035) (lf 3359035))) (node (node (lf 990878240020267148) (lf 116555346772008) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57730333745221) (lf 125358687682646) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273269289) (lf 7969660049559096819724) (lf 57731273269289) (lf 57731273269289)) (lf 3457387)) (node (node (lf 102816082665643) (lf 9150539918246993887276) (lf 102816082665643) (lf 102816082665643)) (node (lf 62127843418185) (lf 1130484879725854732) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124990128) (lf 882786896194338836) (lf 132507124990128) (lf 132507124990128)) (lf 864785695783780396)))) (node (node (node (node (lf 548883) (lf 1026922978950807610) (lf 548883) (lf 548883)) (node (lf 15906218155) (lf 1116987273641803820) (lf 15906218155) (lf 15906218155)) (node (lf 1744981) (lf 792714906532446228) (lf 1744981) (lf 1744981)) (node (lf 137455464104146) (lf 747680008495218710) (lf 137455464104146) (lf 137455464104146))) (node (node (lf 112711552966797) (lf 16643981319) (lf 112711552966797) (lf 112711552966797)) (node (lf 135252682408086) (lf 131954281152576) (lf 135252682408086) (lf 135252682408086)) (node (lf 123709622493385) (lf 101166881873968) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195149) (lf 882806693443436586) (lf 3195149) (lf 3195149))) (node (node (lf 5972877333) (lf 10469720092) (lf 5972877333) (lf 5972877333)) (node (lf 55530505183301) (lf 126457528238156) (lf 55530505183301) (lf 55530505183301)) (node (lf 140752589668568) (lf 101164196823048) (lf 140752589668568) (lf 140752589668568)) (lf 3195211)) (node (node (lf 4362346525) (lf 15301640232) (lf 4362346525) (lf 4362346525)) (node (lf 99739700883462732043010058) (lf 125359358771296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742821) (lf 7453232280287582666764) (lf 7315742821) (lf 7315742821)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 954873081494143048) (lf 1409392645) (lf 1409392645)) (node (lf 7449468967) (lf 954865382698156090) (lf 7449468967) (lf 7449468967)) (node (lf 990910679573217428) (lf 1130525562327777302) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1693419988264583272) (lf 855768595756744730) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695883) (lf 8264916049926136627228) (lf 1695883) (lf 1695883)) (node (lf 1126004372998013082) (lf 963880278534307912) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 104576584825608357357961242) (lf 16845832296) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277083) (lf 96764003221552) (lf 3277083) (lf 3277083))) (node (node (lf 85232590957989897410068490) (lf 1026915279751708712) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377247941) (lf 116555346821204) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604257418583777378) (lf 882806691161735176) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3490133)) (node (node (lf 1876131) (lf 7379562415175108132908) (lf 1876131) (lf 1876131)) (node (lf 59928820162573) (lf 15435907174) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 8191264172823892541452) (lf 1957999) (lf 1957999)) (lf 918820095219302428))) (node (node (node (lf 2751537157) (lf 13690830859) (lf 2751537157) (lf 2751537157)) (node (lf 62126769446957) (lf 8486403099391829803072) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967038163) (lf 138000118136864) (lf 14967038163) (lf 14967038163)) (node (lf 893021) (lf 909820588183601184) (lf 893021) (lf 893021))) (node (node (lf 9731940489) (lf 7527136358968959959068) (lf 9731940489) (lf 9731940489)) (node (lf 106115691405487) (lf 1117002666804592712) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305037) (lf 1130525566756962392) (lf 15101305037) (lf 15101305037)) (node (lf 3457321) (lf 130854232637544) (lf 3457321) (lf 3457321))) (node (node (lf 51129237069837) (lf 954875276826345512) (lf 51129237069837) (lf 51129237069837)) (node (lf 15503843523) (lf 9150666041026793046100) (lf 15503843523) (lf 15503843523)) (node (lf 16040911015) (lf 1071931485487693832) (lf 16040911015) (lf 16040911015)) (lf 3490145)) (node (node (lf 57727649128457) (lf 918828888023990316) (lf 57727649128457) (lf 57727649128457)) (node (lf 6376005711) (lf 1130494775062216712) (lf 6376005711) (lf 6376005711)) (node (lf 62129856946225) (lf 972858889278324756) (lf 62129856946225) (lf 62129856946225)) (lf 112159514787880))) (node (node (node (lf 614411) (lf 123154631311456) (lf 614411) (lf 614411)) (node (lf 1080961229026328720) (lf 8412724209487914467392) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287332425) (lf 1130514568285077542) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248821441) (lf 122052770775072) (lf 17248821441) (lf 17248821441))) (node (node (lf 5704491029) (lf 918820091930968092) (lf 5704491029) (lf 5704491029)) (node (lf 140750441922744) (lf 1008918473160212556) (lf 140750441922744) (lf 140750441922744)) (node (lf 123160269275294) (lf 7969660047360073564168) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277119) (lf 1071975465952673872) (lf 3277119) (lf 3277119))) (node (node (lf 2214846487) (lf 1008923970718318632) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852041) (lf 9150666042126304673878) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500738633) (lf 675616912067182604) (lf 66527500738633) (lf 66527500738633)) (lf 3309935)) (node (node (lf 837765199746654346) (lf 9150548925446248644652) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 101553310987325458780586000) (lf 137998104789004) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958563) (lf 7969903248337021779988) (lf 958563) (lf 958563)) (lf 1008900883859898412)))) (node (node (node (node (lf 1204357) (lf 1116994971498381370) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 136350985551916) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974708232082422267924) (lf 137998642053140) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023543) (lf 999900282413105174) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980976582794) (lf 837755296490520604) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 2039993) (lf 8265060189303468556360) (lf 2039993) (lf 2039993)) (node (lf 9150593986187843240136) (lf 1130514568956166192) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3162383) (lf 1071957877793341482) (lf 3162383) (lf 3162383))) (node (node (lf 2214764553) (lf 123155772080156) (lf 2214764553) (lf 2214764553)) (node (lf 112713432342723) (lf 9150666036628746534988) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181475939) (lf 747672310303211528) (lf 7181475939) (lf 7181475939)) (lf 3440973)) (node (node (lf 4362346513) (lf 131948912394280) (lf 4362346513) (lf 4362346513)) (node (lf 113813212455107) (lf 131956428636256) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584194637) (lf 765688909446594572) (lf 7584194637) (lf 7584194637)) (lf 3416479))) (node (node (node (lf 1122437) (lf 1008916277022687304) (lf 1122437) (lf 1122437)) (node (lf 12819243183) (lf 1008908577555562554) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 1130494776270176282) (lf 1761367) (lf 1761367)) (node (lf 140754200477912) (lf 828753601236353050) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 927837191354318986) (lf 9150359765465805717532) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 4094124061) (lf 1080973869248626760) (lf 4094124061) (lf 4094124061)) (node (lf 1810525) (lf 1130525565012131902) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 1071953475720249392) (lf 3440925) (lf 3440925))) (node (node (lf 102815008776339) (lf 12482723880) (lf 102815008776339) (lf 102815008776339)) (node (lf 8412670172896167502018) (lf 8412724220483030745172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789637) (lf 101164197412872) (lf 15369789637) (lf 15369789637)) (lf 3391835)) (node (node (lf 125355869618308) (lf 8412580083304722071596) (lf 125355869618308) (lf 125355869618308)) (node (lf 100344827939109294114947084) (lf 1117024657037197418) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110620845065368920025317422) (lf 972854492306014220) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1026906486276390940))) (node (node (node (lf 4899282953) (lf 116557561544788) (lf 4899282953) (lf 4899282953)) (node (lf 91880723694654925561987088) (lf 918839884214009920) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076798002144061571222) (lf 138002265882656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105595) (lf 118759604551712) (lf 2105595) (lf 2105595))) (node (node (lf 1204243) (lf 8412580074508629049372) (lf 1204243) (lf 1204243)) (node (lf 12819325087) (lf 136352864600136) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 1130534363252768862) (lf 14832738461) (lf 14832738461)) (node (lf 3309867) (lf 909834883848290372) (lf 3309867) (lf 3309867))) (node (node (lf 85837127663781805736280084) (lf 112157300195368) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 126457663258818) (lf 1026938369496268886) (lf 126457663258818) (lf 126457663258818)) (node (lf 66527500755045) (lf 6124985642184786214924) (lf 66527500755045) (lf 66527500755045)) (lf 3424613)) (node (node (lf 1333122667527872520) (lf 8855355984270085161004) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 7449862223) (lf 1130507969201946632) (lf 7449862223) (lf 7449862223)) (node (lf 62129454063665) (lf 7969741118750436147220) (lf 62129454063665) (lf 62129454063665)) (lf 9329000488))) (node (node (node (lf 1663115) (lf 1080989264223535204) (lf 1663115) (lf 1663115)) (node (lf 1515669) (lf 9150593972437638709312) (lf 1515669) (lf 1515669)) (node (lf 5973385289) (lf 137999850209318) (lf 5973385289) (lf 5973385289)) (node (lf 3219847) (lf 855785095410728998) (lf 3219847) (lf 3219847))) (node (node (lf 10537312389) (lf 112160655638556) (lf 10537312389) (lf 10537312389)) (node (lf 5033730115) (lf 1117004865827717196) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018385) (lf 6124994647185017716744) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440961) (lf 1071975465952804952) (lf 3440961) (lf 3440961))) (node (node (lf 4228112411) (lf 7114276904) (lf 4228112411) (lf 4228112411)) (node (lf 12101532535098593320968) (lf 1080987063388209242) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 66528037642281) (lf 7453160222693544607756) (lf 66528037642281) (lf 66528037642281)) (lf 3457393)) (node (node (lf 33538393350187) (lf 11543461932) (lf 33538393350187) (lf 33538393350187)) (node (lf 101553901350691461164236816) (lf 1130500272888872972) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974931) (lf 8781623037976501747732) (lf 974931) (lf 974931)) (lf 94567328989228))))) (node (node (node (node (node (lf 155653) (lf 11543085067) (lf 155653) (lf 155653)) (node (lf 11068532859376786292748) (lf 1026915280154820652) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107619411) (lf 137998105378828) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 101165136347158) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81000833945388945089052676) (lf 15436177510) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416508055) (lf 125357211287616) (lf 12416508055) (lf 12416508055)) (node (lf 8120901705) (lf 1130511270018580522) (lf 8120901705) (lf 8120901705)) (node (lf 3482023) (lf 999900283486847014) (lf 3482023) (lf 3482023))) (node (node (lf 1237015) (lf 9150539909450900865052) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 9150593979034708475980) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517664) (lf 675614717875765256) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3178821)) (node (node (lf 10671579287) (lf 1080987063388209192) (lf 10671579287) (lf 10671579287)) (node (lf 119310502109321) (lf 15435874394) (lf 119310502109321) (lf 119310502109321)) (node (lf 109412288176133265261609034) (lf 7453178237092054122508) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3375481))) (node (node (node (lf 1597579) (lf 105562445135936) (lf 1597579) (lf 1597579)) (node (lf 3288719399) (lf 8855301948771138011194) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530389) (lf 1130494776001740822) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130775) (lf 882787997316579350) (lf 16712130775) (lf 16712130775))) (node (node (lf 81605370723245044590002182) (lf 10469310492) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638576115739) (lf 7896161336625625464904) (lf 34638576115739) (lf 34638576115739)) (node (lf 1117015867454554312) (lf 96765278486576) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326223) (lf 1071950177185366058) (lf 3326223) (lf 3326223))) (node (node (lf 1261056276323008520) (lf 10469851164) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 125908377182403) (lf 8412679184486756958292) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 7453250292487068925960) (lf 15369789603) (lf 15369789603)) (lf 3244369)) (node (node (lf 1368227) (lf 16643981352) (lf 1368227) (lf 1368227)) (node (lf 1679437) (lf 1080989262411546724) (lf 1679437) (lf 1679437)) (node (lf 16175177957) (lf 909828289194442764) (lf 16175177957) (lf 16175177957)) (lf 3383707))) (node (node (node (lf 1220741) (lf 13422362635) (lf 1220741) (lf 1220741)) (node (lf 12819226791) (lf 125356808634426) (lf 12819226791) (lf 12819226791)) (node (lf 119311441748119) (lf 1130514567479771162) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 909828290133966874) (lf 2056315) (lf 2056315))) (node (node (lf 5435957261) (lf 7822257242551085383708) (lf 5435957261) (lf 5435957261)) (node (lf 1564735) (lf 8486529204579442917448) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 1130525565817438282) (lf 6510321749) (lf 6510321749)) (node (lf 3162407) (lf 107764488405060) (lf 3162407) (lf 3162407))) (node (node (lf 837756402512576650) (lf 918844280247222312) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8412670172896167501956) (lf 1026937270387376212) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029808365607) (lf 909801896888844296) (lf 61029808365607) (lf 61029808365607)) (lf 3162463)) (node (node (lf 10847144907794593103878) (lf 105564659515436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 990904631520952460) (lf 138003608412254) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192058031) (lf 7969669061156398088212) (lf 132507192058031) (lf 132507192058031)) (lf 10470121500))) (node (node (node (lf 109960827576452) (lf 123154631229530) (lf 109960827576452) (lf 109960827576452)) (node (lf 132504104607919) (lf 9150539929242110165056) (lf 132504104607919) (lf 132504104607919)) (node (lf 5973401685) (lf 138003608223776) (lf 5973401685) (lf 5973401685)) (node (lf 1941725) (lf 999906875724562464) (lf 1941725) (lf 1941725))) (node (node (lf 10403094675) (lf 7527172387765978988572) (lf 10403094675) (lf 10403094675)) (node (lf 1441187619047702560) (lf 8486457149184428113996) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 105784551419033653416149022) (lf 7453115184498247565320) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178801) (lf 972885278631592004) (lf 3178801) (lf 3178801))) (node (node (lf 86321998758028) (lf 1008922871206674472) (lf 86321998758028) (lf 86321998758028)) (node (lf 48933703852101) (lf 9150593984532266614870) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454243881) (lf 7231790286609372577804) (lf 62129454243881) (lf 62129454243881)) (lf 3359083)) (node (node (lf 90068884478223274941366282) (lf 8412670155297269645356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1958095) (lf 1130525561388253192) (lf 1958095) (lf 1958095)) (node (lf 141303419363505) (lf 972878684514615316) (lf 141303419363505) (lf 141303419363505)) (lf 327691)))) (node (node (node (node (lf 155659) (lf 954865384912748602) (lf 155659) (lf 155659)) (node (lf 11879686315) (lf 1035922479409578028) (lf 11879686315) (lf 11879686315)) (node (lf 14430134467) (lf 137998641659924) (lf 14430134467) (lf 14430134467)) (node (lf 2056419) (lf 6494001593950499291158) (lf 2056419) (lf 2056419))) (node (node (lf 112711552868493) (lf 868363) (lf 112711552868493) (lf 112711552868493)) (node (lf 16577257623) (lf 1116998268758081600) (lf 16577257623) (lf 16577257623)) (node (lf 123709622509769) (lf 1130525563669954602) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293449) (lf 882796793409601574) (lf 3293449) (lf 3293449))) (node (node (lf 117658348609682) (lf 1008892084881145884) (lf 117658348609682) (lf 117658348609682)) (node (lf 15235375299) (lf 9150611993433217990732) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564942040) (lf 693629116385280008) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3342661)) (node (node (lf 14966579351) (lf 125351439925288) (lf 14966579351) (lf 14966579351)) (node (lf 58829979623499) (lf 1117024657037197402) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176132714901618730) (lf 909804095509102604) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3473785))) (node (node (node (lf 873787397950750852) (lf 12885426187) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 4228243499) (lf 918836584605384762) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 1130507970141470742) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023639) (lf 972859989864153110) (lf 2023639) (lf 2023639))) (node (node (lf 1695889) (lf 7527046286976412385308) (lf 1695889) (lf 1695889)) (node (lf 105015911211163) (lf 9150539933640156676168) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 138002266783818) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490073) (lf 882802290967740464) (lf 3490073) (lf 3490073))) (node (node (lf 85231410240267290920763402) (lf 837764092583575592) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377215173) (lf 117661971955796) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 828759097586614280) (lf 1876069) (lf 1876069)) (lf 3391829)) (node (node (lf 15235080355) (lf 8855274919476792344620) (lf 15235080355) (lf 15235080355)) (node (lf 59928551710733) (lf 131956697071716) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676909) (lf 882782498147827724) (lf 15906676909) (lf 15906676909)) (lf 837755301926486044))) (node (node (node (lf 188423) (lf 1026932874555457612) (lf 188423) (lf 188423)) (node (lf 62125695688745) (lf 136351925076026) (lf 62125695688745) (lf 62125695688745)) (node (lf 16577667287) (lf 137999044902938) (lf 16577667287) (lf 16577667287)) (node (lf 2056379) (lf 792724797103849504) (lf 2056379) (lf 2056379))) (node (node (lf 3288604689) (lf 9150422815860589019164) (lf 3288604689) (lf 3288604689)) (node (lf 1432179870104141854) (lf 8855473093253559795784) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 6241820701) (lf 138003608223824) (lf 6241820701) (lf 6241820701)) (node (lf 3309863) (lf 118759604682840) (lf 3309863) (lf 3309863))) (node (node (lf 33537319477275) (lf 1080973869248479272) (lf 33537319477275) (lf 33537319477275)) (node (lf 14430101705) (lf 1080980466318524500) (lf 14430101705) (lf 14430101705)) (node (lf 15504007335) (lf 1071931485487497224) (lf 15504007335) (lf 15504007335)) (lf 3408225)) (node (node (lf 26940786663433) (lf 9150485875051465343020) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970472097415308) (lf 1130488177992351752) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1080995317645164718) (lf 7969687075554907602964) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 105562444922920))) (node (node (node (lf 106507) (lf 737287) (lf 106507) (lf 106507)) (node (lf 132504104607889) (lf 117660629778496) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426882121) (lf 1130500274633703462) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249018049) (lf 118753162035232) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161240211) (lf 9150485866255372320796) (lf 14161240211) (lf 14161240211)) (node (lf 141300197744825) (lf 8265105227498765598796) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025162911) (lf 6124985639985762959368) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391803) (lf 8191327257303536304202) (lf 3391803) (lf 3391803))) (node (node (lf 120956816359564) (lf 1117009263874179112) (lf 120956816359564) (lf 120956816359564)) (node (lf 48933166948361) (lf 126458199326806) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642341) (lf 8191020978444014092300) (lf 66528037642341) (lf 66528037642341)) (lf 3506539)) (node (node (lf 102815948431523) (lf 116559775957036) (lf 102815948431523) (lf 102815948431523)) (node (lf 62128917192781) (lf 1130485979237498892) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011731837104) (lf 7969876226739257507860) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 94564040146951)))) (node (node (node (node (lf 548899) (lf 102263910383674) (lf 548899) (lf 548899)) (node (lf 130303739125901) (lf 11543593004) (lf 130303739125901) (lf 130303739125901)) (node (lf 51133264076869) (lf 1130500273425743892) (lf 51133264076869) (lf 51133264076869)) (node (lf 991349) (lf 7969786155846221561878) (lf 991349) (lf 991349))) (node (node (lf 6346382602072256233604) (lf 16643981323) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135252279607446) (lf 136352327729216) (lf 135252279607446) (lf 135252279607446)) (node (lf 136904298930389) (lf 101166881923120) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260685) (lf 909828291207708714) (lf 3260685) (lf 3260685))) (node (node (lf 2214780937) (lf 8412724189696705167388) (lf 2214780937) (lf 2214780937)) (node (lf 55531042054213) (lf 1080976068272013388) (lf 55531042054213) (lf 55531042054213)) (node (lf 140752589652184) (lf 972852292208558088) (lf 140752589652184) (lf 140752589652184)) (lf 3244363)) (node (node (lf 6509830173) (lf 1080990361923141672) (lf 6509830173) (lf 6509830173)) (node (lf 99740291179273090748661770) (lf 8855473106447699329120) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742797) (lf 828755799320117260) (lf 7315742797) (lf 7315742797)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 963880277192015879) (lf 4630618117) (lf 4630618117)) (node (lf 7449600047) (lf 116560715481146) (lf 7449600047) (lf 7449600047)) (node (lf 972894631594852500) (lf 137998776467478) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1693419988264583256) (lf 909811792090497050) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433759) (lf 8486276978811053899804) (lf 1433759) (lf 1433759)) (node (lf 137451504222362) (lf 9150548940839411433544) (lf 137451504222362) (lf 137451504222362)) (node (lf 104576584825608357357895706) (lf 138004682702958) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293467) (lf 972874283515314224) (lf 3293467) (lf 3293467))) (node (node (lf 87421711769747) (lf 1116987273641295912) (lf 87421711769747) (lf 87421711769747)) (node (lf 117111747289221) (lf 1080980466318393428) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604255219359170628) (lf 101164197216264) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3359063)) (node (node (lf 1417349) (lf 7527136367765052981292) (lf 1417349) (lf 1417349)) (node (lf 51132458639373) (lf 9150666050922397696102) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856929895) (lf 909804097522712588) (lf 62129856929895) (lf 62129856929895)) (lf 954848892238331932))) (node (node (node (lf 2751602697) (lf 116557561413716) (lf 2751602697) (lf 2751602697)) (node (lf 62126769446953) (lf 9150485886046581620800) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430134423) (lf 138000520839200) (lf 14430134423) (lf 14430134423)) (node (lf 892989) (lf 972870983906312224) (lf 892989) (lf 892989))) (node (node (lf 11879456909) (lf 7822284264148849655836) (lf 11879456909) (lf 11879456909)) (node (lf 12953575599) (lf 13422641224) (lf 12953575599) (lf 12953575599)) (node (lf 15101304989) (lf 138003205652568) (lf 15101304989) (lf 15101304989)) (node (lf 3522857) (lf 972881980096708670) (lf 3522857) (lf 3522857))) (node (node (lf 18143888187405) (lf 112156226453544) (lf 18143888187405) (lf 18143888187405)) (node (lf 15503909059) (lf 131955623329876) (lf 15503909059) (lf 15503909059)) (node (lf 16577781927) (lf 5534689831825006821388) (lf 16577781927) (lf 16577781927)) (lf 3514795)) (node (node (lf 1333122667527872550) (lf 8265060173910305767468) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 7449747535) (lf 1130496974085505032) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913489) (lf 81370840039444) (lf 62129856913489) (lf 62129856913489)) (lf 9328869416))) (node (node (node (lf 1155211) (lf 1117015860944044039) (lf 1155211) (lf 1155211)) (node (lf 8855301943827497320592) (lf 8486511185782886891584) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769429) (lf 137999850012710) (lf 66526963769429) (lf 66526963769429)) (node (lf 1157561459784024256) (lf 130849266532384) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10537312403) (lf 8412634117704157593628) (lf 10537312403) (lf 10537312403)) (node (lf 140750441922736) (lf 1026932871938129996) (lf 140750441922736) (lf 140750441922736)) (node (lf 1008928926440472734) (lf 666607518621007880) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309887) (lf 122052770775120) (lf 3309887) (lf 3309887))) (node (node (lf 4228128799) (lf 1117010363385823272) (lf 4228128799) (lf 4228128799)) (node (lf 57729796874249) (lf 131955757547606) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738601) (lf 6272568601973985820684) (lf 66527500738601) (lf 66527500738601)) (lf 3342703)) (node (node (lf 837764100167843978) (lf 117659287601196) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 101553901283135817486237712) (lf 1130494775330652172) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958547) (lf 972858889278717972) (lf 958547) (lf 958547)) (lf 1026915282369413164)))) (node (node (node (node (lf 1335429) (lf 12482723851) (lf 1335429) (lf 1335429)) (node (lf 15906218125) (lf 7822284280641524072506) (lf 15906218125) (lf 15906218125)) (node (lf 102762974726246480931749908) (lf 1130525562193559572) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147495) (lf 101165136936982) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046286980775231620) (lf 918820090991149084) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16711688377) (lf 8412634141893413404744) (lf 16711688377) (lf 16711688377)) (node (lf 1008925627905638600) (lf 96764875636784) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3211535) (lf 882798992432857130) (lf 3211535) (lf 3211535))) (node (node (lf 5972959253) (lf 125354795368476) (lf 5972959253) (lf 5972959253)) (node (lf 117111478853827) (lf 131955086458956) (lf 117111478853827) (lf 117111478853827)) (node (lf 6778806307) (lf 7969741112153366380552) (lf 6778806307) (lf 6778806307)) (lf 3457357)) (node (node (lf 6510092321) (lf 136347495776296) (lf 6510092321) (lf 6510092321)) (node (lf 927853687049044106) (lf 136354475212896) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584194605) (lf 7453277316283856453644) (lf 7584194605) (lf 7584194605)) (lf 3441021))) (node (node (node (lf 13221568645) (lf 1026930675532202056) (lf 13221568645) (lf 13221568645)) (node (lf 16040468655) (lf 102261695660090) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856315822162) (lf 1130496975293464602) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140754200477880) (lf 828755800259641370) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1187857) (lf 94568469331996) (lf 1187857) (lf 1187857)) (node (lf 4362575917) (lf 1117002666804461640) (lf 4362575917) (lf 4362575917)) (node (lf 6510321755) (lf 138001460822078) (lf 6510321755) (lf 6510321755)) (node (lf 3490077) (lf 104465953521726) (lf 3490077) (lf 3490077))) (node (node (lf 6862900449933387776138) (lf 1008911876090232872) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 7822338331541218279556) (lf 8486511196778003169364) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 7453367386077380771848) (lf 15906676933) (lf 15906676933)) (lf 3440987)) (node (node (lf 1368103) (lf 8486367059599694495788) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 16107044970) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503521126143666798638) (lf 1071933684510949388) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 85771235967004))) (node (node (node (lf 79791760605864921497911300) (lf 14227767307) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 91882494582086001678942224) (lf 112163071557696) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1777753) (lf 7852392480) (lf 1777753) (lf 1777753)) (node (lf 2056429) (lf 122058139484192) (lf 2056429) (lf 2056429))) (node (node (lf 1543675923) (lf 8486367050803601473564) (lf 1543675923) (lf 1543675923)) (node (lf 864796144299262110) (lf 7896161338824648720460) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1826911) (lf 5460866824533992112136) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 972885277557784644) (lf 3391789) (lf 3391789))) (node (node (lf 85837127663781805736280076) (lf 1080976068271767592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 126458200129730) (lf 117654858448982) (lf 126458200129730) (lf 126458200129730)) (node (lf 57731273498697) (lf 6272559594774731063308) (lf 57731273498697) (lf 57731273498697)) (lf 3457381)) (node (node (lf 1400875) (lf 9150503889449974857772) (lf 1400875) (lf 1400875)) (node (lf 1695947) (lf 1130511267736879112) (lf 1695947) (lf 1695947)) (node (lf 13577312605488510992464) (lf 747678908983590932) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 131948911853575))) (node (node (node (lf 1155085) (lf 15301640199) (lf 1155085) (lf 1155085)) (node (lf 1507476) (lf 123158187999296) (lf 1507476) (lf 1507476)) (node (lf 8120901717) (lf 1130534359494672422) (lf 8120901717) (lf 8120901717)) (node (lf 3252619) (lf 882806693175001126) (lf 3252619) (lf 3252619))) (node (node (lf 117108525670533) (lf 954848888949997596) (lf 117108525670533) (lf 117108525670533)) (node (lf 1614019) (lf 13690945612) (lf 1614019) (lf 1614019)) (node (lf 53332690018337) (lf 6493929528659879837704) (lf 53332690018337) (lf 53332690018337)) (lf 3473729)) (node (node (lf 6375596059) (lf 131948912263208) (lf 6375596059) (lf 6375596059)) (node (lf 99135754527527676485861384) (lf 1117015860944044122) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 675616915288408076) (lf 62129453998121) (lf 62129453998121)) (lf 3482023)) (node (node (lf 26941055131661) (lf 1008900881645305900) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 138001058463756) (lf 1728595) (lf 1728595)) (node (lf 1007715) (lf 1071938082557460500) (lf 1007715) (lf 1007715)) (lf 1080958476085461003))))) (node (node (node (node (node (lf 286725) (lf 11543863340) (lf 286725) (lf 286725)) (node (lf 90673421238059478307651596) (lf 8855464070661142249516) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430150867) (lf 1130534357749841932) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 855766396733489174) (lf 2056439) (lf 2056439))) (node (node (lf 81000834017446539126980612) (lf 131948912394251) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16577405095) (lf 1035933474525855808) (lf 16577405095) (lf 16577405095)) (node (lf 123709622509781) (lf 1130514568553513002) (lf 123709622509781) (lf 123709622509781)) (node (lf 3514795) (lf 101166210678822) (lf 3514795) (lf 3514795))) (node (node (lf 10256777031044682629126) (lf 116558702215196) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1728707) (lf 123158993305676) (lf 1728707) (lf 1728707)) (node (lf 12986944728738332016672) (lf 8781325793804024987656) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3195205)) (node (node (lf 12819095707) (lf 1117015860944044072) (lf 12819095707) (lf 12819095707)) (node (lf 118760746287240) (lf 131948912394330) (lf 118760746287240) (lf 118760746287240)) (node (lf 109412288176133265261609002) (lf 7969687071156861091852) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3408249))) (node (node (node (lf 1335443) (lf 1026926277485690944) (lf 1335443) (lf 1335443)) (node (lf 4228259887) (lf 9150449853951027707962) (lf 4228259887) (lf 4228259887)) (node (lf 117112149942421) (lf 1130496975025029142) (lf 117112149942421) (lf 117112149942421)) (node (lf 2040055) (lf 909809593470238742) (lf 2040055) (lf 2040055))) (node (node (lf 1187979) (lf 6862963500321660567580) (lf 1187979) (lf 1187979)) (node (lf 34638576050203) (lf 8265096218100487585864) (lf 34638576050203) (lf 34638576050203)) (node (lf 52233044189211) (lf 138000521297968) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227927) (lf 972878686393663536) (lf 3227927) (lf 3227927))) (node (node (lf 1269787) (lf 9150666010240467468316) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 963886875604074580) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007363) (lf 765686708812726280) (lf 15504007363) (lf 15504007363)) (lf 3293521)) (node (node (lf 1400995) (lf 7084387488397454164012) (lf 1400995) (lf 1400995)) (node (lf 44535388921925) (lf 1117018059967381604) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177933) (lf 101164465651724) (lf 16175177933) (lf 16175177933)) (lf 85764591550475))) (node (node (node (lf 13221666949) (lf 954875280517398604) (lf 13221666949) (lf 13221666949)) (node (lf 16040452263) (lf 126456320278586) (lf 16040452263) (lf 16040452263)) (node (lf 14967054551) (lf 137999044706330) (lf 14967054551) (lf 14967054551)) (node (lf 1007723) (lf 101165405372442) (lf 1007723) (lf 1007723))) (node (node (lf 2214731785) (lf 837755298638151708) (lf 2214731785) (lf 2214731785)) (node (lf 35738356244527) (lf 8855464086054305038408) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321741) (lf 138002266128458) (lf 6510321741) (lf 6510321741)) (node (lf 3211559) (lf 111063023091786) (lf 3211559) (lf 3211559))) (node (node (lf 1286173) (lf 954873077803057192) (lf 1286173) (lf 1286173)) (node (lf 13893181635) (lf 9150611997831264501844) (lf 13893181635) (lf 13893181635)) (node (lf 65428391780391) (lf 909801898499457032) (lf 65428391780391) (lf 65428391780391)) (lf 3277151)) (node (node (lf 15503515811) (lf 7527172396562072010796) (lf 15503515811) (lf 15503515811)) (node (lf 1062962225558880396) (lf 1130480481410842632) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131957436235982) (lf 675621314945531924) (lf 131957436235982) (lf 131957436235982)) (lf 94567328481320))) (node (node (node (lf 13422895236) (lf 125353654517850) (lf 13422895236) (lf 13422895236)) (node (lf 106114751766673) (lf 116561118134336) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348809) (lf 16845176864) (lf 53332287348809) (lf 53332287348809)) (node (lf 140754267504860) (lf 111056043720736) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 14161191059) (lf 7822320292945868685340) (lf 14161191059) (lf 14161191059)) (node (lf 1441187619047604256) (lf 954875278302806092) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12913153249393756454942) (lf 630578719991365640) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244337) (lf 999906876395864132) (lf 3244337) (lf 3244337))) (node (node (lf 120956816408724) (lf 1026937269984591912) (lf 120956816408724) (lf 120956816408724)) (node (lf 57729796874309) (lf 123159664394326) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 7453151215494289850380) (lf 66527500755017) (lf 66527500755017)) (lf 3391851)) (node (node (lf 90068884532267570048622602) (lf 954857686116761644) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040845519) (lf 137997836943368) (lf 16040845519) (lf 16040845519)) (node (lf 140753663541484) (lf 7969849205141493235732) (lf 140753663541484) (lf 140753663541484)) (lf 1138728)))) (node (node (node (node (lf 286731) (lf 102263910252602) (lf 286731) (lf 286731)) (node (lf 97318390292621) (lf 126455380754476) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 1130494775867523092) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 828753600967917590) (lf 2056403) (lf 2056403))) (node (node (lf 112710479093893) (lf 1138794) (lf 112710479093893) (lf 112710479093893)) (node (lf 104465954029718) (lf 12885770304) (lf 104465954029718) (lf 104465954029718)) (node (lf 136904298930391) (lf 138000118644778) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326217) (lf 91266445082662) (lf 3326217) (lf 3326217))) (node (node (lf 2214780949) (lf 1080949679992815644) (lf 2214780949) (lf 2214780949)) (node (lf 1613893) (lf 125358016593996) (lf 1613893) (lf 1613893)) (node (lf 123709958095064) (lf 747672307484590088) (lf 123709958095064) (lf 123709958095064)) (lf 3457353)) (node (node (lf 14966841503) (lf 1080989262411497512) (lf 14966841503) (lf 14966841503)) (node (lf 58829979639883) (lf 16107044954) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 972854491231813644) (lf 1941613) (lf 1941613)) (lf 3506553))) (node (node (node (lf 872488965) (lf 12886040640) (lf 872488965) (lf 872488965)) (node (lf 7449468971) (lf 112162668904506) (lf 7449468971) (lf 7449468971)) (node (lf 121510330671253) (lf 1130514567211335702) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 8781623039076013375510) (lf 2039929) (lf 2039929))) (node (node (lf 1302667) (lf 7822194192156302082076) (lf 1302667) (lf 1302667)) (node (lf 137451705688234) (lf 116561655005256) (lf 137451705688234) (lf 137451705688234)) (node (lf 50033349713947) (lf 16845832272) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195163) (lf 7969903263730184568880) (lf 3195163) (lf 3195163))) (node (node (lf 85232590831888008332066826) (lf 954857684640038952) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111478853765) (lf 1008922871206723668) (lf 117111478853765) (lf 117111478853765)) (node (lf 59930430971973) (lf 7969786148149640167432) (lf 59930430971973) (lf 59930430971973)) (lf 3424597)) (node (node (lf 15235113123) (lf 9150422824656682041388) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 136354743648356) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 882782499758440460) (lf 15906480301) (lf 15906480301)) (lf 864776894657298439))) (node (node (node (lf 319495) (lf 112159515033676) (lf 319495) (lf 319495)) (node (lf 35737416605737) (lf 7822320312737077985344) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564384919) (lf 1130534358689366042) (lf 14564384919) (lf 14564384919)) (node (lf 1007725) (lf 101166210138144) (lf 1007725) (lf 1007725))) (node (node (lf 5436088337) (lf 102265050841116) (lf 5436088337) (lf 5436088337)) (node (lf 1432179320012783646) (lf 9150620998433449492552) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 6241755165) (lf 16845176912) (lf 6241755165) (lf 6241755165)) (node (lf 3326247) (lf 122058139566174) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 1117002666804314152) (lf 15944730714125) (lf 15944730714125)) (node (lf 15503843529) (lf 1117009263874359380) (lf 15503843529) (lf 15503843529)) (node (lf 16577847527) (lf 972852293282758664) (lf 16577847527) (lf 16577847527)) (lf 3440993)) (node (node (lf 57727649128487) (lf 109962706092076) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 74774642688008) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 765693303332274196) (lf 131407076245678) (lf 131407076245678)) (lf 109960491499560))) (node (node (node (lf 221195) (lf 737291) (lf 221195) (lf 221195)) (node (lf 864788446912544912) (lf 1008911876090445888) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5973401673) (lf 138001058676774) (lf 5973401673) (lf 5973401673)) (node (lf 17248952545) (lf 118754235842592) (lf 17248952545) (lf 17248952545))) (node (node (lf 945840594210685075) (lf 109961632350236) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 106115624272048) (lf 9150548943038434689100) (lf 106115624272048) (lf 106115624272048)) (node (lf 123160269340878) (lf 6493920521460625080328) (lf 123160269340878) (lf 123160269340878)) (node (lf 3195197) (lf 972888577166475338) (lf 3195197) (lf 3195197))) (node (node (lf 1302559) (lf 14227767336) (lf 1302559) (lf 1302559)) (node (lf 57729259970569) (lf 1117010363385987158) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454227529) (lf 666609717644263436) (lf 62129454227529) (lf 62129454227529)) (lf 3211631)) (node (node (lf 6862972516324592599178) (lf 8265105209906579554348) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843418129) (lf 1130488178260787212) (lf 62127843418129) (lf 62127843418129)) (node (lf 140753663541424) (lf 882786897804951572) (lf 140753663541424) (lf 140753663541424)) (lf 94564040146955)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080966172666970123) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879686285) (lf 9150666019036560490540) (lf 11879686285) (lf 11879686285)) (node (lf 102762974726248130400632900) (lf 1130507970007253012) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958565) (lf 792716004769005590) (lf 958565) (lf 958565))) (node (node (lf 7526974222789667537028) (lf 16644137080) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135252682260630) (lf 7822338331533634011208) (lf 135252682260630) (lf 135252682260630)) (node (lf 136903762026697) (lf 138001058758704) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293453) (lf 972878685991010346) (lf 3293453) (lf 3293453))) (node (node (lf 5972959255) (lf 8486511165991677591580) (lf 5972959255) (lf 5972959255)) (node (lf 55531042086981) (lf 1117004865827848268) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 74773770272776) (lf 1859683) (lf 1859683)) (lf 3375437)) (node (node (lf 53328528777233) (lf 1117019159478976552) (lf 53328528777233) (lf 53328528777233)) (node (lf 99740291233317385855918090) (lf 126458870415456) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742765) (lf 7453250294686092181516) (lf 7315742765) (lf 7315742765)) (lf 3375485))) (node (node (node (lf 9463472261) (lf 963880280748900424) (lf 9463472261) (lf 9463472261)) (node (lf 11879702699) (lf 9150548933142830039098) (lf 11879702699) (lf 11879702699)) (node (lf 990909030104334484) (lf 1130534358420930582) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1693419988130267224) (lf 972862187813208090) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695903) (lf 774704904928591900) (lf 1695903) (lf 1695903)) (node (lf 4362575931) (lf 117661166649416) (lf 4362575931) (lf 4362575931)) (node (lf 104576584816600607743361050) (lf 1130514569895690302) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3375389) (lf 8781623053369664536624) (lf 3375389) (lf 3375389))) (node (node (lf 102815008792731) (lf 11543085096) (lf 102815008792731) (lf 102815008792731)) (node (lf 125907840311429) (lf 1117009263874228308) (lf 125907840311429) (lf 125907840311429)) (node (lf 13134604257418382426180) (lf 972878683709308936) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3424599)) (node (node (lf 1876141) (lf 7822284272944942678060) (lf 1876141) (lf 1876141)) (node (lf 100344827939109294114947140) (lf 131956831289446) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856929871) (lf 76972793921548) (lf 62129856929871) (lf 62129856929871)) (lf 85771235835932))) (node (node (node (lf 4899086345) (lf 1008922874092453972) (lf 4899086345) (lf 4899086345)) (node (lf 62125695639569) (lf 109964048269376) (lf 62125695639569) (lf 62125695639569)) (node (lf 14967038103) (lf 16845832224) (lf 14967038103) (lf 14967038103)) (node (lf 761917) (lf 101166881308704) (lf 761917) (lf 761917))) (node (node (lf 11879456905) (lf 864776896402423836) (lf 11879456905) (lf 11879456905)) (node (lf 12953575583) (lf 9150666034429723279432) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 1130534362850115672) (lf 14832804045) (lf 14832804045)) (node (lf 3195179) (lf 999903577860980798) (lf 3195179) (lf 3195179))) (node (node (lf 33537319477261) (lf 1008918473160097832) (lf 33537319477261) (lf 33537319477261)) (node (lf 15503909071) (lf 136353669906516) (lf 15503909071) (lf 15503909071)) (node (lf 1108016365720846502) (lf 5682263784414951669772) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375461)) (node (node (lf 1333122667058085896) (lf 8412634126500250615852) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 6375989323) (lf 1130500272620437512) (lf 6375989323) (lf 6375989323)) (node (lf 62129856913457) (lf 6494001592850987663380) (lf 62129856913457) (lf 62129856913457)) (lf 125353654517800))) (node (node (node (lf 1269899) (lf 15033171979) (lf 1269899) (lf 1269899)) (node (lf 1080969475564880016) (lf 1008911876761583680) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 6510288981) (lf 1130522264866586662) (lf 6510288981) (lf 6510288981)) (node (lf 3187075) (lf 828755801064947750) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670547) (lf 918820093004709916) (lf 117108525670547) (lf 117108525670547)) (node (lf 140750441873584) (lf 112157300310092) (lf 140750441873584) (lf 140750441873584)) (node (lf 122609909481630) (lf 5682272789415183171592) (lf 122609909481630) (lf 122609909481630)) (node (lf 3350935) (lf 130849266532432) (lf 3350935) (lf 3350935))) (node (node (lf 6375612447) (lf 14362001448) (lf 6375612447) (lf 6375612447)) (node (lf 57730333745161) (lf 136353804124246) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731139051561) (lf 828744804203675660) (lf 57731139051561) (lf 57731139051561)) (lf 3408241)) (node (node (lf 837765199679471754) (lf 1008900880974168108) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 101553901350691461298487312) (lf 765688910721662988) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1007735) (lf 81370840432660) (lf 1007735) (lf 1007735)) (lf 94565113888775)))) (node (node (node (node (lf 1597573) (lf 12483387450) (lf 1597573) (lf 1597573)) (node (lf 1062946280693907596) (lf 864793389076840506) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726248130400518164) (lf 1130534358286712852) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147479) (lf 7453367393773962166294) (lf 8121147479) (lf 8121147479))) (node (node (lf 253969) (lf 85767947091996) (lf 253969) (lf 253969)) (node (lf 16711688377) (lf 918844282260521032) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867454570708) (lf 138000521101360) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244303) (lf 909820590197129258) (lf 3244303) (lf 3244303))) (node (node (lf 5972860937) (lf 126454307012636) (lf 5972860937) (lf 5972860937)) (node (lf 125907571876035) (lf 136353133035596) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181492323) (lf 747672311913824264) (lf 7181492323) (lf 7181492323)) (lf 3490125)) (node (node (lf 87046201075363972919820304) (lf 868392) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 927853687049044106) (lf 8855473108646722584676) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315693645) (lf 792710505600253964) (lf 7315693645) (lf 7315693645)) (lf 3473789))) (node (node (node (lf 10000375941) (lf 109960491778120) (lf 10000375941) (lf 10000375941)) (node (lf 11745452199) (lf 1080966172667232314) (lf 11745452199) (lf 11745452199)) (node (lf 12618104419557713788950) (lf 1130500273828397082) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1153058410315055288) (lf 765696604417376282) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1140957193) (lf 7084387479601361141788) (lf 1140957193) (lf 1140957193)) (node (lf 4362575901) (lf 13422510152) (lf 4362575901) (lf 4362575901)) (node (lf 6241869909) (lf 1130534361105285182) (lf 6241869909) (lf 6241869909)) (node (lf 3522845) (lf 909834889216999492) (lf 3522845) (lf 3522845))) (node (node (lf 711654513434574986) (lf 1026926274868150312) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8412634141899923931268) (lf 8855446078252865290324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 129757741859012) (lf 882780299124572168) (lf 129757741859012) (lf 129757741859012)) (lf 3473755)) (node (node (lf 10846892702916925472774) (lf 864785693569187884) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 112713566560397) (lf 16643981418) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143398363182) (lf 675621310113693716) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1080949681804935196))) (node (node (node (lf 110510650499205) (lf 1008923970718318599) (lf 110510650499205) (lf 110510650499205)) (node (lf 91882494649641645491191824) (lf 8265096213702441074752) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287348821) (lf 16844980256) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056413) (lf 12348882976) (lf 2056413) (lf 2056413))) (node (node (lf 1812111379) (lf 864776897476165660) (lf 1812111379) (lf 1812111379)) (node (lf 1581121) (lf 954875277229064268) (lf 1581121) (lf 1581121)) (node (lf 53332690034775) (lf 630578716770140168) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440941) (lf 999906875724660804) (lf 3440941) (lf 3440941))) (node (node (lf 86322065875085) (lf 1117004865827602472) (lf 86322065875085) (lf 86322065875085)) (node (lf 126458200178888) (lf 1080981565830021206) (lf 126458200178888) (lf 126458200178888)) (node (lf 57731273498665) (lf 6493920523659648335884) (lf 57731273498665) (lf 57731273498665)) (lf 3506533)) (node (node (lf 58827831877675) (lf 112161729380396) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 1130514566271811592) (lf 14966972619) (lf 14966972619)) (node (lf 13577312605488510992432) (lf 7453250299084138692628) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 131948911853579))) (node (node (node (lf 42333143965709) (lf 15301640203) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819308711) (lf 1026926275271098432) (lf 12819308711) (lf 12819308711)) (node (lf 66526963769417) (lf 1130500274902138922) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 909828290939273254) (lf 3318163) (lf 3318163))) (node (node (lf 14295474325) (lf 8265096193911231774748) (lf 14295474325) (lf 14295474325)) (node (lf 13624713411) (lf 8486511192379956658252) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 828744803935240200) (lf 53332689952801) (lf 53332689952801)) (lf 3506497)) (node (node (lf 4228112407) (lf 136347495645224) (lf 4228112407) (lf 4228112407)) (node (lf 14564270277) (lf 15033172058) (lf 14564270277) (lf 14564270277)) (node (lf 66527500509225) (lf 693631310576697356) (lf 66527500509225) (lf 66527500509225)) (lf 3539313)) (node (node (lf 33538124898317) (lf 8855446056262632734764) (lf 33538124898317) (lf 33538124898317)) (node (lf 5839167571) (lf 1130507969470382092) (lf 5839167571) (lf 5839167571)) (node (lf 1007699) (lf 693636808134836246) (lf 1007699) (lf 1007699)) (lf 1080958477897957420))))) (node (node (node (node (node (lf 548869) (lf 864793392365174842) (lf 548869) (lf 548869)) (node (lf 11068532865973856059404) (lf 9150611975841031946284) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14295916739) (lf 1130485979774369812) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 972859988789952534) (lf 2023651) (lf 2023651))) (node (node (lf 95118293082253) (lf 131950724382826) (lf 95118293082253) (lf 95118293082253)) (node (lf 16577405079) (lf 126456722931776) (lf 16577405079) (lf 16577405079)) (node (lf 119311441764553) (lf 138000118448170) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178761) (lf 1071957877524906022) (lf 3178761) (lf 3178761))) (node (node (lf 10671546515) (lf 8855401011470265925660) (lf 10671546515) (lf 10671546515)) (node (lf 1859779) (lf 1026932872340865100) (lf 1859779) (lf 1859779)) (node (lf 12986944727638820388896) (lf 693629114774667272) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3227973)) (node (node (lf 14966579355) (lf 15033172008) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 136347495776346) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261412394) (lf 765688905285763084) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3424633))) (node (node (node (lf 1597587) (lf 105562445267008) (lf 1597587) (lf 1597587)) (node (lf 7449485359) (lf 105565599039546) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237829) (lf 1130500273559961622) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781975) (lf 7969903249436533407766) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302673) (lf 7084324429206577840156) (lf 1302673) (lf 1302673)) (node (lf 94905178124558541550600218) (lf 8486457146985404858440) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398212635) (lf 1130534360165761072) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277079) (lf 101166881767472) (lf 3277079) (lf 3277079))) (node (node (lf 50029725442067) (lf 131951865233436) (lf 50029725442067) (lf 50029725442067)) (node (lf 125907840344261) (lf 8855401042256591503444) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007331) (lf 765686710423339016) (lf 15504007331) (lf 15504007331)) (lf 3342673)) (node (node (lf 1859747) (lf 837764094731173932) (lf 1859747) (lf 1859747)) (node (lf 44535388921869) (lf 15301689444) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177901) (lf 972878683977744396) (lf 16175177901) (lf 16175177901)) (lf 85771235426332))) (node (node (node (lf 1613957) (lf 112159514902604) (lf 1613957) (lf 1613957)) (node (lf 16040583343) (lf 12483117114) (lf 16040583343) (lf 16040583343)) (node (lf 135804653084887) (lf 1130522264061280282) (lf 135804653084887) (lf 135804653084887)) (node (lf 1007707) (lf 84669375315994) (lf 1007707) (lf 1007707))) (node (node (lf 3288473609) (lf 8412553052910864777244) (lf 3288473609) (lf 3288473609)) (node (lf 11732417495893935505438) (lf 9150611991234194735176) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510321693) (lf 1130534361910591562) (lf 6510321693) (lf 6510321693)) (node (lf 3227943) (lf 111063023288394) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236565) (lf 1026930672914726952) (lf 18143888236565) (lf 18143888236565)) (node (lf 14430052547) (lf 125358553464916) (lf 14430052547) (lf 14430052547)) (node (lf 16040911075) (lf 972852292208951304) (lf 16040911075) (lf 16040911075)) (lf 3318163)) (node (node (lf 15503581351) (lf 8412616112101741101100) (lf 15503581351) (lf 15503581351)) (node (lf 1062970472097464460) (lf 1130484879457419272) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131957436235950) (lf 6272586620770541846548) (lf 131957436235950) (lf 131957436235950)) (lf 102258474024971))) (node (node (node (lf 109960827576452) (lf 9329000538) (lf 109960827576452) (lf 109960827576452)) (node (lf 132504104607917) (lf 8265105220901695832128) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769431) (lf 138004682096672) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018097) (lf 972888576092618784) (lf 17249018097) (lf 17249018097))) (node (node (lf 10403111059) (lf 900805693421453340) (lf 10403111059) (lf 10403111059)) (node (lf 1441187618913386528) (lf 9150539935839179931724) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12913148743045081579550) (lf 5534689829625983565832) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309873) (lf 1071964470836527172) (lf 3309873) (lf 3309873))) (node (node (lf 120956816408716) (lf 1035944469373550632) (lf 120956816408716) (lf 120956816408716)) (node (lf 44535120437257) (lf 9150611998930776129622) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500754985) (lf 666609716033650700) (lf 66527500754985) (lf 66527500754985)) (lf 3441003)) (node (node (lf 90068884532267569981440010) (lf 8855392013067104190508) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750395977) (lf 1130534357481406472) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153054011731837104) (lf 7453367392674450538516) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 837764098019508268)))) (node (node (node (node (lf 286739) (lf 1008908580441292858) (lf 286739) (lf 286739)) (node (lf 11611234445) (lf 1080958476085968940) (lf 11611234445) (lf 11611234445)) (node (lf 963886882651390098) (lf 1130496974890811412) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1859795) (lf 7969741119849947774998) (lf 1859795) (lf 1859795))) (node (node (lf 112711552835717) (lf 16107044875) (lf 112711552835717) (lf 112711552835717)) (node (lf 135252682408102) (lf 9150666030031676768320) (lf 135252682408102) (lf 135252682408102)) (node (lf 136903762043081) (lf 1130534359763107882) (lf 136903762043081) (lf 136903762043081)) (node (lf 3178765) (lf 828759099868315690) (lf 3178765) (lf 3178765))) (node (node (lf 1543675913) (lf 1116978477548650524) (lf 1543675913) (lf 1543675913)) (node (lf 46734412161093) (lf 1035940071595622476) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589668572) (lf 792708304429383688) (lf 140752589668572) (lf 140752589668572)) (lf 3490121)) (node (node (lf 53328528793629) (lf 1117018059967332392) (lf 53328528793629) (lf 53328528793629)) (node (lf 58829979607107) (lf 16643981402) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584194667) (lf 828753600296828940) (lf 7584194667) (lf 7584194667)) (lf 3539321))) (node (node (node (lf 4630585349) (lf 918844284475113544) (lf 4630585349) (lf 4630585349)) (node (lf 4228243495) (lf 8265096210403906191418) (lf 4228243495) (lf 4228243495)) (node (lf 990910679573217476) (lf 137998776270870) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13872496543863466164312) (lf 765696601867157530) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1433739) (lf 774704903854850076) (lf 1433739) (lf 1433739)) (node (lf 137451705688218) (lf 8265105225299742343240) (lf 137451705688218) (lf 137451705688218)) (node (lf 104576584825608357357961290) (lf 138003608961118) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244315) (lf 972874282441506864) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897477251082) (lf 963864884028997672) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125907571875973) (lf 1026937269984641108) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076773038304280644) (lf 792708308187611144) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473749)) (node (node (lf 1417379) (lf 102266124582956) (lf 1417379) (lf 1417379)) (node (lf 51132727140365) (lf 1080990361923174502) (lf 51132727140365) (lf 51132727140365)) (node (lf 1080994217999302828) (lf 909804095912099852) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 864776899690758172))) (node (node (node (lf 1122313) (lf 1117004867103031372) (lf 1122313) (lf 1122313)) (node (lf 62125695672361) (lf 8265042170506912530496) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415255) (lf 137999849668640) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007709) (lf 91266444738592) (lf 1007709) (lf 1007709))) (node (node (lf 5436219409) (lf 7379562406379015110684) (lf 5436219409) (lf 5436219409)) (node (lf 12953575611) (lf 126457259802696) (lf 12953575611) (lf 12953575611)) (node (lf 15101305045) (lf 138004682096720) (lf 15101305045) (lf 15101305045)) (node (lf 3408169) (lf 1071978769453793374) (lf 3408169) (lf 3408169))) (node (node (lf 33537051025421) (lf 13422362664) (lf 33537051025421) (lf 33537051025421)) (node (lf 15503909065) (lf 14227947604) (lf 15503909065) (lf 15503909065)) (node (lf 135805726941351) (lf 999873891047030792) (lf 135805726941351) (lf 135805726941351)) (lf 3473761)) (node (node (lf 57727112241161) (lf 7822338316140471222316) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465227) (lf 137997836353544) (lf 5436465227) (lf 5436465227)) (node (lf 1974385) (lf 909808493555613716) (lf 1974385) (lf 1974385)) (lf 112155286634503))) (node (node (node (lf 352267) (lf 1138778) (lf 352267) (lf 352267)) (node (lf 1080969475564880044) (lf 12885639232) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8120901719) (lf 1130507971215212582) (lf 8120901719) (lf 8120901719)) (node (lf 17248952513) (lf 1071975465952673824) (lf 17248952513) (lf 17248952513))) (node (node (lf 1220629) (lf 7822338307344378200092) (lf 1220629) (lf 1220629)) (node (lf 1153027620231119024) (lf 117661435084876) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123160269340830) (lf 828743704423596040) (lf 123160269340830) (lf 123160269340830)) (node (lf 3244351) (lf 118754235842640) (lf 3244351) (lf 3244351))) (node (node (lf 2214846491) (lf 117653784674344) (lf 2214846491) (lf 2214846491)) (node (lf 57730333810761) (lf 14362165334) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454227497) (lf 8781316788803793485836) (lf 62129454227497) (lf 62129454227497)) (lf 3285391)) (node (node (lf 783720904639398026) (lf 8855401020266358947884) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62128917192777) (lf 76974068596748) (lf 62128917192777) (lf 62128917192777)) (node (lf 140753663525040) (lf 909808493958610964) (lf 140753663525040) (lf 140753663525040)) (lf 94567328858156)))) (node (node (node (node (lf 1138821) (lf 1080966174479351866) (lf 1138821) (lf 1138821)) (node (lf 15906250925) (lf 131952938975276) (lf 15906250925) (lf 15906250925)) (node (lf 102762974726248130400632852) (lf 1130514567077117972) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958549) (lf 972878684648833046) (lf 958549) (lf 958549))) (node (node (lf 7527046280383705464964) (lf 774704900767809564) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1581241) (lf 918844281186779208) (lf 1581241) (lf 1581241)) (node (lf 136904298930377) (lf 1130507971886301232) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326221) (lf 101166479114282) (lf 3326221) (lf 3326221))) (node (node (lf 5972877321) (lf 1008892085552283676) (lf 5972877321) (lf 5972877321)) (node (lf 97926681079912863791333380) (lf 13691076684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040483) (lf 828753600028393480) (lf 6913040483) (lf 6913040483)) (lf 3391821)) (node (node (lf 53330676293661) (lf 15435874344) (lf 53330676293661) (lf 53330676293661)) (node (lf 99740291233317385788735498) (lf 15033253984) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194661) (lf 7969759128750899150860) (lf 7584194661) (lf 7584194661)) (lf 3391869))) (node (node (node (lf 10000343173) (lf 1008916274136809479) (lf 10000343173) (lf 10000343173)) (node (lf 11879702695) (lf 117660227125306) (lf 11879702695) (lf 11879702695)) (node (lf 990910679573102740) (lf 137999044313114) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 141303956054201) (lf 999883785980084250) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1695919) (lf 8855211860285916020764) (lf 1695919) (lf 1695919)) (node (lf 4094124077) (lf 1008916274136957000) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825607806998102042) (lf 138001460625470) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3391773) (lf 999895881279586352) (lf 3391773) (lf 3391773))) (node (node (lf 102814874558611) (lf 102260621656104) (lf 102814874558611) (lf 102814874558611)) (node (lf 125908377182341) (lf 14227816532) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604257418583777348) (lf 999900281473581064) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3359067)) (node (node (lf 1876101) (lf 8265006130714777223212) (lf 1876101) (lf 1876101)) (node (lf 100344237589254090412032012) (lf 136354877866086) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856929839) (lf 1071933684510752780) (lf 62129856929839) (lf 62129856929839)) (lf 1008892087766876188))) (node (node (node (lf 40134926016521) (lf 1026937272601968724) (lf 40134926016521) (lf 40134926016521)) (node (lf 62126769446929) (lf 8265060184905422045248) (lf 62126769446929) (lf 62126769446929)) (node (lf 16577650839) (lf 138001460477984) (lf 16577650839) (lf 16577650839)) (node (lf 14020074998952721350716) (lf 96764002959392) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 96766755176584) (lf 8265006121918684200988) (lf 96766755176584) (lf 96766755176584)) (node (lf 12819325103) (lf 131954818023496) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 138003608305758) (lf 14832803997) (lf 14832803997)) (node (lf 3244331) (lf 909834882237677636) (lf 3244331) (lf 3244331))) (node (node (lf 51129505521677) (lf 1026932871938015272) (lf 51129505521677) (lf 51129505521677)) (node (lf 117661570236610) (lf 1008923970718351446) (lf 117661570236610) (lf 117661570236610)) (node (lf 62129454243941) (lf 666609712812425228) (lf 62129454243941) (lf 62129454243941)) (lf 3391845)) (node (node (lf 10920940892388331929608) (lf 918828889097732140) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 7449731147) (lf 138001058430984) (lf 7449731147) (lf 7449731147)) (node (lf 62129856716849) (lf 828753600833699860) (lf 62129856716849) (lf 62129856716849)) (lf 126453166161960))) (node (node (node (lf 1400971) (lf 125353654567012) (lf 1400971) (lf 1400971)) (node (lf 1080969475564863632) (lf 8855446067257749012544) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526426865737) (lf 1130525563401519142) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195139) (lf 828759099599880230) (lf 3195139) (lf 3195139))) (node (node (lf 14295408787) (lf 9150503880653881835548) (lf 14295408787) (lf 14295408787)) (node (lf 1597507) (lf 1080976068271882316) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 675614713043927048) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 999917871512141912) (lf 3408193) (lf 3408193))) (node (node (lf 2080595991) (lf 123151745499176) (lf 2080595991) (lf 2080595991)) (node (lf 12101532535098123517960) (lf 123152416637018) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 66528037642313) (lf 7231799293808627335180) (lf 66528037642313) (lf 66528037642313)) (lf 3441009)) (node (node (lf 1417261) (lf 94565114265644) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461298454544) (lf 1130496974353940492) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974947) (lf 972858890352525332) (lf 974947) (lf 974947)) (lf 94565113888779)))) (node (node (node (node (lf 1204363) (lf 900825487919087680) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 8412580091001303466042) (lf 1433647) (lf 1433647)) (node (lf 121510599237843) (lf 1130488178931875862) (lf 121510599237843) (lf 121510599237843)) (node (lf 7986798679) (lf 882787995705966614) (lf 7986798679) (lf 7986798679))) (node (node (lf 385055) (lf 1008892084880736284) (lf 385055) (lf 385055)) (node (lf 1531963) (lf 9150503904843137646664) (lf 1531963) (lf 1531963)) (node (lf 1117012018962530504) (lf 1130522265537675312) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3260687) (lf 93465468338218) (lf 3260687) (lf 3260687))) (node (node (lf 5972959241) (lf 1080949679992946716) (lf 5972959241) (lf 5972959241)) (node (lf 117111747289283) (lf 963886874530332756) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504023779) (lf 6494019600652427411464) (lf 15504023779) (lf 15504023779)) (lf 3178833)) (node (node (lf 1335331) (lf 1117024657037197352) (lf 1335331) (lf 1335331)) (node (lf 113263389532298) (lf 9150621013826612281444) (lf 113263389532298) (lf 113263389532298)) (node (lf 7315693613) (lf 8781442889593360089100) (lf 7315693613) (lf 7315693613)) (lf 3506557))) (node (node (node (lf 1155205) (lf 1080973871060746312) (lf 1155205) (lf 1155205)) (node (lf 12819226795) (lf 12482986042) (lf 12819226795) (lf 12819226795)) (node (lf 122610110882003) (lf 138001058578458) (lf 122610110882003) (lf 122610110882003)) (node (lf 136905708208312) (lf 8191120065332397817882) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 2214731789) (lf 7379535384781250838556) (lf 2214731789) (lf 2214731789)) (node (lf 4094009373) (lf 9150593976835685220424) (lf 4094009373) (lf 4094009373)) (node (lf 6241869901) (lf 1130534361507938372) (lf 6241869901) (lf 6241869901)) (node (lf 3178785) (lf 107764488208452) (lf 3178785) (lf 3178785))) (node (node (lf 837756402579759242) (lf 1116998268757737512) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8412670170696942895236) (lf 9150593983432754987092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 7969876220142187741192) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 88859811084653856798556166) (lf 8855301941074556616748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886871693) (lf 136355548954736) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503516619794991923246) (lf 6493929535256949604372) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1116978478823964700))) (node (node (node (lf 9664798852) (lf 14362001419) (lf 9664798852) (lf 9664798852)) (node (lf 91882494649641645491159056) (lf 8412670166292385923136) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 48934106603593) (lf 118755108257824) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105581) (lf 972881979022753824) (lf 2105581) (lf 2105581))) (node (node (lf 1812127763) (lf 9150449837458353291292) (lf 1812127763) (lf 1812127763)) (node (lf 35738356162593) (lf 8265096220299510841420) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034767) (lf 828739306377019400) (lf 53332690034767) (lf 53332690034767)) (node (lf 3457325) (lf 107759119499332) (lf 3457325) (lf 3457325))) (node (node (lf 121506572230805) (lf 13690830888) (lf 121506572230805) (lf 121506572230805)) (node (lf 126458200178882) (lf 14362034262) (lf 126458200178882) (lf 126458200178882)) (node (lf 66528037642343) (lf 828743704692031500) (lf 66528037642343) (lf 66528037642343)) (lf 3539301)) (node (node (lf 58827831894059) (lf 954857685043019820) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 137997836746760) (lf 16040714443) (lf 16040714443)) (node (lf 13577312604388730732592) (lf 7969786154746709934100) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 131950724382760))) (node (node (node (lf 42334217805837) (lf 15301959780) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819308695) (lf 8855464081656258527296) (lf 12819308695) (lf 12819308695)) (node (lf 6510288969) (lf 138001058709546) (lf 6510288969) (lf 6510288969)) (node (lf 3350935) (lf 101166210482214) (lf 3350935) (lf 3350935))) (node (node (lf 14295408773) (lf 954848890023739420) (lf 14295408773) (lf 14295408773)) (node (lf 14161584323) (lf 1008918473831350348) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 675614716265152520) (lf 53332287299617) (lf 53332287299617)) (lf 3522881)) (node (node (lf 6375596055) (lf 737320) (lf 6375596055) (lf 6375596055)) (node (lf 13490495625) (lf 15301640282) (lf 13490495625) (lf 13490495625)) (node (lf 108807751488355205487591464) (lf 6272586616372495335436) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359091)) (node (node (lf 59926403964941) (lf 9150593961442522431532) (lf 59926403964941) (lf 59926403964941)) (node (lf 6107603027) (lf 1130514566540247052) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 7010456384819777716246) (lf 811091) (lf 811091)) (lf 1116987274916986924))))))
set_option maxRecDepth 524288 in
private def p31932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c7ef8bcf03963f6c812cf5318b13f6e03883d71fb63144811c077047e192c0fa819f0cf540867f58fbaa03f1e04363501d984a303c0878bd28dcf0134113864b0072017c05380a901a20b6c7eb8bf118ba0b747e2806b0dce07ec62846898f021a2280dcf5317b931d613f8bfb1846313c089810d022a2f446068c75006e0e0403246758c9619d280cc0d100bd405e7a98c709fdb0f4c6394f1b8096028c7f681048dd31e8c374477f82e205dc61b46918f261a4212dcfb704b5180e30186571e361dfa80ad00d1801404e01f8092a0231e4c36a4feb9fd61b1a807c04d1ff540361f08ff2a0171a643c8868ea01301cc01a8092a00f0184802c65d006a00dc0b4467f814619fc35150038d3a028a800c20f03e13ffe1ee84f49ffb067c0fa4ffb834206fa7fcc60505253fde11f81f49fe7115427a4fb987ae3d4c64c4fa380ea3ee25fdcfa31fae3f1413e8bfb18fd3fbe7a98c4297f73fbc1328fa304fa3f5c7f98bfa8dcf033c1e986e684bb09740514fe79fce3fd61e98bde9fe707ec7f8c65b0cb217ac65685d7142d3fbe13e8c949fd300dc02f4fa384fa090c7ee8fa303123fa2352c7810d493fa67e48fe89fdb1a947f5c7810d393fa66148bd7022631527d1c2430cb2192c7d14fe7844e3f7c5ef86e78146175c12ec6a104ba19f633e86e69fcb3f94624817f183d3f960bb817b18613f8e2c08c2c9fc301b40378c3a9fbf033c0638bde8d631dbc3584fdd8cb2192c0538fa29fb716044ce4f9785ba3f3212ccf4d04b119ee111804d0cf3028c34e867b0d8e06f2132cc670cf209945f3467982263e5a132c679007e099402f4fcd84b23d340de46798cf23f5c6338fcd031230d4089810d1fb53f3633c8fd70472192c7e64fdb983a2f9c0218f569f9b3f3416d4fd98f261ab27ebc65b0c96087433ac077047e3efa132c6790cb6192c05280a701520b6c1328675043a3efe0d281f48ceb19e432580a701520b6c1328ca705ba02ac05281f70cb2022c068839f199e319c17a8be7198e3efc13e804900e231ec11181cb0ce93f5605186ad0f261a6a33cc67919653e9632c864b1f493f4e3258fd180ea04fa7dacfb5029201cc6024fc3814e09b27d6c11318691fae0c28f9e8d4f1a9c3b786c88cf31fac14b86791f8a323c32e864b05b6029c056818504da329c0fd8c0504f200fc0b280928fd709fc61a86791f8a323c0548239194e07ec6028279007e307402f810f17cd19e633c8297196519e633c864b0fd60b6a33ccfd10cf11fae49a80a9048608e463d8fad194d19e63f787eb1f863f1464780a7031a06240c28cd9186a313406f86791f5d3f460c6818519b231347e7c4ab1f5d3f361748cb29f8b192c03b8fc49e7f01e479f4fcb8cfa1b2a7e4c03500bd1d963cc87649f8f1b2c051867d0d413ee63258fb89f8b08fc0f84fc39f7e319a7e0c019004a06e27dfc16d0c9605bc0b88c4d186a3ef603a8fb89f7706840de4f979f2e30d27dcc0e702853ede05186e30f221a6233ac0cf04b21b8c33a869901460f3c7d74679989a319c7da8fb100da192c25589f7134e077c09686ad0cf21a6c05180cd199d3ed60a28147029230746028fb3807a024a7d8c3d51f5f3d4c6634fad83962f9c7d5c03900bd3ea614c863a9f4f090c3bcc1a303911a0e34187789f4b02a406a8fa385ea0b6a7d0c65d0c1a0cac2174f9f8c963e7603a81429f370f8427a4f998c1a18141ac835b07c211627cbc27f19653e5632582470b9a3e4e05a82da9f230c947c7c4d5085d3e36244863c835706ac30846858d0a1e327c5c4c70326140a7c4c08907953e1e30d85650c5d3e1609481588d031e1c34086f905c13e0e30f843a9f03189414c863c9eff1894335829b0c793df633386389ef73d0c0154f7984a628127bbc1a5007e06e27bac40509121cda7b9c40509ae1cde07e84308c67184c31946b98d721cb63c4872c8d6b1cdc3d186b48d571a143554f71808606e2394c7291edf1e8c39b4f6d89a6059a399c7a30e650abe32582ae84c709ac13180b89ed7009401385289ed3195c3cd86810eb214c212bc25703320b9a7b3c23d03dd3d963c387890e993d8e29e8663085d3d8600c802706753d7e0d282b29ebb0abc1598f5b80ee069411f81ee9eb3115422880ec9eaf035402f4f5586060e6a7a9c07907b60c0c1d04f518cd219027a7c25b1e9b1b0c3c886e28567192c1594f4b86b2189c1ab4f49816200aa7a3c6150a6e3d1632b87590f121e6a7a1c1a70c213d061ed83569e7f0f741d04f3d8bca17bc11d8f3b87ca02e279cc0e5081d3cde26883c69e6b181c30784589e6719ac3204f318c4218fa3a1c7910e853cbe07081009e5b13441e54f2b892e1902794c0d500c5172e11d85ca873701e41ed839a9e4f196432e851289df2f742558be289db13bc05a84ec9e4b102c2068f209e47195c17087970f321bda790c1b7036200aa78fc4d90cc93c7632b87371e371e8c3ca4f198c2618c42988f178f0a1d5e3cc87569e2b191c25f85a11e270804788c6570dbe1dec3ce4f0f8b5a3c3626886649e1718240c1818505213c2632384bf071612d2783c6130c3a11bc3194f0581d604f25b0cf05167a11845b04f0588ce11cc5934f038c2615f423e86349e03101c204802a9dff166c12885de9dfb12ec32384dd080612ba77dc2510b360802317c6130c5d) (ReplayFast.packedGroup 6 0x5b4024806d01461a7c3b786f1186606247a9816d21ba439c65a50dd854a0b32853c64b214e315a51dc5811475429e62c82a50b0212ac51d4c339ffa02cc056864b18663efc6124fc79f8e06fa619cffd21c230c48538c2321ba302c60f806d02da02d40598049045243a461a85cd0a7e30cc0df86cb0e8e1a8487150e99ffa43846188c0b183e3d4c61690e7895643962c08b88a1c7028c0628c209867073c61950e18316063486fc6050529437605980ad0c96067c0d081f51849436e1eb9024a1b308c402480c701461a6434e87910f021b8c363825f037e16cc54650d583ea31427fec1131816435485f8ffd186d42fe0c68c569ffb42fc0898ffd039e31927fec1131ffa318a86bc0fd08693ff685f81130166197432d8f5318b212ac7fe82230452314c628820d17e231741e383a712a53ff60248f5318b20f54036816d1ffa1b2c3a386a12156028a86ac1030c0a0b0c14a46958d2a1b2a869c1cf19ad434605980ad219f192c7df50cd854a0b1a827c0b3015a192c0cf81a1209d432601690c8a19741bc64650c98292020285ad06f191d41c603780712059302e85a8fa320e2044c6058c54a18f08ac1108c96a18b09e417850c38226318a860c0b501660f5c85e8cd8a17f044c62750bd8aa2173285dc233191d42de16f825ea16b3e8c0c38c31214e061461590b51846424c612822b184203140b6804900de028c34f876f0de242dc61382df059542de7d181871862429c0c28c2b216a308c8498c2504563084062816d009201bc05186a10e8e1dc434f876f0de202cc0d181c90a7e42dc2a88c34a17313f41fb50b782da029c05985bd0596173c16e8274a16b06147d1860503760a527fec0b3015a192c7dd81bd1ffa3142859cffd19153fae1ec8fb083833fac0e050b18ede1bc2857d06f18a142b606290ab81923172854c1cf1975429e1ea8f53185942960898c56a0970f5405146af87aa412a352c6a50d5d428e070827a8db31d1c36c50a18c9631f484fc0771f7d427611d85cca137426c626506f834a41ba84dc2a5191d1c1e3c08706841b01cc325820d03e1402e80580a2a1331a6c05150978476179284acc7d054a325a849c07720cd4246069826ca11f0c74790506f8c9601dc8375071821e41c2846c2a503c1422e25d840309ba12c2844c4dd1721421e3259085830a420e11c82daa10301bc0f0507f8da21e2a83ed05d014541ee2e090798cb2196c2f250779f3e038c0b55075857609341734a89849a093c5445073846e09b2837c23503e9419e32590669ff341bc14b8ff88dd71e643754c079f3e038c7d18c069ff330247f8cfa30c0a3fc41484c079ff2301c838c119184141be6048fa30c0a192c83782910526061412182daa0df30247d1906f1f4630840878c0b84f2302a837c119022609e4603506d852e0a42835c7270dea1a5a834c6d90d2b1d1c34a505b81a608541364c09a0d2416c604501380e6034c10a9012a0d303bc8358bcb20d200e480c9029124541ae08c8c368cff19fc39350698cba05a48029018a0cf06a411e81f4a0cb0a5c13d50638c62418632b87850f321e5a368c77b0da1417e00c803502d6050282ec76f0d3d416e13c8c3ea0b3029c7f446858d0a1cc239cc7990e71415e12982e08f0f1e243c350558d42028a829cc411f4630aa828cfa3187d1cae3cc872aa09f07d4640504d85d230fa825cf531969412665a83d71979411603a864b2089411e0d281f2a08b07cc0f8802501663e7a81bc5591e313e8e0c18fa29ff3044c0878c0a9fe340ec13d425d98761604621413f84ba099409f8ff09f4b029c7d24ff184923fc212ec13f0492091c12e893518da072c81b8bd689df13bc5e5425d848e3fe409f8fc5051215442e385cd0392173c1e683e5004a1fac7f08fe50c960a2416d82dd1852012c63f8cad0442033c12e4ff9848e04fc05a81890b9a15447fc504381be3c6a820c221044631a281ec3e509e104fe09f8279207940fe1ea9016a07b09fc13e8c23189e0434606503b81c61faa7d9c0a7015a3eca814d02920762fa40a38beca077054c0a48c08a053302c61b814d17e104fe814813f048e092481bc0390cb2196c02f80ab205717bc2e4502984fe3f1481487eb1fc204fc7ef902b206e19ec0e59039979e2f240868279178d40de5e99031a04e314233dc247044601340d0867b079a17342e4853f0b9e3d3c7fd50298c1a40a40c4818504f203b2814c13f048e192c814502b827e091c325816d205104fe373902b206205b47cf80e3003201d4325813f0cba40640b5503598b205c4616503184fe1dfa815ca130dce05b41328fc50c9640cc818877f00ea40ac05b90288eff1dfc60f816f184140c6373816d1f4640d40b79031179d40d68188bcaa06705b4628816f02e230ec7d18c24a05716048159031839624d2815c16d17922f740bb83a11796009c7cf46e784921b9c01c86e70c96017c05380a920530a5c16d4ff581563eaa373c6e704ca31d413f90291fea099463a827f0dce40a4065902b17a601bc7ed81cd17c940ae3258077047e07c41078fd6a053032c32581cb205201dc11f81f5004a00a43f5902b204601b40898c1ea0570f341e983d707423302814d02b20520f5c7a9902f822630b2816cf53190940ae0379026a053072c0658fdb204f044c6124fdb834219ea373cc7504ca)) (q (ReplayFast.packedGroup 6 0x321a666c16d014e02b40a28ccd1f5a3f3c62b8f53028e052465a8c1517fa160401e8395074602527e7c64b1f6b0a9451f4fad98ce32f47da82a503ee04c400781e0999b31446668c8a8d471a8c0514ccf854a192c7d642cb986212ac61642c79f9e33620f2c6af016a02cc163818d031632cc0f28f53217a333c08982ca999f30d41eb8c2c996732cc115822d217a32f2659d093190242f485d41e583ca0b1c0c58c0b0d5e424c7f0816d016a02cc02480a30d361e4c35686d51ea642f41648cb30256003c06f81e71fc630d2659c2c70592063426d82a51966315a164c6af2126409c62841e583ca43bc16482cba1b6319a164c1450596052466783d71ea60b22667cfaf079e333a0f2c2c7031a1abc84990ef03ca42ce85d90e283cb0b1c8778129028a302c35790931fc205b405380ad0092028c34d87930d5a1b54388902f1ea642cc63390bf18b20e3c2c0839303ca0e8c03f81f701322fc2859c14503160b2c0a4811320262faa817c6af21260b2c816901321650b1e163902f2183430c618502f858e12ac7a9902f18b10b268098bfe858f1abc853909321ce302c7f0816d0092062487682a50456028c164869b0f261ab436a812b001e07840fb8c0b0d5e424c7f0816d0092028c34f876f0de20b2c05380b3058d429e05a80b3217a3fac86090d885930514357909321ce0624876822b054a302c7f0816d0092028c34d869f0f261dbc36a86f121de0b2466c8c631ea6051c0a48cc3183630042c08fb303ee0792164d0ed04560a942558faf059206447a990a6a1df1abc05a80b3217943b665c8f53095632d2873d02d0956322a871cc81045a32f2870c4fd14810b1e13682dd058d435635790931816434e7fc825d84ba31321cbc581072d409e3579093204d42ce357909318a2302c61d865d17ee059c0a490b3218f12ac48850bb845642ea859cc8b204f062c8134cb3822642ca654c27d195d0b2e1658ca9192e06246598c5299530b2c05a80b30cb2196c6548fb92056329a7d6c581148d0e3e11582a50022004c098838f03cd32a660586af21263f841658c7d045605b402480a30d3e1dbc3788c0b059630f4357816d195132ce0898c269953424c63e822b21b90b2e05a80b30cb2196c81582ca98670a9451342cb8596319c60586af05962fec8498c3318ae314486d8c37054a302c35790931fc205b402480a30d3e1dbc37882cc85971abc05a80b3209e17245fd90c705960b7c65e85d519750b2e82786af016a02cc2e48bfb0cb20bcc8639093186632a416586af19660a0c7d642cb98161abc8498fe102da012486980a30d3e1dbc37882caa1a716d454650d1849e09444a050c78d5e02d4059904f0b922fec32c82f315220b7c654c6af1952044c61550b39972062c615504f8cb2196c2f7503f8d32028a7d8c2df054a2692654c283195130ce863822519011abe3578c4f018a302c61c806d21a205b402490e118ee40fc05186990f221c7c05a80b31f6217242e78c7918e613f41b983f68d5f434405a80b31f62173429f90e1181601243578c4918c601b4062904f1866332c855cf53079e330a827c6af21c2434a619c16d01461a743c086c7016602b43258fc71ff642ca357d0d1016a02cc7d885cd0a7e302c0b680ad0092192c3578c33186e03147fe902503ea00a40cf83a11f8e01c462150259fc230ec0d08fc69ffb0f547f74c338d5e434405a80b31f62173429f816d009201b46198ffd21563f1c1ea90249ffb02cc056864b033e068486a4c3380da1abc86880b501663ec42e6853f02da02b4024864b018a3d4c619819f001e06840fa902d07aa12ac051869b0d3e1e4c3b786ad0e8a04b4666c19309c930ce7e383d107aa3302357c6af0396073c6058c4b18ca4384652865d0cb2192c2878ccd1ea641bc27e8cc5191a12ac1528a388d5f434405a80b31f62173429f8c33031243847fe816d0092414c62b904f197201b406286af21523f1a868c0b3186606248708ffd1816197432c90e3045e088c114905318ae32e46408c97041a32ec0b38bfd0a1e32dc0e790d0a1c730cc0c48c6f04560894634906f18d543460a484fd113d3ec661981891f6243268648231046631ba864cc7b045e32f27d8d0ad1866062487080b3015a192c8648c7b18ce32f466c8fb11f7e323a7d8cc0b189a01b40b680491f62028c34d87930daa1ab405382a5034207840fb8fb51f9e04ba864d0ad186606248708c0b219231dc65c8c4921a2322c15290e307ae4362871d0d1191606846058c4900da05b402480a30d361e4c36a81e70b0243667a98cc2a19342b461981890cb2432417990e321b2439c8768c4f18de31c48778c6aa1e30b7c53750ed816643c487681cb214143c632c818905e602cc056864b033e413c0fa90a118a23214877c2df095629ba876c3d902da01240368678a1b31964619818905e60f64605816d016602b43258c39188230dc61e8c3b03960b7c0fa882b033e4362871c6591866062486482f307b2302c0b6806f21c630e46208c37187a06840e582df21b1432660590c91ff243ae8378f5304b9432687190af07b242b40b6804900da028c87190e70d3e1dbc3a286990f221a3c05980ad0c9643ac2558c8503e208340fb90c917fd43ae0b684e509fa43a68378c86a1cf02d405980ad0c960e1c1d0802903ea40b2871c3d9215a) (ReplayFast.packedGroup 6 0x2f02106c01302f201b4024822f01463f1c34d81cf0f26331435686d5071e432a003c01500da012405880b7079a400465c817b1ea60f8c65a90c90b76028c34c869b0f221e4c3478711072e001c10690e519010836325820d03e22ff40fb83a701090e5e1cb839119020e9c1068bfca08f012400390a900b540061e6801500da0124325817907c64324051869b0d3e1e4c3b787110e8a3d4c82390011f6a42d632e865b208613941f3839115f640b410683c6a087330c6458391041a0e9c6005001809200541f183cd00da05e486480a32086079434d87930d5a1a7c3b78745208e0dc41b086a10e8e1dc432e865905ee004409882a5200210e41ad853f0b7a0fbc857c50f16f940060bc83cd016e02c4325860309ce30c46458cd103ea113480050438d361e4c36a86ad02f201b47d790b5071e410a853cc7709ca13f46275047802a196432d812d20862e2455e834d170616cc2f28b8ca0871a6c3c987110d5a05e41e680ab016200540368faf216a0e4415283a3074a0e9c0978cbf180a05140208094825b1a6c3c986ad02f200540368011026204b4152865d0cb2143c857819316f94006012810a9fb70e9c5784fad8cb2196c123902a8a8b196432d8544998f04940b7877f0512315a656c48b0a2532a60698c7e874301e41d04c9f85b60ba46564c7f846e02e2605c6590cb60f4c2a28fae97870d9c1f8467780f20e8417e839f0cb608dc05c80d31e59174616f8a20802b174400a4675809214fc7e381cb0c87073c652460382f201b482145d183ca129a2a2c2452055150e8068294895b327c08b8c26894f197432c83e1054313d415084f0894b02dc8004389848a42f2165c225045e31aa151c6590cb6090481542a1888a144a00acf53059600540628c62841b08d4106401598160b2c66c8cc3002a32e433a8c8b0b020a846548c7685430b2c0938ca103962672093c1e50c9608e463f82da802b302c1658cd9002a424c6678c8a802b302c1658cd907ae01b40bc80490466028c34d87930daa31dc00a8c8b0b020a940d081e6802b0b2c63b8c0b19b20f5c0368179009208cc051869f0ede1bc425384ad1786190c00a8ca10396049c16685d100da05e411982a3054207042a285430c05049e03b82330c96096c0fb9046802b01dc34d87930cee1a643c8868f059601b4024864b046a08340f881f5180207dc0cf802d094a02041c48127002932f613e8cac995702ac13a4c7598ea31b25e0d0b9189d16ee1328cbc8953031c0648c9c894b00b404242cb9ea60b2a0e0c1c101450b2e60584ab094a12a47f5817b00da012466080c90596087c051869f0ede1bc42dd8c85178232d4121823918e232640e58fda978312ac7d68cc68b773fac036817b19820324024821f01461a843a38771015e331c5e086430cb2196c325823f20ce08d465a8c710bd632642eb81cb0b7629242de825b05460a842a285430b2a180a165c4ab198203246058cc71fd605ec0368049195e321411680a30d3a1a7c3c0876f0d8e1bc465590a7196a0a2416550a7854a4296660865d0cb2192c28790e118b132ae11681e50c9631c47d68cb505b601247dd81cb19560ba464c4fad82f608b486e4c0b9ea6302c661806d0092332c06483cf1f5a087c11d8245048e09046508c771972322c0e5817920434084051502f8f021b1c7dd4fad9816332c1f18caf19163eb40b78c629e9b072c12f8f4d1f753eb62e6853f1816330c1e780c900da012485e8c7719ae08a40d081cf1f8d32be325909e98ff0ba46574c0b9816091411d821f095605ec0368c7f1ea601246608c9918e203241e881a10cf3072c33c4c7f98160904255902c9817079432e86590cb60f8c2e48c0b00f20e7c7d683a098170f8c2e48c0b18fe12ac0f2865d0cb2192c65a8cc105b6413c131850f18b23ec627e880e9f5b0bf47d680b8999b07ec7d84c7f83ca197432c865b18fe08ac666807907be0e7c1d080b90b920bf47d6d02707953336255817b00da012466080c907a2028c34e87810d8e0f8c2e6853f217a31c466281cf1ff531fe2558ccd18fe40b2666c64b213e3212605cc0b218233347d6824721d93eb632d8fad00f20f7c1cf865d07420bf481783ca9f5b12ac60582cb8596044c62c4c0b9f5a302c65c827f195d302e32582a51816322a7d6c64b199a43b412381e505b609fc2558fad00f20f7c05c85c904d63f72817c1e50cb2172405c902781a617ba7d6ccb504fe32aa666c64b054a302c8734c7f8c9601dc12081f500520f7c1d04c0b80ee09047df46afa126321a0f2d0ad0d5e02d405981e51ea642f486a42c9a1ca32d20f2c1e518161abc8498fe102da02d405980490c9631fc0c6818b196643bc6668f530592409c35687930d363eb40515027825a04bc06f82a5185533368778c7f031a07943258145205e33347a98fad9f6a4122666c145205e43bc05980b50d5e31fc0c68cb30316079460590931fc205b4053804901461a6c3c986ad0daa1c447d68f53199a037c09882a5214933366158c2d071e0e5a63fc6af2126333487780b3016a32cc132822d04fa31fa666d0ef0d5e429c0f28c0b21263f840b680490146333413e8189185331540898c28999b1a7c3b787450d361e4c38886d50d5a3f840b68ccd025e04b40088fe3054a32f47a9839719693f8e34f876f0e8a314464584e509fa))) (q (q (ReplayFast.packedGroup 6 0x9945fd838f073e3fb2256c0491e9900460038011025e049c25683cd01420054036864b193a151463981cb0cf624dc0ee8978895b12b464e439585be28721c7cfb9194d04be0038015025e049c1ca8bfb071e25fa256cc87047e12b21cac011000e150c1ca8c728a8704bc2a1822103ca049c325824705b60b74008806d0092072c7dd86cb0d861d1c3c886a10dc6028c12f817b0b9e32cc2e44543824e091c0978011095b079432582db05ba0124643807720ce3f140fa8c7303ee067c0e582231f99049e0088cb7024e0044357801118e604bc00a839f839625fa164c1f303ee096a097c011000e3272008c00703ca181400883cd07a60f3c1068faf18163eb42a14011800e005432c865b002217ac0978bfb04ca0b242eb897b071f072c63a42c9800e00440978bfb04ca31ac1648c7d047e4282164cf53193200542c0864312f104be00386590cb600442f580150592320c008812f212642cc0368049002a001c32c865b0bd60b2451d817901461a6c3c987110daa1ab434c87910d0e0494325838e825f0e7c0f2812f00220b2400386590cb617ac00a8fb500220b2400386590cb617ac00a8c8300224324036804901461a643c8868705920e7c63d81cb095a016c1b0837106ce335465f82fb06ae10e42268603186912b600284ac873f0b2400386590cb600442f58015073e424c8598a3b02f219e251dc5bb1902175c7a9902c8cf301b402480a30d3e1dbc3a29093002200541f08c8914750e7e1f08c79002a004400386590cb617ac1648f53219202dc058806d0092192c1cf85bb18de32d42eb81cb170a096c2c081f703e232021cfc0150022001c32c865b0bd602dc058864b073e07d40cf84ad190631ea256c06d009219e21cfc06d0092028c34d87930e221b5435686990f221a1c00386590cb600442f58015024a192c641838f9f5e323c84d838f208628f41f483908593001c32c865b002217ac00a8c97194e32f47a9807720ce326416484ad194232341cf44ad83ca13d422a844509590e7e0bc806d009208cc05186a10e8e1dc434f876f0e8a1a6c3c9871100220054273843909ca16f41f5839f07210b2600381db059132365c485b317190046008800707c63eb2008c00700220e561f18544802307941f18011025f05e40bb8c791fe630aa008cc9f07c6001c00a806d009200446378f530546072c1118cb51902028c0d0869b0cea1e4c2e685c50d5a1c4405780a90b9e096c0fb81fb17fa00fc04b8093074605141ca81dd025d004600386590cb617bc0368049193e0894051869b0f261c4436a86ad0d321e4434383e3000e005432585c5191a0a946638131147a004400783e90cea0e4480b4c8d993e0f8c2e4824120820dcc6464c9f800e005432583e30546327a821c0070cb2196c2f78cc6a08301b402480a30d3a1e0436386990f221a1c63481cb00b600140de502d996a16045c24fb5990616ea663c01500da01243258131147a000c007805b049e078265ec64b193f425451f4c838bae2e3233bd041045231aa164c0b72141001e0f28007212608dc16483cd193e42f47f58c830b760f5c33b4c839fd6320a33bcccb198219dc2784c9f879a0f4c1e783891f5d0b261648007197a327a659c3e51995327e1648cb7002a192c7da82c90d5e001a164c007059205e466342c9859230a400342c9993e001c0f282c9071232cc2538cb89967424c641c01503ca129c51dc64b191633647a982a51476330a164c06d0092327c00382371966028c8498015205a320c164502d993e0e240034c838d3e1dbc3a28007212600546414cd7874e211a64fc007193e30a613e8289185133160828c2c9977192c51f4c9f993e0f8463c4c9f800e424c1f18015193e0b2664085bb1ea60b2264fc00721260f8c859806d0092028c34f876f0e8a00543258c891f6a0f846454c89a126320e3258a3f09ca0a9427e8c5098f305e40bd8cb898ab13f48574127802a3f3a003c127000e192c11c81e5193d049e00381e5094e315432e86590a1e31e40934c5583ca08e432582db05d2315263cc01518cb13f45be42a184523eea003c007054232da601c149218d0e7e305860505ee15541af42a1800e00543258a3f054a43a2009c7930e21001e00381e50cba196400982a0872f01dc11a80b8825b01e41cf401387c2001e00a806d0092001c106812d197231bc0bd8f53196a319486485bb01461a6434d87910f261a1c388839705ee004c8238361180531960f2823b0b9217342e790010a7e32ec640837304523192106c3d1215504b60bc8007002a01b4024820d2192028c34f876f0e8a429c7a9806d02f2012405180150c9604b463c8fb50d3e1dbc3a2869b0f261c440bc801500da42d263cc36100da05e402482f70026300e1ac853f00b23f1a096c0150c9604b47da8f530d3e1dbc3a2869b0f261c440bc801500da410c2728abd09f241bc8168c8907220df41d28c82841b00540f2864b047617242e68f530b9e14fc800820d18063ed46344c0382f2005403681e50092192c11780a30d361e4c3888c6506e633146468391074e0a94601880d01a602e2632c04901461a643c8871f0d1e073c66b90b918c91a3e02480a30d321e44343805b000a3f1a106c17900da01241068c7718f20dcc634868f0456028a800c64b00ee07c45e0c26901711a3e34c87910e3e) (ReplayFast.packedGroup 6 0xb2c32e865905e60a8c068803503c212a61f2806189e213d4289848b00c10786026817900da129c15281a1095a1a6c3c986d503c207dc25444ad895a327462e8ccb0196412a256c3cf0146033c0668c52895300d406880730cba196c8048097200e0dfc1e044a78cb219742878c7d18a2322c64382df095613f453642a38cb20054179865d0c0a196c1e3816705460f94163c4f109ea150c28942a38cb6087432e86590c96143c15182a5058e12ac4628a2b147228744d3807f032e2fc2151c6590cba143c63e8bf718a2322c64383a705be13f452b4143859605e4036800717a22f7c5e98bd5009a033c1e780a30d3e1dbc3788179000e2f3c16f90cc802b0054003820d1795005600a814305450e7e65b8cb50cba196c5fe83c702ce0e9c0a488f48547001c5ec825d814e3eaa106c0391ead050e3028295041a001c5ee8015016602b4325818b04ba0a940a18c84841b1814106829484cb300c5e2420da0de00540c5820d04ca0a9415180a71f91099632c865d0a1e321c62890e718ca322a106c18b0cba196c1e38167041a0a9413282c78c9630046318ccb02920e9c46042a38cb2197428780070c9613bc5f18bdf179e13f451c4265895632ea106c6590cba143c6438c5117ee439c64584fd1fb5050e0fa80d50285005683780148287006c02f4053a016021200ac05302860054620414382f205dc63c900d1855014e302829500a6050c0f2900d041a32d487685bb0b0232e462b865d0cb2143c65b84fd16ed083680681e5054a0834667825da14a4362106d00d058e3f3a0f2c25d1811050e11d80070cba196432d81431812310c5e58c45186e03541f180b9201a01cc343850f18920f1c1c584fd1091050e11d8053000e0f8c806814317c6035405c8017000e017c5f141438cb21974806850f0476001c325814309de43b425580d5054a330462c8fb10171050e32c865d201a143c11d800719760a945ec8cb718ae035427e8863017104be2558fce813f001c5e780cd17bd014e642809f191e0f5c634804d000e2f4c06a8c3b00a63f84628812f014602fc7e48bf6825f403464783d7191612ac7f140678076019a04fc00717a6035411d83e30b9a02e400b801f00c20d3c085409d806a4062029c053045608a463740538cf63202003c05318523d4c02981e50c96027403a8143004a3fdc04e8fa300a6027c132820d000e3fe481985812069027e029812f013e0f947d6409f9f46083404f811302fe318a04fcc2102ea30c204ec12f041a027404f8053000e0794024864b187230f40e582a300ee3f1411f81f503ee0b6c0cf8f968547001c106809d013e014c0f2864b0d8630ec12382db05ba12b42e783e30b9108367a986ad00a6083413e8007187d08360298605041a0a8c7d184a90593421c1748292854703140038c36841b014c0f286050c96083410f82db054601d47d181430526009417481f50cee40c2151c64b00a6079410f82db000e30e4111904d18790836356812f000e30f46218c39041a0f3c622420d8396001c621807100a6012405190230d3a40bc61d412f80a6001c0f286050c9608e416d82e920a20a4a029c00700a6190a093c3e50a89014e7a98053024e424c361864b00ea07940a180e31f4604bc029812721261b0c325807503ca050c0718fa3000e3fe484982a3009e129c2c0901c824f014c8648127041a001c0f28c4d0d8630f46218c3900e20f5c164801582fa00548068c1e8593072c0638077000e3fe4024864b01461a743c086c7038206f42d9819f05910a8e33c8c3480a7049c1f1854507c6049c1518fa30e22049c1f182a300ea3e8c0f2864b0286038c35783e3024e196432d80530bde1712029c3e303ca1a8427a8439024e0a8c03a8fa30952192c0a180e30efa090406c82cb009214fc49b81cb00a63fec03781a10d9619d43a386a9198a0f3c1cf4937824e309c0878c128d43049c1f182a300ea3e8c0f2864b0286038c357812707c60a8c03a8fa303ca12a4325814301c61df412082cb00a624dc350812e926f413c2e246a1834201bc33a83d50d411df632c865b20550a8e165800703ca310c61c82a309ea11542228c1f022e311a151c007054630ec0388c3d0396031c024801518923ff4810471182fa05cc61046af9846043c606454388920a521cfc39f185d08367d190de824f3d4c10686af03ca1c4409382350c9601d40f2814301c63e8c2a1812f0c9601d40f2814301c63e8c0038ff90b02014a2a1c64b00ea07940a180e31f46150a388d06f0d85049e32e864b024d1b0e00390d28d5f083405b80b103ca192c3578fa30286009407181f51ea6001c7fc80530a86160409746af800e3fe48758c4c825f04bc61646ad83ca301a350cc31021e306a33cc5811849150e61a84a7821e3072106c6790476001c0f2865d0c960f8c2a183e303ca0e2435084a704191a8611d83e30b92173429f90ad000e07940248605094e400400a82951f4630e4625822f039e4092343c65d0cb601d4039807917da0f1c66b8c4280a7014c612467b845e31a233cc0070c87414c620864b00ea07940a180e3021e30522a1cc45024f01d47e9814301c6049c05c439f821e3062097c10f182d049e069816a80a7043c607401582fa06046188fa3189100463be87010dfe0b9a003c015000e014c4bf4007802a001c09781270022)) (q (ReplayFast.packedGroup 6 0x1af638086bc8e3b1d4c3a8471b8ea61cfa388c7530e611c3e3a9871c8e1b1d4c38746bb8ea61aea385c77b0ed11c163bd871a8deb1dec38646f38ef61d6a378c7a30ec51bbe37a87728ddb1bd439346df8dea1c2a36ac7470ee11b2e3a387608d8f1dbc3a242c18f260b02361c7930e09195e3d086568d831e7c32b46bf8f2e195a357c7950cad1ab63ce86568d531e6c32b42c18dda0b02150c04d05411a86323908a8d3f135c7ba469d8c463e3234dc0771ecd026e039809a812f01cc04b439d80f20e720fac07703e907b603b81ec83df01dc0f741f180ee07c20f9c07703e502560398094812701cc049409980e60262158c64b05610ab632582ac8d3301d4782413d80ea04f209dc0750275050603a8140813f0e1c04f4687800e406a33dc3031e8119e601c8f288cef001c5f34675800e2f8a321c00717c1180e0038bdc8ba3001c5ed45bb800e2f522a2c00717a5150e0038bd089df001c5e744e5800e2f22256c007178d12a60038bc4894f001c5e544a5800e2f921cfc2791d250e3e3bd86de871319b42f742cb8ce23c32164c48f04b3188c31c41e383c605240a38d6483c7362c0a68dce83c319c478741998b5a0f02093c2cd0e8e1bca051c22f02f20a947dd82cd0d8e1e04377409f802a181404f8fa30591027e051809f01aa3fa413d40a383ca027e837820d024e0054325823905d20b6c0c680a704fe1dfc0cc8071000e2f445f18bd307aa08a40d0826d03ee078c36a87930d36027c0514127a0de192c00a823905d20b6c13f877f015a08340038bd117a608a42c0812717cd06767dd81dd04b1005600a8ff1002a0b2c1c481e10cba017c80c80a703390e2607190591f3d0b2e7d182c7800e40e2132c027068107960038bd683c300dc03a865d0c96417a0cec16b1fa50666025804d1845049e038804d000e192c11d8bdf013e0f3c051869d0f021b1c09381c3033e06840fa8bd2824f08ec29f83e30b9900560938015212601840f24127824e32d400a9093190201842dd858118ae001c5ec809d073d049e32c819905e60054849864b024e326462c8c8505be30ca097c1a30371049e00a81990cb20bcc0939093033a099415281e1025e017c32e8659014e02ac27a84f10a26122c03242658cb2196c2f5867718f904be253812f054a328463182df0949078632e865b0c9600dc01a9005007640a41e488c511920e2c4604127a126001c5ea81e1024e15120ccc199000e08345ec4199833200540ce820d2126001c5f38ccf17a5067603080148333001c1068bdc80c30f8c1c4401580c2310c00a8c41059630f432c82f3186e310461c8c0903320e34878419980e206740cc8c44833b032c0b9804d01461a643c886e3216e073462541998bb2312a030c061002a32d40368c5702de06648248265192e315c63785bb0cb20bcc32d864b0bd632dc2eb82c700ee3efc05980b703390b1e065804d0446028c34d87930daa32040d0858103c62a244cc4265996a32e42558cb90b76315c64b865d0cb2196c2f58cb70a1e13f42eb8b78833309940cc42a38072018a132c3e50cb2196c0ce80b32055067632e86050cb20b1a0cccc57197212ac32c865d18aa32da0a1cb890b662e0a030c143002a0b2c302865905e601840cc8c711932316402682df01960674661818b0529066603081990316437a0ccc659002a0bcc0a182a304ca31ac629838f194201340cc44a58c96287451084ab0b023362030c659002a0bcc0a182cb000e19742528bdd18e2326462c804d05be032c2a1819d1986018462c865d17fe059c2e8419d98b205e4036864b1fd6028c5378a270d3204a43c886bf033a13f466044a58cb2005417981430c8612b413284a9094a001c04e8bce894b0b2c16f84a518f6196432d85eb0cea31ca252c65d0cb21294030817900da032c02683d705be001c27284f50872180c8068bc889cb01dc003864b016e07c40fb8fe6894b001c32e865917ce018601a80d100c201dc32584a48953136c165865d02ce32bc05b84f109ea13dc21c84a918ce436c5f880c10c06403461044a982f201b416f80cb09ca2fcc0a487ad095113960bc806d009a12a40a48c0507ae180c80a8bea84cb196400a82f30286099404e8007179e13bc87842658cb20bcc32e8167195e02a413282df10521392132c65d02ce099463190c71fd240a2272c2df09ca0f5c0cc85d11801139666c8c050956052446a4265800e2f3c1328be2895b196417982cb18d6314c1c7804d033232842568bf9017e32bc05b84f50872180c8068c2683330b2c0bc806d095629bc0cd819909ca028c82e87448cef323c6288c8705be19d62eb8a908c87196432e82a30c0a0f8416345d1829223822a2c0070c962f9c5e98bcf0b020a942e84143828601dc12090ce8287050c05a80b30b9200548274143802a050c2a1cc85054a326432c82f318b20b7c3258a26895b001c04e8bd48953067446e88d50d820e3483e43958d3e028a151c659002a0bcc0f0809d0cba196c325821d02ce0a8c1528395095212ac6318ccd180112a63258a1d134e0b7c0fd8bf0872b192c6298bf91942052425588c4854731f45fb8c511916052416f84ab11a90786003864b17a62f545e784ef054a0e520a1c1e118d20a9400a8c6b0286197432c864b05e60a8c62780d1006a0b7c50e84ab095231da0f0c0150286) (q (ReplayFast.packedGroup 6 0x405628f853ca01b0ed4387875ca01716cc28e8582a01316b4048821ca00f0c74197802a84cb006413250058b3e0aec1268208a003188c7f64ffd8e4e1dda3ebc5790abe1f5a7fdc6211fd93fe626580f11e813cee07784169af7164c79d4d779ff235ec1d28d769ff30e9c1d48e1e9fef08a43804ff38c4218ea7f8c07900e616a41e34fed8cd618ea7f5cc770a053f9e61b8f4c99b3123466c4fcf89a23f3a7f1c71108293f862d186649fbb0e2c77e4fdb8b2a1eea7e9c4d9078d3d9e2d08f669f9f16947cb4fcd8b261fe27e4c4cd0982211a7e3c5731e313efe248842e9e0b01cc03b82671e093eee2c085dc9f7301cc03a8a3a9edb01cc03a8f6c9f6b133c2428c1c8dab0f5c2de86d520a93ec601081f71f5f005c0dc4fad97c21aa27cbc07900e60f1a7c6c5190a6137360ee8dc780ee371c7c68149029a37327c6cdc700e601dc6ad81471b0d3dd62bc86309817130c30984730d821aa43888c0a9ecf16544264f5d8a3215bc2984f4f871612ba7a6c4751e8b0ffc20b4f4187fa118c20b4f3b8a320774794c38b0b113c162d3821c9b8f01cc03b80751afe38bc0a98dc69df71c2c2c24eeb843a3a4e05780a504e939a62b9856b0fbd373e6e785970b22221a6e7c8770b1e21e26cec685082d3366311863c99af02bc052827099ab1a0c3564c0d981a1aa2667cc3708293336309862f0f0a332e3ab86bf0bf614c2663c14d1b19331611e81a90391330e11b87789983010404b496592ca25441888944835b06b43084cbf8c2206b41594cbd9dfa119c26e8cbb8e721d2c2814cb983a23a1265bccb71dd613f47334cb789f213fc7344cb5846a07ba659c02718e23c040804caf8ae215ac5654ca18b2e317264fc55f0aca15645624c9d8c4e14942aa4c998ad614dc64bcf170c61323e15d82e2991b0d1c015473789a6121420287369917146429a4c89808e1e8a643c3a7074a358a641c2bb04a23c8a640c5dd18fb1a0c3c54c7b83f60204834908098f308e41364c778e3a1b0263ac1fb03424202639c047005531c62928c6f8c521842635c0b70156072400d806284bf175c12f4c6987c20d72620c3db1881319e1618c6583b60ab210cc21904ef034c04b426f84ee02a41374c63859e0ab250dc4d9012205aa461c8c3057a286a62ec5170a6131661fe845d082d315e335866498ab133c3324c53899e2f72628c4cf085d313e333863a8277038c09d4c4d864a10da625c6050cc9311e2178c458c1e14f2620c30306b130fe3938766987b199c33243438b4617ba19cc339003a0d0a61cc6ad0d06177a1dec041077a0bf419d4c378e221b0261ac6690cc930ce25d850297db16445f64c318e561d5c29785ff082930be2ca86af0de2161a616c62b052130ae1958c29880a10ca613c32b086d3096338850a984719b42894c218d5a1c2c2c44c1f8c1e14f402382ff067530762028430983719b43324c198ce20bc260bc6bb0d8130563a5850098270cac7b14c0f8e221e343194c0d8e5a105a361c3170d861c82605c787082e17e43194c078336141a602c3eb0b320ee2601c30d0a5d3006291852100552f061308bc097b712f45ed4bfd84a208125fcd0610c5d2fce382873c97e306940f74be780e201ac5f34bed80e201bc5ef4beb8f0e1d9a5f3c3eb07712f9615e819702b52f8e350873b17c31e1c3194bdf8a3216225eec6710cc92f6e1ff84b497b301c41eb870097af0bec1be835697ab04b41d082fd1e592f4e06480bd018e36725e8c02f018e07441b6805a979f134c0b54bcb806a02525e4c5ad0791144605580a90b91143628886610a192f1e01380e506be2f162a3854d0c2114a62948610978701cc0b44b8589ae19925bcc09d02c52dde18383050c212a2626883c0947b1dbc19d4a3b89ae059a51cc3ff095d28ae138866f05e128761e887008bc7062405c4273847609cc2d285e30cc9269e25d86a892f708ec1364979845a400a49bc5a50cc9231615982da9183169478f479f831a1e7a414c487080a3e423d6c04706751e8e3b7833e8f43132432b479f848e3cea3cec3ad01051e6e26a84308f3302a405382da8437086c332479780520cf23cacf4303711e4e11185410baa3d3c0df479185f60d7a3c4c68900b51e063b186d68eff1bfc32b477d8b2e1afa3bdc24705b51dce7a285348ee3195c37f82e28edf0c0417f86108ed305ec38047618ec2042a3b1d01f05411d86315828e833b01340ce405380d6014a3adc04d1f8d070602681c081470134051475980de42323a9c0c917851d461e890b88e8f089485b47458c963d7239fc0a91fb9016e024805a8b1719142c545878c8a161a2c4c6450b11161632285848b0719142c144b78c8e12da259c647096512be32384ae8a67185429945358c2a14d2095c06d025506f602681bc810b01ac042413180da04c2040c06b01010e4e0388392838701340e141bf809a06fa082c04b02090e460388390810701ac04144198c2e106220ec6170839106e30b841a882f185c20b41e780de079a318c6130c6112d632384b48963191c25842a98c920aa2153c649054d18d63098634882b185c20a473585763bea29bc6150a6d14be30a852e8a63185429847318f121cd2393c7890eb11afe3cc86be8e2f1e6438b46db8f321b6a35bc7990d6d1c063c8903e8dff1c0437f46e18e021b82369c7010da5) (ReplayFast.packedGroup 6 0x13442854bdf83b62f7a8b7d16f0eb90a6e63182cf0c4a0a6c8c2518f89921ab28c6c26d0bd140de28b861b206d425e84b85eea13b42742f7518b833631da8c4c6290525461e37f9074999f185c66751858d360a3a8c1c2c3055946060c89074a2ff16c42f2517d807e026a8bdc5930c2e45e68bc86a8a0830c2482049d58b2227528b4c0b7015645a28bcc727198d45de16782ae960f2c1c2cf859d13ad2c1e50185a1160d27562ca859313a945a61369168a2eb00fc04a5173832e1dc28b8c5930b222c2a8b7c711083945b630e8a6aa2d70b0c170516987be17aa61bcc370839459e09e82b2a2cb164435f516385b20ab28b0c2ad030a04f26ddc6450a3216447b44db7848e17aa6cfcdb71b3e17646dd515f88da2b428aec7850e723bf28adc0ab074145662be85651311455e0c988d8a21b18748865155804a009c0fa80b70741451e05980b5228d454e0c282da982b1ce460a51398b2e44e28a8c12502cd453e205802a97bf16445ef514d824a2f6a883c30b074117ce388875c8be3441c2f885f30b1240d425a51078d5e30847b79106a2973c745ed514986160bf429e514783ea00a41d04beb8c362fac8055145864e40528a1c30d0a794506148913f8306039c09e513d8e3a141a89dc56b0bb944e62b591378d7e44d63c28634a087410c1d045db8eca1dd42ed4aa388ce11f45515133881a1842898c3ff17b61ca63948414a25f30c43c247499ede1d22896c66d0a1d44ae7b78bda9ecb3d9431a51298f1a3c0a893c04707950ca619483caa197099c8654335866a0f2a610c645184144960cb8c76a247165c32b5121987e14c288fc58f17514476238847315a1446e3c2862ea23309042f451178d720562888c615222144562b69020a227065c0ac41a9835208f40fa445d88e211cc22e8ab2a22319142c885191841443e5dc8597174944362338faca073134c81c4003844a000a824c64b209140c61ef83a09c97156481846939c961a4a12fc0cf04bd2f1e1f18bc68f2707343c94cc78b22331a7c2c2b91f093d3625e8f4c826305ec09850218b224082657c559195d1e76061879c97cf16645f3510b8b4a17ba3acc22b0eb11d4606687508e8f032c3a34fbf899e3efa1c8c3cf0721431e0c390c6817f00c405f506989b241a282ec66f20b9322e2c88c8a98f7039c63d500b8b1e402a650c557194131662618c588e7f034c39f4f2b8cd23caa7f7c06d00e23fba884c64b0282009c7e880b50742061400a4fdf9fbe3c6a864c187219133663348cd89f9b16847e651058c922072109c3bf0426441404b801b003a07bc05b839ca20f17fc25a5105815202ac0f780290739440e1f0844517ad440615582f2a1ff1a1478350fd8922142a87dc7870c6143e6243842ea1ef402c3b287750bb943d62ae859f18b91b3e3ab86cea1e7165c2974beb97d618ca878c5df18fa18d2469c18d09e117b60d085ec9187230c15a82b911a528de48482b9146d23c625e88f09c6b3b1c76885811d2d331e18a8c8a96132c2466385990b2e2c1a663cb09174616745894b098b1e164c2c88b0891e3132c26488f0828f051c6638e34a1df133c218461f8c3e18745db50dd8ada4372876c62b0c520d6a875c56d0ac215dc5cf50e9959e16cc56950e7a1ce157c2bc8948a1cf25342b18acca1cb035413a50e38566082c3a250e19a2a340c0868cf2a1bf43745638579128d43762bd8577131d436e18a8313128543662ab856d0ad62b3264fcac7193e2b0a86bc4511f3543562cb85371ffa17725e5c0d11795434e0d281b89f0b13047c250cf8c221dbc866c5270055432e33785ea87230be41d283908d3706a434d50c981d63e72863c3dd09e1425613685a704e9171e269866d212917162e280b70b8d430e11b81c8a183010404950bf88c611a42378b3ea1770a8c03280ab217300741ab50b78b3a14ba818c61b0a2e40c431843b7898a0eda85ac4d5086942ce25e83ff0829361617485ee8d031a0431a4c7798ee141a0a3c153028e3612857c5a91e3d42b63048294a157094415d82e6817f054c05f8082a15314f43078434a14f128c25084d5080a10d2852c2230452347a33fc78b0c690fd633f83f4a1431874319509b83421d6a807c229201d42562d38664a12712943324d43813e180a672cd4307523392846c4bd1e89422e3c2872b083941f628c85910a6141be28b852ea0d316b404883caa0cf135c86b50618b4614f282fc59f0a6d417613382f49fdb18947f650538c463fb614e8feca0a30ff420a504f84a60b9a826c1131cb1396e69a811519f904160e186a70209343e0898e5a9a1b34340e68d0e9c97073c0e88e4aa097378467681cf1ba940fe111875a9c9f0abc0fa4c7b8306113408547898f121c8a389c035207d1c1e38387128db33d241ac46b387c60d62349ce570396393a040c0ab01521732001c2a503f602040958003001e31ea040c6b30d621b643498759000a0202824c0931e3e025a098c4ab026131ee1108c7aa08f05dc06f8104a087102c820c30b0c2117b611481c28bd317a432f85eca07f0344031503982ce2f3c0718f9ca06b1c2c39e503382160a52818c7850eae14ba817c6b502b540b63258664a0571014814c62b0c2140662ce9018a04b00dc0325023892a3e42810c313203b1464297501b89a6143a80cc3110ae214ba80bc3131861))))) (q (q (q (ReplayFast.packedGroup 6 0x492e901864b155a2734550894f08e648cc56b92478cde168c332874502be4192919c3eb246315e48c5c24f21e1117e9058b9b15b22d5422f84bb246e0cd458e5143870e0f02557c125055d27de19a920b155e2d0455789670c822e6c5008a7b057627da61cc1250e892abe9058add0c8247ac557923115d22d544f58aad14ca0f9c3098c38955f185c9058add23d62abc4e88afb14de2af44fc83e718730aec8c54aafa41619040db87451872168c0928add244647ac9018aaf08e2494c52d89dd057648948a191e69873275c30b8745024a2b748f5923315f62e3c5378abd13f22e341f38577187148ce4eb8617155e494c52d8b1d163627742bb83ef1873094415d8c38955f185c92a9233154129d614c827a8c83190419ac4d9066a16a47cb924706422abc15981371e41190653a8641160948a67b784b08c83482c53a8ae914ea2bec8f5864114ea482c56e8aa108e2185c914920313ba296c57782bb09ba2ade0cd8fea94eb19049058745024a493c5a083a312ce482c56e91eb14ea2adc4fa8a6d061e11e415d924a94eb0e8c4b383ff15820c3c23c9131199e0e2c53a82bb13f5493e1d1920b24521d140928add249e495c55683e724b148a60db8745026e488c9148f20a4b311fc90e8b2aa4af493c90583a30c821d140928add23d6494c92b85930b42272292bd1eb0c82482c1d18add0e8a049492792530c2e48cc92aca5505762732914c40b245148ce91986af1ede2cb2929c3ff0c2e0e8c1878471082a44c4388920307161b04928ca8d0576284a927d20b166e493c55e52298c96188c9148610a49f0e8c4e8920b0c822b7418784712496493653782bb13f1492e91191eb0c96333c1fd83fd036e4894308862316bd1906905866b053a18ec3208623093548ce9198ad2a4930f9c8c55247866a16a4912853ca48b1a845778b2d16554676187919ca4872ba459b8b4916a60e2c805524184a2177291fcb05165a2df2754c5c51d5148f632f82f4a477191435f5239824a05927d6c5f91f5932d60d28cb495e3066c1734add95e22b7291bc3ff071611c418783e7082a0ed4382872ea46b0944173523388e20c3c8f35231a46216842c989e4a4632b942ca89cea45f2f6c58e838b17792cb61ff8f0895bf006c014833a95bb2b7c26284bb15b92b7e56f84bf16592a9628f8c6e952b2a542628aa4a3d719148f549f795e22b045be922f08ee479a4e8c9f70b2616544e8496792ce164c2ca89d292cf2bfc2d089fa928b259c2b28567128948be582830f15812a9e15d86a892cf2a9c2be8966866b13642d4808d066948b65a0847d155948ae2408b40a45301d4912c5230a4248425bdc4c3097a2dea551c24d05c1119613e91d088bf2ef42ca8a1888bb117c22e8aa308c944c625e9130955f0694908445fa44a2abc22f522789762cd2912cb21167e11ac5524aaf88c211dc557522380ea00848e6445f957e117c5b1504d9c2e413469a4465965211945555221a2ee0b3c09a810b0519482e90b83370646135c07e81b12415487e1f389d8a43b1a8426e8c14a43714742d98584a433184c7d644b3897614043a484b2a42f135c07e843517864856203921388123c82158c07500ee0ac2908c02b241f04dc8e6520d88de120c557520b9786059409b802a978701d45e1503f839640fa904c0b7015609c2903c6470c8a2e1a902c6af1ede3c22901d2030b2616544ee52039426168458b51e1a3c216542c78a1693b3137460a8efc93af275c2c985950b1e27628c5c47f2315478e8f185950b1e285257acaf50b2616544ed4af59422168458a49f793ee168457a52018b4630f28ffc5230a3e1b628fec405091210ba8fdc55523f30f8c1ab51f7831a0aba8fac5a9228947ce2d491a0a3e3049425a51ef8c4a40ce15682af0d3604d409b90328dbb1b7437c82e105860ab40b581db00f608128f6c2510dba082403d816aa3d7191c5c451e9974e0c5458b51e78c8e46728f2c6bf0dee0b9a8f1cbb90b3628428f0cbbb0b36284a598c4c309762cc28c2c64b219d283e63182cf2309275e4eb8b130b42283a8efc4c7098a23d25d1c2fd0735275e2cc859b13ad280e5d1859b0b2e280a5d1cba30b3e283a8eec03d0125476e509859f174d47662d3902ca227131c88951d78c9640aa8eac2370bcd2c0e8ea84bf09762c0a8eacb7b098a2be28e9c6290a4e18428e8c69b05590cce26a8332a39f0aec8c54333811a0ccc1e551cd85660abc8e5c23f03dd47268e484bb098a2bea8e4cb05097e2df246bc57108fa3c5c298489d8976227246ac8d50976235a5fcc61317f1471e18684349e2f3c5c31751c58b4640528e1c61b1729470630d8b10a37f189c30851958b2246528dec3df0bd146ee2b98940a373133444f51b7a36e2c142668918a36f131426388f8a36b2e442628b0ca367011c0218434a3632cdc25f8ae891df12fc47750cb8b4e432a47dc8fb0976130447e48fb965a131c47d51af8bca42542f44c978b22325c80e51ad8b3e1afa8d4c4bd235146ae80e8fe39fc61d72485c4cb12153e2626c8f88a3530c54898515da2ba18ba579c4bd09922bca8d3d169025946962ce91a3862a333a485c4bd0986242a8d0c64b1e3d467e25e84c915f546761ff8ccea3370c54618519985761b028cbcfc712ed2bc625e84c909862bc28cac5951371464e1ef85e4a323) (ReplayFast.packedGroup 6 0x18548f58b8d233312ec78151218586320a2c2c48f0c7d07e628c85dd03f244842c2518b870e094415d86150cae1b84104807b0d5a1bcc645830d07853d3615d8af0940713640af864b187a1d040088a031e9a12ec8f5918b142614648cc87570a6215bc49a51998d3e27ac23a819b0e96141c1f789cd091e0a6472c518b897618548a2c2bb0d7e1bdc8c54f4d8c2a47ac709c9f903360aec34f8b3709861afc37b9234940729bc546815f0c96136461e874100221a7c5328a03097618546dd856f1281280e14c8a02940b043c7094a0384f603bc7a6872f0de644546509255150e123c79847419406163c2ca8591140900463a281250c96136461e815f00222a0c5d58a0916d22dfc15d86a10e821bfc8c54f1d861a14d2008c745024a47ac0088c9b93e627e44e1846909761a8426e819b1975004630a864b09b230f48a28f1d230e130c25d8b37171a326c0cd8251157a15b400851878d7e1abc37b8f6f230e462e0cd9234a30f2e343508b729e3b29bc53584bb1e3a1a828a2c655057629bc5358a910d4211a439d921d0e5a0fbc92a8c9b0532299413d80ef1e8100461f78010987b169461e45858a321612713ca8314122dfc7138990a26344a47c64cbf8c9632fc8e651298dc21d7a008c0110bbd1b3e36781d8a23b1c9c7c64ffd9ffa177a77dc31323cd389e25d89f69be31ab428c8efa993b1c9c8f64c9b89b2125407e8c4c98cb0f7c82083a0982b0e2c1da4beb85763faa5efc38b062a42cc898872f024a1c2c5ef82b297c71dbc19e49d593aa2c1a0d6c64b239a0acc01281ac96633dbc3aa4b0196ee0d7a0d6c029081e06b255bc6151b7527f64fe8df0955f17cc29b49fd9c4e043473344f3815613ca4e8c6450b2a46624b3c617098644da3bbc61d17c5117e1618c6504010dee2058f20866b15e412990f085d727f459e42c18c2e27da12ac2531361092e37b907482bf0dec22f82c10b520dec8a2824b02be482c5cb91e114022d045cc8b95130e157c30d85b3049e11ec12a42c186f6117c905824b02be2e5c5a08b99130e15e423d86350f0a1ce461c923e84970cd4125425597c21ddc2ee424b82be0dec125845f13ae284c58b8bbb04aa2672125c37b08be057c4eb824b171a27e457d825512fd092e4eb920b15ba057c1bd91eb04962ba44f58b5312da095624092328497275c0db9223241611cc4b382dd05d6092c4ee895f049e15e431a87850f161ce436886830bba16c42d98745162206c409281d3242249140dd8c9c849711cc1ff838b07d62fac25789d909be138488e83eb08e6184c0a2829f13a215e491990f10c6a200c400824b04aa1e1484c82c10d7d2746911864b12ea27444cb42eb87fe2c6c557873b05d52abe239872d2495259e4eb861312ce3ab4239838b07d6276488e847317d6184c55791cf13e60d3c5064aafa446192c5438a6b13a3189c792861092cf275c58d8a1715220aec3578f6f05d730e4596415f82be2e5c1bd912902be2ef45c4837b08be275c1bd920b166247ac5a78a13162e2eec30b83eb08ea473c546866b05922dbc3a281252439057e0af8b7d06f644a40af8b8f06f6482c56e845f13a247ac59b89f915f62e3430b83eb08ea473c14d8a6e82bf0dec894815f1736482c5a0837b12ce482c56e91eb130e2804582845f1732093c175829b14f50bae30b82bb05d527f630b8b0114ee260c4fe82bb049a0bae3578f231ede0b0c5578b2c82bf0dec9058ab702be47cc3358b5523e619ac33791e30b52451450c89a3176e2efc127851d0ac616cc2ee87750e561d947a6858501de076c13d82eb0559057e905815f16aa057c1bd8b1d08ea326c60a845f177d30561c584bb07d6276460a8b7499371cf464d4c158e16402c1a78bb6895f12ec60a84ae82bf2adc1bd920b0cd60b2433584bb0c960a7431d827b1e6618843a280ef08b604940af9201248a1cec39e872d0e163d149214ab786f62adc894c3270b521d1429e8075026e14847904ab7897647ac9059203156e2a4c50c8b550576185c3578f6f193730e49174ab7a40612ec1bd91eb24162adc5748a6513d60aec22f8b5304de25b40cd83eb04a241d437b8c9b0d7d2ade1bd845f23d612ec90186171d5a0dec325826f1e06447455b4ead94b6257c4fb89dc956f47ac9018ab709ba185c25d838b07d611d4756511d836e488c9124eada23a24d44a0897504a23ab288ed203223a270c4f982531d5944768f5824f1d5a473c5354ead8c46123c3088ead08160e6a55bc6170976447452d89dd057611d455b511d87fe12ec1c583eb095e1ce43a584750a013c0e54889a1142e27de15d819b230e195a320c2990c7d117e91181b7244a1d1422f906088fb0f74096445f826e423a1bdc37b1712117c1bd864124162e5c5a78ad3133a0cd488e8b17061e42cc388912888bf0dec3208bbc86f727dc905845f24a62af44fc8b7d12fe11f42ca857d06f647cc337918b17190dee4bf8abd1e061e3438e878b0dea1e14395857d166e130c23e8afb061e0f9c20e837b0232141a92bc24f0bb9494e22f8641171d117e19a845ea49f102c308524b882e491e077906488bf19044fb845f2416491c5828ac116820e2c1878477226204948bb5247a406482c56e864113ee117c325924b248e11f4927923712da27ac9198b52a49f11f44af89dd163615f48c5c3ef2315)) (q (ReplayFast.packedGroup 6 0x191c30a89eb14ca2cac4e8840317031c6c55cd18b09692786325801109a630f43a089e1232e18848cc8b89166e3cec5ae8b8115720ff48a151998cd2125c28951978022461e0d6813522f719a414e82f105ea0b44138901b22f302ac27a4f3b96be0ff44bf856f1f1a1d7414e827b0e223cea4f0c64b0022134c61e874123de0b0c8f58a6f13f227845c6516fa2de12f425f8ae6a2df2cd42648af8a29b0c4c54f51438626156c8d54b4d969a2a2c58a82bb2345389e1ff8403165107e62ab85b303f111ae26b843082bf40d4784401182be11ac5c8815f08d62e9c4f6801108d6057c3228a090b2a184c713510d8c264432008c46b0022057c5d6513198ce0b82866c66f04c60bd27a0c645097e481264dc6270c22307629290cc94af169419283c08eef474c015446b8eee2e5c52b8c9b1e82135c28c859108b61ddc07e8c1d086210dc3a283fb061a049429a87551ede44c47848b0516ca0c942358ac0a26314642c88b570c3a465a7a0ca5719361ddc23d8b4094af1ddc5cb8a571e8214642c88c9b09ae1ddc07e8c1d090e19fc2b88ac09e833d043238c9b0eee4474500913113da29ea898c5910c2a0aec35f87850c6a44862b989869f8f0c7c21a4f7d8ad619fa7a0c77716f9295e64d877716ca187452b89869d5b011c19e80290371326e3bb80111735295e2c88b3c92cf14642c88fc68cff19fc298477792ce03f413d82970eed27962b989748eef03f43a2812514ae3d043bb84bb0c8e135c30a815f0c96279464d84051d59326e7be8c9a8eef119c3bb4f7d92ea27dc5354f4194ae03f426b815f12fe27944fc8a6f249a2e2412685731ef93c0e2438c1c94af03f413d82970022295c25d8b8e9d5b10d43158a5d808e1e5252bc011240e3ccc30a8a93134627dc50c49e58b22476a4b3c9ed14ae057c4f28a0323d6184c52e896714262a348ed89f71339259e23991eb0c26164435789671ede15ac2b98a7712fe479c18687451d5a3c0c09284d90b4a450c5ed4a5da4a2279432984731e820aec52e857312693d063298473237629724f2ca650c2627948f58a0313d627dc4b64a5782be00445d6801114ae2e6a709c6db0ded295e70989ed93da295a663c31522de331a709ce13002228640088f330c2a3d027aec40b18e13d062619207152627dc4d14f338b3e16445084a5798c60b3c14b869b14ae18ac9104e1380222d526ddc59f13e930e683583f097d7185479149f58ad644c439a467f8de619fa0fcc59f0c2a36ec0fc89f50ee9297652e8634967b15cc5334a778c2a19148bc49e58b3e16444f24a678c5e29763c289f58eae3e324e9c5a523411b1e39987828be7185439d871b0e4e1b0415d8a11142a3d74499448f892a2af222fc5f3198d0bae14e827a802300440af8b9105d600445cb42eb88be274c008869f20a627d456e859116fa2d0436382eb091e2a64189847923cd123e322917a85d7191424782ea8d8f185432285910d5a1bcc6638dbb0ade2552271c3950d8e138a52bd1d1051d117e4e9801120a627d422f8a0092770a64798445f8d3e192c26c8c3d0b22191430a8b7d127629dc59e84bd0d5a0e3c4c1824d08be384a49dcb7d0d3e136488e86150c8a1644356838f0d5e3dbc6dd856f1276462c39a81db056645345a049f594020aec53d49d393ea274c008829d04f603f4799845b16fa2c145ef8b4093eb192c26c8c3d13a6004414e827b01de03f488e8b6517322d047a0872f0de632847fd8b9493db009490749e18c2a320a4e9c6150022299c4f084b909ae295c4e989d10e3630e452e49e194ce00444f08beb01fa049453d8a0116fa472415d85910c8a18544e886ad0e361bcc645830d086a0fec7848b0493c3057c89049d393ea274c4f689e094bb48fc5a04a5794ae2972533c9d90022299c50051218c4a47bc14c82d9035a09ec09b80432241299e00884d90c9630f453d8a67055a076c88e82bb0b22191430a86ad071e1cd45cc4a678c9630f41618a67223b2df425e8b4094cf164432286151c2527b64f6846317bd295e533846314ad3df688e86dc9c270aec7918c83049a260a52bca6d17be295a5f5c4d701fa0592583c58d23422c1a501c4c309762cda257c48918390a6e26c8c3c80230a6c0af8011095e280c4ea91ce9407057c00884af15062dfc5868ba716d20e2c26e819b197512be257815f002227548f58e131efa2fac25d86151d5a1a7c501869f0976185415d9199091e4924569917b15593fae3338fdd8c4a3ea265dc4bb08d232ec77e4beb8c2a2fac25d86150336461c26e84691fd6140c15d874b14261ce47ee5187897618544f989f712e9451607e827a97d712ec57789dd09ba2faa7bece130c2a057c00889d51ef92fae0cd846917d53df68f591c913f227dc4bf448f8c46123c7be4e138022384a890c10b025e0a4a709d20113b303f453a44af8c2a057c00889d5095e276434f8add0d3e18548f58e13228a2774501ca13140627aa4ecc15f002227548f591c9241644844ee8a1313e60fac1c5846913b144862e791eb0576461c0929121055d482e5af89f915f60aec0cd846907d631da257c4af0d3e480652d8a6f151a2994501c47517bd12be52d8a6b14de2a341f584030716137423484ae8023280c0af864b09b230f43a08011239f47ac34f8b470c2e389a501c4d90c9630f40af87411406) (ReplayFast.packedGroup 6 0x11960088fbb035a116c00889f5142211942f98beb035917ce0d6845b08ca27d439b8011142227648af8b6c88cb27d423285f28e6f0044269864b1f6a10143158a85197d119600881ad08b628443a084d30e6e03f413d90ef086e18243078407061a259c2328e4b192e47ec30e8b6a8be700440d6845b13ea28443a084d30e6e03f44ec827b21de1824307840708ca47ec2f949f5835a27d45ef8b8093eb1d040d68b8117c211ec5a98a6504a20aec2b58f8d13ea1d7c0ed86ff22d60ab25c0c741170206b2592c47b16492c7e2378b1e9703116c0088efb170228621ccc3991e6d2e0622d80111df6481c30a84d30c962a4c5df8b5505762e042318b75171e18ac1ff84bd0d82195c38886ff246a046c656850d0836197c274830d20860f0277dc6691f0136ee1e3839997aa0e6479f4beb89062b4a5f0c47b13d52aa623d848315512f7e23d8b4e975f120c23d8aac964b11bc5924b8787fe12f464e4b8188f22b625aec6270aa92c1e5ae8b0695632e0423c846315612e06592846d15512d365a68b5d88f2118c55a4b4d955a11b45954b07965211b45554a8582ba3f7253bc61d16e5284626983251f22101c460865f07823cfc2864a0b85f60d6a0d6c9ed03590cce2ad8bb2835b06b407e8745026a004439b83330cda274c269816b007e134c0b5809722f244b2199c1ad01fa1d1409a8011066643bc4e8d0d70a190cce0d680fd04f60ccc3a080110e6e134c24889670c6a19fc3c287870a2a146428b87570a6e0c3421a8609080e40cc13e91fb150a2ebc50582bb23d9259e2b885730ad6252a199c1ad0e8a04d400887371f3600440d689d9177a0ccc28680fd00221cdc269849102d600fc04b81b9015600a41ab45f394322a4c15d8966866700442868011035a1cdc4ec80fd0e8a2e3c508865f240e09ec3a0812509a6192c2488333025e06e401481a5034e0ab4140861123f60fec21083c1070e27442f984b4942328440d6874500221cdc09a8f9a8be717cc5494a11a03600424e8c65512cf28645df8a9321b22e0220cc3ff07fa2d720d6c9ed083206b45a780110cda274c5838a13151a0aec8cf8b8923d2479a0d6c419035a2744008866d13a6259c50885910c8a185415d8a77169a12f48f386a906262f8430e91c115420d3c5774b4d85762bec53bc591099229da4b3c0110cda274c4b38a6e93a310640d6801114ca2cdc4f5866d13a646c415d866d13a614642c886450c2a274438d8ae9071630840ed82b3024a3eb425a4a8b8c521552533c645169d10663a08419035928464fc8bdf13b9259e5ef8a5a88332a2c4b384bd171a284420c4967970e259c5dd8b8712ce285c5c3896723d6185400889d105761c6c3548b8d17c218743a291bb16e6122c8a1496794ce284c8f5896694cf15ac8f58011169a27e41ff91ab14ce18744e689f3091618d43c2873922f52e1e5488a1115192d3615d8dbb04a2076c8c18bea94cf15ac5334a8b969e2d4c508c5191ef9259e15d861522711ca6595896d0c3a259a0fcc315229906b60d681f913aa3bec5458f3b14222e1c1ff8729169945be2458c22969b481c8b78b4c9e7706b40fc8efb1e762a2e0d68efb16a90966334848d04b107e60d68efb03f11ca65c383ff097a004433884d32036144c26d843f088e122c65f8ad1024a1ca20fcc1f916aa2e3c1ff84bd002219c4269901b0a26136c21f8447091632fc09284b10e761cb4859831315b107e69038f330c2a00445aa81f914222a2c5c382bb097a1abc8f38f6f06262b44245917b8e8a450e1ff84bd024a12c426d850c83f300447dd81f916a93f76286851309d2197c8218f3683f32e3c1ff81f89f7719b44e94efb802219a424688c189a6144a0d6c1ad11823bec5de8f3b971e2f7c58e4efb96aa230600886691fb906b60d689ed1181327691486ae918323045de4c3d80222ae63368ab8918300443258b7516aa0ff40fc866d11812ae6269902c83f3286454992071e66185400884d3177e2e3c25e89d10e221c6c20b80ef02ca049455c41ad802206b43a2813503f112de14e82f088332e2425e8b4e83f3134c3258c3d22f506b60fc864b0022134c61e8741083212f45a784bd0022134c3258669187a29944f58b2b16a6094420191d1155a15b431281ad024a406c26d8f8d0eaa1d7c3ab8f6f0dc21dd425b8fbb0e692e0664e8f8c88330044269864b03f2195461e874108311b76009872088330044269864b187a2d7c5c489f9166e29bc5c683fd04a2474455e8313222a1d743938711083203bc36e49e18c42468a0fcc64b0022134c61e89e103f2134c8cc8b4f14262eec56983ff062615b420a872f0de6417a0fcc01113c22e0426991990c9630f43a08efb07fe465c3108f3b235627340fc8ace9df700445a9918b0c42461a5c0c9e10c9600442698c3d0e822e040088b4f23a22a345098efb15a53cee56b914317691ca6189872909612e06325801109a630f43a089e11e762e048e751d189a646628e7c4d3233246ee5488a1715ae3bee15d8efa97033cec1ff801123562e0431084d3237646644e651bb83f246645674b819e76004426981ad024a468c1ff91ab139a0ffc8d591a3170146ae189856d23552e061ff86470c2a29545c089d0a34719a424b86389e77192c00884d3187a2d4c79d8621231727ac0fc8b489e77004426981ad024a))) (q (q (ReplayFast.packedGroup 6 0x1c436a41df8c8a30ba0cec1df03390f0e1e28663078546b630a91ac99971854665522f897e1aa235cc1910d7148b63ab8536a453094c7915225874a39aa35cc4c107fe03c420b86b91f09427684e85e4a447488c5dc85991629488e2c78593163148866f18d35021e385a90ec0b3016a1722907c07500e6059a906c07300f20f22905c10904e61162902c109052547b61408610a3cf2dbc5cb84dd1711231603a8077015a02bc46282b0a39f034404b51a78a420c8c29e40038182000a886c4bd23cd3e5608c810d19f520e62408483107120d623784831069153e2a786109b770ffc20d4da7831a0b6a54aca950986132454c4089836a022268fc4c522192aa62048f9c947b170c0fa479d825a0052301c02b026e0aba09fc62b249d022651e8da708b604fc8e28047011206c407e843117863c02044c13f147a022490291c50b462ae46e18c1a88e305ac0b380f3239d04fe8f68da708b628f404485a3027e48143368dbb0a1504fe6d3879d0112168c30184710cda2ae460d81b7234e019400a84a918f204fc2dd46039b4e1e7404485a3240a19b455c8c1b000e06dc8d38aa900ca3e5400a86030952462c33b8c790b0204fc68f52059df6369a8b4c2870c213cde0ee82009b4f168c6d3866d0f3a02249028f2d1e6e0c848b483a0a40b168c6d38ab90cda1e740448c1b234e00543cc8c79054648062dd813f095147fe19883caa3df191c3248a3e9b4f369c8f6ca3d01fa02240b551e98646101c21a4da78f3a369c5498b551736268c30b84c314322e6c9038bbd0b2a27da899c6272265473e03a802aa36301d403b82b29b4f02248d88011231647a413c84a31d963a547528da703f6473a8f4c089147a05aa680c0791a01476e09b80f302d1473e49a857d139946c651e879d01123f0c0b380112362009c7ce51b1a36246ee05280af04d946c679080f302d546ae2be8565132d41de332907702cd251605b894483db08d40f651a38076019251eca3d0cc20d0a8ccc18302153f1612681d8947b136426b865d0f3a3f1463c8fc3233209ec07986b3198647143148a3ca3331e747e184d709b23f1433080890b4609e40b18f9d1ec2471486285e49f8702cc7e151978576463615a89ae98f31e6463c50c5810225ea7e2c4d300212516055826c8f3b02242d1866f0f3a134c862479d8112251433785a309ae431209fcfc5027e07ec2a2403380661e72862d0c50cc9251633780890b462514332866f2189462e0d281f2a18b059c0b5903b2189251677d84d90972197414b827b01de03cc67881b70b46251429e90278a4247fa4a2c5a3183e2a940db84a3061a0cec3b78619128a3b2a7c6c1851f39370e0b3816b00ea460c071903b008a0054680c2fd005533c65aa8f8d173512b66808dd119e2044c6e140898b4601cc044866f204e12b460d901b1e4e127c27584e92315409e2d184d701fa19943068435036e0cc40da9027012d12b60448713036a00fc33785a3231a199427784a30c86079433785a30cca09e408d84aca31b01cc26c8097014e02ac8c5c297219934066898d010232381a689c10d021e344a7c6cbbd15b22c747c68b8ea30f08fc0fa5183805200947ce87eb016a45ee1d08014a2f30a4c147818902150dee8148eb706f52a8e15d8aa2a2bf09e40f25107814e45e2848c799012d41ce12181c89f77091c2e6427387c20d62044c1b51f76022426c82730b4614f4303860b0782441c63280b72319410e8218a189f7700fc0da8273238a457c04b4cc19f3a05923b0c613226d1ace3b0828c877b16544ce42738b4609cc33681b5212109ce0208073198245ec660871300e60104359827303ee0ef417d833b09b23eec22e86430a3e0224552860923f6154483985e89f77147c2d186271e4203cc20686110cb23eec2f74cc184e607dc35985a309460cc42108cc101a617bc32c8aa4876f0adc15d8a2684e7010403983b704e645ee19181b11e7545ae8b58f2084e70ef40da86b30a3e010403982fb06763c8404480f322f613647dd905b04e602dc11b8716a2f7168c35980730a3e0bec79085e90bde170432c8eb706ad1c5e5ae8356876f1acc28f85a3061a01ec22d84a3066210840da8cc101a617bc32c86110c32286431987850e2e280450989dd13f20e2c1db50918bde425c848516b81e609ea8afc0d3229b02042f451438b42082289ccacf0ace253a88ec4812419435e501911ca1170a4c843c0e90c21410e5de81dd14951ace02081b50d66034c04b826d064202dc1ac46b3836a17a40208081012e0c84359444f81e600aa221c44f0886184281cca0113f213744f950338b9a17a27eec24503913e567ca80149f373a8476982a51c910ede2628f9b076d3f4e1f385069f77005484381649f5b2c141c58b7c9f370eec1f3859315a53e362c992369dab34e475381cb1d093ade31591329ce33adc76a82df1ce13df672e8d390226386a79dc4d71e0200ac07a84309837134c60d49458c66422c4a24efb88e211ec916447195b22d542388b9a947b011451e4d2b81223f4a154c2b5055130d62698c3497d703943084b1f963e39dc0e78d2a979313645e44bdf8c362a1a5c0c0b9010e40e25b6c61d0c362daa58fc1cd03a2345a542c4d317b911e623c8abc93eb467c8d8473788f62c7a2f9c03f012d11960d684650022134c22d86710a25) (ReplayFast.packedGroup 6 0xe7e0ee807900ee0e2c03981e300ea0e7c0b147ab8f561eba3d8c02103711eae413882310421f0c40341e38f6e1ecc0f191b10fce1f2c3f787d30f6a1eac3dc87b10f76077415b838b22211f2e49d8f050f951f4e41c91b1220a24ec30987d50d5a1c2c3f787d10fa6219440887c310ed1f4e49d85730fa61f646bd87c88fdf24ec3f985730f891f9e3d981e3236224ec3e88f15127601e403a87ef0ae61f4c3ec87e70f911fbe03c807510ca204443b87e7825206441c58e328f87077440641e383c6168c3d981b50fde1f9c3e147f18b461ea23f3d1b100f201d440789dd0ff21f9c1c58129188638cc0c987a90fe1203e8d8807900e6211c426807f10ae204c1c58d8b17fe064c3d4880e90af01cc03a812903ba30246be81930f5221c2426c80903ba2132423d1b100ee01d44068809025230ec71781930f522122406c07900e601dc03a807f1b2a35fc1c5812910251fbe8d8807300ee1ed442387ef00fe20346c38bf70326218c3d4c66d18a9078e00f8017020246c40da81e30f6a1fbc4068dc683c71ecc00b801f020246c4052807900ee078c3d587b10f761ea41c581dd1bba394408c805f1a45078e8d8807300ea371c0f1885710b2213440987f901e201fc0948d5490af46c4950838b13b91ece2d28fcf127601e403983c70786135418687b3064e21e442b8e8f127639a42c891b1220a1edc30988390d5a1bcc645487980f201cc1e18fcf0b4a0f1c26a87b300f201cc1e18017003e16941e384d5020201d43e1837d028d20e68d882bd057e0ae440388790fcd1ece00b801f02020c348d8893b0c5a01cc01180751072128c19f8147036a1ed43d587a90f660adc7ed910c828f051c4c447b780e6008c00b80210972372423887b5097e12ec3d88fcf0f6d372626384c11f923f3c43141e380f201cc03a81e31b9238cc0a98d829ecf12446114f158f7215cc3d34e8f88f61eca734c47b10b1372603c807300ea078c6e44c45865631147df485788f6215a690c4d506624832425c32b21f120962678491184d1f7e3ef88490976211a3efc4bf098a218a3e8c93b109615cc3e847d7892243ba3eacf671f9a27723e5c8250ae61f2a296c52d24311f363ea893a83bf029400b805f1276184c05782711a421f4c3ec87df0f921f140ee87d70aee0adc3e691f50fa20e2c78a84bf0baa077a690c93b00ee15e43fe8d2103a23a3a43cc93b1e0a06d43eace690faa15e443c4e699cd224ee49d8894a55716942f2493b802e007c058802312760d7c01086d925530a642c24fa98cc2483a49dc93b1f5202c401183570c420a6494f8291089a3cc26eac1cf03a237527d4c29d1ff524ee3108fa9127601cc00f84950046005c0108471020229d2953c5ad1e3d4a9603c807700ea39441528e329907166c641529f815e02b494f52a3880612c27d4c6611f51203640681dd10cd4a860ee880d07162022892c4c722494a7e8d882daa35f02bc05291ae8ffb1ff444381dd102d313624a8c4c9e3b0fec2ff8f1d24e94a762d4853ca53719142c984cd0d7d29b648884c716f9235646a84c7098229b294cc1eb05594406880821ca52f0afc26386bea52b198c2f2513b862a4072894c597227514d62cf8209225214d2949c20d05e932662cb8c988bcf170c2f3425f819e097a948c62905294a3e222867aa51b0c241d0528b97d600aa944c28f05260624845902b02153cde15b8f36986330c488d528783d60aca3cbc01b0f2d4a1601e809aa5070aec170528187d2177a93fc4d5066210ba8fbceb700553ff67fe8536a39f061c8fb470785f20e4c3838316806b00d48e7527da2f60bf400a527b9f6a133c2429279808a10ba93bc4031e9d49d626b8434a1f3101487c4e4180de01b4720405b817a016a939c173019a1a8a6e8c4d5086d372e18890b69767185c26586be931335a46e581491ba1155e4c48bb3131e267c2ab899498fb31f42ef4989a4e649d44c6855f131149d62ac856b132549ce2b385730af22e725d9cbb31752158c5cf4bb38aba15bc5d952718aea2ea2937c27905e9396e12385c89c2f396c08f81131c2d3ede26785129c03008c19e4d09830a0aac7e84cf599ea34240898e009bff05cc6ff4f95a212129a67ac11f022a33d26dfc01924dd33b66df8f9519d9097e1138fb704bd49be013833c8b5716ac29e4915922a066c46d526d8152017a935c0d5046e09d28ccc0e7233149a61ed830306bd499e0979265852e010c13d5263a4c629ec0c988e0a4c7066c0c889188a030f641e98500986713746194623879e0fca2c2c6230b094986267866d21f9497e26580f1083933362b585970c2a33342fb85f51ed1497626a83caa4b70b5417650cb8b62432a92cc4c124ab0ae435f525384ce19bc17951378c26133415e91368bb7176c2c15251808e34026f8c6151be1493e15780e7005549365d2859d16292c060ae813c850b0a145804dbf8232044c6df40c7818e016a925c32b0b56405270cc4c50d7d343e70c8d0f1a6d491609486a0a4870cac8304c7d98fa18c291fc10f021a345291bc607052536766ce862ea46b168c919c32b20292f5609685a517a9460e2a88fdca2270af48894cbd897632f212fc22704bd2f260488bc894af135452b490b8ce2406a47dc90b11f540762c8901c97cf13145f34cb38c96460a617cf5300291b560148cb2878b)) (q (ReplayFast.packedGroup 6 0x35940cf8303007200aa051cd6d03be060c00580d5072e208c6ad82391ac2403c36490b1018e002c051821f05991ac66ab8747101d154e0638826843f0a7c7ce8d54837b0f9427a40d981d608ba063c0d91aa600640638cdb020b211403240c781b22132002c1cb018e00140de40d9843e036401380e71aaa01b42a986b1020a35bc11d8247048209146ae8d611ab635642dc82a5009a1b1442c8d6b2062359409883d51fa91b160828d6f01d22fa45e241058aa604146ae8235046e356c6ac88110d8a1d6429f900f041a262466d47598aa604146ae82371ab2013435880e71aaa01b410f88110eb2215484c481181ce35542a981051aba08e46b082351ab60a9411b8d59034202dc10f80272022079c2c08866820b208408281cd1ad90416423804d0b721ac40738d5500da087c82a867d102235846ab81050e8d20462dc81f11ad91ac60738d5502de355a2a9c80f01ce355406c80250586154c40886b110ca0f941ef88391ad521962a980e917d22f14432486787423592432c5cd0aa520e66b28131054a20e242cc455001d20462a9885501ce35540bc88111ab2013403680e9043e2fa41ca88591ad6359c1e78d6508aa2f14934485987a2359a2a9c55310ab2ce46b348399c9e356a2a9cd6f0aa6039c6aa806d043e05e44088d59009a1d6482a8fcb107215046b64839858620446ac80e7004a393c2f68d5a8eb3039c1ec83d71ad635947ac92688aa718a46b780e71aaa05e416188111ab201340748019004a2fa4308851f1c9e356c0d085530eb207dc0dc455380da087c8088847213108be2a585530c21087e117821f1ade08cc438421f87c6087a2a7c5490a9d087e117821f217908be6ac82291ab6087c01281f50452356c1118d5d045e358415590e2901f203c6b048278016042a063c1cb018d1a3e074916884bb0f8c005823b1046077c6b641838016087c11388231ab905b60e68826801721640058d6706e635b2005cd6700160f446b5816d10ee336a0b6cd6700160f3c6b283d11ad605b46b48381251d05b66b3800b07a235ac0c5893b1aa5002e6ab816d19b6002c6b081891aa6029c08a8d6907020a8a005cb1f02da336c6ab80b5014e002c6a9885507021134432400b84ba35646b38b39045e002c21c8867107105b66ab816d00da35540c1887882db359c59c8b1f04ba35640b68d6d039e1a3c11788a91ac1302637683f0967303346ab4b1f8a7e09746ac80b5016635b42a085cd1add26260e78d6c927704546ab48a98312213243cc1131aa521de0c5884d909a354a438c75b1ac1219e05a80a70702219685c806284bb09744088d5284bb0974431c84d19b5215642a885984ba336a42bc5cf0b9521566b4811f1aad214e2678434909b044c6ab41058bae359a007c3e306bd0036308876f01d23c04207400b82fa012c00590031e36407c00781c28017002c00681048d4f070c3539046909311546b5484787a6359a422cd57070220e608a8d68904f19e46ae482381aa02e2410cd5f0506356240bc76f18e5204e0c5810a87ef033c2ec83f690230a0c6af479387ba4a323adc27d1abd1b36037909a8197032c0ba81f08b73033c6b3425b8eb6356c80786cd0dde096c2dc475b831a0aac6ab81711f7a354a12dc5811ea635920f8c5d50a82073412d806f00da00346ad8d550f260aac11f81f703e1096e111804d0eb6096c0cf81a103ee472c6ad480f84fe357a405c5d31acd202613d8807808604023fec59f0b3a27723fcc47b09022ce2225c44b088218423f9ce591a22045c70147ef822e047408f8dbc8fd318ac22c47e789b20f023eccc871bd11f563ea8def0752359a3eac3ad074a35923c4c0c90f12188a383c3a50e0d1f4e1f191830aa200a41af47d1803a0d623e6c04706810e4e1d286230b021c8400983928c470e9431147cb857a316c8924693963e3b520e8c7c90d26074487087cb03961f320e8c7d1039e07440868e0a8fa333b40e6810d19f11a4e3498d0d1a291f2682587c919e6072c6ed47cd821a38523e5c10d1c211f266ea81cd19d51f160e482948f87295415e82b5117d055e0ab90048f7b16744e247bb85760af445447b98cf217ba3dac5931e811eae20291be8f4f1eac3f4439f87d6141a0f1c3fd08c2105a0efc7a7053e077c3da81b50f4e0a7c0f1839f12751e9e0f1893b2362205c2bc87c8873f0e7c2bc807300ea058c3d387c51b9a1f620efc7b5036a078c13c81de8f6f16a469047b583c61f323d9c6c10d7605623d7c3ff01e2105a1cfc07300ea058c3de87fd1b8d078e1cf88671276078c00b80730042008c23884d3073e21c426c91b1220a01d40b180fd01de1edc30987af036a204c42c87d50ff20adc7f347af873e24ec43b85730fb10e7e1cf8fb1073e078c00b80730042008c23884d90f6e24ec3da87d100e601d40b180ef236203f400b8021004611c426984d90f660ad488285930f5e164c039807502c603bc8d880fd002e0084011847109b21ecc1c582b5002e01cc010802308e2134c8d8910500ea058c07e86130d7e1b0437b87110f7221540cd92a505c51ee607783ff08f6105a3dac7cb0fdd1ece4058809102211ec663439fa36220740da880503c6005c0398021004611c426c81b50faa134c8d8910500ea058c07e80ef0f6e24ec30982b70f5e0e7c4228fe710911ebe4298c0b10c5) (q (ReplayFast.packedGroup 6 0xf9c0a5857d001215c428a853d132100261f3814b0afa15942bb85930c2601f41dc87150e0a1bc43a786ad0b06162428382bf05721404116806f031e0654004407d8b2601ac03f807d029e31dc3568c21031e052438584b30b06137c11685bd0dde1f84351414f80d6055415c814f0a0e12cc3a584e109be1d942c18589045a00262de876d0dde404435180092101052e2c9861302960ee421d85f90c5e2fe43c68155227910ee2c9843b18ee05247a0443b82aa053c28387491e11052e2c986130e321c5438287871ede1d3c356862f0a0e052c2fc8f0886f3248c267884d1252135447c8911071624641bc88ed090e10ec4844379909a24a426784d511f2246422d83e7114615f402c86350f161bd41bc484d89aa23e4488838b099e246425c845b092a1224476921f121121262b883110a3240346e5484785760824128824d134121168bd861086670fac3ee8aee835706ac87583330ae215945ce4333a1d62ea429590eb06651ac635885711e2d10ee233861d08063bf426e873b0e6210ea41cc47317f1209e01c8064904316943368f0c8da716446f8454f8cde169c13385ee88b317ec78c43cb8cc20f2a0eac45903aa2df2090c63502421aac3c645498ae6167c12685310cfe1d7c37f86d320ea047c0ec41d58c3a2d7c30d8b830a9e2dfc4bf81d50ae62d74307834f17122af483e848300b21524386c75d0e1a0dda0eac61d16be186c5c1897f16fe15cc0dd8b8920fa1d7c36981d500b2209a2a7c61b170618745af854f037625fc43781b5069e27e455e857d090601644108b8d049e18d483f81d6904319b42d185b9094a1a122a7c61b1706147c30e8b5d16bd116622c8b7c854b3aec74b82a51c8915261868313166e1214628445988b2186c5c1861d16be25fc2be882688b321bc30d8b830c3a2d7c30c8821171a17045c48549052e116459b847b0c6a1e143ab854f0d0a2dfc8108827869e2af2342c51f06f5153e336865b0b72129222cc485080a3ed493d8c5101ee433c325927d04fe1e643cf84588a93186c5c1886f0c3a2d7c30c8549166e12142028fb524f6314407b8cb1219d152630c861d16be186c5c1886f10422e342e185c108f6152441c88270d0a1e6420681090c96153c149483990de178c2a882928d0b11ec336886f0bf2209c3cc86350d0a20e22a4cc2d051e15247658cb1088520e6208827b101203bc4e989f5082d209e05390cc9043173c2888b8910422af4411c61d16be186c1a78b829043120c2c785b10c6a1e2c34185dd10420a5c537825312fd20861b0897f0546016469c4811852e0bc2407c2fd07411fce26587f29017094494147f381e230323e8d0bf0fa211ec2408b208fbb137465d47db8cbe0bba3e8d0bf16c642fc23a8b288f1313745b94763830e3e723add2210eb6370408e8cfc8eb7045c0888cee8eb302cc0e447479c2e1fca392c40524fd1b962c7921a8dc70c946e846c588c21b12366c0fd24ea1b2618685368d8b0ff418a84c908291ac62b885368cfb0aec8d645b9841a17ba2a9d12117210e5e0798164872700ac780831f24e90e0e2d6801085ef2dec9138b3e85bf197c1e042858c8e185c5c3425f8b5a34aa12ec607051d096e1c18f3a848b038c58042418cc205aa10fc0cd143907c611b906504d906fe7a983c28357327c65790d915a90286105826e8017002c050416d8346205a005cd570aa6002c66d811f089a35a2082c2fb06ad031e01783670f1102866a9800b10c5019e0d581c8801702846b680671ade09746ae800b1ace176405480390ef235640e680c70e4a19f435881051aa5031e0508d6d00ce35bc12e8d5d1ace17642dc83e31aae031c1ac800f06c221143a888491aa5031e17d83031ac635941b28622814302846ad80671ade35b42a681df018e2fa401c81a501472ddc01540a180ce35bc12e8d5d1ada15446ac81cd0a7e359c2ec900f203e1b943588d5300720412005c0671ade0f8c6b681df001602e46ab80671ade091c6b082411ab609746ae8d6d048a35640e68d670bb21d1c3b186e480cf35b40ef80c700ce14fc2a08d59198a356c6b38b3907a6174c01c81a30ef200ac05482f705f60c0c0508d631aca0d841c940a180c631ac3e840678142019c6ae80a30b6202846b68d670ba6019c6ae81bf1aae0f846b584fd03e22e4c286838102da31ac6ac41f18b6202846b38d5707c235ac27e8183172906fe6ab83e11ad6359c27e80a3132626040c1d12d019719b494a40a3869a19e2033c0a107b635940388d5707c235ac0ba8d6709fa35b42e98b39079a02ac2d88249044e17a405189930fb60d341fa8067190d028e05580b71ada07346ac8779069a0a8a050cd6d03be031c5f480a1041a35740e68d591abe00e40d1802b060a0c1c11786110c560a12050cd6d03be002c0508d590146357406a8c7e814702846ac8d570eb635840b982df1ace0f4c6b685d5049216c46b385e90fba1f6c12f40a19ada077c0c18d57014235ac0ba80a31ac2032c6ae85b90baa06fc3a340cb814235ac6ab817507b235b40ef8183001603541cb8d5b10aa1b32051c3d91ada077c6ab800b0196357411c8822814335b40ef81831aae028c050817302de35846aa880b04b5028e6b681df0306355c0518d5d0b7217540df87471ac2211c0f841bf809a35b40ef80c70dca1b8c80f8bd9037e) (ReplayFast.packedGroup 6 0x2e6a515c0b3014e06245158fc2974b19b426885ef078e034c4ed4b31a226131c60b47b3857a1eca503cb311e110f760c383dd1f3e009c1d049db878e43041e044fb89f62c2c2d08a0689f7167c2ce89da86673ccc503859517490a1630a85970665052e1ff81290c920a1460684fb029521362cb884c8bbf0fac2ef480f802e38021efc3df101d316e08a8ce698ab0b6c11c8db689c70424076414d80da12ac1ea84e28007053400143d787ae3c6a029c3a700a531362028c5080a70f3c0294c43898e45ca61dc0ed183930de5df89a304a62a4a618cdd3247e3822060c0310182014a616c591162d30ae5dd85911755302e467819b11d1301626a893697f3166c92048658b3a21923d7c4bd0f5d002626b800897d3088c63a4be58b2a3cda5ecc4bf24ed2ebe3258dc288cb14ac23241ad8a5606b2508c49114212e762638be4800705e40014b97839632e25c9c4f703a92e1e1078f76970b13547e34b7b9fae48025aec4d518992a260398ca880b71694544402d805a016a5a1c48718552cfe1f18f531cb6005236ac0230da917c632385f0967b166c9184b398222344a583cbaf160d2cae2688cac965313146024b218ae2456258fc67b078d1d4e0218f7a8dbb0f541d284fd07221b743a942df89a20b7c2894b0189a229ee2d483270781287633691909313131418a8473186126062408f651f1525a64b48573168525968978634873f13141cf49578b4e2e1249dc0110b5a468246bc66f04d60d0a45ec08701ad22a63c88384914b01ec8a848798c2e303243bc671118121c6640863090cf0ffc7a284b101de48e2432c4c923351fce30b87f290c703c46ce48598b5a40b242ac2bd2451213615e86a890930ce46f541e3899603c487f81e28fd319b4268850e8fbb0cc48e247cb976e2efc2d98bbc8eef16442cf89bc8edb0afc03f84cd1e2208223aec52703e91d5619390608e9f11ec595474d8a3e46fa121c2910526090c03347499c9a38340898d168e63124c7a8471984a63a9a0afc38b02be160a385c25d0aa91bc623390a08dcb2b64560846715691ade21f85128d470ff430e8d9c87cb0f947dd462f84f20a4a2dec18d0f3e3db481e44b78cd612da282c7e902123232280c501114e0ad4452450185760adc45e44df857e0ae44d6448f8c2e30da21dcd3d074e34ea1dccd771c390de61bc83b912ad109e5bb8356877325941bc830f128d0eae07c80f318390de686d89648667192492a42eb87420f0a116c671205906560ee86e4831f03948a7415598e21dda0a7c59d0b262e9a0a5c2b9182e3e1204ac0e3027901f601e809480131354004807d0296053c0aa838b171e12245af415589aa00240a5814f06f2133c0aa8b751736121c56c83e71ea62e6c0c98e6482ab01f426a80090296053c2c983790852133c24a848916ca2ad41f3845b05d62d940c991eb0f9629aa0a7cb1d09122bba0a5c009085213540a58a751639052e267807d00120de40a5814f0716063c0aa8b9a831f1254560815589ba064c65d414f891e2e3a0a5c4390852133c1b08a75094101f60048379084e1354267866308b62e5c58b8b89177a12542448ad309da2dbc1f3819309ba100c282874d0e623e0c5d89015174e0c44731400986f247ac20f84d5099e12e432e845b0c2600245cb8b171712064c0a787dd00fa2dbc3a5874d090e1d5c3c38ad31f0e2ec40a58a4724b2167490181b5174d053e309845b032601f43a5874d0eae1adc3c38f0716de121c5698f871762052c523925902520ae41d5815a8297475c552851520322e9a03ec45b1fa630cc569848716dd0026309837923d6109c21484d50972198c22d80090296055430e8aef090e2a8403e86350f0e053c5868591031d055622d8633099e13547d691eb0296064c57d861308b61e343c3871d18662bbc2438aa1029e2c3428c859111ad053e26a91eb0972053c35481b5240501f62b8807d1619052e1c58593099e13547d68613085212e48328a6f057a492468f81948013133c26a8379001205542c991eb0972116c0a58ac1090e2d9430e9219099e0afc50081b517222cf44c3414b86f200248f584cf09aa05542c9842909721984331845b0326052c0ca822d090e0ccc15e906514d50cce30986ad18ee486438583330bee160c8bf8b72845b116c316841f0852133c25085930cba08b430d8acf20ca40a452a851f226e0ed64a78573159108b625c9219057e27340da8ac9167a253a0cacabd090e2d7a0a5c1930b26187465e814b16fe2cf44bf414b8296347a0aacafb160a2a842438aef032632f2004d1eb09aa00240aa8591240606d4586415589aa109c21484b908b605545868571031f116c3b082bd20ca296a0aac4d515f6184c25c866300fa053c3608bf90e3617e430e91c1096a2bbc28f812923ae28b20a7c4d5057e06d44ee407d8aca14f428f8b108013184c8f58427085212e422d859300fa0f9c004814f16fe052c0c98c7682970afc0da89f880fb164c26784b90cc2198c03e83e91732052c5c885190ae20c446e587550eba1bc43878583077616c403f85eb1402099c89b8a7a8297133c03e83e91732164c8e28b950aca052c30d84b9057e2fe203ec59300f9053e2c9884880fb133c25c807d076a0ee4188807f1722052e0da8a0080fb184c38286ad057a419453d4009a3d6109c25c866308b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113c0b54e018cda4aaa6ffc2bd0322445a6fec431204a07946374df3a4f210c26f8c753086937be2418ab48e9f11bc3a741e3968e078c48d4b6588de12045b24deb804a37561478dd5052514b615a8649097a14b4859414181c605026f4c2cf228245da6f2c2972289326e64d8ddf8ad615cc4d04dc38c92370a6eecb3f0aa91db62d0876c887b03dc01541038c520fec14a810308791c2e314823904761c2a6edc2af23320a526eac2d5021537463228ba69b9b03841494dcba11645e264dcbab0af2264254cc2bd1765102e2058c9a952f038c08048e7952e2a64473486388f6218a6e4c3150a6d31362428c4c9b8f19b426885129b870adc8d64dc1812213640b34dbd8ce63c7a6dbc67105e5357e26c8d5e885310a413d4bd9a06a2f626d2c0471e012b0e2b38ac29b4340bc25a4d9d880a326a54bc4c1099a2a5a54cc4bf11c523a647484cd098e2a62474c8e9098a238a6c1c4351aff102420381b31afb06bc0154d7b89aa18446328421078135e626b816a99cb39849128e6687530ea467283a7074a3682672cebd075a368a21dc43b19ca0e941d68ce28753369476283a91d7d0e4e21a8d79182505a626b809102d204dc5e181b3035e0e4a6bcc405094135de4b38eca9adf46640b24d6d9f8204f26b5c61d1901026606980989ad3171c0d64d6784a6359615e819105cd26c68cc82908f771eec46782bf1361358e42c84648f7b167c3de48658ad6195418a88650bee17e47f190f29313132418a89890bee17e47f190b690cb219488d4d61861a41a26aec47b1ab9357e0488bc902d20e1c8f84a15a0fa28543af49498ae615644a44d5d90ca44d23d9c1910f65356e30d8c80958f191456941f9955607e45634d598b523cb26abc5a51e592fa618f8f8e8f031e045f4444f81f2113a6aac66d0bc9354e0e28a8a9a7703840854ce1a10e042a21dc43b19c134de2fa85fd1b3934ae2d482ca9a4716744ca4d218cc20bd268fc67105e934466888d3709fa34ca689c27904362f3a3f9c3ff0fe534362668c8099fb09e42564cef8aba41ba663c46320a132ee1299128940b28146ef4cb78b662fe2566c55f15992e7e07e8c12959b186c2c785b310e12656323922e931316744c44867897a219a31ec6210c79263e26790fc929b133c7b34575856e0ae445c455b8ab625345cf8575159925362b4855d158d156e4a6898f0ab62652654c5a9066213548544c478656125431c865f0cc2311a609c4d7086d2fee3038609092a304a5e5cbeb084a1d4a562c5d30bb23ad250ac6e117c9259e50a896721be2b142be898c942b285456a9271133d285686e90df0ade2532018c031104d27f603580711b0527461568f9c908b3c2c04a47198af21c6211eca17049a2a42018c03104f208f21e2d1070a1908f64e8810317f500c60d18ca920ca09ec0d1827d007200c432582b118760aba0d4c38b235105e612682531429051e30a8617168900c601c827b04fa068c02f80ab014a027414c8031069e0e042a58349197608f48bd802b18de058c20487d1028e24a2018c031007232dc09785ad041a02740d44031870200c2042c3cf074e0fc4835808480a701bc03580711b2900c66778039196e04bc4228039034609ec13e8f551976460c0fb853f13a22de4081817900962f2c018805319fa27f466385d3078927f608189fc99fb030c0668d8c878b08cc02583c4806336e477c8ed31bee3bb40618233006133be13d827d0072068c65d8b7919dd32ee1a68075197533be13d81a306fe116c01c827d069a0d248bd822f230632dc0978bcb19de10dc78086630cc201dc05791af21ca0872677c45b069e08f431687d0996f18b4422837f202a47d40da865b0cc600d40b58381086e08f41a78349045e3d543e884ed081e03ac0a38cb69847169c1c4423d84f6068c1bf827d007214347939183045e432461186630cc2134c26890150bca2f2c097926b0479308e1bf81a304f609f401c8c230a260594935865f202a04bc11e8bcb1ea60b7a11ec21d047a393a676c49119d7133c21b4ce79e0210d2422c34f0072017c05580a7014a09ec0d182990c5209f44e883811089336e0048434908b152c1a4884509ea3c0428687d11be60434735413f827e47da663ce6f021a37e20a5c2b9029532f632f851293a32744141803900be02a43bc827b069e327a4e8c03900be02a43bc89d105320e0479849d197f609f401c805f01521de405580a5034632ec4e84309861231c265dc34922f630ee1a480d90055274601c805f014a02a43bc8bfb04f202740b1829704fa18a405580a703460e044e84c178c1e30ea4e8c54b06920d3c4228f0113a21f449318e06877335dc1dc8c171af12fee01c805f01521de42a88bfa982f0eb47124bfb8072017c05487790c52029410681a30a960d241488bfb182e09ea65cc5ad1e59014e72f810d1bc900c60188052996f248c47c891912220e2c65b497188c211cc4b84ca9807232a2657c99f1266094449f4ca9a4da072264fc0e120b2042a0d4c1a9043932362128f38991713148dc4c878b3a3d1a0bec649149505e60bc817702e205f47184179990e05bc0bc8e04990f37fc6fe4c818c26418a3b4c06d0ed131fe26e8ab498eb3b9c74d85811db131ce1398f3498d7012c0268e10982f00dc94541ab83563b2a2eacef10baa3aba606cb5508ea) (ReplayFast.packedGroup 6 0x36461862d00c24714023851f0c52077c1988321093211748fd81c50062190c552800d1cc1230e316806111864714023851f0b460d544a388fb234e10148eb839d18de196493e87990bde018c6a185e5038a460a4a3c3551186471419884a31df6251c325927d0c861e6415149478a3e077c1bd48c3a38a011c28f86290b46077c4618947234e47ec0e2873320f60d5a4a3c947238a011c17d833a928f4714023851f0c52077c1988321093211748fd81c5006200ac3218beb20c9230e33791c5008e147c2d181df06aa230c47d840518de49f416a82630bdd23ee1a9833a9187471419884a31df6230c41386429187077c8e2851f0c5219bc2d18aa51d6e05b422982931b0a4a423e9c10b05211ed63258d688ebb11bc23d8b228e7f192c410463393720adc50f45e78986131457145719ed63ada2acc59d1c310ebe1d782048a0314042b882b9057e2692279c029003a06e2212ca0d056e2912030c061084a13ca1a5c34b093913ce4c88567174110962ac8573132d0ed6590894916422b0c4a34061993618a4030854f076a0b5427943b580c2326c2a78629052e49941da882724ce06e42128dea89e70a5c933828e884b18a40ef829724ca3f049338c1d0d660a4c2aa82d308a617045e280b904c61cfc5bd441f9c4a0a4a1dac629052e499493381b9069e37aa0f1c66f03be098c2f380b882c7130c26489548207029c279407d838a1cca030c1e3076a326c030834f129a13b2030cc9b076a078c0818163083e18a40ef80ff01ee307407e807d1ea6295c030407d993618a40f181df02c603fc07b8c1d076a040c20f80fd01de49843cc864b23ae18442118385009e2d9470a86330f1a498c355812280c301f402f83850846184483c80610aa5107e31481df01fe03dc60e831b064a109421e8ba30c2246140e2865b0cb21e642f7805f1a85058e0b181df076a078c64d810324c2178c3ae841d083d1d7616c8d7f0d8f1d140088698883f1e6420f875d00be0e1220fc5e3080a38540ef845b083e360c363416382c6077c1da81e31936040c9308629065a0c941be86f108123c041a787b505b206bc0d2801122cd1ed60d78e1516ca1b1a378c6110cba10c20b1c3b503c6183c2f1834d02c5178e66d843282c70ed41a78c9b02060ed40f1832d02c609ec13e92610a8e32fa0b1c1df0f32058c2f485c30bc6454c60b4163a10642140c48c168207078c31481030de2058c2118c2f0c21058e0f183b51936058c20ecf5314ad058e31481e30de20ed4081848708b6326c93081df069a04b400a8611083e10846c181630bd21f4c20e41638c52078c4ea812d002a184420491eb1c2a3f0c67092910d362a2415689d102c646dc90c85711c2d1bc60f183b50206121c2a581df076a18a464d834d052a376c64d85470bd1040e1da81e3069e1bc431481df020603fc3da84251e020e140e28c9f05291ed67c88611069a1e72081c62903c60ed41a786f1193649840ef86e3069a04b400a86110eba040c780475d865a00e41c246f183c60ed43148c9b03be149c2a58e0b069a0a5433186611bb617ba363c75d1c2d040e0e281028aa7350c5bd41039c2a27942a984670de21b1c081478382521ed23aed1c91cbd1cce7808c6e8d8b0cb41c28037086d14b61a4840f045d0eae0a78b0c84cb25842338962847f08fc3ae41e39b4e38c427683b5069a369c3168e31093a078c0e381c50fa6326c31483b520f217a41a483ab0b4e1794330826903be06cc02f802b070a09941d0905b078d0eae13687330371078e7188e151b4e18b424e87d103c618cc3c2872b075633446648c6109fa14b21d5cc9b1c62369c31687d103be0eac2e183b50a8e10740f187990bc6385c31687d10c520a4c3088349093a1b140d9805f1cc11b1670a862d093a1f44362878306fe33f23c1c385013a0baa362cadd1cbd078e64d8da70c5a38c43e883ab0a8e10741618e1503be0b64319878f13ca1bfc0f18bc11936369c3148e3107560ed42a3864b0c220d2436241e39c2e00440f192630ae6323c49a46c58c9618b43e881df18ca103c01280eb239a0acc5c385a70bde19841e38e510d891cce0ef801b0032017440b8384883b0ed41a48e150c5245ec30886330f061ccc72c43ab993618a47188e151b4e18b424e87d1076a077c2aa85e9049232fc8f78ddb25220b0c3cc823922a631e40d9805f182e0e1407783ab061a23ec30986330f0a1e3c39586ff083a25a446182e10d7e164452f4ddb9bb63f0c08381b31839376e0858bc11f8132fe31485550c1e17a40ef8ddb05b238145e08a419ada32fa296ce1714822df45a0852d1721398679c84ac9cbf47bc4ea91972431396608189e49ca3113c0b24e3385ae0b6405c4e31869e0ed26d3c3b5069e38c43e98e33193638c42e185c1076a0d3c3148e511b4e0a540c584f49ca338cc64d8e310b820ed41a791cf09e938ce64d83b5069e19b480d850d08b638ca36ac01d0da938ce3f486c49c630ed464d8d550cc60d3c2f485a71f86251427a912c9c4b09fc70ed0a302151b1636289e49c2f25042b98a828d8b078c85085730f0a25b44af872b0d89385630e89e593ca2da2708c9451f8613d2705c60f0a4a10f42184e09802a381e13e81e4887b03fc21e49b193620aba2b8c2bd0a010ed61da857d0ae1381616c8bc1002115c62b889909c07)) (q (ReplayFast.packedGroup 6 0x15de41381e48acf02dc1ab456589ae03f48f492130861157e2af89c50b2627222afc5950b422a72296c52d056a0aec4d5452d937e0adc511452385720adc44b44218cda442a20cc2b5057626a21a8c66d09450cde070881285d714e421042db86424a72132cbeb020107fe01f804302d5078e202874c82c7103456141339e0210ba030c64517610036006806102c6078c267813304ca31142488cbc82670184006816303c607fc0ef81330cb64854552413380c2147c31481df2466469c29e882723f60cc40e282db026507fe26780610c56212c202848504ca49fc628851f18de2e8c00a8dfd04fa37720f1c00d03c60d4417581e382c60034030862d03be06d420c858d0cb6197c33185a9154a078c1a78337038a06dc8f583490a5a30ec79c83970e8a419428081ff0af229dc5a9847b11e248620ffc41900c200340b1862d0cb6197c33181e3069e2a940ef8337038a0d2479c9065036a14b40db8c3b072e1d1422e81fe83c7147c0ef837b093e078c1f0850a883310642bc896d00c2148c1a784190af211748fa851f0a7a0c342af87110f1a42844ba455fa16625bc4a984c9198d1066030800d0a460d3c28f853d23ea0c345a9800d14ee106423d8c0f216610542648af68a47003429185770af2253a291c9a10afa2b5a19bc51f0c5215541a6833688bb11ec23789608763121c5a18fa101ee2522143c0b3014e09c212ec6070c16183c12180e1021602cc0c4825c820f0a1c0838ce085d70034175416382c6003417583518af2159c5da432f83be3c82175c9970abe2682132c2650c5a439c4a58567159509962be85770aca264a0b1c061001a058c13292330cb6147c1a78629069a0d440b1806104ca147c919865b03be07140db873284cb058c175837f0c5a01840068163069e1274132851f0c52190c1a6832f06a3155419bc629243a396c6709290865f01840b182eb065e077c18e81c5001a0d3c316849d04ca170c015426596c215e44b8826485d701840068163069e147c314862d093a0e1401c805f006214442aa42db873638220b1c061036a018431681df02c6128488e82db104e06c40db86431e022a9216dc1630c52018428f862d223a12844138643154a078c05a8ce119fa09ec1a88f3884db0ea44a1416380c2147c006862d03be09b48eb87ab0cb6197429e882702c6469c19889a5073609bc00a909116f509b628f81df09463bec413894683c718a421341338a3e0cdc399400d80c206d403085a3001a19b484b8d550712078c136808100c2168c0068133071219b484b81e304da40541a7910706fa14320ffc96d12fe228c49c86b91281078e03085a3026649940d8896303c6179c4a841e3a0ca168c93281b112c6038446b8629069a078c16a906c826701840da800d0cda01842d190970bde077c09991a7099e2694136850f0a261214883416380320cdc0b141fd887a10d20b1d1a703be14f4307860b0c0e37c2099c133036a0182099c62d00c20224006845d238a0bec28f866d0b461eb4700910b174a17048098bd48137154c00a400d80c2168c006809b2486148c195860f03be469c21e85e281371d54030800d0c5a323c17585a303be06dc0da81b112c6009c099849d0136113c8b5816323320a1c0b281070cba338429c8b790709058e2d18163013a025c05588a882c709042dc84ac813718b4030800d0eaa2b74099849d0b4606dc0d88963004e06d464782eb02c6026c0ff864b0e8a04e434c80e3073647ac13d8235055a0b0c8f6853924c6480c7298d8d19ca1dc40fe89dc846b07bc11a911883ff01840db81b50c5a0034175809b0eaa2b74099849d16da323c0b191ef0a02462c93192190ef6394c6c681ff076104ce03085a3001a06dc0d88963036a1d5456e862b081a0424461827901da2bf4008813305b52bf603085a3001a06dc0d8896302121d5431581b515ba323c17581630c262bf463091eb0586498c90187711642159c5438a0d13ee2e52590c8a3057a25023b8c61324321dc45ef4afd80c2168c3aa862b001a06dc0d88963021206d456e82db016a2c824b1c1df12c50ec61d889dc95bb168c0ef92650362179c4a88963a00e300429e49518cde009c00745e783be18ac56e83471e41058e0b185e7098613142b3895082c7258c0b184c90ace2bf23bdc613240631dc63942db8ef602dc0e482db05291dee0ef877b0bd22f0459d477b9fba1dec14a400f801e179264fc1c91fba4752647c47b0902258a639d1c32431318614a8cc505592cee63c90c30529097629181c904b9258e59d856712c52c8e3248a32964302cc7e190328eab18b4030800d03be168c80a831d1e420dfc91a834f093a1f442e1c51f0c52190c5528beb01d212b20e3c6290b86071c2aa42eb8eaa1484303832723ea077c2d18f21036e06d456e82eb15c61f9e7a987e685d70f0c175894523792b8e049901322992b7614b906501c2230a561c62b24152a260c889148f5b1eb483044218842184252fc1850ef527968ba821c934b419407b8f2092d307bc11a85ee801b003422e49499e4214841bd49478c860dea47dc2eb23260f0a461c2931f4e0a4224cc52118e511768d59138801b18b403085a303be18a48e2851f008e230c250911d001a469c8fd81c50062190c399400d918618b403085a3238a003488e84a1008e307c03286431549) (ReplayFast.packedGroup 6 0x8ec1e481b1064620240588356879318f46bb42fd8bae1b9211dc23b0852099c0f9827b01fe03dc17e81b10a3e14f47b1865b17bd0bf60f9827b01fe18f44b3812f13561a4c54b8eca8477099c0f98cd70a4e0bf4023823b03620c8c404423b837204bc014823b165d0bf60f9826719ae149c214827b01fe0bf40d88f011ec50bf60dc812f0052159c59742678a9e07cc17e8267036a1cc41da84a518a6085c3ed8fa70d26253c54b81ab03e60f243354a9789062a5a1e4c42b20c90bf613381af036a07cc1e4807910120bf456084299fda12821e4c267036a10a41e48b4c95833dfc1da8ac0885307cc0da8267042e330c6a18429169b3dfc1da8a0b15832d344d5c6e5158213b477b4429894210a462b42678cf6153c13381b3035e06d40f98bd51356196c2d6880f1b7e2f024d5cd1f036a07cc1e4863d12ce419425281af036a26ac18fc42d063e3e5c21e4bd584ce48f45ea4bdf8c122b5241ece3510792f561338d1f04ce06cc0d781f307922f540398f011a4210ba5eac1b50c7a259c252827b01ee06cc0d7821d00ee2f0678081548cd71a4c514894e8c7b19ac31e43c997821282133c1b503e6099c10b90131ff6259c2528c530792419410b81b5085a0f1c4d5c62913550f260f98ffb0942259c80983c907522a845a6cb4d0baf44742eb43c989aa0f2208bce81022e38325e0c29d0cd60bd25dcd1f90bc92ebe7718edb06e634fa5d2c045067d07ce41381f2846b069411a4a05974a072c5024ba59bb2043c70741f383e64192135c20f056507ce0f9866f04f2010c937905d020209ac2f1801f0b462e9433782f11fd60b5424f8f3d0a192e9613c8b6109361d1a558c0431e8618443a985210371266e11482311a5107ce0f98ab1174a3dfc4cd82971d95266e006899a974b3fb424f4959875225625ccc5811df12e16013801d020107ce14b81f2969b353477183671ddd07ce0f9862d160e127c38bc00d1d9508ee05b823b0e2d2cce1058cb4965f06e41388029034e02ac2888716883f18a414782d50c52107a56acb771e92109a0a5c61702952b0655e8c7f15812b0e561836706e636b2561cdb506da36aa559cd451a4e16046a84a9788da25ca514cb2f14520dcc1b28d30945334e41b38ec28baf11fc2368b628bab175477c8eb30bae3bba4cfd0e915ad12de25b829d1ff624923c4c7891731249614e862505a60b543bc841e8a4f14942938809887a09ea0f9cb4d1fda07cc56a858f052e2aac47580f115660ff424f8de31012038c5999177145107ce14b89251fda127c4cf81b1036a2a5c0f990431d2925f64ae838b12f9267e86e8eca924b3fb424f829716a224940788de3133e409456147898f122e325bcc07300f20f0a5b0c27b00863cba59dc54b05252bf619581b72466198c13c8afc9667132c32482b910f1266e5688bb90af6266a597cec91a660db475f4901966613044804b2188de27ca50ec46f16d1238647084cb14c925de1cc8a1c913f227c26089768c074024834825f034a01dc02382fd24a2180c8aa4affa4d20f0257ec1b119cd2bde4ea873f0e812bce03b80731dd5254e84690b301de254a510c64514412ba60f58ae38566458c04a4add85b63c8256dcced035e1f5a425c4cf10952b2e22d8564933311ec915498b9316165c4cc49b7832626da562c24f1d4d096e15b825a9587016469a4a9d89b202440d991db20d2097c0d78d008e271c4c812816a952f06c413d91cd036e2a5a07dc0fb01ea300253ed0691a02097a538c0f1099634dc5d94a6d898212fc47c4a23823239b2510c595252d236646c819122ae29c209cc01f0271126628f84988e1708dc385416981fa05a24c4c4731311156e26c8d62876b0ed42ad44598bea11622b2cfb90ac927f62938d5292270bfc64648398cba2eba16dc52105b51b4e03689fc828f184c0a344c3880e2e1217bc2f719e1096e2618838807700ec12d45db8b1e176a0afc59302bd193632286d288b3193422c40058446001210fc175043d0ac6158924e91b323640cd8912936719b48ec48d19442234415f89b294430aec15e88aa8eef1ddc47082bf138523264648a210572237250fca83056a290a464c2bd056a23224e4c5a70f51271648d82bd150526fe18c8f2c93771f4476549ab83662f8a4d4c7d71f7d269613c8ce69327043c7154975923613045bf497184f2471c29b496f94da12ec260891892c737dc73681191a99170e8ef85c3099a2bfa3ebc32d063610f478087d6925710bc21b84070879226615b89348a47148c44c82bf1255175656285d492c3134c5e780e302cd254e1868d5e918f254c46382bd143d254e15a82b911b123f626b88fc92a311bc56d494b880e3c8213bc21504ed251e22d88c091eb251c47f84c911e9251e26584cd15c9250e2438c28922f2f04105916282730ab415781e9027202e2319caf315c212fc5974419883218ca482d00720c123f607e8f0291e30f942f448db87fe3d3a461c47b168d22ce23d8b48915324745d98b489137226c45982bb11b5226e15e82bf1375204e01f8ae2900f0afc4d747ad889e09ea1dbc3b7231a270a3d5c7ab120a132447c47ab89961334574477b99162554263889a8eef0af415d88ba8ee3164450947558eee465453e46b98b2a2e9a2f1c5e304f5179e23d88fc8bc73f0440345c3a3be245a2dcc6451245))) (q (q (ReplayFast.packedGroup 6 0x1f66192925c83df02cc0f791628fab13248d247bd81220c6465c46d988561ec2293c6d90a4d1ec65c28ba48f2f03fc221413381fe04ca398c5970b3e22da38bc16b012e029c7ce46e5971e12f45aa46d9856e0aec512464396a212f45c54527935a0ad44e04447888e149c5d4427184e22e5231ec2bd117115d62ba859d0b3e273a2ebc7bd153616844e345278b2e167458c450b8a16149c5a2457593c616845704527861e0c4c585450b86220c4c57344a98ffe077440c4499857e0aec46f44858326064453c44478b32165c58544439e0226a221fc6151ed110ee3e58ece885342245bf43c988f6254218fc1df1f362072169c66102cd09c65c184dd16d509965cd8b8f09ba2dd2131c46f09022baa0cec827033a0a5c13282711eda134c3388d1f18320b5416982630cb641dc06980b909d2242a138c19d04ca0a5c8a282711fda0c7a138c26504e20f247f5808887930a5c138905d24ca1ec40ce862b24ca099414b906501e604bc5588453052509c60ce862b04ca0a5c8a2926504e206d43d1843b00f22f247f68efb08520f2221dc19d0c56099414b827116ee0c2a138c26520ca03cc0ce8297228a09c44a480af016217247f6807919ae3bec251857484e349943d882708793210441f882f107620c454a8865199909c6932819d0c56099414b914520ca03cc558812f0c1e0a4c2218f7f1df635da131cd1f150a085c7b68d1f04c6306411c887704e2034c4858bcf12c210fc2238ab0863f128c21d430b835e1eb2132c297033a0c2c66c826507920a5c132830b033a336418f43c9836a153c2854265861619c414b82f5061619c414b819d079218ac932906504ca2d84149854b19850f262428fb686170a5c0f2830a863f192c8c585450cb20f242548f9509de0524252800d124222e40ee88ca86170a5c0ce9001093206d40d78527033a18ac9329065052e0c2c3d18b79031e175c5b08242861712640d785270b5a06743159065080a135407b831f241a0c2a24cc19d24ca419429382970c56126420280f71e862ac43db81b88aeb077c03b85d507de221a26fc57509be232a185cf431562205c30887530b5a0c2c1e045279fda0674315926520ca0a5c5bb85270c7a09cc251826516c23cd231ec19d052e419493285270baf18ac2b3c26516c22cea293c62b16ee101481580f71e861d4c81386d900ee01e40ef880f045e2f148c4844d043220f224cc4a316c2178c24c826482e308c41148ea282df05bc0b884a71f461392285c967094910ee7b98efb0c8510a620584a304310da66a6827906d1098e131890a883f37dc4c98d4c8817101483343ef9dda2e6475043e9857e01fc8a1426389d613a413143e792ce0ee6870832f18610dd677d896286d3288c6fb432f8232044c6e24219865e08641ba836906de34f2001ceb31c923a847698df7000636e21b1c3b902220d8a136c26d1a050dc60048c2886d744cc205802a86c71f543ec8de6865f0864197836b06c63522197cd4106e23b7a190c5910b1e263217fc027067d07ce0f983e707de256a0f9c98307d225520cec8271fda07cc0ce8297228a127a0f9cf7f033a107c19784d9052e07cc1908ff122d507ce0ce841f052e451443b82fd0c86011c0f9833f0046009c17f815503550cbe20f819d065e15947b081b5052e1d1c0858a2b24b50cbe1978339101e1e5c07e8da50861097628f825c883f06745cf8b07052e086438b8ad8853b0a5c933841e84332ebc10c836506ce353210ccd4706da3bba0f9c1f3033a086414e819d093e128407e8bcf0112010421480fd09ae05943378c05143632cc0dc442981fa135c0b280891b7e3ab42e387eb24a508667bf8218865f135c26c8338843307cc337819d0432022421480fd065e10c2214c19d011207cc3378b070672190c49b421983e6067426b84d901120ce20f9c1f30852067410c829d853a3fec8a2849b124a306210cc66f033a127c25080891f7203f493a8bcf1b061824306860f080e07fc6028665025e44b410c91fb11e20bca0f9c19d052e3dfc8a2854f01123dfc5839267083e07ca214c19d09ae134c24d819d08523dfc04444298a9e198c33784f317710cbe3068407008e301419e419d852e0672136ce2906ce388a0cec8270339099e8cc828c84772a5c0d541f3876a3b2a0cec19d03e608ec267867104ce419407b83c904da10ac2148ead1fc20c8c19784a4885316944bb426d83e6419407b819d0476133c338826d1fc2471430285271ba909b61338428833b06740f9823b099e419407b826d0a760c8c7908bdd03be1292136c267033a499c20f8a0a833b07cc11d819d0ce2314430484070c1e1834267827b01ee03fc6e5881103460b547a484f50a1506760f9823b04f6108c24982670ce20f2416e84290362356425b85c50a4e0d7433d80b7015607bc138869312b209b40ce843b156600344ae419d97a62b0c0ce800d06da0dcc4be8ed6833b31d41b38eb11d1a3a7c0ce87808a4f3e9c66182ee896f147c552865b0a7910a62799267083e0d6a1e4d01305e908ee11d81f30cde10a425082fd0c86301413383c91d5a3f842169064879308ec0f9842909420bf4321826704f60f2407f91c5025e107a214cfeb047710a40f984b705fa190c11d8a0b079309ec56080ff036209747b186091e024a240578778847707cc214863d05fa) (ReplayFast.packedGroup 6 0xd6422684411d06176427e81751c1a012c1fa8227178a3a1a1face7f07a201ac05d83f5180b0e8c1d38f551cf9300e04a8e3888931d2408c8449066e375a5fdc0bf1bad2fa630a85970d5d2f8e3338ff297bf093c2b78a1497ab17147684bd3a3ea0222297cd610a5d2f26302829916e607922a9c0151c0e154a57cc16f09dd2b0632591471f3d2aee2cd8c8318ce3c4a55ac4d701fa360a53fc13704d6476a3cec79d0cc90ca62d6832914f90bb614b81a51666461c17649b9859e318c14b8b3305d918e614c862520a63fec56046218c4218e2187cb3515f20c3c55d497984da25e467c85411a0925e61b9836d1c3d141e0c984c70a0d174e037897887e7174c1f9478999421e2235cc6b9141124f641384a4913f166c92b461f956a187c1da8acf15922b4c56c8517113d244e314851f1fd60a641378c950c762a9432f853d122629d2498c93112791c9e25f8726927b29fc49e824f1371018e00b80629783168c8a4839a9773003456c4a7393323032361c3a50c460be436143cb8cbe0f2a4c1c2790481245648a8983032629ca020c4d708d6304c2048040975f003440e442988522da25d4c0112315119e233915c8e770c9c04447278a32163c784815f0e761cf4393870521e6174c60a4b398af64a02530c617231d0ece1959216841318542d087570db61afc82f83b304111b8e24886e2940b00fc10d81b88fdf01bc7fb40b381662812256c4ad0fde298459c811b19ed29863f78c5b19d126d65308253049e26d2530c9e7049a2982502c0a704e91f2610b826e883f02dc655431195920c4455041118f92107c5028111023a33ec0e68cf8940b281468d81cd1a59107e20f8111023a340a5d2c6691e1d0bfe00c82fe97333c042194a4f9816064c0c88a4e8f4700643d14889a1c6420a21dc5c509da099421d44a9895222225c5c1df00f22de603b8e3511112dce02f80311f4a0a3a290c27b008606c4290837a931b00340bc4931926209347bc4931926209444c647598c4a09ec0d88758969b189456046778b8a19da07dc32b01f614f25a2ccc520e60ab259dc02b027e442427145218c1e182c29089638c56258c0154b318c5648124edd10713b52cbe31286690c752c2e3e585c51bf12bae2cd8cd524ad2a6e2ab817904de171454d4a978c522a5a54dc7cb1d710bd654d905d0c560a4c337929324ca06e427981a715d60e6c5858d4305e92c2e229902895d719bc26c85a521252a6e3158293051e19bc9499065033a49945b084051052153c3ca928515352b9e4d1855d176d156630a8558851b0b3c14686291bd11f4e31287d3091218fa3e9cfed0c4a1f4a561c649135d2b06560827b035e1d62560cfc1156745e47d38779052202cc08540f984f603e4079812f22f11d663ac9073141f37348bc475985220a3c3ac8d3a92b3283c315895890933bec25181f910912ac6820839a85ab0b541784aad87fe1f5222fc45f08351e6e3cd833d08652aa658e831516a92a6e7a98552952f4624070917893b73ffc4ed44219042108433c84a489c710342714a9580ee01cc10e47d3803e02b494f87d295130b3c1474a7989b20234893432989b202341944a33826e0aca517ccfd0e8d20e604885ad0ce23c3c41c8f2c94570c945cf4a258eae41f45a74a2389b2059455490b493c7120423d8a2e90a7183c42949df8b3e10fa4e7c59f1039144e2688512913f164478c489d913e131c44e49c7950e0af448e4937862a48b241dcc4d107640aa20dc31508351be630986f70df224dc35f49c180fe40124ddc4cd1039058e0138162935b062471249ab880e2fa24d4cbfb188d264e15e8b3090c7132c431498b898236820a6c17b0299245e00f891693070b74544403b863600ea4bec16702d6038c7c6481d88b22072188c31506222ab24bbc47b0ae9258e0848242810b030c042496188de37ba4adc0b71f25144e248851281f7183c07d9274851b318c8bb8cc505190ba600a82e903c925661678c630d36099a146d13f05191ade35b850e92ab120c4e649518c9224e249bc5f521f5233613f8014875f07741d74877891621da403c937100e233240ec81d190124de15b82b9117524ce20b8a32924b11bc5b9444f81e606bc227881706122f220bcc179195d11d64c2847512d524863b7852886430c844c5490d8ade41f2482c4cd087d0e262d1838892030274106821c914322844ae807f126523c60fc8ec091630af4621417982f22a3c0bc88b091bf093c10148cba39a07bc34c48b98566458c6b645299e8614a2196cfb901fa360c196831b1af917ce0b585f3014e330213bc03f04ed0bae2b282eb242d22de8b8924c8bcf12042f348b1849e2702130c5a704c217aa457c8af121e12fc47b48af899a130457c48ad86c20672455c1af1011221e0d8886598022412020c16b0082059241ec83d11be0ae4512450ba21e164488f4063814a018a0fcc50b03f11dce30a87728be30e2c2f8484193d22b9c03f8902907f0434736400b801633740878d70907b0af415a88ca90771454601426784ce0aba418c49d137506360c68c54905f167c455413381ee03fc015876f026518f60cd863c903b17dc21f48119202132c25e890c901f203c38bc4cb0982277a020c0410e2d203e45684bd115d18f60c888b08933126431e89c08fd747340f780948c7b126431e47db8b4a)) (q (ReplayFast.packedGroup 6 0x259c156827f04f219e41dc40a1833a0282016c0c3005903561938d5881a703dc07f8886817714643b940998b4603ea042c32509aa121c07e812f1f8242d46b790ad1f1a0592025d1d30879005e2688858801f3fac00780170b46021400684a5009606740da80bb183e2a942d1866d0cca02642f740bb894a1fc200bc04b0112021400b800f0176133c89640bb915e47ac0ce81b509322bd4286845b0176034c59a830f01e2123a069caf50932034c5318aab13d225ac126819100b235945e6877e81a72bd424c87f2817722bc475890f11ee46744814099a18a032a042c04b0b4619b43dc404b8712083400780170cda406c2868497010a0e240da80990b9e0d8405d80d30096337a069c00f002e0e24042866d203625340da809901a636245b081131ae9034e2e7800f002e0d841c480850cda406c2868497036a012c05dc00d166608347648d391d2e397476680cd0ea2012403783d102ea1c7c38087ef0456000475d80af85123df2042c1b5002e19b428784b90cba168c286848b092e116c80d8389129a35540078297237625ec86280d50a3e47140db8aa5036209e44438107061a0fec4658085001a0ee2042c50123d62bd46678b54809724a450c807f1639005e0da804b002e38441c440178292168c33685ef041a012c0de800f08fa005c883879f002a19b40c580af0a12021417840af8b462f72025c00f0b4619b423e8017009613a484e404b8c4e471428f84eb001e168c3368f3d0bde034c025834f015e3ed48d38bca815f147c60f9028802f06d4007847d029a02ec0ce85a30cda46ec00b80af0bd5005e0398023002e471402581e3067502ee2d180bb1aa9053605880ad09e905262d18d54801f3fac336814901121cec5e98b2b001d05263f485a30cda0e6480985ee815f02bc05885cc823f2b7419f411b95262e6c0cb8928822f0034252410d95b606bc3cb410388f61eba007c5a320c20c1c007404ba38a154c1bf804a81db064453440d78c4a1902063c3ff12a502fe64d8634817b0a5c03c8830815300346b54079869e02940f2852101520004052843900ea01dc034807300f2077c6d48d391d2e3b1c72280bd045202fc05d8e1b1da205dc06f83d6817f0294054800100ee077c74b82291a7201cc6d480bd00ea391403c8ec7009a4aa421c80bb1716113422a8ecb1d9a12040a640bb816202bc1a785cc81530d3c0528779015e079429040a5815200e402f80a5180202ec29e865b129102ee054803900be029484740a986fe00c45988381081a007c0128031069e00e4954862b0212141414a83e5004e0a5c13c8433036a03b479f820d0bd202741e189d71eb609e401c805f0f3204dc8f580bb001a1eac05488b30eee356a05dc7cb176e171404e820d01762c2c737810d1c5902ee1e180bb017e0d8c58c40bf8ac6367c23a8bcf114102ee6fd811b1ce502a62ea83ef1775021613c84ac80bb0aac8c3404b8cf20d0a019c9671d09000672680331a2e012c6eb811b1d020e0400082a2809700cc68b80011fd100ce0278119023e1d246eb8e8101c2012c741844d0216466454b80b51c721e449348e7b1cfa12ac36e8e7e805b0eb461c80328027045c68b40019c9a000468b802d023e3a02000c0a701a2363c7268001028a054c0a48c031bad00060688d8f1cfe000473d83ad005a3a0472684ff01aa39dc1b780bb00661a5c376801307f1000606a8e7700020dbc73f80ab18da0bec1bf827306ae11447428bc50bb217a456b404b9c9a112468b402d80020dbc73f9103088a39ec742802d1b1e03440698d170d2639dc5e885d90d16031c3658e7d24d214fc006857e805b02ac0008e85220639ec222836f1cfe02ec1d6804b1cee035468b802d010a3a1c02e92691cfa215c311408587a60fca02ece7b1cfe0eb4000836f017631b45e287931cfa0f3c1f884f7020500b672687210d2200b45fd404b800239fc03d8c6d01563a14222836f04921764025838101ad012e634842715ae15342f440019cfe3a0c00084fd1c99004e2ec8e8480033a0c00080131ea639f2016ce4d009e029c02e40139cfe0f44053804b0e461c8434480130d2200b473b80d301aa363c7268d17074e02fc6eb805d823e1d24740844d1a7500b61b78e7f18da089411382211cf23a1c73a805d1b1e0e9c0d280a91cf6011c0168d17010a2fec72640a9872200cc25581451a1238e2042c0ab014a0bec1bf802b06b23d2c2a38bea805b2e5c016405d9cea083c7ad404b86de39fc05d83f1074e363c069805d1ced000673f8e8307a200046c780d101a639dc0258d170092393473f83d101761c7c3b4811f0e9238e463d8e8080970dbc02e8e7e800339fc74183d106de02ec03580011c1a012c0bf83f480030004726405d87ee3a12000c06b1cfe3a0c1e8836f0152017421c8457043e01240008d1701aa39dc4198e7d010a07dc0fd8bf11ce920ce0248d170cf649a41c0850d1d0a3cc4006887288af0dbc73f80bb01561c7c1f883ad074e39ec73e8bd70cf63a041bf811f1a2d0176741817500d639fc1e8836f017601741fac7010e3e30141f8405d86de029463680491a2e0fd41c0805d0a1a21741a7834708ae114c7a1896287eb20cc41b844d0a190dbe73f83f51d020dbc74243f586c239fc0558c6d1d0a0dcc1b28d171cf6035406882fb17ae440c73b8d8f1c9a) (q (ReplayFast.packedGroup 6 0x499493390d318c60f242cf81f706e240dc54b84248793435c2cf81f70a56003431583c720ca0a5c93380ef15120dc415b89e30c6a19fc3c285ff0e5624ca1e3c37103ee0eb61db80110eed0dc600690d7139d0d4e0a2800d057e167c0fb852b103a13042638353033a419414b926706e2075478c4371a1ae12e481b800d0bee18c43c287570a6e0c3487c8a9717290d4e15f859f001a207426384c106a6075431843538f0a1e3c37f889d11aa055e0ab9074832f065c2ce800d06e20d4c15f89ba86a7065c48c859d098a0d4a1b8c1971176167426683538eee2eba0cbca0913222e44541891b032e093483a8e1307d10c6e4b5846312e505660ac86b525450b4616882f2830b3a34744836d1a3104ce943802a81eb46c411d802a80c7101431581b500c620a4243809b063603d430586f1073600541a7862b1f4e18bc023862b059209fc5b940f5836a018c04d862b080a0d3c490409b8c56101487c865d069e0d1c2944063880a18ac0da80630266026c81583070a51026e1da893c80c706cc1a9837100c609e45984063813640ac315806306e20d4c084829509aa03d400f8c17030a007c2d68f531fa20f1c04583551c6503d607a8a1a86e3026c03185ad09aa3e5c6ce406386a6101404d8c710c5606d419e8371086a03dc3a98063075a09e410b866a86e3101404d8c7106a618ac331837101ee0eb63a9827900ea02b454a819d11120a3a1b8c09b080a31c40da833d06e10d4e04d854b2055026e003865d080a10e41a983551ea645ec1d68c4d086a10bc469903b089a3fbc4138fe509ca1a1c0f28675094e09f41ea80df0136150c6a1820f214a3f7c2dd43ad880a19748d9865b036a0cf47cb84050cba46cc0da833d1ea6182c45581af2346154c13c809116750cc67728ef306ce353a191cd430b750b267a988cd03c904ce24483ad02660cc4191832b0592196434e86211746005413f8f98859304cc1d68539205504ce16484af091210146f9862b17920a643e9813285930eb4244862b080a198432e842d0ede0b24023879a875b12248fe86611f01090e1a7824309c644242b88243004e006400f80250a722cea121c3ad021218ac1bf840d069e09e40f28242875b006400f802507921b641d682790aed0f260b18279104e103459881e5045d0f1601881e4875b14e409f43a7a53200421ccc5170aba277a1c8c50b036a478a131cf0108d508ee0d291611ebd08b618a8aaf047501f65b2807d08b61d3c1d384cf0aca06d40d881b7045a10c461388351e0108b63f5880680fb116c3a783a7001e133c1cc8645045a098c006839112c224946288ceb1f421b142c7860f190218745b6886115fa01f454b43a7943a08b61cc822d0e9e2d9413183a712c2116c237886115b60c3c07e8ae9146d0e9e2c88bae845b14643228263001a2c844ef83ad164225843a78b65099e173c29582bb074e19c428985af045a379440343ad96ca14642c8800d075a29dc78c43ad8e9e25344b043a788de29aa1ccc46f16dd0e4650e832b12c1098e13183a7097e11bc577426384c60e441cc8a1112c10e9e1d38263001a2e4c31887850eae41f42378b5a874f0e641c88acb08de2d621ccc737097e0f241cc84b90c5a1d7458385a9064e47d457f4399964a098c0068729082612f45c98c96872311bc48484c116bd0e2648384cb164d098e4b7911d21ae120422d846f16ae12fc515826286f325bc8f5800d2072479c2ca8761057e246448484dd12210dbe6488f2284ab253c56b824f04a90d8e13d86d511550d0e3ac826686770af43bf8d6486730ad4827432d8c7a26dc453431f9f722ad20abc2bb0b3e1b6c0ab8cca800701d403b8073253e46ec00143118c2a1df2187c4cf0fae24aa178c59d126d0ac60068630837b094c0de428b84fa30ba144c6c9173d09ce14b895884cf0a645a642618d0a1482099c4051e8604ca122c4bf11b508f630e84668477132420d422989ae0cb20d5c4bf0355062e15d818a844f12f451c4221897a36ea10fc075063d07f623d8a7083f7091c13041e388c21a8a0a5c4bd029506f62cc85de8357164c60a418b8b362ff20bac1b7110d030e14782910346030c1584153a36248420a6c72b0e72031a0a4c5931e51044e3229164820f0cc426a8f0103f903ee19288290922144c1e583c523b902be11e89a0814309b40878df506ce37b2019c279015e00cc0d291b101422d8407d8808814300cc0d28043204a02848d8864b022648dc8c48107027e20243498149064610ac11d861e8293044c8c480430066069432591b1246e04fc05790250fd606d4514861e822702bc01981a5008646c43258b450c521b5421e8566815f00cc0d291b101fa1eb407d80ae820f02848d8864b033a48dc8c4813f160e127c75281ab1d9606d44c640fb834a192c06180fb0c562dda07dc9ad04cd030e3258b4505120a2c7ae89b0815f069402190252362192c0618b451eba02ba061d237027e02be583849f209900ce021902522c60acc571824501c603f405780c3014246c4325829f129200ca061c49f1a761d1a019c967025e3a5c7538da900661a4c3c040af855a02840da900912ce0ce47618379015e1a4a050c19d0cf209bc05980a104f6082c0da82b312ce030c04a914506723b0c5148310818709ec15980e3035e010c53e8ae28143067413780a1036a) (ReplayFast.packedGroup 6 0x97c1ef85e480df185c3d0406d856e2baa035c2bf073101a625e8aba8093013402481d680a7014c445405d861a0c7a029c05d00a60034051405d9116014c006806d00ba1d9c3b587870e360ac431a887d0bf2186c03e888100d22144784886c80d3116c02991f50e4a210c23b885a80bb014c02e807100d601bc034858f10fa16242fb82b10f0a1b6c0c5814080d305744408069111e21f40298629001a01c4035806f0a3e071c0b1864b15623a746d9820f17e1058e029800d00e201bc84f8bc11d3901a6447805302ba2204036807100de058c2fb85ff05621e1439c887d0fba003c03490d70b6212d42c38595036a1fb20b1c07100de162c2d8806980d22ccc2f4415d80e201bc28e858910fa16540a0c1b51005030e2c7923a80d3014c006807100de3d4c74e405d80a601740348631001a014a034c069053e050441540698c3220ac40d82cf24ca0a5c061405d90560174034888f0cde05040adcc6322ee49948698b33170e0844880414180da01ac037829720ca0bb46c98e3b02ba0502034c069111e014c0db81b1036a01ac037866f0b46235c824800d12d23662096cc6316660b445f84069825a2054029800d033a49940da9065036201a2096c0530f0a003436d806b00de067493281b520ca06c403487fb056e081c2ca888480d301a443280e32316390202ec7850db620ac02e81f7052e04b202ec82b0f0a1d5c0ad85970eca2fb43fb805d00a60034034806d00e201ac932829720ca06bc62e8531110214543148611030e390c6d1815d1089017602e8162830f18a45f583090055056e3c286db10fa0a5c0da8803025b01ac037859b025a080c1038249057e0adc3d287c71a3e0042096c06b00de237a051d07d187e2fb2029c0a31056014c096880280a71f8c02982bd00da01ac037824d0396061c102865102b61aec37e9074839706440294187871e1bec83a405380a61f02096c053014601b4038806b10da1f0441582bd025a216c1ff81911315058614c8be2825b224c029816300d206d414c83630129045630a912280a7224c0518053022a004414c812d00da01c40358da30396390a096c115025a01ac03783b71056200c0b086f70db6062c11a888e82c321d43f1824d15e104b609690c700da01bc14c8e3a825b058409681870397057453a418780d601bc14c8d9282c304548c5412d822a2ea4036806f1c7e21d4036806f1c7a13f4717411582c204540c3807100d636c46c58daf09fa21d208ac12d00d605840378bf517ee045443a882b103621b47aa82b50976084c0da829b10fa2fa4447412d822a04b40b0806d00d60a646c0418782c2072c0c386d31b823d520e5c3e109e104560e58dc1039624ec0b0806b00de086c1558d9304fe18dc6c38d73022a365a10dd299026e072c1c18a7914f9072e325821b039507d613c830a82c305847f7809103ea086e333895721ae01b4038806b10da214442d8bdb0e7a1c1413383bb062a086a133c59d043706d443e41cb911e01b4038887510da21440e58be70d3e1c54895885a84271ba47b7806d00e201bc25a881b10561804154416182c2199c0fac875012201b4038806b10a2072c34f888f10da216c5948bf317b5072e036807100d6223c436885f16522fcc350416182c2017410d40538cd2134c0e5805d043619a402e92a703ea3d5402941f580ba084461a412da28e45547ce405d80e201ac037864b1fde01745fb826717fd01767f78cb30c960244838805d03ea005405b812c839719a4038806f03963fbc8228c8507ba406a0e5c0a314ea134c8e8871304e2084c0ae87e303960d4c7f5826e839701c4035806f1eaa3654671869b039636421a9c07100d63d546cd421389a6059c61a829900da01bc1a982131c750d4e03680711c8509c68e880f3186a19a40368071215e21f42ad88c1091a0a641388353077e390a1a9c67b0da509c63b1901a84cf45545604163a2123fba051cfed1125023627682711d9901860308bb714ea010c31282992362192c04681af168a0a4c07080a2812b018c133408d811a01845db8a75008606e48698f5f22c60254312829901f23364008408d80c22edc53a8625053246c432581b104c22d145074061811a058c1a9878f0dfe1e1436d8061132e283455182c3055a076c50682350e6a2ed21a9c00d0c6218d45b6845b1ee622ca0b1c00d2362192c1a983710c6218d45d08b6d08b609844a48163116609e45a143718f1e1bfc030808d132e24748c08a0c86a726e4030889b001a2474506859f103a13045c1406180c22c44006835300c20dc44dc8459072616744e38d0d12390e4e2fb91c1138e24742ce890486e306d45d0406186a624744dc89c7132e06d45d0808d0c26192c0c883710f0a1e3c37f904f00c22ec45da8591104225bc35f4371801a3c1c31a8b6b00c622ca1a9ca9d001a06d45d08b110b3a35745a48063063e135c5b58b6d061a29fc23786b104522b3a046c9b9150d02163168353011a00341b8859f03ee0e4c3c28757002202121a9c08d06e20d4c2cf81f70a5640dc48e8629078e1ddc4b78bae878f06747e0829724ce20a48bc408d8b3e07dc04691b7001a2074139c77704e6201a1c9c63508b63dcc5b2408d8a560dc407e84d703ee3f0400885f2810b135c29580fd02d614dc046830d173e02141c94371878e07dc2959065052e))))) (q (q (q (ReplayFast.packedGroup 6 0x269202ac04d003a0194514828104fe0b1c5bb404d904e056406b8067033a0a64876804d014e02ac3cc835906ae192c2208445178a1d3402a84a30816018c5204055833a1e6413f8299030600cc1f3404d80ce067494f80551c660f8c1f083cd05ae056406b827f04fa0a6402b843906aa013403089790196128c03189450bd200cc05090a70ad207ca065c9790c96067406f80a1006617a4065866d212a1992050c0a101b6347206fc5610ad20ed400789a081b7014c1988cf31aa205fc06d82311e36033468a40a186e6028202bd0ed06b6127c25091fb13fa10f4429404d830a0f8c1f083db079a10e41aa806112f2015c0268edf0a823b8202bcd4b0a823522026c29f06da0cc477a8ee902fe013474f82ab1c8e037c82386a5026101360298231009a06842c081e70dae404480f909900ae0a8202ac15901ae019c13f827d053206744ad835906ae14fc21c8441088a058404f9029178a1d340c2823f02c60154714836d19fd01560b8836d00aa05fc1984171833a35244cd8d2512ce06842f486a7210a341a02ac04d06da0cc477a8e9f07b217b480f80550ba5058e0298edf1dc234f476e8e1f04620f640e7817f00aa07020b0c159033a019c4ad8357088a110421c83590a7e035c13f827d0532058422584b7178a08fc0b1817118f208e484a827500c60d442f2417180a617a44b3826d06623a6c7558d411d1605fc1e881a1019e40fa0b1c36706ca09b468e8d4f18d605fc1e88d5102e2349c2f681a1203e1a9c2e98d0b019e421469741618ba20d94252406780ce42ec10c806706ae02d433d801501ae0a64876849f094205846708d3b10a5058606b829900ce127c1ab80b10cf6005485d835b23f243b40ce8295045e07147808423013206dc4a285e907cd019e8768159089a110414a806706aa45ec0a9406798820d6400a80b700cd0566413821882a71134225854b2521052e1f78f9b148d050e1b5851f0371027e29f864b0d0e0a2c8bd809f0a8609fc2dd84e50446050c25381770d4e1b9c0cf81a1048e172451e85448287192c52f8af90dcd035e4138a28812b2d545cd89290296292a027c04f171e058c55e8fed14de02540b080d716fe12540a14095809e2e3c3128299189e0b740ac89f9036a2dfc04a814382862cda027c163157a208c4bf804f16fe15cc0c5409983663c02027c04f16fa184c0b18abd10de06d40db81b113f2061c5c68175004e47ac5c4800d0b2a18c43c29297122202640a98b3704b628fa0c3c1b513f2013c5be897f02c62af42bc859b049e31f41f58afb23ea2e0c5668b88809f25fc5c98187171a071c53782531eea1e143c786db0dfe013c0da89f917124a0c39a8be50586076c1568a3e809f071c4bf8187171a15e4537825317263dd43c586d103b2013c3168163157a2dfc0ea8c99166e0c342488384838f072c5bf81b702c62af443781b108862cdc4bf8187171a06d44fc824f0af22e4c83282b1052e03bc3c586d103b2001c695826113ea078c5af418792fe003c5bf8573038d058e1018b7f02c625fc5c7857d03ae061a101c97f02c62e3c2be81d70c6a1e2c368836100b206740da8a6f1f8a27e20b1c361033a058c1018161836a27e40b0815884070a644bf805916fe22b45378143166e075c1b088271a6a124c2448b7d09da34420b1c2031fd62dfc7f68a6f02862cdc04a816284070d840ce8feb036a058a0ebc48308fe11b45c78b7d04b22d7a0a1c14303ab07545c741439fd6050a0eac1cb16fa00342398187830e18d20e5c00d038f2e4c0c5c631030f1e143ab907d1711050e029841110d62e342cb8143171e15ac4bf8253030e195486b8a0309922e4c7ba8c7d10e21e143c783d30eae1bfc12b904f20ae08cc93986ed0dde0fc418991151c9616fa0c3cb8d12fe094c0a18b8f0ad6165c0c58afb030e244415e86f91ac9062e5c68143171e15ac4c4831503aa325c5c44187828a2e344bf825302862e3c2b5859708f618d44b283350f0a1e2c3c7830d06261b6c34186ff20d232ec4fc83d31e9a00b48024143a3d62e344bf82530b2e050c0c3891082872e344bf856f1712146412981430b2e10440c590d70cd2156c51f8a1513f23c3c29780070d9d062e5c6897f0ade2e2455b814309b22e2428c8b8d12fe15bc1298597056a0aec51f89f90c9606cc53f8ba50a5e2df43af819b0dfe0b9416183a714f9061e15e8bb30dee35920a1cafb233e2e342cb8143157a15b44bf825316721dd423c901682c705644fc4143971a25fc2b7825315f60c542cb90d51ffa0fac5be89e10285056653781f704de2e340ac8b7d12fe09340cd82991ca905768f586be82b325fc12682991e563a9c2bd8abc8283324c1b741158422434a076c8b7001e488a051c4c10c8e018c44a80090252028c26d8bad04ca1854267849124c22b6c5df80ef0b2e1ecc6128a92814704a415c84c10c8e018c44a8009014613b4883849115b63fa40778337094e33d44e481591f0a2d9c5b886bd0229028e0948c4900c6002471b819301462e6c338898e8147064409482b90982191c54080ed090a4a8c4e48f6f17d22a3a004c1b5076600248d887b70ffe1efc434884f09522032004c00901ee252c0514009865606dc0d88ce700122e62051c0f701fe300405184871f4240aa051c0d31e420d241958fbf04f210ea038c5a720d2) (ReplayFast.packedGroup 6 0x2de46379007005b03a45f5875a800b2fac13d400180f200b42d8851f23ea0d341a4855100023b2403e83610a563b2c1be83810a7a3b0c69c858d073a00bc0648ec70d860be41d28635062e1e2c38486df0d063f2c34680050bb900b628f91f506c214ac3148ed10aaa00c41a683491a723b241e9807d1d960df42d58ec30d360e740178e350e0e3b1a011c0af21a2270c129893480430f4c016401980320a64011401980322ee40104023904e06740118019129e2b5c010856f159206d413782550b76077c13089130eb1008600c802315ae209c4a7819d094a01343168045004201640da827b159200cc2cb90370f862ebc02a8719103e233c52884cb06c6293202ac059202602cc1058da90276420c72282a502a222fa010c0450046006456b894f158e00840da8ac900aa23b402380578982013a02ac019033a2952010c279008a0134413801900462b5c4a7819d0f7609bc12a8d2f1bc2008408e86350f1e1bfc8278a54808b00640ce8a55009a18b441380450032008c56b894f033a094c02a827b1d4e016407980331d26107c05990830d6608dc5c04055809a18b441380450046067413c805504de08545e7405584f200644a7802315ae094c41380211cad013602a804d00322b62026c827094a008c00c819d0c4a0a6431f8b2f13b229d431d80590936010c0798fa9035e063c0aa804d17a9015602b801900aa23aa02bc019028a2b6402ac299165e015a023c5970c2a094c19d4023904e0064563819d1fd6008c02381b51592015403384a508422724473806514a623ac54f81f9057a321a032c05500ce108400c8aa10032008c02381b51592019c02a8421104e12944e4819d00ca239c6ae859d149a0af45d7406591ca357447140558032011c0118feb104e067452780551772397468a8e6d04f204746e940558942018c25140478032067401187bb1fd6253c5638047001e293c02a855f11d22b6400687610df2255483a8a5480ab067400c8023008e003c52781b1036e3fac4a78ac705b601540ef800d020e294c4e58ad1157e128c77d90d70b2a317c4fb4055833a209c02a82791952128c1ba40479fd600644a7819d15922b644e68ad30a32152452a40238032253c7f58089008e01944138067008a306c2e384f31f8210842eb84d31592067456c903700ee46ec13b85e1004627f47014077846a134c349827902ca17cc09a89d10f6a09fc22d811080cf00647f58bb880cb209c2528543039a3d4c19140479fd6209c00c80671fd6022402385c709a607fc097404780323fac0448ac900ca209c02281df008e068c0d9807701fa098a03bc827008a0ed4314800d03be011c6448efb00ee09ec8348849050607e469f810f1c4101de3148c8904f2113c478406797721292032c01915b202144e6405984de095475340578032067414c8055949e3972026c019008a3fac4cf4045894a011c02282fd1ee63bea023c4a1094618ac202806308160bac52e404586d23b2a011c019159d00866f081191a5d007e196808511b1006602680210046468c02282fb21da067402a8019003e4a7c40b401f80460bec0ce90ed008a0084026801f00b20d6400c91a300aa0a440a98299102e01dc10f84831129007e00c82fb008a468c02a90ed008e2b5200cc2fb008a468c02a90ed061a067400f801900ae0414505867b23f202ac4ad82950522152c06c822f05322fac39983fb23de0cfc583849f036a462c0f8814b0bd2175400691e30c8614b46678b5080af011417d90ed033a015c02cc0b712b60d543e2405785f601148d180551d6e006400f83590a3e0bfc031814280ab43b40ce81e505160a544ad835906ae10e404f404d8046011417d90ed033a013402a810901d2041433d861112b6005202ad1a305f643b402a404d8c16145430780230042011417d90ed061a067402b8105141647e48cc804d016e256c117851f1c9e0064070828f05fe36fc8f7879b0532135422d84a11c02107c4b38fc12012019405f87850f161d5c37a853306ee231c4ba876100b20c82032c2990a162eb44d1897100b21c3202bc0230042042402b82fb06b2147c87680650a3e182c307806314b901963058c8880af182c17d90ed0162205a010c023034e00948d182fb21da008402ac04d08a60b24308404d820a02d4085402185f643b40ce802106b20d5c0e2843905260a5404f804d23d900860128021008a0bec876819d07b6256c00a816d05290136012802100360bec1ac83571b3a3c9419f40458c960bec876804500aa01340f791cd01d604dc30885391ad9015602a83e32362192c17d89fd06b6015c0d3902a80af009400d811f15bd015600d91b10c960bec1ac835723a61014342833e808b0bec876804501560d641ab81af00c6192c02680550e9a1e8a022c2fb21da011405a82d922c604e40f5804c808b0bec03291b12346192c8768057055a0acc022827b036a06bc13f8047102e0bfc19e80eb00c61e6c250882107cd011615982fb236201140718d7c80cb46c414c8a75036a0c2c45587b080af46c40f480b905f643b40f5804d00aa006432582fb036a2e1c08a892105fe0cf41aa84d5163d01568d8864b013206d43d1404da362192c40b4023809a00a40138023060a00741818055002a0554183813f06ba02dc0e480b50d6602ac1518b770c4a086424f84a1099e)) (q (ReplayFast.packedGroup 6 0x3ee39f804f00361cc403380bf101e03ec40840f78c261afc2fa85fd0b72218c5334021804214ac07b81a5117101864ca804e804301943c2800d0036018439f802100ca1e14395810100ca1e3c37f801b1176041c53289b51ac9041e03287850e5600340fe8ff90b2e27ba080c897125a3fe449740218e7e13dc00d859f175e01943c2872b0eae0034010838920fa247c7fc8b4a804303ec23d802081f701943c786ff0f0a1b6c532880b05860ab40ed87348043193c00d801906c2167c032878b0d061e1436d8757001a2ecc01188e111462cf4894905f0042401205fc4bd00cd01863ab907d0a56275447a8cca80370edc32580650f0a1d5c006801b0ca614ac7e084f3206e14c403085150c5218442078653206e0164030401b8caa194c2958019007a006c04280650f0a1d5c39c80bf11fa03f426b8f1d009e059409290390961006e07d80190a56124407b800d003503ee00c861d0eee23f48b682bb13e503de00c84911f5e0c3a00dc6530a56006c31887850eae0a2486988b90a0103ae2ce8dc88083124402040459fb20112043c087041a197432c864b05e602744be4087852e079201bc087013a2f3c01b8f5701ad021e07580871a3e19c42698d12810f347c6db84ef02de2dec2dd80870dce16f448540eb907203ac485847d05d103ae269821717b903a601e8018808303f42358d7f0081033e30a884c813706d42d6821d04920ab41618099175a2a4c01986151252006415e803d05c22d5437b84cb240e45945de4099833a026426c8a7f035e0ca204cc64b03c20262019ca93134622540da8bad0136066c50d8b9b01fa02d45df856f0066292c15a8bbd0dca2ada019c0330f7a07d204dc1b5175a024426c8a931346026c05a8bbf186e165c2b780e9149606cc8ed80cf0ebe1bfc17282c3055a07ac53e40e9836a2eb44d1809b016a2efc2b7859715260ce437b8bbd0eae146429740b580e2208204dc04f016a2a4c04d82b5153a292a05ac09101fa35e204dcb9b09762a4c5aa8a73029a1bdc17382e304920b0c3014099809e24a40ce803d16aa268c0da8bad14e61ebc39786f30a9e012a039c4c1097a23ba02fc03d21ad01561d9801880972efc4868bbc807f0afc504403d807a16b4075803d0b5a1f64047809d09aa0c949068d83007e35fc217403f81ee108c8af8154807b107404d84d5007a015453d83a1015600fc1d98092807b3d4c04d803d064a13541e080990cb6197c02f804b09aa28140e2860f1515012e1928073009642d202fc32509aa026404d80fb00be20a42ab838506be02ac05a80e90202108c1dc4101820242d204dc4c3020e26ac22d80fb00be026c19284d5105213cc13c80fd016613b47d9837901d2343a083c325037d03ee19284d5013a01541e18ff509e60e8202fc32516ba408c20380fb006e027402f915b0785041614b8a96820303f48ee403d81360c9426a803d086e10d4304860d0c1e35ec63285a501324874288803f0d8e288c049403d864a20a4080838508463d4c52b8099167e01cc01e8bc702aa1712080c037013a017c3ed851081f70c9424a838481d70c9426a882915fd026e508809a81d334ec08584090869037e5048aa31321036e312863a81b329fc11440d7852e347a067cd610a6d032e2d191f5064e0b6c40983cb11f502c608b8fe0813703ec371408d836a02347828dce811b06d40d7829720ca4994067802b011a181c60e83010032040404d8ab2811b06bc93280cf00560a5c2c6808d051a0bb414b90650daa24040f2408d835e06d414b80cb20ba18e414b92650b1a142c2e2855700ca3b446588785059604fc3ab84ed011a3b343c480b0819f06d431c829720ca163407180e122ee0bb4480854f0a1600347be40cb852e417458440c9905e23ca05fc19711a102de0a78b0d20fa2c5a059c009003102c65d385b3175501c632c8070815f01f40d640ad8c8e3272050c64709821afa04fcf650a05026619283c28113191c4d34005819e0f4400240778a3a057a001c51f0c5200340018019249647d40009233248601f432d82eb03620a5c57e82790f922a9446580ad01621e9c94f882506f213d4738400380ee147c006862d003206d40d881b700020a5c13c849d0fa237dc0018cd3069200ac347883f1c5501de00781b50032000414b826f23ea01943c2800d0c26008c6518ca513ea01dc3bb89d70d7d01de5528019000209e42698165178603ac1828f2080cf01943c2861302b90196006863500fa0ac430d806700ca01647da80630bf2184c00c80fd00c220a448e8a45084a013c8e087831761019e02c82b10c360034459863480cb0ac430d800d0c6a01642408b9480b30d3c00c40558b5247fa029c05324e501360298394808b014c84c402d80a61c02002c05320a9000628f802d0a7a196c00081df0c520d240028f20805b18a41bf81e5063a00040ef8aa50a3e0df40168f208003000402291f51eaa3b1c7648551069a147c026837d0702418429e8ec30cbe0e947f9895d00aa1a4a026c04d06fe01142a8800106563b2c798834f069a016400787d080b33b2c79880550d260c6a02ac70b0b9101360228551069a147c31490611cb60a3a022c0010c5227f4764851f0aaa47d47aa804d06fa0dfc022404d9d8e47d428f85ab0a7a3b0c34d865f074a38d47f98b14808b147c6588f31070a) (ReplayFast.packedGroup 6 0x25b449a8473077a0212046d1f50031021600687608043008404289868113435c069832b19cd021601689410032003c4d081b5010a265c1a78002810b01943c58683001a24d465b899c80bb050c0014021800a00844c3800f132100864c38021005f00140da8990804300840068005132200644d0884b126a25b42cd847b0c6a1e1443b88a3057e07f2010c0190042124401681b10fca0c3a010c45d001a0082016c005132100864d086350f0a1d940028991126a267400189b9132e065449c4005810a003403287850eae017483e8787005a00bc0278409080e00840028613036603d44648d22810b003403287850eae41f4016802f080e00144468083852e22aa02ec02100ca00b400287850eae00342ce805d0a6d00be010859d005a0014006806500c61e143ab808300321b342988c5d0a6e14541868fbf010a09ec0448629005e2a5a044c9151cb9021601680210b3a003403287850eae1b3404185310a2a31744b8865d0972184440e8629138d020e010859d001a01943c28757005a41f400280630a62145462e8bb100b70a5c8328629020a00be1e286108043008458b80650f0a1d5c017856b20f900be010800d00ca1e143ab907d16260084002802f0a9e296a017c02f001a00b40108005163628b42d3864b0f52016c15e88f900e7006426b80d880b70084016800500c62bbc582861d0c621e1c02780210c2630b4044402f856a19240068021005a001403180650f0a1d5c0178b1715de164480e80a9061a0c7c039402f804200b426780191ece2c6a016c00d00ca1e143ab907d004200b40758b16805b00340328a250f09008600285ad0032008418c805b005a0c0c017402d8042006401e8005001a016c5c2906508b201943c2875720fa1e1c016804e80b70c64834402180ca1e143ab800d20fa00140328787010a00844dc805b0e7e013c8f5802d92461304016405b803200f403287850e56013c49189990f5e2d3a016cbbb019e2a32010c019005a1344002803d01060214046808f0b5a00847a983c08043013c00c80650f0a1cac002830d004201f48598b4e805b001400c803d010602140508005010a023402d8f53005a066202dc019007a435c8f780650f0a14ac02d88c900ce0c44615408d803200f40028083010a02840df405b809e435c00280650f0a4194176854f011a016c03385e70572278a050c0050366006403287850e561d5c006830d004214cc29b807d0bfe194420a8b4e810b06cc04884d9035e11c2041c0650f0a1d5c006907d1119016e077872b211a2b8c51888ff050a2d2a017c3c1078600b68098661221500861218d7c803f12ec239814c800b007c509801f000a01943c28757001a14ac2cf801920ca499c62e8bb1069e041200fc0650f0a1d5c006907c803719c414b82ef24ce3f0414386b2800b0084002801f1bbe01943c5868300362fe4017401b80ca1e3c37f878b0d061b44002808509ee008404183a300320d846ef801f0036008c94182e7046605cc0178eff07a603341f8871f005a01243f0402f80ca1e143ab80211bbe41f45dd401f80ca1e143ab80211bbe007a002c021000a006c295861300322b0c01784f700ca1e142ac89dd007a435c3a086be805f270c017801906c200846ef801b142e008c5008801126a165c04183a3007a01943c5878f17c21a0c37f82570d0243c465d904f058a0f4c6048052805f00144d740218042016c062801b005e013c05f89ea80b7031400291ef00ca1e3c37f878b0da2003405786db0eae006c04284d30032016c05080c920fa2a8c87a824d200a074c161820900f606ec896916f161e2f3c19b9290819300344af82f112d9016e042800d1042417c042830d1aae016c04e83870d0d031607480c9018a013a064c00500c20212062c0650f0e006c3098d2313b902be3c280648143001400c800d00ca1e143ab804114ca0bc483e8a588107008404180650f1e1bfc3c586830da21e146ef80a114ca0bc452d40a19bbe028458d82f116a5028600c8361014227741288bf91dfe202c85583d3019a0fc411981730e3e00b402487ce8143001400d82f1164627ac011820881070014030c01900833ee4020402f8b22167c509402180360064010803d005e1ff403287850c260284027402f8032008401e852b005e1674064402f8c26006c03287870042006401e806111f1008603287850eae0034010802f20fa2372017c021003622ec032878f0dfe1e2c36887850db61d5c006859f1146417c55190f520ea09347e2900508b214c4104820103a600bc06280830a3608ac34a81c2804301943c786ff0f0a00340028021015e055c07d89510cf903ee265896c815f1c5c0028ac300ca1e1400d86130ee21afa010ca650996270c0328785000a370c513401fa0fa2a32002c02100ca1e3c37f878d0e3a1e14006852b010a006c30980af0226004400f829f116a26f43fa89fb05c60b9c2408981180e08940c08127000902be010801121ae03a4039c0650f0a1d5c006907d0b850086325801b0a56184c0108073009e0034232806513aa1e143c38757107602fc4ca907d15c901ce057802180ca1e143ab800d0c9614ac010807315ee20ea039c04f0c8e01943c2872b003614ac30980fb00e61afc2ce80c90aea25dc3d740fb809e191c03287850e56006c07d84c10e7e0c448d6810313cd))) (q (q (ReplayFast.packedGroup 6 0x11948f98bac8037000c50c40078c961842002c1cf1a69000e00280070006003600c82970001000e00f800500aa007c001800512de008400d8019001a186c5b688830761003600f8007000a006414b9065007a0034921807904b900864dc8006801b47bc00689d7100e320200fc00700060014006862d017a0062003c0650f0a000c002800d0c2606d40db81b1000e163433185a90b4614ec3e4802100463a9c65182790d7e1f7c67390d6800f00140da8003000e12e400f9203075a019a010c005036a000c1d6401f897206d400c80650f0a184c26c80cb23d647843bb86be800f00140da801900ca1e1431680030c26001c00f803d0196435c339902d23de14048f086be803f001c00281b1036e06d400c8003003e00843bb81b52406019a010c7df0111007e316867313ae40b428091b700cd001e00281b1036e06d40018011000e007c01a80311f5611c40b580a70f32009c13c86b2803f000c0038005036a0044316801f01561e6401086730f39008600f920f000e00140d881b7036a00640068175094a03cc02e80810bd209dc0b5401fa41e001c0028055036a06dc00c8097003e05d405880f30481007e00190d7002247bc03287850c26275c1db86be800f001400c83270fcd000e002800f000616a4268801b23c2007c00c91f5064e3cb453d8f8900f600840118065005a1e1436d8847000e2a42010c4d1150a242c1ee8fab22be059200fc01b0006001400f80e90041007e3bb8019036e007a010c005001e006c8f08003001a0084017806501ee1e12017c0af0c9e478401d8bb313d62d3c0178b528077193c8f088bb1246249c017c24f159a0234454402d9426285c5668a0c800700140da804f000a003c006802d00ca00bc3c288051426277450b87650716402c506851f0006006402a837b09162f84669402f805a0014007802f056e0aec01d8a9113da292201dc02f05760adc010802d00ca1e2c341800d049e227c2d8800713da242c8c58a4708fa0a5c71a4007804201943c586d1001a07640038005151a20b40db81b1159a0174543402f800a00b4901806700aa27d2016d203009e09cc5368066803f19c42d484d1064e3cb4049850f014e2cac4ed401b836a0016002801b1236015c016801f00ca1e1c0028dd10c261ae4354402d803e006c002803f1235007e00d801f00ca1e143958005168e246c46187af009d007e00d8021003e001443f810d0031007e006801f000a2e4448d8981000a018c214401f800a246c5c884c7174e00343098b4708e618d43c2878d0e561d9438e801f161a0eac94d89c5032603c492f8507073e105c1d28bab0bfe432c2c1401f801a00145c88b4700320d8448d83a308e618d43c6871d0d561e1439584c7000a26040c987af01e2497c7fc85070246048420b83d100a205fc200831709ce1d0c381401b803e00140168021003600dc03290651bca1e1401780ef168e1cac846804e803700145048bab049e006c4dc8a42803700145d38a0903ba0adc3a0800d0076134c6f2801b11860b0c31a87850db61bac10288a5054d00ee00c80051ba20034017876100be46d2016c005003e0034010861300ca1e143c5878f0db61b4434186ff005a1d04498804900320d845d38a091506037c5d5889f1dfe0aec83a8f4d046616d4061825702e6014c02686ed21620fc41d782cc805b00b400c803d00ca1e14395800511862d1c834830d2166013a016c01f004201943c58683000a00340168b91161a2a0c0de8baa805b013c00c814509a600b414f8a7f04522c24032878b0d061e1439c872b000a003443d8ba7161a2a0c5a388c317560e2c1298335165a423411385dd07a20fb40bd80dd025616dc022402d80322c240328787000a374430980410c66287c354401f800a00b4521801f000a00ec01b806109e60a5c6f280d707361f3458682770751018601d801f009e01943c287390e56134c6e387e908b6136c43380051bca2d1a01dc02d003e00ec2e3800500ca1e146e8861300e2018431980850d7e0ad45414085800a0eaa01dc005009e106401d86b9003200f400280bf168d00ee0328787000a184c4ea8061132a02fc570402d809e007c33689d3000a2c3426989b3141230f42c68dd10c2612fc032878702b62a9c541401f805a00ec042801f009e01943c287390e5646c4002800d174e2c341c5823d16d200640d98063005e2d1c8468b2d01de049427183470265007e002804f00ca1e1400f8169168d00ee01d8018810b00145c8403b800a2e44016854f0076013a03ec269117900ee03287850e721cac3ab80051ba2003430984bb035e00bc01d807d14862d1c15a80c7016e1afa03ec005150500ee0028fb900c60c7c26b80fd085213b401d8d6f013e0cbc6a7402f800a116c03e8f730ff100b600c8011000a01943c2802f1bca00f420c802c805f00bc0328785002218b40028dd1001a184c86b87f90d7e1064832866f052e03cc93382d525260bd424e810b145d00be032878f0dfe0034010858d13aa136401787550cde0a5c625926705ea03e2017c005172200140cd9075141100b60028dd10c2627548da86be804300bc01084f7005a0044309899d126a228c51080ae805b00b4042802109ee00640da805512a200f400685230ef624d44af85a109021d82042c005132224e40da8899036a254401084f721ae) (ReplayFast.packedGroup 6 0x16540464017809e01f40928021008e005c0da8003055a076c0338037009a16440454037806e0162033c03700b2011c3258821036a000c30a807d024a00dc04080210b22005c15681db0a323084035838d011219341d181f7007e020405686570d7a1384017805300ce034c05c8b9d1326479411980c080d7100c1ff806b008901f607c8047836a00dc040800300a600bc023805080b300bc15e8052808f02240238056804b37fc7fc400b801601440058059014e09bc035861700fa03cc012407d819e015c2b18ca280d7018c01d4025814e020405f86bf0dee03b2005c0630016003c39f80dd004a0d3c03580ce804b000c040819d017a02fc059400b8c9646c400586851f821d1401281ef0279002e05d80892362018c067806b00fa0294065808522fa1d140ba81b101ce038c5a2862b052a034c161800b01b2185c05c407d8042015c03e8595003501f605f808900fa00ec017801b00a62ecc125406b811201ac00140bb8cde04b2059c021011202ea012c025047501ae0408057003601ac017406380c602cc4d48018816702cc031c62b00c6101406880ff0f2a09e401cc03903c903463158063080a006478189430cba297203bc61701ad004602784d700760ffc30b805309a600fc26c804d0022191c25c805700ee000c06881b513ee006a068c5a1011b06d400d4077807629cc3ea40118cc602c402482b500a5001e02780690162168c01b91b113da029c13780d1001206dc00886630cbe01dc1578397239a0a046008029000e1adc2074077806e02c400886630cbe32b40348009011a04dc09280b10b46007c3258077154a18a45bb840e80ef0084067809700ed034600080de816303ec028864b006e00445428053009e03dc01d84bd0c2e191c05880fd0cae03d406840fd8c9600dc0088a8500e6034207dc037187903de059806881eb094437f86e101e901ce15d805280d301cc034865f000600dc4a381ac80d303dc0268ab900a203443258a8500a6094415d804f0c8e000c30a80e900d200ea07bc04f097e2ae402880d10c962a1402982510576191c0018615157503d6898873481af12f48a540b1806e035c058401f8cbe00dc00f40eb855e0ab4092804f03b6022a068c037003501ce0088037804206d400180eb026e013c092864b00e6171c01b88c501ea03f4068805081d701cc269826b02cd01ce0da80030c9601c40398a9d009a03dc00b83a70042146402782af026e06cc1568c1d03b60dac0a480eb17b2011207bc04f01ee2a74028803f004203ec8bb805281f701340da80030a32015c159856f037a076c3ba8765029103de0278125153a01340da800301ee0082068c04d0076032406840f7871603dc07d8063007629cc0d440fb807e03ac0228469096501ce039804e81f3005c1574073804201cc54e804c80e706d4001838b01f2005c03980fa81fb08a400c40fb819e00ec1ff83a3019216441578057024a281c67740f98006033c28b805101ee025c2ab85da81ef01441f5803e81af163406b81b5187903d604884d90b5a29fc0d981af005626fc00c407780ee0132079c01b0b360142011c0cf00061574011854f0aad03ae01f84dd008903461ff87268073181401c40c5820a419204dc59d045900264d48008807300e45b9408f8992117a045c4bf0be1020604580e90101022e01784cd0099020601784cb007501f60ce80d2802f01f4074807d036a000c04080170586153c0628019011628cc114408b8c2a023a03ec081035e46c40d982b3011604dc01585a70032240403e83451c65022e04081b30566458c02b808b002e169c00c8ae3027a44fc13d827d01363d5c256834b122d026e4f2821d01a20742047c0890171022e040864b0b4e46c48b182b3036a2a74571813d0d3209ec047821d011638cc00c91ed069a3daa047c2150135020604080210c8a0aac00b82c30a9e06d400186150b2202e46e0808f041e28ea040c0210556076c00b80eb036a3704001804f0102146401f804d071605243b3876b0e5a1c3c38d8efd008a018c01d80c907fe091420a84f9035503ae00b854f0042191416180eb036a000c0628615017103ae0da803d0a9e00843228003028e164405cc03f00a622c4017401798460b642d3866d03f609a48d880b904920084075866d001e000c32589c9002e03242d38ab9001e000c2a7901d0ebe1bfc076c0531aca00ba075c00f000619b42f285c10199037e04b8ea88007000c5d6409b8006026a04cc003013100ce00180328097000c02540b3800602ca06ec00301d9025600180948147000c05140098006002206cc0031081035e001839081a7000c08d40cf80062eda066c00315cd03260018aa8818f000c54d40c5800622da061c003107902fe0018498817b000c0fc40b78006111a058c003066502be00185268157000c26f40a9800605f2053c00302f102860018c36813f000c27d409780061f2a049c0032085023e00182f6811b000c71340898006481a042c00315e902060018b0280f7000c3df407180062252033c003112101960018a3480c3000c5b1405f80062bb202ec0031309015e00189a280ab000c4ff405380062a4a028c003177d01360018b1c8093000c525404580062dd201fc003173500ee0018b54806b000c40c402f800624a2016c00313e1008e001893e8043000c5de401f8006)) (q (ReplayFast.packedGroup 5 0x460368048800f002c00285cf21ae004c0088003004206740408007001e006c02b8bdf0091004e01d84c90099003e02b803b001e013400281b5000615bc005924701360ffc027400f801e185c01d400f801e015c01780810016026402482b9015200142e780370d5a1bcc0da804b0005003e0058087254e02444c1800f061600a4013801d14f9003e03a82d2800b014400a800f003e1f4400f800b20ca03bc86b854f004a2d0402a805d00c200141fe800324ce004c20b40258076007c005906501de153c00d8057008a001462c800324ce004e39786f321ea031406740058016067400f906500e219bc2d181b102ea00040708c9f093a4a4c41880050025007e00f800b0cde153c83292670c564a4c7b8829303ca114c7a1401f801601e40ce400f802a002c028854f003e067443b800f0bc5007e0288015003e0054028802500722082012c00b00a2153c00784f324ca434c01080150076000c1a08025005a019402f81dd062a3a42012c02100a2003c001800b248e0ff4047804c803f003c005819d0a9e001c2f14015852e002a008c19d1a5603548fa809d012e19da005c01100a200ec00a802f00a6185c00a8081002200dc15e80f1003e011c005826f014e009402b8855028209e4608402585860abc092801501020094022401f806e02a454c86f71ace015a00ac03700d6007c029803b009a185c2648015003601cc010808919060b0c01980eb009100ce0298015003601cc010808900de1b841288be4802b014c00b804901520ad453086f300ae0054010913b00cd007e00f801100d600dc00c802100fa033c04b85c50066029c13780c700ae329c03b8563070e43da03ec01923ea000c019802100ae2f7c00d401f803e012203bc5a9160236f2035c01100a1007e00f80b0802b15bc03340118022005c02480110b4e005c03580770cda171c05a901b08fa063400a407780d6013c00881b50006005c0548053007600cc539804d056a2ab2035c04f002206d40a38003002e030c054803701021b04388803b005e0ffc09480f100ee02541108879070e0c34064845b05bd0046029801100d60214007873f028e006c02b824d007602a401b807f00f9021600d808900a6435c01b803b00ae0b0401f407f897a013a035c0bf015e13640354011802202fc02b8037009a014c00d803b005e01fc8be8085001e034c83a86f717de2eca042c04d00fe014c126803b006e000c06489c10a6a1b842fd806e8023015c01b804d00a6006c01d84c9049a185c00d801100d602a4057807d81263c4a035c64b01f601a432f8fe080cf06d40014037806e000c2c880208017011c00540378042) (q (ReplayFast.packedGroup 4 0x10c00583490055002e001800914ea00c40f280e5045d002600180070c4a0a4c14781891c39001e0018585003100167f68003800a000c004801880070014003800d0036005c024800f005e004401f8063008a0204001861500b2002c026859d01521abc7b79245009d00360fb800f0019004600c8005129a0044007c069000a0064005800f008200fa007c00f00d2012415a80a9000a000c005804d00c601142ac874b002611a4619804e8027066c0074011801a002c0078007002e00bc00380c3016e000c30a80810152195c37f800703220284173400f800e014a006c00b005e006c026800700a6000c30a91eb0eda093402b400b81d20012003c00500c6067401e800900060a5c4dc91450152001c14e809f019e145c06680ab010210fa003c54f052e00140ce800905ba018c00384070016008c2e280971da1002e292805a800f0a5c002914513720674041804f00ea00d4051807a800b002c0028057000e158c2b780cf001a000a003c057000a003c00d824f0016499400380110006434c6318049142a0082008c00b052e067400285cf0002025a003c00b052e067400780050b9e004c9048007000206c44dc85cb03da024c74c4007801e001400592650076185c02b801b000e434c63180a90021004e005829700ae00140078ac50035) (ReplayFast.packedGroup 1 0x60a6400180070686000c00c80db0cbe3fac00280090346000453a8f7115e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31932 : (runProg 6 (evenMask 217) (s31932,get4 s31932 0) p31932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h82 h84 h90 h91 h94 h99 h104 h109 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s31932 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4249 u63 63) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1098 u18 18),(R (R Z5297 u63 63) u127 127),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u57 Z2091 57),Z6092,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2947 57),Z7184,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z268,(R (R Z4707 u63 63) u127 127),Z268,Z268⟩,⟨(R u91 Z1374 91),Z5641,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u12 Z2261 12),Z6460,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3333,(R Z7593 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z488 u76 76),Z5018,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1695 65),Z5735,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2475 u64 64),Z6760,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3620⟩,⟨⟨(R u7 Z725 7),(R Z5173 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 Z1853 99),(R Z5829 u109 109),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2735,(R Z6922 u28 28),Z2735,Z2735⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4428,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1132 7),(R Z5517 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2164,(R Z6176 u80 80),Z2164,Z2164⟩,⟨(R u121 Z3046 121),Z7268,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4919 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1450,(R (R Z5662 u63 63) u127 127),Z1450,Z1450⟩,⟨(R Z2293 u76 76),Z6524,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3388,(R Z7683 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5052 u117 117),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1744,Z5754,Z1744,Z1744⟩,⟨(R u121 Z2541 121),(R Z6819 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3690⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5856 u63 63) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 Z2792 62),(R Z6993 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4508,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1171 71),(R (R Z5571 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u99 Z2217 99),Z6260,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7341 u116 116),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z4968,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1521 u26 26),(R (R Z5692 u63 63) u127 127),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u62 Z2358 62),(R Z6656 u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3472,(R Z7744 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1763,(R (R Z5773 u63 63) u127 127),Z1763,Z1763⟩,⟨Z2620,(R Z6861 u116 116),Z2620,Z2620⟩,Z3741⟩,⟨⟨(R Z942 u27 27),Z5245,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1971 u104 104),Z5930,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2857,(R Z7043 u28 28),Z2857,Z2857⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4620 u63 63) u127 127),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1212,Z5614,Z1212,Z1212⟩,⟨Z2245,(R Z6336 u80 80),Z2245,Z2245⟩,⟨(R u126 Z3202 126),(R Z7464 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4990 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5711,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2405,Z6723,Z2405,Z2405⟩,⟨Z3534,(R Z7811 u104 104),Z3534,Z3534⟩⟩,⟨⟨Z687,(R Z5148 u84 84),Z687,Z687⟩,⟨Z1818,Z5799,Z1818,Z1818⟩,⟨Z2672,Z6892,Z2672,Z2672⟩,Z3799⟩,⟨⟨Z1044,Z5270,Z1044,Z1044⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6016,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2908,(R Z7126 u116 116),Z2908,Z2908⟩,(R (R (R Z4185 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4380,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1102 u18 18),(R (R Z5302 u63 63) u127 127),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u121 Z2119 121),Z6108,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2956 121),(R (R Z7200 u80 80) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z288,(R Z4716 u117 117),Z288,Z288⟩,⟨(R u91 Z1384 91),(R Z5647 u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2271,Z6480,Z2271,Z2271⟩,⟨Z3353,(R Z7607 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z5028 u63 63) u127 127),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u65 Z1703 65),Z5740,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2481,Z6775,Z2481,Z2481⟩,Z3639⟩,⟨⟨(R u71 Z748 71),(R Z5178 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1876,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1876,Z1876⟩,⟨Z2744,(R (R Z6936 u28 28) u80 80),Z2744,Z2744⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4465 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1141 7),Z5530,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2175,(R Z6196 u28 28),Z2175,Z2175⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R Z7285 u104 104) u116 116),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4925,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1472,(R Z5668 u117 117),Z1472,Z1472⟩,⟨Z2308,(R Z6536 u28 28),Z2308,Z2308⟩,⟨Z3428,(R Z7696 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z609,(R (R Z5056 u63 63) u127 127),Z609,Z609⟩,⟨Z1751,Z5759,Z1751,Z1751⟩,⟨(R Z2556 u117 117),Z6828,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3707⟩,⟨⟨(R u65 Z849 65),Z5229,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,Z5860,Z1931,Z1931⟩,⟨(R u126 Z2815 126),(R (R Z6999 u28 28) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4056⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4528,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1182,(R (R Z5585 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2222,Z6284,Z2222,Z2222⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7393 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4975 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1577 u63 63),(R (R Z5697 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 Z2365 62),(R Z6676 u104 104),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3503,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z654,(R Z5133 u84 84),Z654,Z654⟩,⟨(R u99 Z1794 99),(R (R Z5782 u63 63) u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2652,(R (R Z6876 u104 104) u116 116),Z2652,Z2652⟩,Z3758⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5254 u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1975,Z5964,Z1975,Z1975⟩,⟨(R (R Z2875 u117 117) u127 127),Z7062,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4644 u109 109),Z194,Z194⟩,⟨Z1224,Z5623,Z1224,Z1224⟩,⟨(R u12 Z2249 12),Z6404,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u126 Z3302 126),(R Z7476 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4995,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1637,(R (R Z5716 u63 63) u127 127),Z1637,Z1637⟩,⟨Z2432,(R Z6733 u80 80),Z2432,Z2432⟩,⟨Z3589,(R (R Z7835 u104 104) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5153 u84 84) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1832,(R (R Z5806 u63 63) u127 127),Z1832,Z1832⟩,⟨Z2676,Z6897,Z2676,Z2676⟩,Z3806⟩,⟨⟨Z1051,Z5275,Z1051,Z1051⟩,⟨Z2042,Z6032,Z2042,Z2042⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7147 u104 104),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4400,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1109 82),(R Z5308 u117 117),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2136,Z6127,Z2136,Z2136⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u122 122),(R Z7225 u116 116),(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R u121 (R Z2964 u89 89) 121) u122 122)⟩⟩,⟨⟨Z293,(R (R Z4729 u63 63) u127 127),Z293,Z293⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R Z5651 u63 63) u127 127),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2279,(R Z6493 u28 28),Z2279,Z2279⟩,⟨Z3373,(R Z7644 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z550 12),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1724,(R (R Z5746 u63 63) u127 127),Z1724,Z1724⟩,⟨(R (R Z2505 u80 80) u104 104),(R (R Z6783 u28 28) u80 80),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,Z3663⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1893,(R (R Z5842 u63 63) u127 127),Z1893,Z1893⟩,⟨(R u62 Z2777 62),Z6965,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4476,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1148 7),(R Z5547 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2185 u122 122),Z6224,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7298 u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4930,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1497 u94 94),(R Z5676 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2318,(R (R Z6564 u28 28) u116 116),Z2318,Z2318⟩,⟨Z3446,(R (R Z7725 u104 104) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z625,(R Z5067 u84 84),Z625,Z625⟩,⟨Z1755,(R (R Z5764 u109 109) u117 117),Z1755,Z1755⟩,⟨(R Z2582 u18 18),(R Z6840 u28 28),(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3713⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z5235,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1940,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1940,Z1940⟩,⟨Z2825,Z7024,Z2825,Z2825⟩,Z4080⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z4551 u63 63) u127 127),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1197,Z5593,Z1197,Z1197⟩,⟨(R u99 Z2226 99),(R Z6304 u80 80),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u62 Z3191 62),(R Z7428 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4980,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1581,(R Z5703 u117 117),Z1581,Z1581⟩,⟨(R u126 Z2388 126),Z6692,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3512,(R (R Z7768 u28 28) u116 116),Z3512,Z3512⟩⟩,⟨⟨Z661,(R Z5138 u84 84),Z661,Z661⟩,⟨(R u99 Z1803 99),Z5786,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u99 Z2658 99),(R Z6883 u116 116),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3762⟩,⟨⟨Z989,(R Z5260 u109 109),Z989,Z989⟩,⟨(R u7 Z1986 7),Z5980,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2882,(R Z7078 u80 80),Z2882,Z2882⟩,(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4660 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1231 u84 84),Z5632,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2253,Z6428,Z2253,Z2253⟩,⟨(R u126 Z3306 126),(R (R Z7486 u80 80) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u12 Z453 12),(R Z5004 u109 109),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5725 u109 109),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6744,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3610,(R Z7845 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z710 7),(R Z5158 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1836,Z5814,Z1836,Z1836⟩,⟨Z2680,(R Z6902 u80 80),Z2680,Z2680⟩,Z3824⟩,⟨⟨(R Z1073 u117 117),Z5283,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2052,(R Z6044 u80 80),Z2052,Z2052⟩,⟨(R u57 Z2935 57),Z7159,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4416,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1118,(R (R Z5312 u63 63) u127 127),Z1118,Z1118⟩,⟨Z2160,(R Z6152 u104 104),Z2160,Z2160⟩,⟨Z3018,(R Z7254 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z297,(R Z4907 u84 84),Z297,Z297⟩,⟨(R u91 (R u90 Z1424 90) 91),Z5656,(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨Z2289,Z6512,Z2289,Z2289⟩,⟨Z3382,(R Z7651 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z5041 u63 63) u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1739,Z5750,Z1739,Z1739⟩,⟨(R u57 Z2512 57),(R Z6813 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3674⟩,⟨⟨(R u12 Z775 12),(R (R Z5187 u84 84) u117 117),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1898,(R (R Z5851 u63 63) u127 127),Z1898,Z1898⟩,⟨(R u62 Z2786 62),(R Z6980 u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3875⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4488,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u71 Z1163 71),(R Z5559 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2189,Z6244,Z2189,Z2189⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7322 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4935,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u62 Z1510 62),(R Z5684 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2348,Z6592,Z2348,Z2348⟩,⟨Z3454,(R Z7732 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z637,(R (R (R Z5114 u63 63) u84 84) u127 127),Z637,Z637⟩,⟨Z1759,Z5768,Z1759,Z1759⟩,⟨(R u82 Z2596 82),(R (R Z6846 u28 28) u116 116),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3735⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z5241,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1948,(R Z5869 u117 117),Z1948,Z1948⟩,⟨Z2848,(R Z7032 u116 116),Z2848,Z2848⟩,Z4100⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4576 u117 117),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1203,(R Z5604 u117 117),Z1203,Z1203⟩,⟨Z2238,(R Z6328 u80 80),Z2238,Z2238⟩,⟨(R u126 Z3195 126),(R (R Z7449 u28 28) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z387,Z4985,Z387,Z387⟩,⟨(R u91 Z1591 91),(R (R Z5707 u63 63) u127 127),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u126 Z2394 126),Z6708,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3524,(R Z7806 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z675,(R (R Z5144 u84 84) u117 117),Z675,Z675⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5790 u109 109),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2668,Z6888,Z2668,Z2668⟩,Z3778⟩,⟨⟨(R (R Z996 u18 18) u28 28),Z5265,(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R u7 Z1997 7),Z5996,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2897,Z7103,Z2897,Z2897⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4684,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5636,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u12 Z2257 12),(R Z6444 u116 116),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3320,(R Z7588 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z5011 u63 63) u127 127),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u1 Z1666 1),(R Z5730 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2459,Z6751,Z2459,Z2459⟩,⟨Z3616,(R Z7851 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1843 u35 35),(R Z5820 u109 109),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2684,Z6911,Z2684,Z2684⟩,Z3829⟩,⟨⟨Z1078,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1078,Z1078⟩,⟨Z2056,Z6060,Z2056,Z2056⟩,⟨(R u57 Z2940 57),Z7169,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4251 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1099 u18 18),(R Z5299 u117 117),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u57 Z2095 57),(R Z6096 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2948 57),(R (R Z7192 u28 28) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z269,(R (R Z4708 u63 63) u127 127),Z269,Z269⟩,⟨(R u91 Z1375 91),(R (R Z5642 u63 63) u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u12 Z2262 12),Z6464,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3335,(R Z7594 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z493,Z5019,Z493,Z493⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5736,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2477 u64 64),(R Z6762 u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3632⟩,⟨⟨(R u71 Z742 71),(R Z5175 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1859,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1859,Z1859⟩,⟨Z2740,Z6926,Z2740,Z2740⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4440 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1135 7),Z5518,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2166,Z6184,Z2166,Z2166⟩,⟨(R u121 Z3047 121),(R Z7270 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1459,Z5663,Z1459,Z1459⟩,⟨(R Z2294 u76 76),(R Z6527 u116 116),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3390,(R Z7687 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1746,Z5755,Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z6823,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3691⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1924,(R Z5857 u117 117),Z1924,Z1924⟩,⟨(R u126 Z2809 126),(R Z6995 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3881⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4511 u63 63) u127 127),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u71 Z1172 71),(R (R Z5576 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2219,Z6272,Z2219,Z2219⟩,⟨Z3124,(R Z7356 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z338 7),Z4969,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1553,Z5693,Z1553,Z1553⟩,⟨(R u62 Z2360 62),Z6664,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3498,(R (R Z7746 u28 28) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R Z651 u109 109),(R Z5127 u84 84),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1764,(R Z5775 u117 117),Z1764,Z1764⟩,⟨Z2626,(R Z6869 u104 104),Z2626,Z2626⟩,Z3750⟩,⟨⟨(R Z943 u27 27),(R (R Z5246 u63 63) u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1972 u104 104),Z5942,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2858,Z7049,Z2858,Z2858⟩,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4624 u109 109),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1217,Z5615,Z1217,Z1217⟩,⟨(R u12 Z2246 12),(R Z6340 u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u126 Z3207 126),(R Z7465 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4991,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5712,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2423,Z6725,Z2423,Z2423⟩,⟨Z3545,(R Z7813 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5150 u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1829,Z5800,Z1829,Z1829⟩,⟨Z2673,Z6893,Z2673,Z2673⟩,Z3801⟩,⟨⟨Z1046,Z5271,Z1046,Z1046⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6020,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2913,(R Z7133 u28 28),Z2913,Z2913⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4384,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z1103 82),(R Z5303 u117 117),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u121 Z2123 121),(R Z6112 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2958 121),Z7216,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z289,(R (R (R Z4719 u63 63) u117 117) u127 127),Z289,Z289⟩,⟨(R u91 Z1387 91),(R Z5648 u117 117),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2273,Z6484,Z2273,Z2273⟩,⟨Z3357,(R Z7610 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5029 u109 109),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u65 Z1704 65),Z5741,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2501 u104 104),(R Z6777 u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3641⟩,⟨⟨(R u71 Z749 71),(R (R Z5179 u84 84) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1879,(R Z5835 u109 109),Z1879,Z1879⟩,⟨Z2745,(R Z6940 u80 80),Z2745,Z2745⟩,Z3862⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4467 u63 63) u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1143 7),(R Z5534 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,Z6200,Z2177,Z2177⟩,⟨(R u121 (R u91 Z3060 91) 121),(R Z7288 u116 116),(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4926,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1487,Z5670,Z1487,Z1487⟩,⟨Z2310,(R Z6548 u28 28),Z2310,Z2310⟩,⟨Z3437,(R Z7710 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z620,(R Z5059 u84 84),Z620,Z620⟩,⟨Z1752,(R (R Z5760 u63 63) u127 127),Z1752,Z1752⟩,⟨Z2560,(R Z6829 u28 28),Z2560,Z2560⟩,Z3708⟩,⟨⟨(R u65 Z853 65),Z5232,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1934,(R (R Z5861 u63 63) u127 127),Z1934,Z1934⟩,⟨(R u126 Z2816 126),(R Z7011 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4068⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4532,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1189,(R (R Z5586 u63 63) u127 127),Z1189,Z1189⟩,⟨(R u99 Z2223 99),(R Z6288 u116 116),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7412 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4977,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1578 u27 27) u63 63),Z5699,(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R u62 Z2367 62),(R Z6680 u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3505,(R (R Z7764 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z655,(R Z5135 u84 84),Z655,Z655⟩,⟨(R u99 Z1796 99),(R Z5783 u117 117),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u99 Z2655 99),(R Z6877 u104 104),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3759⟩,⟨⟨Z976,Z5256,Z976,Z976⟩,⟨(R Z1976 u104 104),Z5968,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2876 u127 127),Z7064,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4140 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4645 u63 63) u109 109) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1228,(R (R Z5624 u63 63) u127 127),Z1228,Z1228⟩,⟨Z2250,Z6408,Z2250,Z2250⟩,⟨(R u126 Z3303 126),(R (R Z7479 u80 80) u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z431 65),Z5000,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1639,Z5718,Z1639,Z1639⟩,⟨Z2434,Z6735,Z2434,Z2434⟩,⟨Z3591,Z7837,Z3591,Z3591⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5155 u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1833,(R (R Z5810 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2677,Z6898,Z2677,Z2677⟩,Z3808⟩,⟨⟨Z1054,(R (R Z5276 u63 63) u127 127),Z1054,Z1054⟩,⟨Z2044,Z6036,Z2044,Z2044⟩,⟨(R Z2928 u104 104),Z7148,(R Z2928 u104 104),(R Z2928 u104 104)⟩,(R Z4221 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4408 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1112,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1112,Z1112⟩,⟨Z2147,Z6128,Z2147,Z2147⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7244,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z294,(R (R Z4731 u63 63) u127 127),Z294,Z294⟩,⟨(R u91 (R Z1391 u89 89) 91),(R (R Z5652 u63 63) u127 127),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2280,(R Z6495 u28 28),Z2280,Z2280⟩,⟨Z3376,(R Z7646 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u12 Z551 12),Z5036,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1726,(R Z5747 u117 117),Z1726,Z1726⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z6789 u80 80),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,Z3665⟩,⟨⟨(R u12 Z771 12),(R Z5184 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1894,Z5844,Z1894,Z1894⟩,⟨(R u62 Z2780 62),(R Z6972 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4477,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1149 7),(R (R Z5550 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2186 u122 122),(R Z6228 u116 116),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7301 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4932,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1498 u89 89) u94 94),Z5678,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨Z2319,(R Z6568 u28 28),Z2319,Z2319⟩,⟨Z3447,(R Z7728 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z626,(R Z5071 u84 84),Z626,Z626⟩,⟨Z1756,(R Z5765 u109 109),Z1756,Z1756⟩,⟨(R Z2584 u18 18),(R (R Z6843 u28 28) u104 104),(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3716⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z5236,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1942,Z5866,Z1942,Z1942⟩,⟨Z2826,(R Z7025 u116 116),Z2826,Z2826⟩,Z4084⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4560 u109 109),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1200,Z5596,Z1200,Z1200⟩,⟨(R u99 Z2230 99),(R Z6308 u80 80),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u62 Z3192 62),(R Z7430 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4981,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1584 91),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u126 Z2390 126),(R Z6696 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3515,(R Z7792 u116 116),Z3515,Z3515⟩⟩,⟨⟨Z663,(R (R Z5140 u84 84) u109 109),Z663,Z663⟩,⟨(R u99 Z1805 99),(R (R Z5787 u63 63) u127 127),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u99 Z2659 99),Z6884,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3763⟩,⟨⟨(R (R Z992 u18 18) u28 28),Z5261,(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R u7 Z1987 7),Z5984,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2884,(R (R Z7080 u80 80) u116 116),Z2884,Z2884⟩,(R (R Z4160 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4665,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1232,Z5633,Z1232,Z1232⟩,⟨Z2254,(R Z6432 u104 104),Z2254,Z2254⟩,⟨(R Z3315 u127 127),(R (R Z7488 u80 80) u116 116),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u90 Z472 90),Z5006,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5726 u109 109),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2452 u127 127),(R Z6746 u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3611,(R (R Z7846 u104 104) u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z713 7),(R Z5163 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1837,(R (R Z5815 u63 63) u127 127),Z1837,Z1837⟩,⟨Z2681,Z6905,Z2681,Z2681⟩,Z3825⟩,⟨⟨(R Z1074 u117 117),(R (R Z5284 u63 63) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2053,Z6052,Z2053,Z2053⟩,⟨(R u57 Z2936 57),(R Z7163 u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4419 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z1121 82),Z5511,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2161,Z6160,Z2161,Z2161⟩,⟨(R u57 Z3020 57),(R (R Z7255 u28 28) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z298,(R Z4910 u84 84),Z298,Z298⟩,⟨(R u91 Z1427 91),Z5657,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2290 u76 76),(R Z6513 u104 104),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3384,(R Z7665 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z5046 u63 63) u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1740,(R (R Z5751 u63 63) u127 127),Z1740,Z1740⟩,⟨(R u57 Z2516 57),Z6814,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3675⟩,⟨⟨(R u12 Z777 12),(R (R Z5188 u84 84) u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1919 u109 109),(R (R Z5852 u63 63) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u62 Z2787 62),Z6986,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4492,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1165 71),(R (R Z5562 u109 109) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2210 u35 35),Z6248,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7333 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z334,(R (R Z4936 u63 63) u127 127),Z334,Z334⟩,⟨(R u62 Z1515 62),(R Z5685 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2351 62),(R Z6596 u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3456,(R (R Z7739 u28 28) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z646,(R Z5120 u84 84),Z646,Z646⟩,⟨Z1760,Z5769,Z1760,Z1760⟩,⟨(R u82 Z2605 82),Z6857,(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3737⟩,⟨⟨Z917,Z5242,Z917,Z917⟩,⟨Z1949,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1949,Z1949⟩,⟨(R Z2849 u63 63),(R Z7036 u116 116),(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨Z164,(R (R Z4587 u63 63) u127 127),Z164,Z164⟩,⟨Z1205,(R (R Z5607 u63 63) u127 127),Z1205,Z1205⟩,⟨Z2242,(R (R Z6329 u80 80) u104 104),Z2242,Z2242⟩,⟨(R u126 Z3197 126),(R (R Z7450 u28 28) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4986,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1603 u127 127),Z5708,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2401,Z6713,Z2401,Z2401⟩,⟨Z3528,(R Z7808 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z676,(R Z5145 u84 84),Z676,Z676⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5792 u109 109) u117 117),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2669,Z6889,Z2669,Z2669⟩,Z3780⟩,⟨⟨Z1023,Z5266,Z1023,Z1023⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6000,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R Z2899 u64 64),(R Z7105 u116 116),(R Z2899 u64 64),(R Z2899 u64 64)⟩,(R Z4177 u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z4689 u63 63) u127 127),Z247,Z247⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z5637 u63 63) u127 127),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u12 Z2258 12),Z6448,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3322,(R Z7589 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z484,(R Z5013 u109 109),Z484,Z484⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2461,Z6753,Z2461,Z2461⟩,Z3617⟩,⟨⟨(R u7 Z720 7),(R (R Z5169 u84 84) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1844,(R Z5821 u109 109),Z1844,Z1844⟩,⟨Z2685,(R Z6912 u104 104),Z2685,Z2685⟩,Z3830⟩,⟨⟨Z1079,(R Z5294 u117 117),Z1079,Z1079⟩,⟨Z2083,(R Z6064 u28 28),Z2083,Z2083⟩,⟨(R u57 Z2942 57),(R Z7172 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4243⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4252 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1100,Z5300,Z1100,Z1100⟩,⟨(R u121 Z2112 121),Z6100,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2954 121),(R Z7193 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z270,(R Z4711 u117 117),Z270,Z270⟩,⟨(R u91 Z1376 91),(R Z5643 u117 117),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2269,Z6472,Z2269,Z2269⟩,⟨Z3337,(R (R Z7595 u28 28) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z5020 u63 63) u127 127),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5737 u63 63) u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2479 u64 64),Z6763,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3633⟩,⟨⟨(R u71 Z745 71),(R Z5176 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5832 u109 109) u117 117),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2741,Z6928,Z2741,Z2741⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4448,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1137 7),Z5519,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2171,Z6188,Z2171,Z2171⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7278 u104 104),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4923,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1461,Z5665,Z1461,Z1461⟩,⟨Z2299,(R Z6528 u116 116),Z2299,Z2299⟩,⟨Z3425,(R Z7693 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z599,Z5054,Z599,Z599⟩,⟨Z1749,(R Z5757 u117 117),Z1749,Z1749⟩,⟨(R u121 Z2547 121),(R Z6824 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3694⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5222,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1925,(R Z5858 u117 117),Z1925,Z1925⟩,⟨(R u126 Z2812 126),(R (R Z6996 u28 28) u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4516,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1174 71),(R (R Z5580 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u99 Z2220 99),(R Z6276 u104 104),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7360 u28 28) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4971 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1555,Z5695,Z1555,Z1555⟩,⟨(R u62 Z2362 62),(R Z6668 u116 116),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3500,(R (R Z7754 u28 28) u104 104),Z3500,Z3500⟩⟩,⟨⟨Z652,(R Z5128 u84 84),Z652,Z652⟩,⟨(R u99 Z1792 99),Z5777,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2631,(R Z6872 u116 116),Z2631,Z2631⟩,Z3754⟩,⟨⟨(R u91 Z958 91),Z5247,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1973 u104 104),Z5956,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7051 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4628 u109 109),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1222,(R (R Z5616 u63 63) u127 127),Z1222,Z1222⟩,⟨Z2247,(R (R Z6344 u80 80) u116 116),Z2247,Z2247⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z7474 u80 80) u104 104),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4992,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5713 u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2425 u63 63),(R Z6726 u104 104),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3547,(R Z7815 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5151 u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1830,(R (R Z5801 u63 63) u127 127),Z1830,Z1830⟩,⟨Z2674,Z6895,Z2674,Z2674⟩,Z3803⟩,⟨⟨Z1047,(R Z5273 u117 117),Z1047,Z1047⟩,⟨(R u71 Z2023 71),(R Z6024 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2925 u104 104) u116 116),Z7141,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4392 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1105,(R (R Z5306 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u121 Z2125 121),Z6120,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2959 121),(R Z7217 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z291,(R (R (R Z4720 u63 63) u117 117) u127 127),Z291,Z291⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2274,(R Z6488 u116 116),Z2274,Z2274⟩,⟨Z3359,(R (R Z7625 u104 104) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u12 Z547 12),(R Z5033 u109 109),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1712,(R (R Z5742 u63 63) u127 127),Z1712,Z1712⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z6780 u80 80),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,Z3656⟩,⟨⟨(R u71 Z751 71),(R Z5180 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1885,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1885,Z1885⟩,⟨Z2772,(R Z6942 u80 80),Z2772,Z2772⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4468 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),(R (R Z5541 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2180,Z6212,Z2180,Z2180⟩,⟨Z3071,Z7289,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z324 71),Z4927,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1495 u89 89) u94 94),(R (R Z5671 u63 63) u127 127),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2313,(R (R Z6552 u28 28) u104 104),Z2313,Z2313⟩,⟨Z3443,Z7719,Z3443,Z3443⟩⟩,⟨⟨Z621,(R Z5063 u84 84),Z621,Z621⟩,⟨Z1753,(R Z5761 u109 109),Z1753,Z1753⟩,⟨Z2572,Z6835,Z2572,Z2572⟩,Z3710⟩,⟨⟨(R u65 Z856 65),Z5233,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,(R (R Z5862 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u126 Z2818 126),(R Z7014 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4069⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4540 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1193,Z5588,Z1193,Z1193⟩,⟨(R u99 Z2224 99),Z6292,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u62 Z3181 62),(R (R Z7413 u28 28) u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4978 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1579 u27 27) u63 63),Z5700,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R u62 Z2368 62),(R (R Z6684 u104 104) u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3506,(R (R Z7766 u28 28) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z657,(R Z5136 u84 84),Z657,Z657⟩,⟨(R u99 Z1797 99),(R Z5784 u117 117),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u99 Z2656 99),(R Z6879 u116 116),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3760⟩,⟨⟨Z977,(R (R Z5257 u63 63) u127 127),Z977,Z977⟩,⟨Z1977,(R Z5969 u80 80),Z1977,Z1977⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7070 u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1229 u84 84),(R Z5625 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u12 Z2251 12),(R Z6412 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u126 Z3304 126),(R (R Z7484 u80 80) u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z5001 u63 63) u127 127),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5723,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6737,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3599,(R Z7838 u116 116),Z3599,Z3599⟩⟩,⟨⟨Z705,(R (R (R Z5156 u63 63) u84 84) u127 127),Z705,Z705⟩,⟨Z1834,(R Z5812 u117 117),Z1834,Z1834⟩,⟨Z2678,(R Z6899 u116 116),Z2678,Z2678⟩,Z3820⟩,⟨⟨Z1070,Z5278,Z1070,Z1070⟩,⟨Z2046,Z6040,Z2046,Z2046⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7150 u116 116),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩,(R Z4223 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4411,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z1114 82),Z5310,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2157,Z6136,Z2157,Z2157⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7246 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z295,(R (R Z4732 u63 63) u127 127),Z295,Z295⟩,⟨(R u91 (R Z1393 u89 89) 91),Z5653,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2282,(R Z6496 u28 28),Z2282,Z2282⟩,⟨Z3378,(R Z7648 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z553 12),Z5037,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1729,(R Z5748 u117 117),Z1729,Z1729⟩,⟨Z2507,(R (R Z6791 u80 80) u116 116),Z2507,Z2507⟩,Z3671⟩,⟨⟨Z773,(R Z5185 u84 84),Z773,Z773⟩,⟨Z1895,(R (R Z5846 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u62 Z2781 62),Z6976,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4480,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1158 71),Z5557,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2187 u122 122),Z6232,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7303 u80 80),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4933 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1504 62),(R (R Z5679 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2320,Z6580,Z2320,Z2320⟩,⟨Z3451,Z7729,Z3451,Z3451⟩⟩,⟨⟨Z628,(R (R (R Z5072 u63 63) u84 84) u127 127),Z628,Z628⟩,⟨Z1757,(R Z5766 u109 109),Z1757,Z1757⟩,⟨(R Z2585 u18 18),(R Z6844 u28 28),(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3719⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z5237,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1945,(R (R Z5867 u63 63) u127 127),Z1945,Z1945⟩,⟨Z2828,(R (R Z7029 u104 104) u116 116),Z2828,Z2828⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4564,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1201,(R (R Z5597 u63 63) u127 127),Z1201,Z1201⟩,⟨(R u99 Z2233 99),(R (R Z6312 u28 28) u80 80),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u62 Z3193 62),(R (R Z7434 u28 28) u80 80),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4983 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1585 91),Z5705,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u126 Z2391 126),Z6700,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3519,(R Z7794 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z666,(R Z5141 u84 84),Z666,Z666⟩,⟨(R u99 Z1808 99),(R (R Z5788 u63 63) u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R Z2661 u116 116),Z6885,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3775⟩,⟨⟨(R (R Z994 u18 18) u28 28),Z5262,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R u7 Z1992 7),Z5988,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2885,Z7096,Z2885,Z2885⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4671 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1233 u84 84),(R Z5634 u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u12 Z2255 12),Z6436,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3318,(R Z7568 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z473,(R Z5008 u117 117),Z473,Z473⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5728 u109 109) u117 117),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6748,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3613,(R (R Z7848 u104 104) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1838,(R (R Z5816 u63 63) u127 127),Z1838,Z1838⟩,⟨Z2682,(R Z6907 u28 28),Z2682,Z2682⟩,Z3827⟩,⟨⟨(R Z1075 u117 117),(R Z5285 u109 109),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2054,Z6055,Z2054,Z2054⟩,⟨(R u57 Z2938 57),(R (R Z7165 u104 104) u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4237 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4420 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1126 u94 94),(R Z5513 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2162,Z6168,Z2162,Z2162⟩,⟨(R u57 Z3021 57),Z7266,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4913 u84 84) u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u90 Z1433 90),(R Z5659 u117 117),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2291 u76 76),(R Z6516 u104 104),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3385,(R Z7676 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5050 u63 63) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1741,(R (R Z5752 u63 63) u127 127),Z1741,Z1741⟩,⟨(R u57 Z2518 57),(R Z6816 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3677⟩,⟨⟨Z782,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z782,Z782⟩,⟨(R Z1920 u117 117),Z5854,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2789 62),(R Z6987 u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4500 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1167 71),(R Z5563 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2213 u35 35),Z6252,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R Z3120 u122 122),(R Z7338 u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z4966,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 Z1516 62),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2354 62),Z6600,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3458,(R Z7742 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z647 u109 109),(R Z5121 u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1761,Z5771,Z1761,Z1761⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6858 u104 104),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3738⟩,⟨⟨(R Z938 u27 27),(R Z5243 u117 117),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1957,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1957,Z1957⟩,⟨(R Z2850 u63 63),(R Z7038 u80 80),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4112⟩⟩,⟨⟨⟨Z180,Z4593,Z180,Z180⟩,⟨Z1206,Z5610,Z1206,Z1206⟩,⟨Z2243,(R (R Z6332 u80 80) u104 104),Z2243,Z2243⟩,⟨(R u126 Z3198 126),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4987 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1606,(R Z5709 u109 109),Z1606,Z1606⟩,⟨Z2402,(R Z6716 u80 80),Z2402,Z2402⟩,⟨Z3530,(R Z7809 u104 104),Z3530,Z3530⟩⟩,⟨⟨Z683,(R Z5146 u84 84),Z683,Z683⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5793 u109 109),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2670,Z6890,Z2670,Z2670⟩,Z3782⟩,⟨⟨Z1032,(R (R Z5267 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z6008,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2900 u64 64),Z7112,(R Z2900 u64 64),(R Z2900 u64 64)⟩,(R Z4179 u84 84)⟩⟩,⟨⟨⟨Z262,(R (R Z4691 u63 63) u127 127),Z262,Z262⟩,⟨(R u91 Z1372 91),(R Z5639 u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2259,Z6452,Z2259,Z2259⟩,⟨Z3326,(R Z7591 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u90 Z485 90),Z5014,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1692 65),Z5733,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,(R Z6754 u28 28),Z2463,Z2463⟩,Z3618⟩,⟨⟨(R u7 Z722 7),(R (R Z5170 u84 84) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 Z1846 99),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2686,(R Z6917 u80 80),Z2686,Z2686⟩,Z3832⟩,⟨⟨Z1084,Z5295,Z1084,Z1084⟩,⟨(R u57 Z2086 57),Z6068,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2943 57),(R Z7173 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4372,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1101 u18 18),Z5301,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u121 Z2117 121),Z6104,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2955 121),(R Z7198 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z287,(R Z4712 u117 117),Z287,Z287⟩,⟨(R u91 Z1377 91),(R (R Z5646 u63 63) u127 127),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2270,(R Z6476 u104 104),Z2270,Z2270⟩,⟨Z3351,(R Z7596 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u91 Z531 91),Z5026,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5739 u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2480 u64 64),(R Z6774 u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3635⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,(R (R Z5833 u109 109) u117 117),Z1871,Z1871⟩,⟨Z2743,(R Z6934 u80 80),Z2743,Z2743⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4456 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1139 7),(R (R Z5520 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2173,Z6192,Z2173,Z2173⟩,⟨(R u121 Z3058 121),Z7279,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4924,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1471,Z5667,Z1471,Z1471⟩,⟨Z2304,Z6532,Z2304,Z2304⟩,⟨Z3427,(R (R Z7695 u28 28) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z606,(R (R Z5055 u63 63) u127 127),Z606,Z606⟩,⟨Z1750,Z5758,Z1750,Z1750⟩,⟨(R u121 Z2548 121),(R Z6827 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3696⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z5227 u109 109),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1928,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1928,Z1928⟩,⟨(R u126 Z2813 126),(R Z6997 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4524 u109 109),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u71 Z1175 71),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2221,Z6280,Z2221,Z2221⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7390 u104 104) u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4973,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1574 u27 27),Z5696,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u62 Z2364 62),Z6672,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3501,(R (R Z7757 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z653,(R Z5132 u84 84),Z653,Z653⟩,⟨(R u99 Z1793 99),(R (R Z5778 u63 63) u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u99 Z2651 99),(R Z6874 u104 104),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3756⟩,⟨⟨(R u91 Z961 91),Z5252,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1974 u104 104),Z5960,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7056,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4636 u109 109) u117 117),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1223,Z5618,Z1223,Z1223⟩,⟨Z2248,(R Z6348 u80 80),Z2248,Z2248⟩,⟨(R u126 Z3301 126),(R Z7475 u80 80),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4994 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5715,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2427 u63 63),Z6731,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3550,(R Z7817 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5152 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1831,Z5805,Z1831,Z1831⟩,⟨Z2675,(R Z6896 u104 104),Z2675,Z2675⟩,Z3805⟩,⟨⟨Z1049,Z5274,Z1049,Z1049⟩,⟨Z2041,Z6028,Z2041,Z2041⟩,⟨(R Z2926 u116 116),Z7146,(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4396,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1108 82),(R Z5307 u117 117),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z2131 u109 109),Z6124,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2961 121),Z7223,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z292,(R (R Z4727 u63 63) u127 127),Z292,Z292⟩,⟨(R u91 (R Z1389 u89 89) 91),Z5650,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2276,Z6492,Z2276,Z2276⟩,⟨Z3372,(R Z7633 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z548 12),(R Z5034 u109 109),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1723,(R Z5743 u117 117),Z1723,Z1723⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6782 u80 80),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3658⟩,⟨⟨Z762,(R Z5181 u84 84),Z762,Z762⟩,⟨Z1888,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1888,Z1888⟩,⟨(R u62 Z2774 62),(R Z6961 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4472,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1146 7),Z5544,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2183 u122 122),(R Z6216 u104 104),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z3092 u64 64),(R Z7295 u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4929 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1496 u89 89) u94 94),Z5673,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2316,(R Z6560 u28 28),Z2316,Z2316⟩,⟨Z3445,(R Z7723 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z623,(R Z5064 u84 84),Z623,Z623⟩,⟨Z1754,(R Z5762 u109 109),Z1754,Z1754⟩,⟨Z2581,(R Z6837 u116 116),Z2581,Z2581⟩,Z3712⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R Z5234 u63 63) u127 127),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1939,(R Z5863 u117 117),Z1939,Z1939⟩,⟨(R Z2821 u117 117),(R Z7022 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4072⟩⟩,⟨⟨⟨Z141,Z4548,Z141,Z141⟩,⟨Z1195,Z5591,Z1195,Z1195⟩,⟨Z2225,(R Z6300 u80 80),Z2225,Z2225⟩,⟨(R u62 Z3182 62),(R (R Z7421 u80 80) u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4979,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1580 91),(R (R Z5701 u63 63) u127 127),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u126 Z2386 126),(R Z6688 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3509,(R Z7767 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z660,(R (R (R Z5137 u63 63) u84 84) u127 127),Z660,Z660⟩,⟨(R u99 Z1799 99),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2657,(R Z6881 u116 116),Z2657,Z2657⟩,Z3761⟩,⟨⟨Z980,Z5258,Z980,Z980⟩,⟨(R u7 Z1981 7),(R Z5972 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2878,(R Z7076 u80 80),Z2878,Z2878⟩,(R Z4145 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1230 u84 84),(R (R (R Z5631 u63 63) u109 109) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u12 Z2252 12),Z6416,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u126 Z3305 126),(R Z7485 u80 80),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z440,Z5002,Z440,Z440⟩,⟨(R Z1654 u94 94),(R (R Z5724 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6738 u28 28),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3609,(R (R Z7844 u104 104) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5157 u84 84) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1835,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1835,Z1835⟩,⟨Z2679,Z6900,Z2679,Z2679⟩,Z3823⟩,⟨⟨(R Z1072 u117 117),Z5282,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2047,(R Z6043 u80 80),Z2047,Z2047⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7158 u104 104),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩,(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4412,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z1115 82),(R (R Z5311 u63 63) u127 127),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2159,Z6148,Z2159,Z2159⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7253 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z296,(R Z4904 u84 84),Z296,Z296⟩,⟨(R u91 (R u90 Z1421 90) 91),(R Z5655 u109 109),(R u91 (R u90 Z1421 90) 91),(R u91 (R u90 Z1421 90) 91)⟩,⟨Z2285,Z6500,Z2285,Z2285⟩,⟨Z3380,(R (R Z7650 u28 28) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u12 Z555 12),(R Z5038 u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1735,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1735,Z1735⟩,⟨(R u57 Z2509 57),(R Z6808 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3672⟩,⟨⟨Z774,(R (R (R Z5186 u63 63) u84 84) u127 127),Z774,Z774⟩,⟨Z1897,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1897,Z1897⟩,⟨(R u62 Z2783 62),Z6978,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4485,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1161 71),(R (R Z5558 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2188 u122 122),(R Z6236 u80 80),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3116,(R Z7304 u80 80),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z332 71),Z4934,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 Z1509 62),(R Z5680 u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2321,(R Z6584 u104 104),Z2321,Z2321⟩,⟨Z3452,(R Z7730 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z631,(R (R Z5107 u84 84) u109 109),Z631,Z631⟩,⟨Z1758,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1758,Z1758⟩,⟨(R Z2586 u18 18),(R Z6845 u28 28),(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3733⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z5240,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1946,(R (R Z5868 u63 63) u127 127),Z1946,Z1946⟩,⟨Z2829,(R Z7030 u104 104),Z2829,Z2829⟩,Z4096⟩⟩,⟨⟨⟨Z160,Z4568,Z160,Z160⟩,⟨Z1202,Z5601,Z1202,Z1202⟩,⟨(R u99 Z2235 99),(R Z6316 u80 80),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R (R u62 Z3194 62) u64 64),(R (R Z7442 u80 80) u116 116),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4984,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u91 Z1590 91),(R (R Z5706 u63 63) u127 127),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u126 Z2393 126),(R Z6704 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3521,(R Z7803 u104 104),Z3521,Z3521⟩⟩,⟨⟨Z667,(R Z5142 u84 84),Z667,Z667⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5789 u109 109),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2667,(R Z6886 u80 80),Z2667,Z2667⟩,Z3776⟩,⟨⟨(R Z995 u28 28),(R Z5264 u117 117),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u7 Z1993 7),(R Z5992 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2888,(R Z7097 u28 28),Z2888,Z2888⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4680 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1234 u84 84),Z5635,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2256,Z6440,Z2256,Z2256⟩,⟨Z3319,(R Z7578 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u90 Z476 90),Z5010,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1659,(R Z5729 u109 109),Z1659,Z1659⟩,⟨Z2454,(R Z6749 u80 80),Z2454,Z2454⟩,⟨Z3615,(R Z7849 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5165 u84 84) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1842 u35 35),(R (R Z5819 u109 109) u117 117),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2683,Z6909,Z2683,Z2683⟩,Z3828⟩,⟨⟨Z1076,(R (R Z5288 u109 109) u117 117),Z1076,Z1076⟩,⟨Z2055,Z6056,Z2055,Z2055⟩,⟨(R u57 Z2939 57),(R Z7168 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4424,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,Z5515,Z1129,Z1129⟩,⟨Z2163,Z6172,Z2163,Z2163⟩,⟨(R u57 Z3032 57),(R Z7267 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4914 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1447,Z5661,Z1447,Z1447⟩,⟨(R Z2292 u76 76),Z6520,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3386,(R (R Z7680 u104 104) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z564 12),(R Z5051 u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1743,(R Z5753 u109 109),Z1743,Z1743⟩,⟨(R u121 Z2535 121),Z6818,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3689⟩,⟨⟨Z811,(R Z5190 u84 84),Z811,Z811⟩,⟨(R (R Z1921 u109 109) u117 117),Z5855,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u62 Z2790 62),Z6991,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3878⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4504,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u71 Z1169 71),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2216,(R Z6256 u28 28),Z2216,Z2216⟩,⟨(R (R Z3121 u116 116) u122 122),Z7340,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z4967,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 Z1520 62),Z5691,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2356 62),Z6628,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3469,(R (R Z7743 u28 28) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R Z649 u109 109),(R Z5125 u84 84),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1762,Z5772,Z1762,Z1762⟩,⟨Z2613,Z6859,Z2613,Z2613⟩,Z3739⟩,⟨⟨Z940,Z5244,Z940,Z940⟩,⟨Z1960,(R (R Z5872 u63 63) u127 127),Z1960,Z1960⟩,⟨(R Z2851 u63 63),Z7042,(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4116⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4619 u63 63) u127 127),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1207,Z5611,Z1207,Z1207⟩,⟨Z2244,(R Z6333 u80 80),Z2244,Z2244⟩,⟨(R u126 Z3201 126),(R Z7457 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4989,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1614,Z5710,Z1614,Z1614⟩,⟨Z2403,(R Z6721 u28 28),Z2403,Z2403⟩,⟨Z3531,(R (R Z7810 u104 104) u116 116),Z3531,Z3531⟩⟩,⟨⟨Z685,(R (R (R Z5147 u63 63) u84 84) u127 127),Z685,Z685⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2671,(R Z6891 u28 28),Z2671,Z2671⟩,Z3783⟩,⟨⟨Z1038,(R Z5269 u109 109),Z1038,Z1038⟩,⟨(R u71 Z2019 71),(R Z6012 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2904 u64 64),Z7124,(R Z2904 u64 64),(R Z2904 u64 64)⟩,(R Z4180 u84 84)⟩⟩,⟨⟨⟨Z267,(R (R Z4692 u63 63) u127 127),Z267,Z267⟩,⟨(R u91 Z1373 91),Z5640,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u12 Z2260 12),(R Z6456 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3328,(R (R Z7592 u28 28) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u90 Z486 90),(R Z5017 u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1694 65),(R Z5734 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,(R Z6759 u104 104),Z2472,Z2472⟩,Z3619⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 Z1848 99),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2691,Z6920,Z2691,Z2691⟩,Z3833⟩,⟨⟨Z1086,Z5296,Z1086,Z1086⟩,⟨(R u57 Z2089 57),Z6080,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2945 57),Z7179,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4248⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31932 ok31932)
