import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s35118 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94567328481320) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 819749693805658152) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634058124478159274122) (lf 8486421118188385828936) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 972878683709308936) (lf 16040943791) (lf 16040943791))) (node (node (lf 109960827576454) (lf 963880280748900424) (lf 109960827576454) (lf 109960827576454)) (node (lf 130304007577741) (lf 1053959967663112232) (lf 130304007577741) (lf 130304007577741)) (node (lf 120960776315076) (lf 9150621013826612281444) (lf 120960776315076) (lf 120960776315076)) (node (lf 2105595) (lf 972859988789870612) (lf 2105595) (lf 2105595))) (node (node (lf 1319057) (lf 864791188308672536) (lf 1319057) (lf 1319057)) (node (lf 9076626847213796245654) (lf 8486484153190006341676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 1130493676758532122) (lf 1810525) (lf 1810525)) (node (lf 3260711) (lf 8191327228716233981974) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236557) (lf 7084324429206577840156) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853827) (lf 1035933474257109050) (lf 117111478853827) (lf 117111478853827)) (node (lf 65427854647335) (lf 138004682096710) (lf 65427854647335) (lf 65427854647335)) (node (lf 3441003) (lf 882796793409601574) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597573) (lf 126452897726504) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 918834384642424872) (lf 127005875298467) (lf 127005875298467)) (node (lf 14832738445) (lf 8634103157169387765832) (lf 14832738445) (lf 14832738445)) (node (lf 13651122103079349665842) (lf 1071931485487693832) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 81000834017453136196747268) (lf 1026938371845161046) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7449468967) (lf 7527091331768779194412) (lf 7449468967) (lf 7449468967)) (node (lf 999917878962176150) (lf 1130496974085505032) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3195139) (lf 972865486348091412) (lf 3195139) (lf 3195139))) (node (node (lf 83418980732527781374738436) (lf 981890277923356696) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094124061) (lf 1026920777309962294) (lf 4094124061) (lf 4094124061)) (node (lf 6376087631) (lf 137999447277600) (lf 6376087631) (lf 6376087631)) (node (lf 3359031) (lf 747682205236772890) (lf 3359031) (lf 3359031))) (node (node (lf 270367) (lf 100066027552796) (lf 270367) (lf 270367)) (node (lf 8412634141899923931268) (lf 981901273039798330) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273269289) (lf 720650709317615624) (lf 57731273269289) (lf 57731273269289)) (node (lf 3539321) (lf 96764003139632) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630585349) (lf 900819990360948790) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128457) (lf 128649974464552) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695949) (lf 8634058123372137234508) (lf 1695949) (lf 1695949)) (node (lf 8121147495) (lf 5682272791614206427148) (lf 8121147495) (lf 8121147495))) (node (node (lf 647215) (lf 1035953267681312868) (lf 647215) (lf 647215)) (node (lf 11215908654132681310224) (lf 7379562415175108132908) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12691760790363645214744) (lf 1130494775330652172) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195149) (lf 6979895316) (lf 3195149) (lf 3195149))) (node (node (lf 963870385950048390) (lf 963886874261880856) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575921) (lf 7896107283534492270646) (lf 4362575921) (lf 4362575921)) (node (lf 15772459235) (lf 138001058676774) (lf 15772459235) (lf 15772459235)) (node (lf 3227975) (lf 909828290536620064) (lf 3227975) (lf 3227975))) (node (node (lf 35736342732825) (lf 8486367050803601473564) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933166964745) (lf 1035953265466703930) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411962027) (lf 675614717875765256) (lf 131407411962027) (lf 131407411962027)) (node (lf 9060024344) (lf 107759119417412) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 1122439) (lf 119856096297018) (lf 1122439) (lf 1122439)) (node (lf 1053937981860438154) (lf 1117002666804314152) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14430134419) (lf 8486529211176512684116) (lf 14430134419) (lf 14430134419)) (node (lf 1693419988264583256) (lf 828753600296828940) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7600842271574581133446) (lf 100059182333976) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1507506) (lf 112161729380396) (lf 1507506) (lf 1507506)) (node (lf 12765570287955625001034) (lf 138002265882644) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3277079) (lf 828753600967917590) (lf 3277079) (lf 3277079))) (node (node (lf 50031738740763) (lf 774704900767809564) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 8412697182392592056374) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 138000521019440) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227993) (lf 828755801064947750) (lf 3227993) (lf 3227993))) (node (node (lf 3422904355) (lf 8412670146501176623132) (lf 3422904355) (lf 3422904355)) (node (lf 58829979623499) (lf 8634031095177303195712) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726093) (lf 747672309632122888) (lf 15906726093) (lf 15906726093)) (lf 128652189450264)))) (node (node (node (node (lf 548871) (lf 9060171816) (lf 548871) (lf 548871)) (node (lf 125905692565637) (lf 918828887084204072) (lf 125905692565637) (lf 125905692565637)) (node (lf 12249124504285601153036) (lf 8486457146985404858440) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1076488969238724782) (lf 7969876220142187741192) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 221195) (lf 13691314252) (lf 221195) (lf 221195)) (node (lf 1062946280693907596) (lf 1035947767908483112) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48934106488855) (lf 137999716098084) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105565) (lf 765696601867108372) (lf 2105565) (lf 2105565))) (node (node (lf 1812111379) (lf 105557411708952) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 128654404042796) (lf 16711622839) (lf 16711622839)) (node (lf 6241820749) (lf 138001058578458) (lf 6241820749) (lf 6241820749)) (node (lf 3162411) (lf 6125039693076896153626) (lf 3162411) (lf 3162411))) (node (node (lf 88521223397517) (lf 8043555121041219354652) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182403) (lf 954873077803057210) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941351) (lf 138003608305758) (lf 135805726941351) (lf 135805726941351)) (node (lf 3309935) (lf 972868785957175334) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597575) (lf 819749693805658123) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 1026920777309929512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214727) (lf 7896161338824648720460) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 738667307118788620) (lf 2023603) (lf 2023603))) (node (node (lf 112710479093893) (lf 14630871130) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040468655) (lf 8412535047308448284716) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568553951382) (lf 137997836664840) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3285391) (lf 101166210138132) (lf 3285391) (lf 3285391))) (node (node (lf 47832446984211) (lf 1053947873035026456) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362559543) (lf 7379562420672666271798) (lf 4362559543) (lf 4362559543)) (node (lf 1004422578034032798) (lf 1130534359092019232) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277119) (lf 84669375234074) (lf 3277119) (lf 3277119))) (node (node (lf 6375596059) (lf 900805692213379100) (lf 6375596059) (lf 6375596059)) (node (lf 47834058006599) (lf 981902372551442490) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500509225) (lf 882780298318872584) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391869) (lf 107764488126532) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9463472261) (lf 12214919222) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 981890277923356712) (lf 1400875) (lf 1400875)) (node (lf 1646737) (lf 136353133035596) (lf 1646737) (lf 1646737)) (node (lf 974935) (lf 6272586616372495335436) (lf 974935) (lf 974935))) (node (node (lf 1302673) (lf 1117019160485757030) (lf 1302673) (lf 1302673)) (node (lf 11879686289) (lf 8633941012189639344172) (lf 11879686289) (lf 11879686289)) (node (lf 136903762043081) (lf 137998105100300) (lf 136903762043081) (lf 136903762043081)) (node (lf 3162383) (lf 118754235842580) (lf 3162383) (lf 3162383))) (node (node (lf 13745439023113) (lf 1053958868151468056) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288670369) (lf 7822338321638029361206) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007363) (lf 1130525563401519142) (lf 15504007363) (lf 15504007363)) (node (lf 3408201) (lf 7969876233336327274528) (lf 3408201) (lf 3408201))) (node (node (lf 106113677910173) (lf 7822320292945868685340) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729259970569) (lf 7896107289032050409536) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234498218) (lf 6051252706886319079432) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 100064886702104) (lf 972885278631592004) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 22541666230281) (lf 126452897726522) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941055131685) (lf 13690830888) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972254741) (lf 136353804124246) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956054201) (lf 101164465848332) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3288473613) (lf 327704) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 7896161321232462676012) (lf 1499191) (lf 1499191)) (node (lf 122610379350171) (lf 1130491477466808342) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195163) (lf 747680008495218710) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897410068490) (lf 900805692213231644) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 128655075131446) (lf 15235375299) (lf 15235375299)) (node (lf 129757741859012) (lf 138000521297968) (lf 129757741859012) (lf 129757741859012)) (node (lf 3440987) (lf 792724798580326438) (lf 3440987) (lf 3440987))) (node (node (lf 12013838499) (lf 117658213859356) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 119859653066816) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941677) (lf 6494019600652427411464) (lf 1941677) (lf 1941677)) (lf 864776899690758172)))) (node (node (node (node (lf 286739) (lf 112159514787880) (lf 286739) (lf 286739)) (node (lf 25841275035683) (lf 11543085096) (lf 25841275035683) (lf 25841275035683)) (node (lf 14832738507) (lf 119860189937736) (lf 14832738507) (lf 14832738507)) (node (lf 17248936113) (lf 999873890375745544) (lf 17248936113) (lf 17248936113))) (node (node (lf 1269899) (lf 14228185172) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 16643981352) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151126) (lf 138004682154094) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974943) (lf 972862187813158932) (lf 974943) (lf 974943))) (node (node (lf 10403111059) (lf 475160) (lf 10403111059) (lf 10403111059)) (node (lf 4094124083) (lf 8634112148975479734316) (lf 4094124083) (lf 4094124083)) (node (lf 14832853197) (lf 1130525562596212762) (lf 14832853197) (lf 14832853197)) (node (lf 3309867) (lf 720660607472500762) (lf 3309867) (lf 3309867))) (node (node (lf 87971467575436) (lf 8633850931400998748188) (lf 87971467575436) (lf 87971467575436)) (node (lf 117111478853765) (lf 1035937872303685690) (lf 117111478853765) (lf 117111478853765)) (node (lf 135255434215590) (lf 5534653800828964536328) (lf 135255434215590) (lf 135255434215590)) (node (lf 3424627) (lf 93465468256298) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1335443) (lf 900814492534374444) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 109955995090984) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731143) (lf 8486457149184428113996) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 101164465160204) (lf 1859795) (lf 1859795))) (node (node (lf 7527046280383705464964) (lf 15436144742) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 900814488306401324) (lf 1450033) (lf 1450033)) (node (lf 48934106603545) (lf 137997836943368) (lf 48934106603545) (lf 48934106603545)) (node (lf 3514795) (lf 972874282441244692) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546408279848181766) (lf 13422362648) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 532535) (lf 8043645207327418089526) (lf 532535) (lf 532535)) (node (lf 1004422578034032798) (lf 138001058660388) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3440961) (lf 738678306798600224) (lf 3440961) (lf 3440961))) (node (node (lf 10805829787) (lf 10469457948) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821732469624815622) (lf 1026940568519524410) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030211084363) (lf 999873890375335944) (lf 61030211084363) (lf 61030211084363)) (node (lf 3506557) (lf 12348883014) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221601413) (lf 1026920779927552054) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 1116998268757737512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 117661971955796) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 7969687071156861091852) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433739) (lf 864776894657298456) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 109962706092076) (lf 3959873587) (lf 3959873587)) (node (lf 136354006221012) (lf 1130534357749841932) (lf 136354006221012) (lf 136354006221012)) (node (lf 3293455) (lf 6051225692985136201750) (lf 3293455) (lf 3293455))) (node (node (lf 48929945346057) (lf 1053959967663112216) (lf 48929945346057) (lf 48929945346057)) (node (lf 140750441873584) (lf 8412634131997808754742) (lf 140750441873584) (lf 140750441873584)) (node (lf 8634112179769926238370) (lf 138001058709546) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342667) (lf 87967910117408) (lf 3342667) (lf 3342667))) (node (node (lf 105563922088092) (lf 8043699236229295472668) (lf 105563922088092) (lf 105563922088092)) (node (lf 13490495625) (lf 9150485886046581620800) (lf 13490495625) (lf 13490495625)) (node (lf 7315742821) (lf 720650711867850760) (lf 7315742821) (lf 7315742821)) (node (lf 116557292929048) (lf 118754235842630) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 79791760533807327459983364) (lf 981890281211904064) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926672416805) (lf 963886874261880872) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510599237843) (lf 128657491050586) (lf 121510599237843) (lf 121510599237843)) (node (lf 136905708208312) (lf 1071933684510670860) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 9731940489) (lf 864785690750451736) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 8486457131592242069548) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066907) (lf 1130500273559961622) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 972878684648833046) (lf 3178785) (lf 3178785))) (node (node (lf 120407194820755) (lf 981870486713860124) (lf 120407194820755) (lf 120407194820755)) (node (lf 46734412161093) (lf 8634112154473037873206) (lf 46734412161093) (lf 46734412161093)) (node (lf 129757741613220) (lf 138001863196740) (lf 129757741613220) (lf 129757741613220)) (node (lf 3375461) (lf 101166210400294) (lf 3375461) (lf 3375461))) (node (node (lf 15235080355) (lf 8486484144393913319452) (lf 15235080355) (lf 15235080355)) (node (lf 129207314784459) (lf 126456722931776) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 765686710423339016) (lf 1957999) (lf 1957999)) (lf 954848892238331932)))) (node (node (node (node (lf 1106053) (lf 1105960) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 1116987273641295912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 126457259802696) (lf 112713566560397) (lf 112713566560397)) (node (lf 140753462198448) (lf 8191327221019652587528) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 42334217805837) (lf 1035944471856726100) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 1117019159478976552) (lf 3154468903) (lf 3154468903)) (node (lf 135804250415255) (lf 1130488177992351752) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249018049) (lf 792721498568917012) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161240211) (lf 900825483422728216) (lf 14161240211) (lf 14161240211)) (node (lf 3959775259) (lf 918834384642457654) (lf 3959775259) (lf 3959775259)) (node (lf 14832738461) (lf 1130494776672829472) (lf 14832738461) (lf 14832738461)) (node (lf 3211569) (lf 6125057707475405668378) (lf 3211569) (lf 3211569))) (node (node (lf 120957017759884) (lf 7527091322972686172188) (lf 120957017759884) (lf 120957017759884)) (node (lf 125907840311429) (lf 13690830906) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273498697) (lf 630578719320277000) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424633) (lf 999892582744703018) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1089541) (lf 1053936880133685292) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 119852807700520) (lf 57727112241161) (lf 57727112241161)) (node (lf 1958095) (lf 8412679180088710447180) (lf 1958095) (lf 1958095)) (node (lf 991349) (lf 972854491231715340) (lf 991349) (lf 991349))) (node (node (lf 385041) (lf 15704612970) (lf 385041) (lf 385041)) (node (lf 35737416572945) (lf 11543199788) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526426865737) (lf 1130488178260787212) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 972885277557686292) (lf 3260681) (lf 3260681))) (node (node (lf 118209782145171) (lf 963882476215304216) (lf 118209782145171) (lf 118209782145171)) (node (lf 483375) (lf 8633941017687197483062) (lf 483375) (lf 483375)) (node (lf 6778806339) (lf 137999715991588) (lf 6778806339) (lf 6778806339)) (node (lf 3195205) (lf 747685506053357600) (lf 3195205) (lf 3195205))) (node (node (lf 14966579355) (lf 7379562406379015110684) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964805) (lf 15301640250) (lf 48933166964805) (lf 48933166964805)) (node (lf 58830516477995) (lf 7231799291609604079624) (lf 58830516477995) (lf 58830516477995)) (node (lf 9059893259) (lf 999917876880851032) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 73735) (lf 105562444922938) (lf 73735) (lf 73735)) (node (lf 129204361732267) (lf 13422362664) (lf 129204361732267) (lf 129204361732267)) (node (lf 14295916739) (lf 125358553464916) (lf 14295916739) (lf 14295916739)) (node (lf 1117028512710705334) (lf 7231844329804901122060) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1695879) (lf 981870486713761816) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 9150485875051465343020) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 137999849668628) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 720658408449245206) (lf 3227925) (lf 3227925))) (node (node (lf 48930482233353) (lf 15704342552) (lf 48930482233353) (lf 48930482233353)) (node (lf 1597507) (lf 8043744286519220420662) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 1130525563669954602) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391829) (lf 999887085186564128) (lf 3391829) (lf 3391829))) (node (node (lf 1335331) (lf 8633995046589074866204) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 8486421113790339317824) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 828752500516749320) (lf 7315693613) (lf 7315693613)) (node (lf 1138712) (lf 999910174930747466) (lf 1138712) (lf 1138712)))) (node (node (node (lf 79174032212100) (lf 1035933476740448320) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292645) (lf 1117009263874179112) (lf 97318390292645) (lf 97318390292645)) (node (lf 990910679573217476) (lf 136354743648356) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 958557) (lf 720658405899026452) (lf 958557) (lf 958557))) (node (node (lf 10805715081) (lf 11543085080) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669463) (lf 8412679162496524402732) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029675162) (lf 1130525562327777302) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178789) (lf 7969876227838769135638) (lf 3178789) (lf 3178789))) (node (node (lf 981870491076804746) (lf 1053928081825529884) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 97926090784102505085681668) (lf 963875879145439290) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 1130534361507938372) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457383) (lf 101166210678822) (lf 3457383) (lf 3457383))) (node (node (lf 1351717) (lf 128653330300956) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 8634112159970596012096) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927759) (lf 792708308187611144) (lf 7449927759) (lf 7449927759)) (lf 1026906486276390940))))) (node (node (node (node (node (lf 155653) (lf 100064618266664) (lf 155653) (lf 155653)) (node (lf 15369281699) (lf 94561892663336) (lf 15369281699) (lf 15369281699)) (node (lf 1679437) (lf 8633995070778330677320) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 999900281473581064) (lf 16040911055) (lf 16040911055))) (node (node (lf 109960827576452) (lf 13422878792) (lf 109960827576452) (lf 109960827576452)) (node (lf 130303739076749) (lf 1117010363385823272) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 137997837049864) (lf 1761367) (lf 1761367)) (node (lf 2056429) (lf 82470351585300) (lf 2056429) (lf 2056429))) (node (node (lf 1450129) (lf 900819985864507416) (lf 1450129) (lf 1450129)) (node (lf 1107986675685179542) (lf 8634058105779951190060) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6241869909) (lf 1130494776270176282) (lf 6241869909) (lf 6241869909)) (node (lf 3309863) (lf 972859989864153110) (lf 3309863) (lf 3309863))) (node (node (lf 15944730714125) (lf 7379472334386467536924) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571876035) (lf 1053947873035026490) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798918) (lf 1130525565817438282) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457387) (lf 999890383050162214) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1138823) (lf 126453166161960) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 954863182198259752) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906480269) (lf 9150611991234194735176) (lf 15906480269) (lf 15906480269)) (node (lf 2056439) (lf 675616911396077580) (lf 2056439) (lf 2056439))) (node (node (lf 95118293082253) (lf 1035945571099918422) (lf 95118293082253) (lf 95118293082253)) (node (lf 909359) (lf 7822239236948668891180) (lf 909359) (lf 909359)) (node (lf 9076798002144061571222) (lf 1130500272620437512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3219847) (lf 87967909806100) (lf 3219847) (lf 3219847))) (node (node (lf 10182981044251920580612) (lf 12885426200) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4362575917) (lf 1035927976698921014) (lf 4362575917) (lf 4362575917)) (node (lf 122610245099727) (lf 1130514567882424352) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391803) (lf 7453232287984164061210) (lf 3391803) (lf 3391803))) (node (node (lf 6375612447) (lf 8412535038512355262492) (lf 6375612447) (lf 6375612447)) (node (lf 8412670170696942895236) (lf 14227767354) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500738633) (lf 747672307484491784) (lf 66527500738633) (lf 66527500738633)) (node (lf 3187075) (lf 8191327243009885143088) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 918834384642424843) (lf 1409392645) (lf 1409392645)) (node (lf 10920940892388331929636) (lf 136347495383080) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1695945) (lf 125358016593996) (lf 1695945) (lf 1695945)) (node (lf 8121147479) (lf 675616914617319436) (lf 8121147479) (lf 8121147479))) (node (node (lf 81605370723245044590002182) (lf 1035953267949748324) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 105564659515436) (lf 11879702701) (lf 11879702701)) (node (lf 103972048106303450790821912) (lf 1130496974353940492) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3244301) (lf 972888576092618772) (lf 3244301) (lf 3244301))) (node (node (lf 963870386419851398) (lf 14227767320) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362575905) (lf 109963377180726) (lf 4362575905) (lf 4362575905)) (node (lf 15369789635) (lf 1130511269750145062) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 972878685319921696) (lf 3260743) (lf 3260743))) (node (node (lf 87045020344130017658339344) (lf 8633941003393546321948) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57729259986953) (lf 1053968763756265530) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407411765419) (lf 5903651732698609958920) (lf 131407411765419) (lf 131407411765419)) (node (lf 9328459800) (lf 1071964470836248644) (lf 9328459800) (lf 9328459800)))) (node (node (node (lf 1237127) (lf 1105978) (lf 1237127) (lf 1237127)) (node (lf 1053936882281627786) (lf 954875276826345512) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14698569923) (lf 9150621005030519259220) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988130267224) (lf 747674508655378444) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1187857) (lf 3892641816) (lf 1187857) (lf 1187857)) (node (lf 12349489316) (lf 8412634126500250615852) (lf 12349489316) (lf 12349489316)) (node (lf 12765570287955625000986) (lf 138003608223764) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3293463) (lf 747680006213517334) (lf 3293463) (lf 3293463))) (node (node (lf 85231410240267290920763402) (lf 819740897712603164) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 8486484158687564480566) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304034852) (lf 1130514568956166192) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3277145) (lf 7453250308979743342630) (lf 3277145) (lf 3277145))) (node (node (lf 6644129827) (lf 8486457122796149047324) (lf 6644129827) (lf 6644129827)) (node (lf 58829979639883) (lf 8043744292016778559552) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726061) (lf 7969741112153366380552) (lf 15906726061) (lf 15906726061)) (lf 85771235426332)))) (node (node (node (node (lf 155659) (lf 9328607272) (lf 155659) (lf 155659)) (node (lf 15369281669) (lf 954857684640038952) (lf 15369281669) (lf 15369281669)) (node (lf 100344827939107644646129676) (lf 8634031099575349706824) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958125) (lf 882780300735184904) (lf 1958125) (lf 1958125))) (node (node (lf 352267) (lf 13691347020) (lf 352267) (lf 352267)) (node (lf 1062944631225090188) (lf 15301640232) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232641470535) (lf 138000118751274) (lf 52232641470535) (lf 52232641470535)) (node (lf 1941725) (lf 101165404733460) (lf 1941725) (lf 1941725))) (node (node (lf 1812127763) (lf 109955995090968) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184567) (lf 136350985551916) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241820701) (lf 1130511268944838682) (lf 6241820701) (lf 6241820701)) (node (lf 3195179) (lf 6272613645666841002010) (lf 3195179) (lf 3195179))) (node (node (lf 121506840682651) (lf 94568469331996) (lf 121506840682651) (lf 121506840682651)) (node (lf 117111747322053) (lf 963880277192015930) (lf 117111747322053) (lf 117111747322053)) (node (lf 135255904018658) (lf 1130534363252768862) (lf 135255904018658) (lf 135255904018658)) (node (lf 3482023) (lf 972878685991010346) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 94561892663303) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652230) (lf 1035927976698888232) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989323) (lf 8043735291414593568844) (lf 6375989323) (lf 6375989323)) (node (lf 2056419) (lf 747674506507747340) (lf 2056419) (lf 2056419))) (node (node (lf 112711552966797) (lf 1026940571136852058) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 8486322023603420708908) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 1130514566271811592) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 972868784883023892) (lf 3293443) (lf 3293443))) (node (node (lf 84022336846697872777953286) (lf 1116998268757737496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362559535) (lf 7527136373262611120182) (lf 4362559535) (lf 4362559535)) (node (lf 122610177982622) (lf 1130494776941264932) (lf 122610177982622) (lf 122610177982622)) (node (lf 3309887) (lf 8191327230915257237530) (lf 3309887) (lf 3309887))) (node (node (lf 253975) (lf 918820090991296540) (lf 253975) (lf 253975)) (node (lf 56630687899719) (lf 14362001466) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282128667113555558440) (lf 74771488473096) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3416479) (lf 107764488405060) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074084997) (lf 12214255627) (lf 11074084997) (lf 11074084997)) (node (lf 32438613270563) (lf 12885426216) (lf 32438613270563) (lf 32438613270563)) (node (lf 113263389507728) (lf 8486529206778466173004) (lf 113263389507728) (lf 113263389507728)) (node (lf 7986798647) (lf 828747003226963980) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433745) (lf 1117019160754192486) (lf 1433745) (lf 1433745)) (node (lf 12953460881) (lf 7527172396562072010796) (lf 12953460881) (lf 12953460881)) (node (lf 136903762026697) (lf 1130514566540247052) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211535) (lf 122052770775060) (lf 3211535) (lf 3211535))) (node (node (lf 48929945346069) (lf 1117009263874179096) (lf 48929945346069) (lf 48929945346069)) (node (lf 141300197695665) (lf 7896125297933001785398) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007331) (lf 137999850209318) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 882793494874718240) (lf 3162443) (lf 3162443))) (node (node (lf 106113677893777) (lf 7896107269240841109532) (lf 106113677893777) (lf 106113677893777)) (node (lf 57730333745161) (lf 109964048269376) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234301610) (lf 6125039683181291503624) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 9328607256) (lf 1071964470836527172) (lf 9328607256) (lf 9328607256)))) (node (node (node (lf 40134926016521) (lf 128652189450298) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055131661) (lf 1026932871938015272) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400632900) (lf 9150621006130030886998) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140754200477912) (lf 882782497476739084) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 2214731785) (lf 125351036780568) (lf 2214731785) (lf 2214731785)) (node (lf 3691405351) (lf 8043735273822407524396) (lf 3691405351) (lf 3691405351)) (node (lf 121510733439131) (lf 1130493676490096662) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244315) (lf 7453250300183650320406) (lf 3244315) (lf 3244315))) (node (node (lf 87421711769747) (lf 918820090991149084) (lf 87421711769747) (lf 87421711769747)) (node (lf 1017928978064244931) (lf 136351656640566) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 129757741858980) (lf 1130534360165761072) (lf 129757741858980) (lf 129757741858980)) (node (lf 3490139) (lf 7969786164642314584102) (lf 3490139) (lf 3490139))) (node (node (lf 15235063971) (lf 8412679153700431380508) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 8486484164185122619456) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676941) (lf 828755799051681800) (lf 15906676941) (lf 15906676941)) (lf 900805696709787676)))) (node (node (node (node (lf 548883) (lf 116557561364520) (lf 548883) (lf 548883)) (node (lf 30239321546787) (lf 1026915279751708712) (lf 30239321546787) (lf 30239321546787)) (node (lf 15906480331) (lf 8486484168583169130568) (lf 15906480331) (lf 15906480331)) (node (lf 1958065) (lf 74773770584072) (lf 1958065) (lf 1958065))) (node (node (lf 1400971) (lf 14228217940) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 1035953265466703912) (lf 3288719399) (lf 3288719399)) (node (lf 119311441748119) (lf 1130480481410842632) (lf 119311441748119) (lf 119311441748119)) (node (lf 909407) (lf 1071941381091704852) (lf 909407) (lf 909407))) (node (node (lf 12013723795) (lf 125351036928024) (lf 12013723795) (lf 12013723795)) (node (lf 4094124059) (lf 9150620983040286703660) (lf 4094124059) (lf 4094124059)) (node (lf 14832853149) (lf 137999044902938) (lf 14832853149) (lf 14832853149)) (node (lf 3391789) (lf 7453205266386399789082) (lf 3391789) (lf 3391789))) (node (node (lf 120957017759898) (lf 819740897981153308) (lf 120957017759898) (lf 120957017759898)) (node (lf 125907571875973) (lf 1053952271081603130) (lf 125907571875973) (lf 125907571875973)) (node (lf 135255904018598) (lf 5682227753418909384712) (lf 135255904018598) (lf 135255904018598)) (node (lf 3252619) (lf 8191327239711350259754) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 11543830572) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 112155286781992) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449862223) (lf 8634031101774372962380) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 882782497342128140) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980976582794) (lf 15435874315) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416622121) (lf 918828887084318764) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526426882121) (lf 1130534357481406472) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178761) (lf 96764002959380) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279781031942) (lf 1053952271081603096) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 532511) (lf 105565330604086) (lf 532511) (lf 532511)) (node (lf 1859683) (lf 137999715713060) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 828753601639006240) (lf 3522881) (lf 3522881))) (node (node (lf 10805829783) (lf 1026906483658801180) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768226848774) (lf 1035947767908483130) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 59930564976683) (lf 74773770174472) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359103) (lf 130854232637510) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221798021) (lf 1035927978913873974) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 918844280247222312) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 8486466160781729382484) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 6125039685380314759180) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695883) (lf 900805692213133336) (lf 1695883) (lf 1695883)) (node (lf 1499315) (lf 8412616112101741101100) (lf 1499315) (lf 1499315)) (node (lf 1117012018962530504) (lf 137998775795732) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326223) (lf 6125012669280108625942) (lf 3326223) (lf 3326223))) (node (node (lf 18143619751945) (lf 14630469656) (lf 18143619751945) (lf 18143619751945)) (node (lf 140750441873568) (lf 116560447045686) (lf 140750441873568) (lf 140750441873568)) (node (lf 1876069) (lf 1130511270018580522) (lf 1876069) (lf 1876069)) (node (lf 3391821) (lf 909815092638990368) (lf 3391821) (lf 3391821))) (node (node (lf 864779649745649808) (lf 112160655638556) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 119310502109321) (lf 8043699256020504772672) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742797) (lf 7969714090555602108424) (lf 7315742797) (lf 7315742797)) (node (lf 117656804573208) (lf 122052770775110) (lf 117656804573208) (lf 117656804573208)))) (node (node (node (lf 79791760605864921497911300) (lf 12886007872) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90673421238059478307651620) (lf 14227767336) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311307530437) (lf 136354072559706) (lf 119311307530437) (lf 119311307530437)) (node (lf 140754200232120) (lf 8191327223218675843084) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10805715085) (lf 900814488306286616) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 8634031084182186917932) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245001371) (lf 1130511268676403222) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 999900282413105174) (lf 3211553) (lf 3211553))) (node (node (lf 711654513434574986) (lf 10469310492) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55530505183301) (lf 900825483422728250) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 1130514570298343492) (lf 1892455) (lf 1892455)) (node (lf 3391845) (lf 909828290939273254) (lf 3391845) (lf 3391845))) (node (node (lf 12013887651) (lf 9150566931048665137180) (lf 12013887651) (lf 12013887651)) (node (lf 120410416439491) (lf 128655746220096) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449960551) (lf 828759097586614280) (lf 7449960551) (lf 7449960551)) (lf 981870490002604060)))) (node (node (node (node (lf 1138821) (lf 327691) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 100059450884136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832738501) (lf 128656283091016) (lf 14832738501) (lf 14832738501)) (node (lf 974947) (lf 972852293282758664) (lf 974947) (lf 974947))) (node (node (lf 80999653353768227677749252) (lf 981902375571374166) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 385067) (lf 819749694074175532) (lf 385067) (lf 385067)) (node (lf 122609976631447) (lf 1130491476527284232) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105537) (lf 101165807435796) (lf 2105537) (lf 2105537))) (node (node (lf 945853788618670227) (lf 918839882200645656) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11584825526706189451290) (lf 963870381587251254) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 995415378645057692) (lf 1130496975696117792) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3244337) (lf 738675008263716890) (lf 3244337) (lf 3244337))) (node (node (lf 1302559) (lf 7822239228152575868956) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 1026932871938015290) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273498665) (lf 7969624018563054534664) (lf 57731273498665) (lf 57731273498665)) (node (lf 3449251) (lf 101166881767472) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 1116987274916986924) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 475176) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972619) (lf 119860458373196) (lf 14966972619) (lf 14966972619)) (node (lf 958565) (lf 999876089398591500) (lf 958565) (lf 958565))) (node (node (lf 647185) (lf 16644104312) (lf 647185) (lf 647185)) (node (lf 91880723694654925561987088) (lf 1026915279751823404) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48933972287513) (lf 720652914045222924) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293449) (lf 107759119400980) (lf 3293449) (lf 3293449))) (node (node (lf 118209782210711) (lf 981896874993221656) (lf 118209782210711) (lf 118209782210711)) (node (lf 483359) (lf 9150449851752004452406) (lf 483359) (lf 483359)) (node (lf 6778806307) (lf 1130534359360454692) (lf 6778806307) (lf 6778806307)) (node (lf 3227973) (lf 792721500045443104) (lf 3227973) (lf 3227973))) (node (node (lf 14966579351) (lf 8043645193033766928412) (lf 14966579351) (lf 14966579351)) (node (lf 57729259987013) (lf 15435874362) (lf 57729259987013) (lf 57729259987013)) (node (lf 13355938164705535475786) (lf 675614715594063880) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 85770966892555) (lf 118759604682840) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 188423) (lf 109960491499578) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 1026930672914726952) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916691) (lf 126458065109076) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 720652910891106316) (lf 2039929) (lf 2039929))) (node (node (lf 1433759) (lf 10469212184) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 7822338316140471222316) (lf 12282388627) (lf 12282388627)) (node (lf 51133398212635) (lf 138000118136852) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162391) (lf 7969714098252183502870) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 16643981336) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 117659958689846) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 138000118644778) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490133) (lf 828753601907441700) (lf 3490133) (lf 3490133))) (node (node (lf 2617548835) (lf 9150503880653881835548) (lf 2617548835) (lf 2617548835)) (node (lf 58829174317131) (lf 8633995066380284166208) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315497005) (lf 738665110377365512) (lf 7315497005) (lf 7315497005)) (node (lf 125353386082328) (lf 999917871512141912) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 900799099506311300) (lf 1053947875249963072) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292621) (lf 14362001448) (lf 97318390292621) (lf 97318390292621)) (node (lf 120960776315090) (lf 128658296356966) (lf 120960776315090) (lf 120960776315090)) (node (lf 893021) (lf 747680004065902612) (lf 893021) (lf 893021))) (node (node (lf 11879456905) (lf 1026915279751708696) (lf 11879456905) (lf 11879456905)) (node (lf 100617327796375) (lf 9150548925446248644652) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 137998776467478) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162407) (lf 882787997316579350) (lf 3162407) (lf 3162407))) (node (node (lf 981871590588432522) (lf 1116978477548240924) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926681079912863791333380) (lf 981890277923356730) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808365607) (lf 138002265882694) (lf 61029808365607) (lf 61029808365607)) (node (lf 3309929) (lf 1071957877524906022) (lf 3309929) (lf 3309929))) (node (node (lf 55528357437477) (lf 136349911810076) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634004080183119200394) (lf 9150639008433912496192) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503516619794991923246) (lf 882806691161735176) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1035913685262712860))))) (node (node (node (node (node (lf 286725) (lf 100059182333963) (lf 286725) (lf 286725)) (node (lf 11611185285) (lf 864785690750451752) (lf 11611185285) (lf 11611185285)) (node (lf 42336231399437) (lf 9150503904843137646664) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 101164197412872) (lf 16040911023) (lf 16040911023))) (node (node (lf 1138699) (lf 13422911560) (lf 1138699) (lf 1138699)) (node (lf 792728653582860428) (lf 14630469672) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775721031) (lf 137998105485324) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056413) (lf 720660604922314772) (lf 2056413) (lf 2056413))) (node (node (lf 1204243) (lf 12214255640) (lf 1204243) (lf 1204243)) (node (lf 1107986125593821334) (lf 125355869110316) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241869901) (lf 1130496975293464602) (lf 6241869901) (lf 6241869901)) (node (lf 3326247) (lf 999881587628425238) (lf 3326247) (lf 3326247))) (node (node (lf 18143888187405) (lf 7527046286976412385308) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289283) (lf 1116998268757737530) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798886) (lf 138002266128458) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211631) (lf 91266445000742) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1204359) (lf 128652189450280) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 981884780365135912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8707854107422429315212) (lf 9150620998433449492552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 693631310173995020) (lf 2023651) (lf 2023651))) (node (node (lf 112710479126669) (lf 1035945568885194763) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702699) (lf 8043600165833586163756) (lf 11879702699) (lf 11879702699)) (node (lf 1108004270019068054) (lf 138001058430984) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3227907) (lf 1071944679626637332) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 1026926274868150296) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 1053942375476838454) (lf 4362575901) (lf 4362575901)) (node (lf 122610245099679) (lf 1130525562998865952) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211583) (lf 8191102050933888303130) (lf 3211583) (lf 3211583))) (node (node (lf 2080595991) (lf 8486322014807327686684) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172895966150788) (lf 1035944469373550650) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500738601) (lf 792708304429285384) (lf 66527500738601) (lf 66527500738601)) (node (lf 3219847) (lf 972874283515314224) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 963870384875814966) (lf 2483134469) (lf 2483134469)) (node (lf 10920940888539839889416) (lf 900825483422728232) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1679561) (lf 126457528238156) (lf 1679561) (lf 1679561)) (node (lf 8121147447) (lf 675616916899020812) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187979) (lf 1053967666459263076) (lf 1187979) (lf 1187979)) (node (lf 12953460911) (lf 8412580083304722071596) (lf 12953460911) (lf 12953460911)) (node (lf 119311441764553) (lf 792710508083281932) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260685) (lf 111057654333460) (lf 3260685) (lf 3260685))) (node (node (lf 7896026205551422750854) (lf 1026937269984591896) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362477601) (lf 8633977046484216512566) (lf 4362477601) (lf 4362477601)) (node (lf 15369789603) (lf 137999849930790) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 101165808025632) (lf 3293511) (lf 3293511))) (node (node (lf 10625473221738958618640) (lf 9150449837458353291292) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 57730333745221) (lf 1117021358502264890) (lf 57730333745221) (lf 57730333745221)) (node (lf 129207851638955) (lf 7969687068957837836296) (lf 129207851638955) (lf 129207851638955)) (node (lf 94567328481304) (lf 909834883848290372) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 1368199) (lf 1138746) (lf 1368199) (lf 1368199)) (node (lf 1053937981793255562) (lf 963882476215304232) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698569875) (lf 125358687682646) (lf 14698569875) (lf 14698569875)) (node (lf 141303956299961) (lf 7453250294686092181516) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1140957193) (lf 105557411561496) (lf 1140957193) (lf 1140957193)) (node (lf 1458340) (lf 8486421102795223040044) (lf 1458340) (lf 1458340)) (node (lf 12765561280206010400794) (lf 138004682096660) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326231) (lf 7969741119849947774998) (lf 3326231) (lf 3326231))) (node (node (lf 85232590831888008332066826) (lf 85765799608348) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 125356540198966) (lf 15235326147) (lf 15235326147)) (node (lf 125909316706469) (lf 1130522265537675312) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359067) (lf 8191120071929467584550) (lf 3359067) (lf 3359067))) (node (node (lf 11208532131) (lf 9150539909450900865052) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 117660629778496) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941733) (lf 8191102041038283653128) (lf 1941733) (lf 1941733)) (lf 819740903416971292)))) (node (node (node (node (lf 286731) (lf 105562444922920) (lf 286731) (lf 286731)) (node (lf 1026915284114751620) (lf 963864884028997672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124504285601103884) (lf 117661166649416) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040960177) (lf 909801896486158344) (lf 16040960177) (lf 16040960177))) (node (node (lf 614411) (lf 1026932874555457612) (lf 614411) (lf 614411)) (node (lf 1062946280693858444) (lf 15435874344) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641372183) (lf 138000521404464) (lf 52232641372183) (lf 52232641372183)) (node (lf 140754267504860) (lf 882790193923571732) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 3422773267) (lf 116553870163992) (lf 3422773267) (lf 3422773267)) (node (lf 16711688377) (lf 8486529189186280128556) (lf 16711688377) (lf 16711688377)) (node (lf 6241755165) (lf 137999044624410) (lf 6241755165) (lf 6241755165)) (node (lf 3244331) (lf 828750302701420570) (lf 3244331) (lf 3244331))) (node (node (lf 121506572230797) (lf 8412490002516081475612) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907840344261) (lf 981894675969933370) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365720846502) (lf 138004682096744) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359091) (lf 101166479114282) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335435) (lf 94567328596012) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 1053942375476805672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731147) (lf 116561923440716) (lf 7449731147) (lf 7449731147)) (node (lf 2056403) (lf 765688905285664780) (lf 2056403) (lf 2056403))) (node (node (lf 6346382602072256233604) (lf 1035947770123173978) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 8633895976193365557292) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603593) (lf 1130522262853320712) (lf 48934106603593) (lf 48934106603593)) (node (lf 3318163) (lf 91266444738580) (lf 3318163) (lf 3318163))) (node (node (lf 84023517438318590189256710) (lf 918844280247222296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 532539) (lf 7822284278442500816950) (lf 532539) (lf 532539)) (node (lf 122610177917086) (lf 1130496975964553252) (lf 122610177917086) (lf 122610177917086)) (node (lf 3350935) (lf 972862188887408666) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 954848888547131420) (lf 6375596055) (lf 6375596055)) (node (lf 98530627489893313900199942) (lf 1026938369496236090) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751456828358694338600) (lf 909801896485748744) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3441021) (lf 118759604551750) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13221568645) (lf 12214951990) (lf 13221568645) (lf 13221568645)) (node (lf 58826892337187) (lf 1026926274868150312) (lf 58826892337187) (lf 58826892337187)) (node (lf 1728595) (lf 8634103159368411021388) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 7231817308207136849932) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695889) (lf 1117021359777448042) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 7822320301741961707564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1117012018962530504) (lf 1130525561656688652) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3244303) (lf 130849266532372) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768329) (lf 14362001432) (lf 18143619768329) (lf 18143619768329)) (node (lf 141300197695649) (lf 8043699250522946633782) (lf 141300197695649) (lf 141300197695649)) (node (lf 15772442819) (lf 1130534359494672422) (lf 15772442819) (lf 15772442819)) (node (lf 3195211) (lf 972865486348402720) (lf 3195211) (lf 3195211))) (node (node (lf 864779649745649808) (lf 109961632350236) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12101532535098123517960) (lf 8412616123096857378880) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 9224435015574619766954) (lf 828750301493461000) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 105562444922904) (lf 111057654333510) (lf 105562444922904) (lf 105562444922904)))) (node (node (node (lf 40134926082057) (lf 136348770959418) (lf 40134926082057) (lf 40134926082057)) (node (lf 24741897609229) (lf 1035940071326973992) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400632852) (lf 125358956118106) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140754200477880) (lf 909804095509413900) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3288473609) (lf 136347495235608) (lf 3288473609) (lf 3288473609)) (node (lf 3691307031) (lf 116559775957036) (lf 3691307031) (lf 3691307031)) (node (lf 121510733373595) (lf 1130494776001740822) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277083) (lf 792716004769005590) (lf 3277083) (lf 3277083))) (node (node (lf 120407194837147) (lf 954848888546983964) (lf 120407194837147) (lf 120407194837147)) (node (lf 1613893) (lf 8486529194683838267446) (lf 1613893) (lf 1613893)) (node (lf 125909249589412) (lf 138003608961118) (lf 125909249589412) (lf 125909249589412)) (node (lf 3318163) (lf 8781442903887011250214) (lf 3318163) (lf 3318163))) (node (node (lf 11476983971) (lf 119857237147676) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 8634058116775067467840) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 765686708141637640) (lf 15906676909) (lf 15906676909)) (lf 918820095219302428)))) (node (node (node (node (lf 548899) (lf 117656804573224) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 1035922479140667432) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980237) (lf 9150566955237920948296) (lf 13758980237) (lf 13758980237)) (node (lf 1941681) (lf 7969903241739952013320) (lf 1941681) (lf 1941681))) (node (node (lf 1663115) (lf 1026937272601968724) (lf 1663115) (lf 1663115)) (node (lf 401455) (lf 1053967664244621352) (lf 401455) (lf 401455)) (node (lf 135804653084887) (lf 137997836255240) (lf 135804653084887) (lf 135804653084887)) (node (lf 210014640652382) (lf 747685501624123412) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14161207443) (lf 126450682773528) (lf 14161207443) (lf 14161207443)) (node (lf 3959840811) (lf 864791188308705334) (lf 3959840811) (lf 3959840811)) (node (lf 14832804045) (lf 1130534358689366042) (lf 14832804045) (lf 14832804045)) (node (lf 3457325) (lf 7969714100451206758426) (lf 3457325) (lf 3457325))) (node (node (lf 990879889489084556) (lf 7084369465202851627036) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377247941) (lf 1117002666804314170) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846502) (lf 5903588682303826657288) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375481) (lf 972870984980430890) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597603) (lf 11543863340) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 116553870164008) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695947) (lf 8043744298613848326220) (lf 1695947) (lf 1695947)) (node (lf 1728691) (lf 76970511728652) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980775231620) (lf 15436177510) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416605737) (lf 954857684640153644) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106505241) (lf 137998104690700) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211529) (lf 118759604551700) (lf 3211529) (lf 3211529))) (node (node (lf 100615985488019) (lf 1117002666804314136) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959873583) (lf 8412580088802280210486) (lf 3959873583) (lf 3959873583)) (node (lf 6913040483) (lf 1130514568150859812) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 747685503771656224) (lf 3547567) (lf 3547567))) (node (node (lf 14966595743) (lf 1035913683047759900) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768159698950) (lf 1053962166686400570) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076801099) (lf 5903633718300100444168) (lf 61030076801099) (lf 61030076801099)) (node (lf 3383707) (lf 972888582535184458) (lf 3383707) (lf 3383707)))) (node (node (node (lf 882795696314450053) (lf 1035927979182309430) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 90068884532267570048622602) (lf 954873077803057192) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14430150867) (lf 8634040113371674230868) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 6272613637970259607564) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302663) (lf 918820090991050776) (lf 1302663) (lf 1302663)) (node (lf 1466531) (lf 8486403088396713525292) (lf 1466531) (lf 1466531)) (node (lf 136354006221000) (lf 137999044263956) (lf 136354006221000) (lf 136354006221000)) (node (lf 3178773) (lf 8191048005539336503318) (lf 3178773) (lf 3178773))) (node (node (lf 48930482233365) (lf 15301640216) (lf 48930482233365) (lf 48930482233365)) (node (lf 140750441808032) (lf 8412670160794827784246) (lf 140750441808032) (lf 140750441808032)) (node (lf 59930162520133) (lf 138000118366250) (lf 59930162520133) (lf 59930162520133)) (node (lf 3457357) (lf 8191327234213792120864) (lf 3457357) (lf 3457357))) (node (node (lf 105563922088080) (lf 8412634117704157593628) (lf 105563922088080) (lf 105563922088080)) (node (lf 14564270217) (lf 112163071557696) (lf 14564270217) (lf 14564270217)) (node (lf 7315742765) (lf 8191075019440519381000) (lf 7315742765) (lf 7315742765)) (node (lf 117657073008664) (lf 130849266532422) (lf 117657073008664) (lf 117657073008664)))) (node (node (node (lf 79791760605869319544422404) (lf 12885426187) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90673421238057828838834188) (lf 1026937269984591912) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510330785989) (lf 8486529214475047567450) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056427) (lf 972854492306014220) (lf 2056427) (lf 2056427))) (node (node (lf 11879456909) (lf 954857684640038936) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 9150539918246993887276) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 137998776188950) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244321) (lf 101165136936982) (lf 3244321) (lf 3244321))) (node (node (lf 8043492070650799079562) (lf 1026906483658653724) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042054213) (lf 918839882200645690) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616135) (lf 1130525565414785092) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424613) (lf 972878685722574886) (lf 3424613) (lf 3424613))) (node (node (lf 15235113123) (lf 125354795368476) (lf 15235113123) (lf 15235113123)) (node (lf 129207314800843) (lf 136352327729216) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076833871) (lf 792708305905909768) (lf 61030076833871) (lf 61030076833871)) (lf 10470088732)))) (node (node (node (node (lf 1204357) (lf 1138728) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 864791188308672552) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15906480325) (lf 136352864600136) (lf 15906480325) (lf 15906480325)) (node (lf 974931) (lf 8781623031379431981064) (lf 974931) (lf 974931))) (node (node (lf 81000833945388945089052676) (lf 14362402902) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 7084369473998944649260) (lf 7449468971) (lf 7449468971)) (node (lf 135804653068439) (lf 1130493675550572552) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162371) (lf 882793492458504212) (lf 3162371) (lf 3162371))) (node (node (lf 46731190542357) (lf 954868679756480536) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362575931) (lf 981884780365168694) (lf 4362575931) (lf 4362575931)) (node (lf 1826911) (lf 1130500274231050272) (lf 1826911) (lf 1826911)) (node (lf 3260721) (lf 6272640667264605274138) (lf 3260721) (lf 3260721))) (node (node (lf 2214846491) (lf 7896026204447548293148) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172896167502018) (lf 1035940071326974010) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500755017) (lf 675614712372822024) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473785) (lf 7969876242132420296752) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1409359877) (lf 100064886734902) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128485) (lf 125351036928040) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040714443) (lf 8412697194487219961932) (lf 16040714443) (lf 16040714443)) (node (lf 958549) (lf 76972793430028) (lf 958549) (lf 958549))) (node (node (lf 647179) (lf 16643981323) (lf 647179) (lf 647179)) (node (lf 11215841098488869093392) (lf 1035922479140782124) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426865689) (lf 1130491476795719692) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326217) (lf 118753161953300) (lf 3326217) (lf 3326217))) (node (node (lf 819742003734659206) (lf 13690830872) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732417493144888000542) (lf 7527172402059630149686) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 7181492323) (lf 1130496976098770982) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 882806692772347936) (lf 3162439) (lf 3162439))) (node (node (lf 999887088878043286) (lf 105563585773596) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 40136939708425) (lf 15704342586) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355929156955920744490) (lf 7969669054559328321544) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 85770966892568) (lf 909834881834991684) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 319495) (lf 116557561364538) (lf 319495) (lf 319495)) (node (lf 783720904639398026) (lf 1035937872303685672) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698602707) (lf 128657088397396) (lf 14698602707) (lf 14698602707)) (node (lf 13872496543863466164312) (lf 7969714092754625363980) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1695903) (lf 1026906483658555416) (lf 1695903) (lf 1695903)) (node (lf 12416606373) (lf 7896125292435443646508) (lf 12416606373) (lf 12416606373)) (node (lf 52232909840411) (lf 138000520839188) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 8191075027137100775446) (lf 3211543) (lf 3211543))) (node (node (lf 50029725442067) (lf 1035953265466703896) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033730115) (lf 8412679167994082541622) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280612) (lf 1130534359763107882) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359063) (lf 8191327236412815376420) (lf 3359063) (lf 3359063))) (node (node (lf 2885984291) (lf 7896161312436369653788) (lf 2885984291) (lf 2885984291)) (node (lf 50032947060803) (lf 7896161332227578953792) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941739) (lf 738665112659066888) (lf 1941739) (lf 1941739)) (node (lf 125353654517784) (lf 1071975465952804952) (lf 125353654517784) (lf 125353654517784)))) (node (node (node (lf 900799099506311300) (lf 1116998270033264704) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119232770189) (lf 1026938369496236072) (lf 95119232770189) (lf 95119232770189)) (node (lf 118761551708356) (lf 136354877866086) (lf 118761551708356) (lf 118761551708356)) (node (lf 761917) (lf 101165136265236) (lf 761917) (lf 761917))) (node (node (lf 1187977) (lf 1116987273641295896) (lf 1187977) (lf 1187977)) (node (lf 135801968320663) (lf 119858310889516) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224362949183415074970) (lf 1130534358420930582) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211559) (lf 999881586957139990) (lf 3211559) (lf 3211559))) (node (node (lf 1286173) (lf 6715389547731715719196) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 12885426234) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 65428391780391) (lf 138003608223814) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342697) (lf 882796791127900198) (lf 3342697) (lf 3342697))) (node (node (lf 10773096719422698307588) (lf 8486529180390187106332) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8634058124478226456714) (lf 112163608428616) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040943847) (lf 101164197134344) (lf 16040943847) (lf 16040943847)) (lf 1035913685531148316))))) (node (node (node (node (node (lf 548869) (lf 100064886702120) (lf 548869) (lf 548869)) (node (lf 15369347237) (lf 900814488306286632) (lf 15369347237) (lf 15369347237)) (node (lf 51132458639373) (lf 116561655005256) (lf 51132458639373) (lf 51132458639373)) (node (lf 131407411994831) (lf 882780298453483528) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 106507) (lf 1035937874518523976) (lf 106507) (lf 106507)) (node (lf 1062946280693907620) (lf 1026940568519524392) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232775720983) (lf 137999447662624) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105581) (lf 747682203089190932) (lf 2105581) (lf 2105581))) (node (node (lf 1543675923) (lf 1026920777309929496) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 126455380754476) (lf 12953526455) (lf 12953526455)) (node (lf 6241869853) (lf 1130500273828397082) (lf 6241869853) (lf 6241869853)) (node (lf 3457321) (lf 1071939182069088278) (lf 3457321) (lf 3457321))) (node (node (lf 51129505521677) (lf 7822194192156302082076) (lf 51129505521677) (lf 51129505521677)) (node (lf 125907840311491) (lf 918844280247222330) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526567) (lf 1130534361910591562) (lf 131407143526567) (lf 131407143526567)) (node (lf 3285391) (lf 8191327237512327004198) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335431) (lf 136348770959400) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 12214255656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 9150639012831959007304) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 720652908340871180) (lf 2023635) (lf 2023635))) (node (node (lf 95118293049477) (lf 14630838362) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 100067101294636) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568621101206) (lf 1130511267736879112) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3252619) (lf 792724797103849492) (lf 3252619) (lf 3252619))) (node (node (lf 47832447000599) (lf 1035933474257109016) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094009373) (lf 1116992771199549494) (lf 4094009373) (lf 4094009373)) (node (lf 122610177982670) (lf 137999447556128) (lf 122610177982670) (lf 122610177982670)) (node (lf 3244351) (lf 972878684917268506) (lf 3244351) (lf 3244351))) (node (node (lf 253979) (lf 864776894657544220) (lf 253979) (lf 253979)) (node (lf 8412670172896167501956) (lf 1053958868151468090) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731139051561) (lf 101164196724744) (lf 57731139051561) (lf 57731139051561)) (node (lf 3375485) (lf 8781623053369664536624) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630683653) (lf 981884783653765174) (lf 4630683653) (lf 4630683653)) (node (lf 10920940892388331913224) (lf 963875879145439272) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1679505) (lf 128656551526476) (lf 1679505) (lf 1679505)) (node (lf 974951) (lf 6125012663782550487052) (lf 974951) (lf 974951))) (node (node (lf 1187975) (lf 1117018061242564708) (lf 1187975) (lf 1187975)) (node (lf 12953460909) (lf 8486367059599694495788) (lf 12953460909) (lf 12953460909)) (node (lf 136903762043093) (lf 1130500272888872972) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293453) (lf 999917870841004052) (lf 3293453) (lf 3293453))) (node (node (lf 18143619768341) (lf 1035944469373550616) (lf 18143619768341) (lf 18143619768341)) (node (lf 1441187618913386528) (lf 9150485880549023481910) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15772475619) (lf 1130514568285077542) (lf 15772475619) (lf 15772475619)) (node (lf 3342663) (lf 882793492593016864) (lf 3342663) (lf 3342663))) (node (node (lf 10625612834976808763408) (lf 7527172387765978988572) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 48933166948361) (lf 7822320312737077985344) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234498250) (lf 693629116385280008) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 100064618266648) (lf 8191327254005001420868) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 1122313) (lf 125353654517818) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 981896874993221672) (lf 1417261) (lf 1417261)) (node (lf 8043744303020015894674) (lf 126458199326806) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775325369) (lf 792710504929165324) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214731789) (lf 117653515862040) (lf 2214731789) (lf 2214731789)) (node (lf 1507492) (lf 8633995055385167888428) (lf 1507492) (lf 1507492)) (node (lf 122610379350219) (lf 1130488178931875862) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162395) (lf 8191102048734865047574) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957989897477251082) (lf 864776894657396764) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161633475) (lf 126456051843126) (lf 14161633475) (lf 14161633475)) (node (lf 130307497435301) (lf 1130525564072607792) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391835) (lf 828759099599880230) (lf 3391835) (lf 3391835))) (node (node (lf 11476967587) (lf 8043744272225569259548) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 8412679173491640680512) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941709) (lf 747672311913824264) (lf 1941709) (lf 1941709)) (lf 85771235573788)))) (node (node (node (node (lf 548875) (lf 109960223064104) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 981879282806915112) (lf 1368103) (lf 1368103)) (node (lf 13758980293) (lf 8634040106774604464200) (lf 13758980293) (lf 13758980293)) (node (lf 2105583) (lf 972852292208869384) (lf 2105583) (lf 2105583))) (node (node (lf 1155211) (lf 1053954472319729740) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 15704342568) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151174) (lf 138003608412254) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974959) (lf 84667093172244) (lf 974959) (lf 974959))) (node (node (lf 5570256915) (lf 119852807700504) (lf 5570256915) (lf 5570256915)) (node (lf 136352328261814) (lf 8634103141776224976940) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853205) (lf 1130514567479771162) (lf 14832853205) (lf 14832853205)) (node (lf 3260715) (lf 7231844337501482516506) (lf 3260715) (lf 3260715))) (node (node (lf 121506840682637) (lf 8486276978811053899804) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377215173) (lf 13422362682) (lf 125908377215173) (lf 125908377215173)) (node (lf 130857387704486) (lf 630578715964833800) (lf 130857387704486) (lf 130857387704486)) (node (lf 3391859) (lf 882798992432857130) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597579) (lf 864785695783780396) (lf 1597579) (lf 1597579)) (node (lf 26940786663461) (lf 105557411708968) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989319) (lf 8412670172889455689804) (lf 6375989319) (lf 6375989319)) (node (lf 2056371) (lf 792710503452540940) (lf 2056371) (lf 2056371))) (node (node (lf 7526974222789667537028) (lf 15301927012) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452263) (lf 864785690750566444) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882133) (lf 1130525561388253192) (lf 66526426882133) (lf 66526426882133)) (node (lf 3350935) (lf 93465468026900) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546404981246148614) (lf 954873077803057176) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362526767) (lf 7896071254737473241142) (lf 4362526767) (lf 4362526767)) (node (lf 122609909481630) (lf 1130500274499485732) (lf 122609909481630) (lf 122609909481630)) (node (lf 3408193) (lf 6125057710773940551712) (lf 3408193) (lf 3408193))) (node (node (lf 778271) (lf 981870486714007580) (lf 778271) (lf 778271)) (node (lf 98531217785703672605851654) (lf 14630469690) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 972852292208459784) (lf 1925227) (lf 1925227)) (node (lf 3473789) (lf 122058139484230) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11074117765) (lf 1026920777309929483) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 1035933474257109032) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839167571) (lf 8634112166567665778764) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 693631313126834188) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302667) (lf 774704900767711256) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 7896107278036934131756) (lf 1466419) (lf 1466419)) (node (lf 119311374647496) (lf 137998105378828) (lf 119311374647496) (lf 119311374647496)) (node (lf 3260687) (lf 5903651740395191353366) (lf 3260687) (lf 3260687))) (node (node (lf 48930482233367) (lf 1035945568885194776) (lf 48930482233367) (lf 48930482233367)) (node (lf 141300197630113) (lf 112162400469046) (lf 141300197630113) (lf 141300197630113)) (node (lf 15772442787) (lf 1130500274902138922) (lf 15772442787) (lf 15772442787)) (node (lf 3260747) (lf 999887084515278880) (lf 3260747) (lf 3260747))) (node (node (lf 88521290514576) (lf 9150485866255372320796) (lf 88521290514576) (lf 88521290514576)) (node (lf 14564270277) (lf 8633977051981774651456) (lf 14564270277) (lf 14564270277)) (node (lf 9224444022773874507946) (lf 7231844327605877866504) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 109960491499544) (lf 999917870841004102) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 79790579942186610048679940) (lf 900825487650652224) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055082509) (lf 1053954470104891432) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400518164) (lf 126458467762266) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153058410315055288) (lf 76972793839628) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3288604689) (lf 94561892663320) (lf 3288604689) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 8412670155297269645356) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066955) (lf 1130496975025029142) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 882806692101259286) (lf 3293467) (lf 3293467))) (node (node (lf 120407060603027) (lf 963856087935942684) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734143692867) (lf 8634103147273783115830) (lf 46734143692867) (lf 46734143692867)) (node (lf 1062975421309026468) (lf 16845832296) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3514795) (lf 882806693175001126) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 8412697168098940895260) (lf 12013854883) (lf 12013854883)) (node (lf 129206375243971) (lf 125357211287616) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906480301) (lf 7969759126551875895304) (lf 15906480301) (lf 15906480301)) (lf 954848891969896476)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856096297000) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 1053936877918584872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793849541) (lf 125357748158536) (lf 121509793849541) (lf 121509793849541)) (node (lf 2105521) (lf 909801898499457032) (lf 2105521) (lf 2105521))) (node (node (lf 1155085) (lf 1035944471588290644) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 1117018059967332392) (lf 7449485359) (lf 7449485359)) (node (lf 122610110881943) (lf 1130485978969063432) (lf 122610110881943) (lf 122610110881943)) (node (lf 2105593) (lf 765699900402040852) (lf 2105593) (lf 2105593))) (node (node (lf 12013756563) (lf 128649974464536) (lf 12013756563) (lf 12013756563)) (node (lf 3959840795) (lf 900819985864540214) (lf 3959840795) (lf 3959840795)) (node (lf 14832803997) (lf 1130493677161185312) (lf 14832803997) (lf 14832803997)) (node (lf 3178801) (lf 720660609754202138) (lf 3178801) (lf 3178801))) (node (node (lf 120956816408716) (lf 7379517370382741323804) (lf 120956816408716) (lf 120956816408716)) (node (lf 117111747289221) (lf 981896874993221690) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755045) (lf 828739306377019400) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408249) (lf 8781623050071129653290) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7158066364012550996100) (lf 1026915282369413164) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 117653516009512) (lf 57727649128487) (lf 57727649128487)) (node (lf 1827023) (lf 117661435084876) (lf 1827023) (lf 1827023)) (node (lf 1126035161941164210) (lf 909804095509004300) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 253969) (lf 15704580202) (lf 253969) (lf 253969)) (node (lf 26941055115281) (lf 981879282807029804) (lf 26941055115281) (lf 26941055115281)) (node (lf 66526426882073) (lf 1130485979237498892) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227913) (lf 107756837699604) (lf 3227913) (lf 3227913))) (node (node (lf 118208171532435) (lf 954875276826345496) (lf 118208171532435) (lf 118208171532435)) (node (lf 483383) (lf 8486367065097252634678) (lf 483383) (lf 483383)) (node (lf 7181475939) (lf 1130525563267301412) (lf 7181475939) (lf 7181475939)) (node (lf 3178821) (lf 8191102054232423186464) (lf 3178821) (lf 3178821))) (node (node (lf 10671579287) (lf 1053928081825677340) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 1117012562409111610) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 828744803935240200) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441023) (lf 111063023288394) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1105927) (lf 105557411708939) (lf 1105927) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 963880277192015912) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698586323) (lf 119860995244116) (lf 14698586323) (lf 14698586323)) (node (lf 16577650871) (lf 828750301761896460) (lf 16577650871) (lf 16577650871))) (node (node (lf 1433735) (lf 963856087935844376) (lf 1433735) (lf 1433735)) (node (lf 1466515) (lf 8633977040986658373676) (lf 1466515) (lf 1466515)) (node (lf 136354006204616) (lf 137999446966292) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195157) (lf 828750302432985110) (lf 3195157) (lf 3195157))) (node (node (lf 48929945329673) (lf 15435874328) (lf 48929945329673) (lf 48929945329673)) (node (lf 1153027619828400288) (lf 8486457137089800208438) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 59930430971973) (lf 1130514568553513002) (lf 59930430971973) (lf 59930430971973)) (node (lf 3490125) (lf 972865487422292000) (lf 3490125) (lf 3490125))) (node (node (lf 105563922071696) (lf 8486421093999130017820) (lf 105563922071696) (lf 105563922071696)) (node (lf 118760746287240) (lf 8412634137495366893632) (lf 118760746287240) (lf 118760746287240)) (node (lf 7315693645) (lf 720650714149552136) (lf 7315693645) (lf 7315693645)) (node (lf 1105944) (lf 972888577166475338) (lf 1105944) (lf 1105944)))) (node (node (node (lf 79791760605869320014209030) (lf 1026926277485690944) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90673421238059478307602444) (lf 1035944469373550632) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510599237829) (lf 126459138850916) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056411) (lf 693636807732150292) (lf 2056411) (lf 2056411))) (node (node (lf 1187981) (lf 963864884028997656) (lf 1187981) (lf 1187981)) (node (lf 135802102669479) (lf 8043744281021662281772) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 1130514567211335702) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277089) (lf 882787995034877974) (lf 3277089) (lf 3277089))) (node (node (lf 981871590655615114) (lf 1035913683047612444) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55531042086981) (lf 954868679756480570) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 138001863475268) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424615) (lf 999900283486847014) (lf 3424615) (lf 3424615))) (node (node (lf 8338730055520019054755) (lf 126454307012636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314768067) (lf 8486529200181396406336) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449960527) (lf 7969786148149640167432) (lf 7449960527) (lf 7449960527)) (lf 10470121500)))) (node (node (node (node (lf 1335429) (lf 125353654517800) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 900819985864507432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758931085) (lf 8486529204579442917448) (lf 13758931085) (lf 13758931085)) (node (lf 811091) (lf 999873891047030792) (lf 811091) (lf 811091))) (node (node (lf 81000834017446539126980612) (lf 14362001419) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 385063) (lf 7379517379178834346028) (lf 385063) (lf 385063)) (node (lf 1108007568621101266) (lf 1130494775062216712) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3187075) (lf 87965628104724) (lf 3187075) (lf 3187075))) (node (node (lf 10182728842672787832836) (lf 963875879145439256) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4094124077) (lf 12214288438) (lf 4094124077) (lf 4094124077)) (node (lf 6376087639) (lf 1130511269347491872) (lf 6376087639) (lf 6376087639)) (node (lf 3309873) (lf 828753601236353050) (lf 3309873) (lf 3309873))) (node (node (lf 2214846487) (lf 8043600157037493141532) (lf 2214846487) (lf 2214846487)) (node (lf 7822338331541218279556) (lf 1053954470104891450) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500754985) (lf 693629111150739464) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506553) (lf 882802290967740464) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483101701) (lf 864791188308672523) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 126450682773544) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040845519) (lf 8486484170782192386124) (lf 16040845519) (lf 16040845519)) (node (lf 991351) (lf 1071933684510261260) (lf 991351) (lf 991351))) (node (node (lf 647199) (lf 16644137080) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 1053936877918699564) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426767385) (lf 1130493675819008012) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178765) (lf 122052099489812) (lf 3178765) (lf 3178765))) (node (node (lf 963857191810515078) (lf 1026932871938015256) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1581121) (lf 7822320307239519846454) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 1130500274633703462) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 101165807747104) (lf 3211591) (lf 3211591))) (node (node (lf 1318945) (lf 8412580074508629049372) (lf 1318945) (lf 1318945)) (node (lf 57730333745223) (lf 16643981370) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407411962059) (lf 8191029983444245594120) (lf 131407411962059) (lf 131407411962059)) (node (lf 85771235328024) (lf 972885277557702724) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 581639) (lf 119855827861562) (lf 581639) (lf 581639)) (node (lf 8633859947400709554314) (lf 1053952271081603112) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134467) (lf 136353669906516) (lf 14430134467) (lf 14430134467)) (node (lf 1693419988264583272) (lf 720652913172807692) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695919) (lf 94560953106456) (lf 1695919) (lf 1695919)) (node (lf 12349489316) (lf 8043699245025388494892) (lf 12349489316) (lf 12349489316)) (node (lf 50033349713947) (lf 16844898324) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227927) (lf 720658410730946582) (lf 3227927) (lf 3227927))) (node (node (lf 50031738724379) (lf 1117019159478976536) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 119858981978166) (lf 5033746499) (lf 5033746499)) (node (lf 107598678058756990325784612) (lf 1130511270421233712) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3178841) (lf 972867686445547556) (lf 3178841) (lf 3178841))) (node (node (lf 2886000675) (lf 116558702215196) (lf 2886000675) (lf 2886000675)) (node (lf 58829040083011) (lf 116561118134336) (lf 58829040083011) (lf 58829040083011)) (node (lf 15906726117) (lf 828753600028393480) (lf 15906726117) (lf 15906726117)) (node (lf 126452897726488) (lf 1071978764487688286) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 109960357789828) (lf 954873081494143048) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318390243469) (lf 1035945568885194792) (lf 97318390243469) (lf 97318390243469)) (node (lf 120960574963908) (lf 8634112179761805312100) (lf 120960574963908) (lf 120960574963908)) (node (lf 1711431637323710524) (lf 82468069883924) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 11879587985) (lf 100059450884120) (lf 11879587985) (lf 11879587985)) (node (lf 828762948696850582) (lf 8412697176895033917484) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956382669815962) (lf 1130491477735243802) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227943) (lf 82470351978518) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236565) (lf 774704901707366428) (lf 18143888236565) (lf 18143888236565)) (node (lf 112713432342723) (lf 1026926274868150330) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808136231) (lf 16845176902) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391851) (lf 7969876236634862157862) (lf 3391851) (lf 3391851))) (node (node (lf 11611185315) (lf 9150620974244193681436) (lf 11611185315) (lf 11611185315)) (node (lf 8634058123378647646346) (lf 8412634141893413404744) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943823) (lf 909828288926007304) (lf 16040943823) (lf 16040943823)) (lf 1053928084040663068))))))
set_option maxRecDepth 524288 in
private def p35118 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x245c0a4815319ce33fc0d982f51a0608d4683918d81fe07528c5c62f125307e41724917922e0cb4494518980c21a140cb90ef2239461e8c19174a30b07b41558264a30718bc18382e08d571c4400b876d0d5546063498cfca2ff0a9c112517d8cbe19fc3cb87ab0f511c1e3c58706a2f700740249179833205e28bad1750cea0cdc5b4505f8c72114425e850320bd1ac6358875aa2ef0a9c83951758cea2ef28b9c68501b603240d8916f059945c631f865ea2df09fc0cc516d8c5e0b928b5c23d1a251d9e3d58766a2d319d44ac51678f361e628b2c6d10185456633a8a8e8eb31eac3ac4b39867e19d459c9158a2c319d48b051638cea2afc1968ac8a2c32ce45c1515f9a2a45763498d10a2b7017433a9083042e43946824b39866e19d41968b38a2b30cc45925157812219d413182610062036c8355155836242aa8a9c5971fe942060db9080a2a3107c058514f8062007410682e48daf1b5c3d286b4a29b34142db8d0ea297012c89c5007a00e32628a4c6772009451e21c80e0a28b0a441498d3ca28710fc296514180b632846ad8d55029a0f0c03b513f885e351289ec23b1a5543c607890f0a27744ec89e8cb502fe32e289ec1850302335289dccd719fe060c65e513980c2449e07e80788bf301743678701018617e410f510985624422351c0c30d461c2a384c7a30e1132fe8938cbf198544de8868cf500760534037513583be15fc10f513380ba420c10e857f1aa944c63c986fea25f33bc66d8ca1225b0524095512b81da03a46495129845e08d464e512784de09ac69651258dea448e3c986b6a24305fc0e1510780ba08d4883511f8b6e351a88ec0f100f1446e0a681c2a23310c46a2511780b6030c8648132a22b19dc241848d0a623522889c5770afe35fa888c10103a9443e07680e92122324a886c6770cea02541fe84151991442e07780ed1935435638590d50579442634186810c3132fe1348cbea20f00f403751059a8e440e2bf8d7aa2031e94360507da0fa0af287fcd030afe34323d3c6210cfe1e9c3c650fd81ee43ee02780aca1f31e9438550c7a18e1bfa87bc05d21c543d60ce818101860274879c6c90f461afa878c08f009202b2877c6850092065a848c43521211abe21684311af51ab63a380c30d5e1b4a34fc6fb0e061a7c35686b30e8a42ea876c6cd01851a9e06186c90d9a1a7c35386b30e8242ee85d8072a1d71e4c3a050e98e061db43a250e780ba017c6a250e583b20992871c1df043143866b0857f06be0ed2848c08f0cee19d484850df86be12341da50dd8062099286dd0ab1a3943662188d60a103024484050d780de000c09550d58f4a1c62869c09521a310d407050cfa192030a862d0c5018543363c986dea197019403c50c98dbe431e3c986cca18b1b3c818812a9adf35bc65250c3844e430631586230b1535be1208d6ea17f030c36882bf0e3f1ab438f50bd834a06a467c50bb800e0eba85cc0890116341285bc7a30db542d602d803f01d60534859c06f20f7030c83d86b2a1631e1c37650af867e070a844c67720fe41dc84450ad834a04aa855c189213d42a63d186faa14f1e9437450a5851a428e0f382648e9f10ec29646a98f461cf2351c7a50d9500260b286e90dda1a8c35486cb0e9e030c00483e6a14341ec378509f8cee05de0488176a13b0324166509b8d3e1acc03750998dc21e1c3805097825601bc84ac6db0f461aca849c7a50dad424620a83fca0570254815508f8d5a1c0a846c04900f11dfe3d5877ea1171c0c06186ad0da1420633b9080a11340146c5508787a601fa842c0912101420e0ef8216a10304440bd507f857641f6061871720f71e8c364507982fe339283bc42f1b0141d669d907383ca089203fc06100fd41c6186866ca0df0134800506d81f201e2835c67720d302440bd50678716419628a8478a0c707bc0f88636a0c3132c335505f88da1d6c33086b18d621e7a82ec2d305c1416e3288699061619ba82cc6970cd5415e0f3804f0419415622a84c708f5414e22a90518a2e11ea390c7b50e41413e31c8660a09b1444346504b8a3241262f3868c8f231e44310475d8f6a1d72823c2cb058a0382822c1270921410e3158ff8a08315a43458478a07f0074019839ea07b018407d8078a0771bec3d18716a0730324066852ca06f033406e81cea06b018407c807aa0671d0c818c7870dc140be0da852ca05b034c06c80368eeb19fc3ba879b0f5907a60f481eb0c6d40ae21d8400a053193c293502780c20404812c3d500f5408e0d981cca04310fc070501f8c4a18c4251501d886e406e0da8528a0331a6433950178c9a19c280ac0f9202706cc0e7501181f2403e0308078a01b03e403083d300f5075e26c9005200d07460eb80c903a1402e06d81d2a013018407d807c894f129c31384a0a00f32ac26e8cae9fff06d40e7452b812a0d847ff45278a5603742935005836a400e21b852ca003018407e83d100f53ffe207843507f13ff61058203006d3fee3168ff98a321a323b2c50507c2174c270867f0eca1e9e3da87a69fef07b412e4ff58c72197c2ae8ff38f2e1dce3d587729fe309cc7f7c67f0e2a1e2c3d74fed8c6a0b827f5c7950f671ed43d94fe98c72190c25b86609fcf04640ba4fe58c62189c2c8858b055e08927f1c45908b600da7f0c1ed055608b232ec6390cb9) (ReplayFast.packedGroup 6 0x10ac219842f20ee35546bd8d7f1a420ff4200910d029a103c3098033007635c46b08179079209ac0be8bfa9a67474c01f8d330e7a1e8c35991950bea06c402c91c91a3603ac0a691bd00dd47661518d5ca39334cc3a087930d9a056c33081b103360164033808b0536030c075910b1a3a47248ebc5b70c2634a28e9cd330e821e4c36682e90362066c02c907323a6345c045829b01d6030a8eac3450581474e8ca90731a5934ce69991c9a32a0ba42fa81b10336037406d80d5019e016433b8675044a00c401a8179080205f46918d5701d60534045829b01861b243d186f10662070a699d19505d217d40ad86610362066c0468d330b6e346c15190731a5a42d48dec23f1ab541ce06d80d520e534ce17485f501b6035402c91bd2392474c2b990df20e634ca83ac2e901b6035483a51d381ba036c06a8675045a18240f28d3aa39302348ca85f50362066c06e80db0cea474c304808d232a01642b990df1a4247246aa51d39a5235748e4c29b216946f606d80d500b2089411581e50ae6437c699823f1afd460611d82411a7120fe1de83ae8beb42040dc8cf923760f7c676919519de0a6c0d88ce901d6066c02c808b01861b343c987410d921e8c35985f5107e460285dc573044d20fe06e80db00b219d4304857319ea33ec1e190ba8beb42042fa8cf1048233ea2fad081037233e434990ae87bf06c40dc90810336037406d80590cea0f7c2fa8ce919f203ac14f91bb107e46f406186cd0f261bfc8cb823119d645dc67781df043e15cc3049180a32f036c06786752106085c8728cee907f42042fa829f036233a407583df0c5e188c107830500b21a041aa8cf1046a0d1441f91968beb06c403391c90bea4746075910b1a3917d68e483df02b619840d881b90336037406d805923a208d41188d1d236217d43c391c4a3a30f7c0d8908103360a7c84b9169a2d2053466b51cd81b6033c33a9083042e439468d509780b2435c3b68703042e00440029096a3930f7c0d881b90336036c06780590cea472414f91d1239a34940a690d70eda1c0c841821721ca356286bc0590d761b8c86b51d1a3920a7c1ef81b10336036c02c80eb01ca32f48d48cd71a3605240839083213204aa8e6d1c9053e0f7c0cd80dd01b6016433a91cd0f0e1b3c3808217043a00342b980c30c12473e2199076a39b0f7c8e291cca18f431c10e51cd8c46083c0d880dd01b618ac33a86931a52472e2c88608a393036c0d882310472215c1ef815b0cc206e40cd80dd00b2470c2fa87870362471469351c78cee0cb458e51c58dee1b840cd80cf00b219dc0a6812b020a05e40be81c4a38734e48bb8d5aa3831a4c6ae50a19a3645dc68b485781d6349a1efc2ed07bd071e06190a1038d0f7e0d8908100b21a0467480eb053e0f7c1aa9173046a0d148cb833710ad465e84081b119d20d140dc8cf92376066c06186c90f461c5c16043dfa10206c48cb83dea15f184c67e43dfa10242bc65b803b037233e48dd829f036233a4075819b00b2036c8de80c30d961e9435086c90f461bc435986bf02b6198406480cf0cee01bc10983df02f205f40e1809b237f0cfc13382cc87bf42040d88ce901ba033c33b867500660414200801719a633dc1ef8185013942be84081b919f246ec14f81b119d203ac0cd805901b646f406186c90f461bc43598cd3007a054c037823119d642bc8c451bd8116021c67791a9196d46ee2178cf4a2e70bb467850af82fa06c4840819b19d633a485791728beb0a640ef808b0cea1b3c38080c3043e15cc2fa860920ee362a8dcc10b034a022c18c82ed02c62f848dbd0cd0dd546d659c8b82a3671b4412887118eda1c428d8c6751a5e353c851c093214546b68d68d14a2ef079c8bb51af80c606ec24b813ea35b0c646ae51ab8802358a39dc7930e751d1e3968746a353023c33a827b04c143ce87980c2a34f1b2c061515581d6039468c91551981469608481071a06420467651a18632353a8cac093230945de33a809304f2098a8b8c2af0c3145a60a49194a2c744940e151598632058a5fdc05901ca2fea860c0eb01ca347468b918919792fee04d807117db448c3614be1821604aa5e2c31904a11cc607f8730922f01948bb4731836241ac01280312102024431786230e620c12358c08b04a119868ba8cd50cc245b435891692102024431786230d0606c483590ab004a0c148c2828901fe1cc615380e10e62089a3ccc63922e11cc630190c08cc345b466a91750c5e19d48d086b1041a1984170918306122fec1968bc48d634204317862303ca0c12330d16922b2335431f908122ea18ac34181bf230615a435887310f361e6433046b18d62458a330c63f0c72198448b815702a2334a358c36d0c7219dc33a891700da468c5f68bcf071e2f8425e84510a061984358846aa3470c8c15a8346a34302443428677003a013c0bc817b036206628cfc6830cea0a34145919d854a09928c2c67523091c8e3d58722a3370164075819f038604ac86686f4a3331e1c387519799a646560a98ce8a2d333548b49081230e4204674814919ad461e0a9814d19a533568c38cd4922f19d448b51938e2246463b686c6a31f34048c5c0f504fe0b328c4c08f01ea09fc87d51879a12462c68091870cea463c64c80612312012c88e90112276270c19689b6a31f461c8ba91590cea)) (q (ReplayFast.packedGroup 6 0x33c02c86750632057c6ac826504c246a40ec8267199a085c072803b013646443815155865a286a8a2c2ed053e06d4085819b00b219dc293848302661b843c38701239a08e469350fb9a2206d467f4cd785da2c6e1968b1e843704a409280bd01ba036c06786770c5e188c33a862d1a0634640da83051a92086c59884dd1a8e10046a284a9006a12341328d3d06320cc458d4b318662471a10dc1291a3206d46a4913f01b604943178623060a02f468180890336037406780590cee19d410d8d3d04ca098401a82670802351c26e8335058e34fc0768295217d0cd633b8b31066e2dea10dc1291a3206d46a48125017a340c33b86230c5a0c6410d8b7b0a3e12a45bc421b8252346414d81b51a9244fc0e4821b1a7e0d246a0421b817a340c044819b0192033c02c80ed217e099c1358269198243ec695412983360cd466b8129029a03ac0df80db019e01643408675053e425c1188239228a09848aa810b17c2466c36f817d03021e4c10d872706aa0cf418c8cc3231234b28aac0bd1a25451666b8335037e1a0410d9119858e0d5266bc335017a04a40a68d030216335c8cd4d3986320cf219ac1bf024a02f40de82ed1a060cd466bc17f19b11cf6891871a866b1cf466080bd1a0604a40a680eb0336036c06780590cea070c36d86f7066a0c643c38d3d0e3a099413091a903ce099c69f8d2b04760aea39ec0bd1a060224094814d01d6066c06d80cf00b219d40c081c30db61bdc18c87871a7a1b1413082670076026a36dc10b01120acc0b14339883e112a159c6770dd61e4c36f812d0906149a094c331067e053407580bd03360164094821b1a0602245f086db0dc21e8c3c386bf0d661b3c19c80c3056634ac01f806f047e352a159c0eb0192033c02c82b300de00e401d8cc1231202b469f827d22890ace05e8d0301120cfc07580c901b60acc69f9189059a330413383df8076335a19cc0dd01b618ac31186752232472c6a6421b829a03ac05e819b19c60ce4683821b1a0245dc6828299212e08e4689421b829a03ac05e819b01ba036c02c86750462076c84b90d705421db468a870304350ce60cd8ce306720534075805901122f8436d86e10f461e1c35986cf0e020f7c663873d007608c40374ce3829a03ac11a8293212d0f7e02c814d03362f8437087870e021b6c3d186b301d6037406d867507be338c84b806f0542001401f889f0437086c699c5730c11338e11882392385335e0c0809a913f35748bb8d3a87bf01640a6819b17c21b843c3870f0112032406d81df05320b341338bc486730534075819b01b6016419c808917c21b6c37087a30f0e1acc367870107be08d411882390e7a462c69c473d8336037406d86752362077c14c80c3043e43642b985f58c1235aa1efc14d01d6066c06e80db00b219d484b806f05260a641508005007e46c410d91a90ae618246ae4339829a03ac05e819b01b60ce484b82930532341c8d48d04867302f406d823504620ce2094c1bf02510ce68c78d0682531a140c980bd81ba036c06786770cea06e40d883df0bea02f409491551a9234648de8d331a7a455c1328267006200d40bc840102fa351c0468339068a34fc8e291a90f0e3304362809a867305348cd91a519b104a62fa81b10372420406e80cf0cee1a043418675232a04a439e8339085610cc21790771aaa35fc6908d7b0c260ff48869091081e0d541448d61088a35c41a2826b07922b0239ec6230c5a022c6aa848d0952227a19cc129232a17d40d881b92102066c02c873d1a3603ac19c8cd701850ce68ca86230c5a12a46aa848d06722eaa66bc5f50362465468d814d01d602f40cd80cf00b219dc36687930dbe04ac082817902fa335a39ec5f5036242048b48ce3017a17d40cd80cf00b219dc39e8179020a04ac37087870d9e474a671c1b100ce03ac88580e519c6347239ec1b100ce1cf48e8829b02fa066c02c8cd701851cf60be819b00b21cf46718cd723a70a6c0614cd7817a17d40d8819b00b21b2436687a30f261bc436f812b020e071466b4ce382b619840d880eb197a42448eb8d228e7b06c43428097033104a68ca80bd0bea06c40dc819b00b234946ac80eb029a022c14d812901861b343c986df0256041c6714129a32a06e46ac808b0bea06c4692814d01ba033c33b867523b6360c2008d7d00660d8421881791aea362c0be8041077a4244666861317f609ac6b340bd8bea0f7c0d881b90336037406d80d5019e016433b867505d202f46a48d25232a03ac0a68d5901160a6c8398d37007e07748e990b500de1acc3d1873d0d3a476c6c184011afa00d41ac8361045a005c6ba857302520ef41d851db885235f28e9c0bd03720ba41ef8d4920e634dc11f8d88a39316dc6c140bd8bea0f7c0d8819b01ba036c06780590cee19d405e91551a32053489f91bd1a6634f48ab826504ce00c401a81e702f21004695817d1a8e02348e487a50d82026c66091a91a7e0d1414a823b20fd472636586f301860cbc0e14d3387be46f489f85f5036234640a6915502b619840cd805901160a6c06186c90d9a1e8c3c986b30e8234cc6a385b71a9a352c03782410c2634fa8dec03d19b1350e02c8041079201c2699c3df227e17d406e80cf00b219dc33a84011a8a0d641b0848d075a0ef46a140bd8bea06c406e80cf0cee19d48ca8d33017a) (q (ReplayFast.packedGroup 6 0x8ec13482ba9a6304a48ca82950e3202f485c819b01ba033c02c86770cea34c468a8d29235a06cc0da8cfd1b16042c83b80c30d961b343d287930dd21d040b484dd1b0e10046c0835906c212341d683bd1af134c602c80bd02521c648ca82952172066c69890a10b6e35b406186cd0f261d04844cd6d01ba033c02c86770cea1a4c2f9883f036a348c2008d2106b20d841d783bd1a3d20fe06e80cf00b219dc33a8d83080235f41ac8361107d35b684484331ad934c685c8cd51a62428668d903b836a35be3498d589a63066c18c86931a621c2c3d286cb018642246b6c431036a35f2698c67504aa0ad452046af8d5e36042148d868e3334c438c8d6f04d235b481d50798d92030a6b6c129230e06ec69b90791ad940ee34081bf06aa1c646b780bd2076090415a8d130632242281dc7191ade09ac1338129017a465485c819b00b242bc8508d7f2076333c21490911b0942be6b782910d6e1e4c38d91d4a1430324067805900ee350c03783c31ae200e48a88cc89adf04a4698919500ce35646ad81bb04820a5467791d50e7a450238cc683025202f48ca90b9033601646b7828921221c646ad8d551aae0904214829520f91c663418129232a35bc1449091017a42e40cd805905221c641a28d0d1a1e10a485f471985221a043418129232a35bc14490910cea06fc05e90b90336016433b8355068a0c6485f82bf16f62e0c38d871907c61e4c3d28d851af61adc38582410786094400280729adf04a40df9195017a1a041aa8345140a09046898d5b155f0d1418c8aae9a6306fc0949195017a037406786850cee1a0c33a8d31085610bc66b8d551af635fc1fe90910a5644342228195051235c40c0826b0792260a698c51d037e02f409491952172066c02c8d31052a35ba83cc2f520e540ee8ca8d5b052235be06186c90f461c5c8ea4d31825202f403391811ade41cc17a81bc99af10bc686472781da184c68e4129a38a04a2368c319175d04a6094821b85460a7c6a641298da204a40d9821b017a066c06d80cf00b219d43938d4d1a2a34a46c590770112030c36487a30df2335c6ae826504c207640f382671a7608c401f81fc99af02f468a80890336016483b80c30d961e9437480dd019e19dc33a831920f2058c0b3800309ba361c1fe840321ea2d7e8488cd08e4f1b4410d80bd0d26352468887271ab20c645af84311af92d7e3938d5903be02f468880890336037406780590cee19d406186cb0d9a1e943c9870b0e82095c2db8d83080235f41ac83610afe20fe41f8d748e4f02f468880890336037406d80cf00b219dc33a8265006a07640f384011a6e360c118842d0bf215fc6be470389ba358a1efc6770cea0f7a368c1290366086c05e80db0cee19d407580ed01ca33fc6928d291a3a32f48d490911a360f7e69183190b6e13745da4129825202f4673821b19f2033c06e86770cea036c1ef8cef04ca00d42008cf709ba33b40f38ceb04622a122fcd08b04310f7e094821b19f246ec67683df017a339c044819b01ba036c02c867505321c9c67e86090ae617e410c87030eda1b44061885781da184c67847278252086c3498cf8843704a40dd8ced043617e611c8cfa843704a40dd8ced036a33a43178623060a037406d862b0cea086c59c8b310bf20f7c05e8ce701120a7c075819b01ba016439387030eda1b4435d80c307c610c489b8cf68e4f0a7c363c331042d086e09481bb19da0f7c14f80dd01b6016433a821b043215cc3048cfd0afe33d21efc0db019e19d40ec81df04ca33ba10dc059025206ec05e8ce719da06d467480eb04360a7c37d87a30e2e0f7c160917287bf06ec09481b519d203ac05e8ce7011233b414f819b00b21c0c3b686d101861bfc3c9870d0d8e037406d862b0c4619d41ef8cef03be0c6412b85f70bf3472c67e43df817a06ec6738089036a33a407580db019e19d413091a904ce0f7c65b421b81120a7c0cd80dd01b6033c33b8675232e1c0c37d86ff0eda1e8c3c986d10e2e1c9c061833d063233bc1328261006a099c20082bb19ee33c421690ae825318bc31181250252086c66b82ed060a17e442b8d3121420bb4092903b02160bb414f80dd01b6033c02c8675163e0c645af821d042e15cc0ec860904ca47025afc19b0cee1c0c3b686e30266147c5af50898862348281dc0bd037a35b46b38349066a45a458a4d318252086c66b82ed024a18bc31183050bf2215c14f805901da34c481d90a12112362a850c2ed0bf2451442b508981120a7c8448d590632286a844c19b01ba036c06786770cea0994130803504ce100483f842d1b0540ee02c829f05da17e40768d3110ae022405e819b01b6033c8c78b1f0d2619d484491ad1a67099c1304d3181ba036c33a86090ae640ec10e4857853e02f406d80cf21f6456c37d87a30e2e1a4c68a86131a0e03b416045f9817a08e46898239046208d4176829f0336037406d80590cea02246988d1d10ae42840ef8319067a1c9c39487930f0e1bfc2fc821f1a6634a2698c231046a0bb406d8b1f063246c46988349166534c66a891771a61471606e86752387036c8d2c609233718ac3118590a3230a4c06e80db0cea18242b98219207740ec160478f8f561e3c310518f80b2042c0cd91cd0e061db43718133091a348266bc21b024a18bc311830519ad45a6044829f01b6) (ReplayFast.packedGroup 6 0x13740af8161011202f402c86770cea10bc1ef810108720acc6ab8857012a0ff4072803b01c2100c04e828f21e50f7e21784dd0112016433b867508720acc6ab8d1b10ae02541fe80eb0076100c87a82950be90ace21c862b0c4619d40499185055a472a094c6cd224601ca05ec0bd056603b407281291a0e32e48488613228904a63818677175e0c6409482b301da1aac39383df036a465483b47278c263582381c2b301ca0374355910d07be06d407687031b02463c35583df036a13746be46ab87be06d40d982b301ca04a48ca86770c4619d431684a90e4e1aac83b8319176a2ea48d885b7231643028d8cd8b091a33f2355c72707be06d415980e501da462c86084dd0d56359a8c5cb5f0d26461e8488ccca183463c6c346ab8252465415980e507be06d442b8319036643040858727017202f485c80db06be13746c58ccd0b6e1aac69b91890392462a860d187212232da42bcd59198613748488d568e4f18b41ef81b50c4606cc25482b301da04a48ca867710ae1c9c30991a11ace347e2468ba88e4f0acc07683df036a0394381c613198e359c84887028beb184c6a743df856603ac0728cbd2122348c09491951a3617d469485b70cee19d41ef831906ba2ed468f83dd083e2e7a1efc2b301d6039465e90911a4604a48ca8d1b0bea34a42db80ed017202f485c868507be0c6469281bb19d2042c355819321811aae02c803f03ba1aac12b45f5856603ac39342b3817a17d41598d0ca35733f4085831902d141d634991c88da71b4c06142b38bea0acc0da9074a31f1a4c6c151518a0e0c642db84dd09be0f9412a825707d2323c347832722a1461e67c84dd19ed45663498d7c8567461c8c781bb0bea02f409491952172066c02c8d2119ea4564085814d0565456667a8d55021645628cbc7930d49463e2fa8d2102fe337a8c3c5f520eb41d48c0cd7d0d2636028b4c69319c941de6b78d5ca077100c1fe483f829204b236dc059029a04b22fac0bd0252465485c90770336016483a8cf301861b343c986df0d921e8c378883f228a17d46ae903b1a3645a436d8d6ea2d304a48ca817f19b517d683a883f228a02f40949195217241dc0cd805919e6030c36587a50e160c648b4825104ce17d28b4d0750252036c06a81d9218517d683a883f228a0c6405e8129232a42e483b819b00b233cc06186cf0f0e1ca42fa80c901b6035431586230b1608ac16682e9067e0cf28adc05901861b3c3c387290d9a1e4c3a086cb0f4a1c2c1de835b075e15cc113822b03b20ba412891bf067945460f181e10bb61e9a8a2c129232a02f48a0c661226f453468a50bb8b6e0faa857c31706261e9a36dc0bd02524654682819b00b206ec677814d17c21b6c19481c299e70a6c8ec483fa0ee41d405e8129232a42e40cd80dd01b6035406780590cee19d41ec83fd0802103c8488403107e35746a982a319e6030a41fc03520ee41d405e8129232a42e40cd80db01aa016414d80c3107e33cc3498d7899e71b343c9874106b200d402c83bd21760eba41fc0bd0252465485c90770336016414d80c30d9a1e4c3a080db01aa33cc0da90bb107d33ce05e8129232a42e483b819b00b20a6c06186c90f461afc6798d1f197a010489d809c99e70a6c83b80bd0252465485c805919e606ec6888d75226e3332679c29b20ee02f40949195217201648578cf3196e339c89bc04121e942be05e8129232a42e483b819b00b20a6c06186cd0f261b7c36487a30d66036c06a814d215e342c02083bd00e142be5f090a185d2089283bd0750252465405e819b00b210c421786af1a2a35746c59091036a06ec66883191a5233f40c0814d0db541d630985f48e3310046ab45f58252465438c8d4f017a341c06e80cf0d0a19dc33a83190bea35a46b083c3085e10a46b38d63036a0ff48488d1d088a06546638181135117d638c85f51ac134c619387a687cb0a6c18c8013002a05a41f282568beb02f4094919521721c646a7829b0336016406186cd0f261d0406e80cf0cee19d46b483c30bea0ebc1ac835f235517d606e80db0cea15cc2ba85f49a4f1a4c6b34719817a04a48ca90b90336037406d80cf00b219dc33a87191a6218242b982951a4e06cc0da907501861b343c9874120ee42246c48cfb21be12346c283b506b21002844c24107861a9a83bc0bd0252465485c82950336016406186cb0f4a1ba406e8d0d1afa355467a8d7f0632042c120816920fa1374135910d1af541d63418129232a02f406e80cf0cee19d483a8d0d1afa35546bf842b063235ec1fe910d212214ac222826b051235c41e48ab0a0eb1a0c0949195017a037406786770cea10bc21490fb1ab236246c1831907860ff48488445199a0a2483a4d27852a037433a80db1a621a0c09486090ae61c6405e91952172066c067867719fe346c6938d21063209041e186a70852348c1fe9091088a0a2465e907584d62ac2353c0590d4d35b635683b29a6334c40949195052a1c6405e90b903360164340867520ea35b406190770d9a33fc68d83550f260c645c187410b6e422283bc1b50e3204a48ca82951a6241d405e90b90336016406186c90d9e1e8c3c387170e521a4c87d8d5906320cf41749073214234da83ac0bd0252465485c819b00b234a46ae91ad036a362c83b80c30d921b3c3d187870e2e1ca419e90752143)))) (q (q (ReplayFast.packedGroup 6 0x1acc3a08071000e0eb28e5c62b0c4619d48e551d78cee19d48e9c0950801474621b815c964b16dc59251cd80ca0a9c07051c98cee401468e4c898cee401468d8341197932166ae834119a10786374870b0e9a07821bdc62b0c4619d48e442558cee02f4213852c83c7069c044837a83c30c6414d81a7011219d426f84db07ca16dc1f4825710d6095420185db002207740f181e104ce1a3c0b1817d064e02643d38c851912013c05a51c98552472a8d4c677017a1d3a8c5c437230f02f437cc6770a5907f604986c90f461be433a826104ca099c0ec81e71a5600fc11d81fca2a30d7c02c80c30d9a1e4c3a080bd0cee15fc1da8483086e14c281dc0590afe08c42fc4d778906445a44fc6cd0f261bfc6ae8093230a353410d80bd00b219d444f82a50462076c1328217004e00c417482ed027a33f26bac2ed212d34de5e182b31aa92f0e21482b31aad2d7e14a829f1a7d1aae15686aa86f7042c0b0c2ed222d05760b0837b02ba2d7c434cbc30112069c18c8868978703948c348699b160a7433a86771afa10c404a805901861b243d186bf10d2359c848843520763332434cbc31b1635f4218829d00b2030c36687930e821bfc43480bd054e215a434cd8b053a35f421880bd00b218ac3118d490b2a077c2bf821f10d20ecc17482ed0906050c67c4b5f82c20dec6c5815d1afa10c404a80891ab246146a482a10afe34dc0d38b5e9a6f0dec6ac815d01da47241528d6696bf02548c28d49178635f45af86a7046a359a5e1c6771afa0ef42958d7496bf02f4152885682bb05841bd8d8b0c56188c33a8d8302ba03b40728d67199a0d046ac85b7063235f42c58d890afb15d45e1457b9a92362c31586230cea35f42ca83dd8afe2f0a1a0c2a5235105761bd8d8302c20dec6c5842d011201640d382a301861b2c3d286e90e161d340ae91951ab216dc18c915104e3095c008816282bb05841bd8d8b085a02240d380590546030c36587a50e1635240ae8d590b6e0c640ef825682bb0dec6a481611b1610b404481a700b20a8c06184db09be05746b3823501260a8c06186cd0f261bfc36487a30e2e323c33a82c120fa0d04133826303b2079c2fc82171a6e15f42bd82eb04e21e9a0aec0930d961e9435086c90f461afc1bd808900b219d415291a904c20994666826703b200ec8e2809b07ba057400b437b82c235dc1bd8b5f239940ee135903a96bf06a4044918b054e475c8c582a716bd462e8e9918b16bf1a4c8e7829b00b2030c36487a30d7e35ac04a86770cea2d7c1358435207740ec8e251cd9aee05848e680950cee19d406f840106c20d6414791cf0352022402c91d10186474e072869316bd474634986cd0f261d048e780591b0235e41de851f0759215e04a86770cea215a8e6c1611aee0dec0d4808906321a4c8e680e516bd47366a681df053619d433b8095239e016406186c90d961e8c3d286b30e1609448c58d6b23a209ac1b08cd108320ffa8c5c6750cee025405e8857886a040c38cc71908010dee6bb809502c2473c0d4808900b219dc34186752316037c14783fd0802100c01a802106b20d848e69195054e35546a98d4f00820ef407688570186025c36482890f461afc39b809f06f632fc2a9820ca39b35dc8c580df051e473415291d323af42448e351d382c219d433b8d77012a10041b091cf0352022402c80c30d921e8c359869323a301646a68d811ad635e411a8041077a01ca8e6c1612381462e6bb81612392462c8ca91c0a393025405e867501c6039442b8265004e43428c5c161043635dc8e781a90112016406186c90f461afc349918aa38b00ec04f518b812a022433b86751aba09841328267006a079c1ff8d3b0806105401f809f19a135de0b084dd0beb1a4c6c34161811202f402c86770cea05842fa8d77012a10f41ef84011afa35641b08d7500820ef48488ccd01ca35fc14782a9055e359c6a4826b03be08d41288073217b448c3864d7f812a10f433b8675231535de2fa808900b2360c6bb828f05520abc1568d671a92356407681df046a069c6be84290bf215e46c44d77887217d46c18161011202f43098d670d5636241208d591aee42f40ce80631a4a040440580e09aef0a4433a86090ae635f46b8c0ed085242222fac5f501be034426e81a902c2022433b8675238a0ff42078445171e35dc6b883c91afd35de1e183bd1aed471e07680e5198d471615782a9051e358c6a38d851af646fe076842f0af24222094c129018546ee11a85f88beb13740b080bd0cee19d421c86090c2615cc35585f5101202548c5c40100522ea2404c0bd0872184c3558d632316361412091bb101203828ddcd630d0646ea2fac1a90112355442b85f51ab610bc072829521111aae33a809304ca009c35551bb811e332c144826b1059462e6b18d570d021a0c08080f71a460d548a2cccb05122abe1358aae975319dc33a809517520ff2355c6830cea024c130826501c2079c35550f5875a1c0e241813e82c3058487a80d70e0543d633a83190e063564013802304c91c6601480e082c3137433b86750632058401380230052035c06c82650e311c0e05e86830cea0c646ac8093055a098413281e708721c0a5d4c44701c1058626e831902c235541ef8d7a8e07038430986ab81ee0a321efc0930cea0ab413280350cee10f420041618632) (ReplayFast.packedGroup 6 0x95464280bd02ba0acc8c086770c56188c2bf8595115a4392159c15d04aa18ac3118595230215fc159869307863622159c6770886304a12ac4390c26043407680bd0cee057415981fd863228e4086815d0cee01a4487410d83fa04340ae86770d0219d43688255239e1c9c18c8bb50bee362c80283551a520f6e1a28b7a84ab1b440fe825500ca0abc33a8427017a35fc0ae8677063220245da886107b603842238b9684ab095443486d1021a057433b868106322cc4802835516f60d146904b31966219dc0ae86d1063221a46a4823514712cc60fe8869227e08d4368831902ba19dc51c425590d21b440fe842f085204340ae831904aa092433b86831b0642441448ccd149309ac55b4869821a21a46b0433596620cd2434c1fd021a10a42178d632352359a368c1fd021a057436891cf0e4e217c2188d7890bf19dc3408d5d1b16024c8c290051a9a0d546948235068a2922393d0d91ad51b460fe810d017a1aac6aa842f178646a46ac46ab884e1aaa159c6ab1a9d07f6159815d011201640d3829501861b2c3d286e90e161b4439381fd19220a540d380890cee19d418c8bb502d20044084825104d6443467285b71af507f639386d1034e022402c82b303fa465414a80c30d9a1e4c3a086cb0f4a1d34374815d017a19dc33a8319176a05a4009810910be339434985f310d20ed4664c4830a61217e21b916910d11c9e0fe91951aa2355442f81fd232a1b446ae81a701120164159810d052a030c36587a50e9a057405e86770d023324598833506aa40143934cc9a32a022433b82e905ea41dc6778531021635da42fc1fd232a1b446ae81a701120164159829501861b2c3d2874d086e1c9e34988688da3069c0448059056607f414a80c30d961e9438586e90da20abc032815d011202f433b8675063221840b4801104a209ac21c8d7f0c120384404857301ee333c6b88cc88da30abc8ca8675087218242b98d552112356a0fec1a70566022402c86d10436030c36486cb0d9a1e8c3d287930e2e1ba438586ff03fa1c9c0ae8c910436069c04486770cea0c645da816900220944135910d10be447c6a6485f834e02240ae831902d2041433b885f017a016411a908321c60ba46b4813d23551c9e0fe8d4503fa069c04480590da2086c06186c90f461c5c159815d046a349c3938d811ad319dc33a85f3176a0cb41604d2783fa3552393c09301861b243d187170cea431c2fc82e903b22cc41318267057507f60d3808900b21b4410d80c30d961e9437481fd0632188c315859502ba022433b8675176a05a45d981090be633920fec6d1034e022402c821b01860acc3938d4d1a7a07f48c38d7c83fb037c0fe472782ba1b44311862b0b2a069c04480590436030c36687930dfe1b243d18717056619d411a8727012641f416082671662098c17481d9042d1c9e33b8d5d226615fc19b8bb28da3069c36881a708720acc0868089017a016414a80c30d921e8c38b8d271a7a08d416091d5067e444468d46d185360acc0ae808900b219dc06186cb0f4a1ba438586d1063221840b48167002205f4128826704d609a466090fd1a551b4636687930dfe1b243d1871700b208d484182e916620b02159c10d0566462c38142b3821a069c15991950e4e353c36883c31ad10ace08681a7011201645af80c30d961e94374810d034e057404482b3234205a40848cdca2b70c641768b1c9afb1a4c6a44d27817a1aaa381cd271ad51b460448059021a0a6c06186cd0f261d0436587a50dd209240ae80bd0cee468442f8169020a004c08583ad0e0633c22dccd67091a33c2086c0bd0da216e40864d7984aa35f22dcc2a710ae184c357410d834e043436882a7232a0194158815d017a324439391ef238219dc2dc4c91886e456444fc4391b010436368919501120164086861319e6030c8f6808900b21b448ca82a7021a184c67980c300ca057405e8677113e16e618c8861021f040c070410d8da246540448059021a10e467980c30d961e943a684390da2465421b8868821b1b448ca843919e6022402c80c30d961e943a6870b0dd2033436882a700ca057433b8675113e0c645da915b02d2059c34986911af2004c008810f021a324429582510bea0c9c2ea85b923be0f9a8f7d1871af947b636587a50e9a1b448ca80bd0cee14b4434c15d0112362c6ac88691b0647ae1af90ba913f1a4c44f50c7a18e030a8f0c2992105477e28687a68da302f433b86d1084e14b48ef91cf1b1610c48c051df884e0dea368d18b0da134c616382608da334c41bd91df034e022402c8d3106f6086c061815d017a19dc31586230b2a4604368857f115a2ecc18c90e58d2647846ac4d318872086c8c0862b0c4616548ef81a70112016406186cd0f261bfc06f80d302ba19dc33a8d310afe2ecc18c83370d263564872821e9a63069c044805901861b2c3d2874d0e161ba40ae86770cea362c648889f086a17d418c81df07ca2ed40b3816904a216ce1f385b30b721a44286810f021a34c28f4c73f23cf1e943a651e581260a9407043fd812a0ff28f0c2a523c1478e02c80c30d921e8c3598073000a17e28f0c6750126098416480e0a3bf35243498d4ca3bb34f41a08cc0a3b735342bc8d8c8da3057433b86d1113d474606190c9025905760ae8677017a474429651d981861b2436687a30f26)) (q (ReplayFast.packedGroup 6 0x16468a8d071a0643fc21880ed046a16e48eb83611a160ef48f1869f001a08622dcc43b11590f7e08680bd00b210f41ef91d700660d848358d0b1a0e34346818d0500820ef4076823500e61acc3d186fb0da2438a0fec10d0cc21b1c2dc91951a42420464281fd1af61b1c2dc91951a4219dc09786ff2102043433082b319e607f402c8681011a215c35f80c3085610b41f18ce51b16052480283551a520d1449046bf821a19848ca88570d7e16dc6aa46bf8d921e8c359805919ca00f40a4806f048236322dcc1fd021a19dc64490810b7206ac0d0815d200a33a22dcc12f0d8e07f410d8c890dfe42042dc8d691ac116e6363821b025e07f4644810d0cc216e412486bf0e4e10ac21683e310bd1afe8ab8267011a19dc04880bd02f6041484f817d0dfe420402c80c30d921b343d187930d7e1acc36f8869114a46f46768cd901360524660806f04fa44f2452c08d166121a602c8cf119ba2f0c69f45b98cee024405e817b020a42046a88cce83fb1b1c097810d0cc207f48ca8d2121021bfc6428677017a33cc80185b8907f0d140e145b99a4219dc04880bd02f6041484086af021a198402c85b9011a030c36687930dbe215c43485b7236220fc672486980b2336c4348d5890af304c67e45b980b2355c67b8ce11b06022c0a4848d23a10ace6b18d4f0b6e35aa0fec10d03fa057421b889e83fb04bc363821b10ae19dc04880bd02f6041401890810dfe07f429686c7043604bc42b809121021bfc33b80bd02f600c408281fd0d5e016445280c30d9a1e4c36f8cd30d8e04bc10d88572102229433b8091017a05ec08286ff0d5e0acc2dc91571663099c59848a58c5a188c254862b0b2a02346c38cf71b06441424688a4966308d402c907c8b73358c8b98cf10b72023488b42b390ae024484086ff0cee02f40bd8031020a07f43578059056641dc5988d630116077c88291ba83fb19d406f826503f9215e357810d0cee34546878d0310ae02340868d0701da45448ae46c7821a02f421c86c71a4e01941578d0d012235bc84f4d278872227c21c8677017a14b46934d77940a0cb45014d27825e10e43638c890122420405e909f0dfe19dc0bd80251aee0ab45af80591a4e34fc69e91bd19da33646a4808b029244fc0618d4b0d92090484d4d27825e1b1c64490810dfe2d7c6bc8cdf846a33d46938cde9af304bc6b04d77817a35be07086851aed1b1e21c80bd0d0a19dc3638091213e05ec0128d6f055e03846bbc10101ee06626b7c4390d8e420444f812f0dfe2d7c8e582ad0566358c6b4cd4719ee338411a8d2785da052484b489f821a02f433b852d02b91bfe05e80eb01da436c8e342b386be10a40468b5f0cee024405e817b020a420402c80c30d921b2c36687a30f4a1e4c35986a10dbe1bfc159889f19a733b466c9115107d227e33b8091017a05ec082908100b2077c00b803d19ba334c11a82ed21050ace8408d4f19b633bc1598d3c8d8f10e4097810d0cee19d46838d0f052a023436382af0c1215cc6898d7110af06840ae900519fd1b1e097810d1a0e02f433b852d021a340c11a91cb055a34140ef8429011a0a54076805902ba030c36486cd0f461e4c38b86ff0d8e0b02370c29b052a353a159c149220d04be30980bd113e04bc8ca82a70566215a097c89f021a02f433b86751a4e04bc04a84011a1a00cc0bd412f9a4e184c10d889f021a198405e80590cee3224048908102f60acc08282a51ad214c42418ccf1ade16dc6a38cf719c2077c1768149025e1b843c387012206087a6b7d0811aae33bc0d58d50999f016467e8d5d1a9a06ac1768ccf0dc21e1c3809083047236326b4c2a522b22cc26a8c677012202f40bd8105210204343308059011a10b42db8d3d19b633bc0a482ed02561b843c386cf018603ac0728d1b2156330a598c10d02ba19dc04880bd02f6041484080591aba362c667808b239e1b843c386cf1662030a693c89f0cee02f42968613113e043405e86770cea349c04a8401006641ac8af4d278c26086c44f810d0cc202f435788ad05660a9483b808b20ea19dc04880bd02f60414840810d02ba33f48d88d4d05da445c598c0eb01ca2cc2159c6850cee0aca690c10d2281227e44f80df01b2184c8ca88570cee034c05e817b0062430a67cc08b222d215e0868661017a345442b914c913f043421b80df01a6198405e86770cea33e444f8d0d02f600c41328d550b6e215c6bd4cf981be02f442b810d02ba184c10d80df01a6198405e86770cea33e4840817b0062041413281fd01d6039483b8b310b6e348c8558cca99f3109c06f80d3021a198433a8d151a06343c8a6808d22ee0d041328d0119720764072903a83fb109c086866100b207f404580c30d9a1e4c36f8ccf0b6e351c67b8bc319c1333e02c8cfd19ca2f0c6a641fd884e037c069805900ce07f469e8cef011a0bb406190c9225d32260868d0c990b06ac67e8cf7182716dc6774bc385da44b2598cd2921563342487cd5d0afe34f2456c10d22bd21a6246883e90130a6c14f8d3c8da315e468942b38122427c0bd802501c203d407f819884ab1aa435941fd821a02f433b86751a1e355c86e817a82bb06ac0d78cf921023442086c67702ba07f408680ed04aa03ac15991c90e050ace08680e504aa03ac6428c89056646546b742b3821a03948ee80eb1912) (q (ReplayFast.packedGroup 6 0x26ec4d385b91385148633b8d8b19a213740c089ba88032d7c69f8d1d0e4e35ac3498d670df601740d380890cee331c07380c30d9a1e4c3a083db01be14c424190e087b7024c3418675214a098215cc6d107b5059e15c867502ce0ab420042b98d0604bc33a816701260ab4130826503ce0a3415c80f3004e451a15cc167055a19d4049826503ce07641308267025e2d7c0d380890572351c6b18d351a460174117834501de41fc8c886aa857304bc33a8167055a0ae4200c0dd23490ae6341867501260ab4130826503ce0a34013801f04ce2d7c0d38089017a1aac15c843f01c203c42008ca285731a041aa8b5f034e022415c911d080302f464f8c9b221644a402e834520fd0ae633b8d6709ba2fa41968bae82cf19d40b380dd238509463418289017a32843578ca282cf04bc5af81a7011202f40b38cab1a8e355c02e81df06320ae42bd8d571ac619dc3418289199609ac0748ab704a21c2c3d286cb018614848028d828573355c18c8d630d020d54691834516f90ade6ab8d630d0645120b3c12f0cee1d3c80287a700f60d042bd83190cee40140978b5f034e022405e8c9f0802401c657805d03be10ac0b387a50d961bf439280c3056e0cd45bd82e90572420a15bc0630632069c0448677067e34e4174813d020a05a437687870e1e094415b8a3886830c640978b5f034e022433b86830cea0a24434834104d603a455b882b157e13741f18d490186077c8d94869817a19dc8038a49192501ee18c81010cee401405e86830c5a328c6b3806109ba21840fe82871a5e2adc1368cc7009202c403d9001204e419c66e8d5f1aca11a45d047a7817a328408081cf21de40423a7c4390cee14b41ed46fb817a0f7465146af817a326c5578c928cc31b3c06143db8d0204bc1aa83db07ba1a143418289032a198418c86af0df613746928aaf19991bee33b8b7b156e0d141358cbc8d5f19dc68e8cc71ace060426e89ae8cc319dc6a78cc31a3635640c0834509ba26ea1edc0bd0cee32846518c9b200e0c641ed457b809240421eec04900c244721a0c683051219dc6638ccd09ba2adc65f81fd80964042097c675025e033c06d819b03fa343c681808d00ba0a7c30985b31a2a45dc1a0826104ca10b46808cb904ce007c02283dd07ca039c34990fa87bb02f464c84052002342a1bdc04b20790c5e02e91b88437455450e41fd8c4604bc06e837b0c56165406d80cf0c5e19d43a7812f01ba0dec10d86230c56165435790e70112066c06d80cf0d0a18bc33a8317060a07f40da87a707ba09248bb834104c209940ca826703b215ec3308d4519da34648ee8d2b06be042c0c0804501ce005c37d809a8cc30bb467a8ce919d632dc2bf80e719f608cc2fc457b8afa15ec889857d8cee2c8c5b1815f13490f76311862b0b2a19d433083dd1a8a34f46a583190b6e15f23d3c6230c56165434286771a9a33f46c082ed1b1a15e45918b63235a057c1a08195134907f609780dd06f6032406d80d5019e19d40fe874d20ee1afc132474f9a8e361c882874f060a33dc1768b2306320cb46ab8d31166d1d3e0dd918e87bb0bb41ee831919dd198633a86610d1f0c645924317825e03741bd80db019e19d40dd874d03fa41dc3a78264825f04bc33a8093054a0994013861310d203ec35f4313862e0c4c34787a690d31d3442fc103101310dc070474f81f61be23a6c0bd19661bfe3498cae8df7465c36146f9804e1afe00f807887cb43cc04f412f87ca04bc0d385b2825f069c097815c87cb188c309862b0b2a1afc2d9862f07ca0c1418c86f91a8e33dc6c3910505da2c8a37cc6bf0c2616cc0fe86d1886e1be2363c9930662269a1eec67505da33d467e885707b91afe30985b30c5e188c1f283051aae34f467782ed0cc3357464586770c56188c33a8d550b2a243c5918b6316e216e618b831309be136c34785b50b621e9a200c62f0c460c1405e8677193e325c803915a87cb100430985b307ca19dc2dc8d870d2614b46c145b98cee14b40fe457b9a8a15d46a541fd863207f42db86930af507f6311862b0b2a36046c584dd03f916ce89b8cd487cb1004309843721820f946c583190b6e15ea1f2c6230c56165426e8c9103fb19dc18c869323b62eca0b3c74d0e161ba426e80bd193e320c0ef831907ca095c0fe81690b66059a200c613080219dc80290768803355c3098d5d085a34f402e80bd194203ec03188092172346c20085b90186039c8468cc28b7335742168d3d00ba19dc36687930e8241dc2988d5509060d7c48783b48803357434984371ab1020e026808287bf012488e41fd84a200440ef81691a8e13746a4412f887e0dea086c0590186016436687930dbe428409540bd825e043405e867703fa0f7c03291950dc21afc200874f02b9100633a8677012a043405e85b91b0234340bd8033080210ec8ac45b98cea19dc04a80bd0d8e198408680bd00b219dc6838ce721723454076843101861b343c987410b72475c1ac83611a160ef41d68483091a14c468846c7821a02f402c90811a0e42e468a80ed0862030c36687930e8216e48eb803306b20d8468583bd21e91afe032843d055e2ea21efc1fd021a0f7c0ae843b113d0f7e0978b5f021a0f7c6b08d0d1a8a03b48408cde87bf04bc0fe86750cee025405e83df0cc305ec019843508010f7e5af83df021a) (ReplayFast.packedGroup 6 0x18bc31183050d02059c1aa81d700f30adc030868500f24474064826083af0cd48ba83e3011a2d7c84081d7017a327c651910b192e326c17681ab01861b343c986df192a0f9608381470255059e0b3806500f6024433b83e5036205ec018873122fd0f960b383e501f601ec15b90ca880300cc1d243e582ce0a9c032807b017a184c65986ff062702440dc885e82cf01ec048867702ce06c40bd803106260f7e33a919c862701ec0b390810c5e188c1828677012206c40bd801d004a0c4c8ba4341817a3292189c0ff00f202f46558ca10b6e184c65942b781221a1433b917a84c3066484f416780f642043178623060a059c07d806101221a1433b8079211a00748bc41d780b601746764167a2ea024405e86751956184c65985b719420a94132803120d606e437f407b80f6059c6878d0d00be10a40eb82611a0e342405e8c9901f24654682829b217201940fe80791a02007401c8049009a09a40f08cb91a16339c074840503560f92130ccff1a0e0d143408355017a32648a58d07232a34143418d01050e09a48b58a0483af059c03d91950c2616ca0b3c16703ae18bc0fe82e483c301940d982f50279075e15b831903c2059c03d9195017a19dc3418ca304c20c4c0eb8a3916f60ad455b8ca5050e07941a041d7817a075a189c07b0d020d441a0801f232a0c4c079808f017a328c03286770d060abc1a081e5193a0a1c13480ad156e07248109006868302f465482af00ca19dc311862d044a0bd48a48c97200e32bc2548d1e862702f465186770d060a248028868856f059c03d919503c2019405e8ca101f2355c6a786850d0607f403c8287009243bc0268cdb198632fc6a98425030610144c24261817a19dc6599005068109460d980e082cf1a040f0835500f6465405e81671956348c15b804907bd059e03d81e10d020d54128816706260c6413083df80ca449a1a1c1e504190c4e3408355232a1b846ae91950d26356421b80fd00ca19dc311862d1aaa0c4c02485270a5a06ec81284a4862710b485c81a71a9e346c077805f01861b343c9874106be0d143498d590d0a19dc33a8195198606044e185270be6120c1da416780f60784340835504a2069c8ca86e12172019433a82af087203f4304857302ce0c6489382618d0a19dc3418675009243bc026913b084a26bc4db83e11355059e6a78d1b1a6e35546ad80ef00be0d7c06186c90d9a1e8c3c987170e8247541d7823d076e059c6964251a32a02f433b86751942328c64d825106320d145c18b7b19520f845ba8cb1088a107c5b983bb194d0786309807b054e465403280bd0c56188c34181e11956355c6c383191af6162c6c282270aea007c0f290011a6a15ac6b9855917810786309831300f60a9c03286770c56188c31681e101f6162c113801f005a01f442f83d504c107868ca8cf3017a19dc33a8cb3194210b42db8319176a07843d28785195210b405e85fb0aea32c2189c07b0c261d3407d82a700ca18ac311858b0d7e089a097c6a304ad01ee03d84db025e0d0c2d980bd062632621a1c677080104be26d807b1a1e02340978d0316be0d0c68380bd19321a0c0fe83131a023414143822f04d235da1a1c15d1a0e01746888cd7017a3264030833f03fa3404117834307be32e226dc07b1a1e04bc5af8d0719fe340c26d84291a19136e04680ef0342017406186c90f461c5c8ea82371a2510060da914287b70ab430442b380c2059a130c527037612920b3c04b00f901ee130914902ce4304159826102ce02f41ed807b0d2632bc189c0f900c2024c33a81fd062601e21edc0bd0c5e188c6598d8b01f2137419a8305057306cc0ea42b384c2059c0978b5f034e022405e833f056632ac6a38d631b0601840fe805d239e34d4117834307be332a159c12f04c2059c03d82b90566024c341867507b6035c065834103fa0a3435f8262868709bc074907e868302f437f42b985720cfc5af81a7011202f46598d8b00c207f48e7834107be33421a0cd3b01d209bc26d42b9812602f433a8ca301f207f415c8313803e01248cf8262857302f48078ca280f7059c130807b056715ec3a6407b825e098403d8167068241da03dc07b1a9d09860b3812f16be069c044862f0c461a0433a83550572033c06d82611a8e358c6c38d2300ba0d1407785f51b0606ec1828cf722c20bb458a83190bee355c69990be84c30ae406d80cf0d0204bc1aa81670c5e188c33a84010a3a06ec18282b304c20f6c13e83431a32321c68e8d2919d2345c176822f22aa0c4a1a1c2670c5e188c182833516be069c0448343068a03bc8b083e309be33b402d90be89bf017485f44db9a9a34ec02e822f20fd0d0e3178623060a0cd426f8d3f191a35ac8b9831306862ce43b2832d163202ac2f9919b0af90c4e19a84db09be0c4c8b042b38c5e188c182868106aa2d7c33a82b30a42346468d8d2919d20bb43474521866a136c26f81a701120d14077916107c6215c02d80c30d9e1e1c39485210b6e16d42d88c8b1a7a0bb40f18b150c9242ba290c1a71a9a35741768d38856719d415991a12369100609781670a421c0a15cc1670cee0ae42fa90031b050ae60978167057210043688520862716d42d883131629148609781670a420f743a645218d020d5434281950a4234a43498d248a4319dc33a83450a421a4c6478ccd0302))))) (q (q (q (ReplayFast.packedGroup 6 0x16ca666c1ab05da04aa415c0ed046a0a640ef882a9997083416a82e0998f05cc0bb811909ed22b613481dd11591836306868c99870f54040457d8a9e15f2660c4d90a4d32fe26c8530997b154431b4cb981b6075265bc5170d1904be045829b063204ba130c2ed04c2426410b4cb38842063c0574cb18632238a657c7af073d0d3e1a7868c991f063c647490f88aa11e2140c281121d32b61a5868c99570b4c16f4ca98d360d4a653cbed013932960dd813c994717842e64bfb8bba2fea650c01d201d327e00d900e993b15042b4425180c609420ebc1d700e1185630b86150d19326e1668c9981be112a64bc5150d19325618c829b00f61c24649801104ad324e18c81a702c5324631982e0991f185c3464c8d8a8e1732645c4c508aa419a644c35b0759321e2ff80e0990b120c09f4c83838a027488086f298271ebc1d14bfb8a8217325f0c5dd0b991ce603d8164823f1ce408f47b5a2461b6486687b500e12f16084811e9787145423d4bb585ba18da5d4c6b309bd0a0e141868c9743011c08f4b71806a0e825b1c1e904191ce685b86d48b5b086437e87050e721d1c396837d076212bc2d64b5f891a04ca59cc46902412cc609691b702c92c9624b8142905709ac01d882a955f229409e4a4981e6075250ec04b201d26962bc835b075d243e21180b0915b0a4486a8252914b044c170489f871a17ac434d0430ad1215e07b841f016120ae12990bd00dd1ed609084ad02591ec608081ce8f5f0d941b186368f5b1a5c339417b830605ea3d5c10108951ea638f82c08f4f0c6412b4303829a1c520bdc10902f50bfe17f862906051e9687483ae821b01940864271833a09c2004c08d001117e602e85f88f4701748c8479b80ba431a3c9c08d1ae11e4614991be8d3f017c34f478d833e42d20bdc29b02f51e2e0458bc48f130a548ea4787811a42ea3c2c08d23d5078e14f81e28f07017c89a477d8856437a3bdc08717f50f960cf83e48db7067c36d4779833e338a3bbc08723891dbe05e900680e70164039406f80b201ba03ac05900e901c602c807080ef016403b455f8c76157a2b0c63b0ac1058e0448162842f017410b409f810e027a050c0870141094e045825282cb02240b24169811205a21d8c05f07610ebe02f83ae8137021c04d43e9811a0fa21d6c05f07590ed602f83b48767017c1d9421f80ba087a10cc05d0431087602e821c8267016c099412d80b604b2098c05b026104ae02d812a87cf02341f3409d810e0272237c63d08dd11b631e846c84af022c12b43eb811a0faa32fc6390cbd198e31c866288d718f423545638c76158a2adc63b0ab5157631d855c8edb1e6c3c8476b8f361dda398c7ab0e611d4e3d587528e271eac38940178f26005a3b0c7930ec11b663c986d88e971e8c83c469d8f461a7239ac7a30e951cce39a87328ecb1dbc3b5475b8ede1d6a3abc76f0ead1d8e3c587828eab1e2c3bc47518f161d52310c7b50c411cb6396877c8e9f1db43c4474d8eda1dea3a0c7870ec51bde3c386f68d431e9435047398f4a1ce233fc7b10cfd1cc63d4867e8e571ebc33f46a58f5a19fa310c78d0c41005e35280168d431a8400b469d8d3a005a2d9c0eb00b216ca394c319034e0a6c19e472780b206740768153046a00f40bf85b28e4b01748f047158216016c85645b1833a16c2387c06522fd1c2e326906087f302541fc40b5811e02d2058c08f01610896032822487f702541fd43ff812a0ffa2e4c6750b9108b6032822c84530194114422780ca089a115c06504550996049826484bb024c12e425f8126097a381c0931fed098e049826289f319dc27c45cd8cea173227dc67709f513f633b84fc89ef19dc27b413d80c604f20a1c0630285051603181448103018404040af811e02ba056c08f015902ce04780b28283018c0a0413f80c604fa2e5c6750b95173e33a85ce8b8f19d42e3407d80c201f237fc0911fcd05d6048817482e702440b94179812205e227fc67709fd1bee1ec807887bf024c1ef415d834e0572376c64d20b11ba602590088dcf013480646e180ca3f8236fc0bd195d1b4605e8cac8d9f02f465546cd817a32a2365c0bd194d1b2605e8ca28d8302f465046bf817a327a35bc0bd19391abe05e8c9a8d4702f464b468f817a32522fbc0bd192517d605e8c988b7302f465845b582b207122d9d16300dd16c6044810902fe058a2bec54d006d15ee3c587148a4308d48ea427182a605fc13881c289bf03b488344db869a1a342f5820c87c7018c0d9813c866b1324327866a856f03bc1a282ba82f7022c0d3831902f6058a138c08b0dee1bcc3c387a50e1e1ba41384261834e01741768be083af1adc3c986f5038905ee0bd8256838f178c144417ba3321bb20b3c76d0e55030e396875080f71e8c373407982ce01ec04880bd0cee01e40d8817b004a00748368cab011a06c484f817d2156420405e86771946325c8958c93192a0a5402d81ab0086071c04d86c10f4a1b2c061842b200a32ba0e3c0bd04ce09ac8ab8ca080f301ec05e826102ce075c8ca86e100f601e40469081017a328c8858c971936016c0d58345192a041c0a382b7037232bc21581c6856f02f48408c9700b6023433b909f02fa070c37a86f70f261e1c36f86cf025a030c2418427085614c465741d780f602f40eb826180f232aa0ebc07b2102) (ReplayFast.packedGroup 6 0x200e06a80c722250bfe3eb84c905fe0c244014de5828e36c2401c0d501b214bc6f2884920f2200c40c507980c601841768dbe90073794031880310a708e478242ff8fae035406c84c90a5e379417f910d10a6206410a884890a7035406c852f00c6214c83c88a290070354063814d061a075488183091005379606a80c700ca018c0308de51dce05347bb8f3722270c340ea510d8c9a351a17fc06500c60bfa73dc06500c605340a98e7b1cfe15e4741510788361a32882c68d0a2e14641cf510380ca018479b8dd504723d6287fc5130d1936967598da504723a9a401c7c1102a049c40150fd80ca018c1698300a1f7019487ac53f0b2143ce807801f044917162e185c50b151a7e34f821883ef18c431a81f6a1df144c0cc50e986b60ee41d650e783b643961508218a19301248645087809a421a871c0dd019a0752870c0cd0196182286fc41921bb0d841fc44f189e241a2362d06304491ac618c826b0d8a058c00180110d611b1637790b10e221b143c580050135436e26e81688d630a4435850d9834a042c09950d586d218da867c299043d432e0d5813296630694085817f028e2cc2864c0f100f916fe21e85bf06d20fea863c063027e00ac07050c38f2e1dcc2ad50c188aa42f632b8636a1770dd485cc5370ab51036193840ca16b0fc42124d318a7e15a23a8c56b0ad2014c698440d8bb602643958751081942be32b849ea15b0b5c17250ab8bde02ac14450a587060e4c01b4401803a1002850c5d9064607ec15a8276a13f014405a4c8d812a024c646509b9bbe3dbc1de8f70a12f17cc2c25091842a3de2846c64d20e921364268864a11315ac31982dea10707ec2b150618ba6418283ec0950122144c27d484d866e213283cc1271de541de0168224a0eb1a643365043839e0d4a447c5db111d41062fe86189e371cc4785c7970cc53a2e74d8e8b030238c2136c26d1d9e20d241cc0950126175c2e9883717f620e2768c08f012617b48214e779caa0c6473b482d905a3b3e0478093058e3c2a720c68b051109b61368864993f023c0488517032d230e32984a484db4024768826d019e03140e78e552081208e0628c9e84db402418688bf012a024c12788b917f60c64136481f9186207c2cb88229187167c2d288c284db099c016801b041a0344112808f012209b440388510b4a07ec78d426d9c8209b47674e419c820bb47234e77811e024473b503d99ea1a92775c0d3019e025404890250a5e13ea74bc63505c93a2629b855c9cab024c7448e550302060c74b4e559d12023c0498e2d02fe3952768ceeb111614647684eeb81a200b411282671da21a2c289903d1dd541b635291671a0d3bae04a8093109a22a477588b8a07b025400d8093005a40f2447c095012617542ec888e9e330254048850f1e313bae12783e11dd60bb47b150618a6e093c1f085bc9e33115c27e4ed1811e02440cb4ecf9e320bb47684e77a0c20bb473b8ecf030a3902833c03b00dd418604780911e123a1c0c28e469e1717a41444e89811e024c0488e491e1606147444ce588523392821c2070515410619b87e4911f223c5fd888ca07b2fec2e6820d207718cc1725025812a0244810c45d09f9403601d807117da1dda804c02b019e04f23adc75b08d539760c18e5ca00f0aac0f68226a00b0f2411f855914b540066a1909502553fde1538fe09fcf014405841f383e607d431b4fe183ca089a76ac0ff06920b326c6c42d06be15fc1da4d8b8afe0eca6c4c2411ef1361e07a827b0161361607f8d83836a03826c0c2a504be17742e34d7f854a09e46bec1e704b935ee2ce8fdd1f1215fc7e84d799fe6197a6bbc063094d35ce29b85609ae3014c6094cd799ae0eb26b7ce3902a2388a358c26b0136464c3584d6b834a042c0b14b39808e2ce26b4c52b1c6d1b5e1e384690dae01c26b3c1070216389236bc6d70241359635086b49ac7016c8e84d61820e060c0d28163236e04b26afc053006d35762a48d598caa18da6abc4310aea0eba6aac1b7022205126a9c19f219e04c26a8c0f50161353e28c80ab033135363d986949a9714d42ae4d498d321a326a3c6970cd9351623c8d3f8c6215a269ec45720cd34ee22b84789a73177434643a78bd21a321cec39d00420e9a69bc6970d1934d607b80b09a67014420c8d3186c20e7a697c66b0c4a15aa696c6330add1d6e3ad867e9a5717942b486250cd534a6287845708f5187e3ac87730ab6187c2354d278bca1a32692c45708fd348e10382e49a43195c2544d1f871e347622a847c9a370e3c2404d198e561d8c2de4d178c6215ac2b4805306c60e7a68ac45508f5344e1ca856e9a2315042e34d0f8a220fc427b4d0d8a8615a2685c38f208134262a280368f3f1d6c3cf904e9a0f18fc8274d058d361a32681c39508fd34062a28543006d33fe22b84f699fb14043464cfb8996416267bc1e704bd33d68b3904e99e701743a290eb211e33c6876800d043133be046842d0e9533b602880ae99d706ac0d381af1da933a6880873e99cf0904672c35f0786338e1d7825500e533860da81011011337e02d848d0efa40cc0994cdd808203b412083c900e5336e2a385c6867b0a541a2916502ce0cf266cc041077a0ebc66bc25500e1335602480ae8a47148c22e84f699a706dc088817299a317bc2124ccf836e04f22d9c3450342)) (q (ReplayFast.packedGroup 6 0x43346664ba18806054c075803d00c21b3402b868d0c2a183c5d083c9047201bc35986b522023ea47338e711cd60a4c2078cef1cd92e860a9803d1cde3e847d48bed09bd0ade06c80c7076e3754225841f082a10840a980eb007a018436680570d1a185430782b705422e841e482391f7a44b40374ba18542054c07580571f9a3e846778ba89147036406383b7089608bc2c980651146398c20f8f7d07923e12451c0d9018e112c201815301d600f464142b79f860f247ea422f80c2018c6dd85931bfa228c7668dd1033e041c0a3812d0dc61c7c36e83b700c2374406c80c708962e841178043008e366420f8e06845f100c880806100c636ec08380651bc2015c7d48d99083e381c20a822f1c1a37b41ae9112845f031c00c80ad04ce01940308de120d609ec6ed8df5045e0a4c15b4fa9830a3ea2835c0c7003209f40564ba18806424c880806100c636ec6e88147020e05f48358d99083e2e8470351138116077c350506b80863ea6073809c9d9b018436683b701b2031c7668fa9069a112c6ea8ff89d9b035406381ce9d8b195c18241218086060c0904c83830a320a6d5c5691b5318c423f48a380c2164c6fe848300c2018c6dd83b701aa031c4518e0f09aa1df48898dd08efb051c3eb459380c2164c3be8dab00c236a403083bb1b653aee26b84d51d6f145422a847e9b7301846a68dfc9137019432985908edf147406c80d500c6018401480250c5a188c33b86a323ae41ac254848d0ede226a6cfcdb9077637023becd9f07921df47604eaf9ff6146423f4e7f85da1de273dc653095136b6137809e9b3f164c3be8eb69b1b1794698477d87860ef475d85938b261dde1db80d9018e112a2c9c0611cfe164c0318777091a36741e18e828eef164c73f83b70efa0f0c3be80610d1e100c217806500c63ab47418fb90836103c20f81ad1d8a38f4046835f007603943bb83b51b1a3b343098eb3046a0a4c73d8faf1d451dde072808d00ca3ab406b8057004e1cfc87591e7220243b41f48777053216bc133825f1d5d1df6030868f080610bc06a806500c6015c0128d9d1b463ee420d840f083e36b41af8db30af21df439f91e707ce136426e8d9f02ea3ebc0cc513f80c644f63188625095139fe1db8fb901b2031c225841b00c639fc0308dab0d9a3ebc74f814d0fad44de33484d6a24f190c8274fc1877e0f147034fbfa3ae01e275fcebf1f7e0f2c7e04ebf878e3afa7e4c3bd07860f047e4510d83be17e287bc29921ed3f4670983b91c151bee06c80610052475c367c6fb0d9d37ee0148019074617ac1cf4d4d9c0a0eec6fd458187860f042c09127116116060328f8905fe22ec2c0857f0cba35343ca4ecb9c120eec70d4ebf87923f426d8c32d10c5164e2c98ebf01b2035476082ff117616742d188b1115e4434297459380c21a3c1db80d9018e01946d883bd07863aec7568ecb08963754201840f08363b147d588b10afe164c7664db185fe01846d88061226e0efc6d9513780c244dc6d7513b8e8643ac81890ed001604b289bc3b701b2031c225840300c2135c26a8515222a115423f840f1b5a01840328da31b5636cc7d585791182232289ac5370ba21572899c53f0ad523062ce85a3118144be3188625094944b667786b2a257479c37e455b8a6a156a6bac29f1ae9449e1db80d9018e0ef41e08fc91fb6112c201840f1f563f5a88fc60f220d3ec62258dd503aa106c6824faf9a0a3ea273dc0571cf6067c8594fab86be10a406c80d50ae614bc296848309b23ebc1da45938c1e1a322c7c5930c4a163a7d4c0d5018e0752788cf1107920ef47d84f119f520f0c7d54e4f9c9e3c440c18e5a9c9f06140bf8e4ea23b018c76c81491d3d445622a85151a05443632990faa20717c487ec63f0d29420e1f885c6a0f3120c2974fd389e614b27dcc0290032179c2f283a09f5f47a41f34f838a2e11fa7acc35f07cd370e287868c9b2b364c6d08d8f0302367a6c9cd931b2a060c6e14d93830a05fc6c94ce3802a00146714f4f80da16841d58e129dcf17942b44edd8bb2420a74dc06300c23a6a708c651061641d2401c64f10053796227846a99b3194418490fc90a70d6c66c48458e7a0af217fc84510a60bfc6dfc0d901aa018c2978de50a59228e3eb889d096a220a429c0d901aa193c2974845908a0c3417f885300c63c044518dbf01aa031c0ea8f55029a01947c387c104723f6a429c2ff114638447a78dbf00c6019477380d5018e075476e815910a61f027a7c06500c6384477382ff108a0c2c3768ef3909222c410a88189c23228c24482ff1b7e05443e080651f0608e47e94dbf80c6018470c8dbf09123842451c06305fe129c44e484585fe3d3c03184a700ca3ee47d78ef31eee122482c864d0ca2228c422821510293d3e06c80d500c614bc296864f1bcb117425246df8a5e380a17fc2ff1bca1b7a74dce7d1d36369c03180611daf051c6db4e9b80c639f40308dcc9cfb3a6c0a681531cf93a6e74d81491dad3c1610f909902653bf67fc87fa9bcb036406a852d0a5e12546a386690cee0364063844b1baa4132401c30d1a8d1b7e40180610dbe0bfc06c80c70896375434b8c969bab036406385e70895200e17f84cf0c9e351c17f87d7100637546f2814d22063d647a783c3101d37960318f051dfa0f0c4414dd580c601846df8de51ba9) (q (ReplayFast.packedGroup 6 0x37fe8b387989bfb06c40704dfb8e621e5c3cc4d5380b6354a493c91f0756249a6fac63f1fe937b63cb865c9a3318ec68c4de18362074a68cc5d10a6e3462358c2950d611036286840c99cf10a4673412f834e04ba641c3cb190508462cb82108fa7039c3e94dad8b3e42422dac0eb0b69337e0d68cde84c30a7c13048978ba2225a090c109024101160228dac9bb70a9c8794dd59f923afa6ddc1a921b536e62e890ba9b6f144485a4d8b8862362a3c5c1b50a5d1e2614d878a8f0f03bc3c4442d885a1e1a3c2c4290f091e0e14e87828ef700ec3bd4bed83de2fb22c9c1b90b25367e0218fa89b3306cc09f4ccf8222333a140c0f7050132ce0798cb29a23177c68844f1837213c241cc5db10711c0e15587029b2f0ff41fd845706c211fa6c8c57f0d3d35ce21f82ad01c135360f2822499e3131423c4cd78b3607ec2ec8d4a99ab0a9c1154ccda3b200040078cd699070f047c24bed85e208a25d4c1e504512e863198590966315042ef856a95d705346ba48c981da1a7a460c349231916ce0a9803d0b65228e1ad83b0914303dc059469f99c61a7a44dc1df219d225e1bb8d72902b30ac2ed8aea86730ce472e8f148ff7195429f858a89e3046427847df87aa43223edc0f119a91f460f3820c8f73115c27c477d8c6e1ebc3bbc54b006d164e21d8fd2875317842a683ef0b8d0bf62c7858b05fa194c0a2436f854e089a117c4b1096e317a108c6410a6a430c32f41bf912212bc44e409f8bae3fd202bc57f21c90066031806100321a8c11783b700ae027c1b78db4813f0edc1e1806300c21a8c1b78ede80af00641178593076e06fc02b83bd07861ddc108809f0752018c03086a300ca3754346860f1c8a3ba4783858f030a15fc3fd43a980c6106c77d4211876e0ef41e1806304223bea02bc3b701b2031c22585930032018c03080571b2206140df87f5013f14640cc4057803208bc0308063076e08446cf402785a60b9200cc019017a0edc1b78593003205243dc822f07860ef4013809f020e0edc06c80c700ca015c3be844b09063adc26b82ff1e963e040d6842f01d60ea46b18f9f0542184c7e547bd8a2a11fa00cc593045e009c00c81470f791f1e0c480ae8f7b1bec1db806106de2e841dd8dce8033009c04f822f0b260edc3be801909ae0bfc3e3851d227d006606a80c700c2009400c845508fe145c28a850f039e1ef40ba80af1b251f1e1db8061098e226c3e88dd50fbe15a43ed83750b32382a3bec7c709a9048e09686dd2126048a3b7c50308a211aa013c3b7013e009c117859301b2031c03280610efa1f5c0a486fb174220543b788971142372c2bc88c911462302450c477076e3ee47d74897876e01942c7860f1f7205241db881508ee1bec34648158df600a400c83a3073e37ec89b88150a7e43ec44d866709a520560328061174220542bc836f1b95205644b811d1df91dbe1db84c705fe1dbc2468b3111422e842d38814974301841b78dd69663036406388a3872a112a3e3c7c705fd1df63be85928fdf1a547f5904e8fa7010c64147c18bfa163a26fc19f01de358a1d4c19f01d6041c26f823505261acc89190b721521b6c1d583a919e11b7e3ac846a8b0313745984339830a05fc728409f845e0ce42c0809e867314742468d771139027e2c9809f02961f5a04fc7d700c208bc76580610b26051c6e986d1004e0edc06a80c7005200640e781d5069a44141db8fb880d7189c31a8304804f009c74d8061068208bc1db8063013e36dc1de806b1ddd027e2c98027029236e40308027076e0d0474d806b81b203540638fb0804f08bc030802700d63532013c59300c2018c0358db7020e01946ef8341045e0edc1088d9700861ddc201840f083637fc214835f004e1b7419c81ad1c0618547028fab1be615e411b8820804f021c03280611bbe035c02b802723ce4404350911307d2076c6f585af1bb2097c1338279013e03a46f9433980d601842c980631b6e08bc08380d901aa04b4241848d0dbd084606c80c7067101ae108806b0f81084678883b7045e0f0c06c80c704223edc109c40f0895084611783c30fa6164c0328f7900c63bd4083803d00de0234214835f04221b74666421180c63bd40328f7900ae1a841098211035643123e9c22f0786164c01e83b701b2035c063806500c6015c01386b30d6a1cd48808f111ef23bd4083844b0806103c20f8fb71cd210a41af83e9013e444c2d7826704be3e323e3c48d0fa51eee0d6848d02590f96207852b1a520e7a117c3b7045e0184366836f81b203540638dd5039e112c28c8fae856f06ac6ba422f845e164c15b8f3f06de3cec3dd877707ca3d423ddd11d007a396c07287ef0f761b0c04d826700c63b640328f3501ae031c166830705da1f1a3ddce5b01ca019479a911d007a1eea3f7c0d5004a05f40b98e4e8f77448c03782391ea10dbe11782b700ca3cd411a836e87cb0f2420f8f4686df44743e042b7856e067c117859300c60194771815301d600f41db80d9018e112c2018eff079208e477b806f083e1ad472191011f510ade117859302a600f41db80d901aa031c012844b1baa100c45182b71742145428c8511083605d472787bb0fde2ea41e4836f07ca1b0c7d48e6e87cb054c075803d00c6015c891806f1dfe433408383e50426005a5d4c0631cd63bdc7d481070d86) (ReplayFast.packedGroup 6 0x13f2909c51318aa13e41fd816f205948460b684f8a41f10d41fe51f3a3e61862906d1fd05c1482e58d8ac2a40f19548f88636967717941039132964f2c9c59d4bcf979e341c60e4bcfa40e1e5c38982770baa2f3c1968b92a4130cc41968b16a40f0c7c1918b72a40b179481d51ed8bb609da5c6cbcb065a2e3210dd1ed0435480e08a8636962729fc42b4a19943216a458952018cae390a589c59d1429286658985a1143147fe2e6860104b940ee81d856aa3fb0b5416b8036a3f70e248ef51f185b247c242bc05110ad47e617986369bff18e46ff51f788ba315247ac8f522b147d67ee86931fb547ce21c844aa3e30b6c01b4a83886e112a53fc207239d295e8f88a8314ae167453f51f18a3e2a128f7cdc1091a384a8f6c331066e28ba407c019101d47ae1578226a2b7456c60351e39f2a0c6479651e1886e14ba3f7c63f0fdd2e1630e846a96772e1419b8b3aa2b3456462f51dfa15a0b9416a80369f3707d41324e059c0a3e6c11a8f78a3bb05ac0c851db8cae118416d8636a3b30cdc5be51d58a2e3f8c23d51d18a3a1eda762c52d0a4e06ec76251cf85ce0b94169830e96370cc458d4b8d971a147c5c551cb97ea47265ef84b91795471e1988b5a98af314428f8c56a38b254c28f894c999b017c66651c3831e1a32596cb77066e2cb2593c331065a2c9a6f9c13b1a412ba65748f67047237ca668c51919a143f6834819098ab144c27b4c1b83aa0642605c8190b3e22c25eec8bb103221246d688b09793044c252412f83be04ba57dca91042a31f257ac46509f12ba611b82411bbd1ede3db90fc959b1c2437844ad95d22b3425d84ad123d2ba65ee8bc7096a2472566c91909622f224a8caf5095e12f44a848f591ea12e425e88f291eb2b3425f88f49293306c60584bf129123de57484af097a23da574cae9096e23d257acc55096e252247ecaf515f612c447e4ca5894a329424f4831803220c22dec24907b216f2248c6490921411628f904497c711442278be2a08b114c82251c1861e0b7a8dfc955096e3192737d18d1cdd46f62828c46a377194c31b87778a921dda8dcd0db006d12463ae84530a3e12440928304a36b12f447451b38c8a3ea28d8c38508fd46b602983a1235700d41064fa98a6e17447d44eef9dde157268ac4c51a2946a60298b629f5316947d451a58b4a288a744c1fb1d12198a8d0c5970b4a2a32744cff31d11467e25e84af1299467618782e0a0b30ddc1ba8bfc9a8f0c246a34719812a1c62264c64f099241628cdc5192333179c69b47758eea42e28cbc0f903313c4621e8f1123a52b9e26386ec95c72b8c57346c5855e1b128c9c0cd0a5d464606e844aa31f117c7fe518d88760ff28c5c45f0c6d461e849873ea30b0c2482e518184160b92339c66d0ce6193c267517fa2d201440cb517b83ca16428bcc43b07f545de29f8ecaa2e70abc112456d8a7e15b28b5c6550b2145862f291329f3f17942b84c339f3e4582579cc330bb6174c5794c339866175456d51698326065c07980b0a2c7007c01a839ea2c330b42828c569ab314fc6ac515f8a3a1a52584cb090ba630262ea8ae09613311c2ed8b0894ab30242ce859f14a945668ac895aa2bb12e48adc4bd1261302660485a914ed2d5e322864116ad456625d8c1ca2af140c63951558a062fa28a9c43b0a5d45468aa915322a145566288c5f0966301a8a9c4af097230328a8cc1d095a31a281ec6392079453626a8478a293145c2f28daaa28b451425b84bf1819451649884b3129945060668528832b07540ca4e6f87fa39bc2544a49832629240cb5137854a097a896c36107f544768169113819e14b2882c51f21f9399e2f58e6689cb056c2724e9b88a63a6a87dc3690ad143ce2f88618a1cb0a9c30c50db8caa152c31b4a458b46291286ac51f18c9433e1b6847ea18711e41b68d78a1773fcc32e50b58b4a2882836c63920d942463298636a0d72f5428689bc9fd714344b94781988614344fa477d8caa1df23b5c7810ed616127e9c50f08ae3f26029847e93bf315c28389de9af317446bc90b89f8717643984fb18a163ec27dec74f0e893ee62818c709f6f175c1bb875a9f63140c4f64faf80a60e8a34ac5f30c8e1a527d5c4510eb5187e1bb861e9f5307ec7fa4fa78b4a2a127cfc5030a1230ea7c0c0f30159376e07d8dda8e9b1d343a24d098a6a19048a943998ae215ac1cc8d089efb133c3354f3b8c9e416279ac0ff20160b323adc63d0eb536e62d18db89e2b013c05a4f1186ce4352785c4af18c92b8e2e88ae28b7714f42f985ba961f040c1664ae7961e17642eb8ae6961f2c3c2ed8c4c95c717542e98ae28eaf3fbc13a440b813219fc3ab840a9dfb3bf44ef850d18593bf6284850b13a53bee02780ae9def00840574ef58ba617446214eef9fe6198a752c61f1e1515461b485509d273a4c75281811c7d3b6621a83fa9d9b175c1084ecb8ca6162a75fc7750ab92a4e2d4859d15253ade0e089549d37147c2704e718a2a0e5c23f486f803221ba737c0dd027939b6018803304ca037c8e94dff8a7a19043c78e5c83eb07d40f3856a8f6f37fc3db4c1b8972306a735c6310c4a127a733c38d1a61398e0db811102e939763cb865e9cb714fc728c64d0b1539167d186931f4d390e23086369c1b135c24f4e0b8a3e319a703c46102723482701c5d117dd)))) (q (q (ReplayFast.packedGroup 6 0x488603280630caa45ac3198304a43b17941c78d30a43307cc1324fb1828e4862755c5131d553e2e2ee8f8a99a302ac66849df9f62277a85cc5d12171344e2f58d12808b03a40224db78bc236da57ac51315e908062f682009a77143c69d47b582961ed2862c05b21890cf60d0833c84e303ac138513b80b644ea3d2c57f0f4a015a90cc19f0d1d3f0e31d8fc2a42f18ec398520d8a0a1a928fdc1f9215947ce16b82e0a32304048a3518f83f2158a8c5c2a91b09460e02881909c1f17243818594832b024404781949c1337547048e0f1c35460609c912e9f9f3f6c7e783c31c31454e8f89200a283024404780c5019e306a88cc6270c52046a078c0f1016143862a183890ad11ac607486b0862f144c18b4fab8a063eaa3ecc7d9097e2212440c4b7097e220285ed0a70d693fee2898ffa98ab162431b48ff865a23fa18bcc5509fa148c0dc80e083eb10d422540a5814a0c5c10381f48a8b0e6c8fd42018a8a08042b54cb9819632e2812c1b120d13fee8129213006d07d62f2828b0ad607d42a08ffaa13b195c8c550419ebe386c1188f889ff70a2c14682c304c93fc6105920c9f470b4c6ae4ed7865a2e8a73ec2f90c6d369e73e8dcd1dae369a7cbc38908b211fa7c9cbaf0a0a2e625cfc5db0baa2e7a7c5c5fd0b912f6e2ed85d517b5390e3298e429e4f317c2848c4891eb0cb45df4317814a23d418b8f27088e065c0cc81b103a93c9e05288f5062e066476dd0e30f55065606280cf0329295604a8a549d8719dc8f88e809d63031406882cc9d5705bc0cb4af582de2bd2740c45d2179383615282a90b912f3e6bf85c891eb2f3c28c86890bca23d408091f29b7f013403f4bcf91ea146428b85130d1202942f28bcf1b1a40fc8f980c921f92f3e2f286890a3223d46998dbf0a32145c5e74dbf91ea146434485e522662cc46994dbd81924642699d1f321c21862681c1b7027d326e2f29040983330642cf8a5897db0b5c87e48f5862e146447a4b1381b64272579cbcf166123d60818c9a8e330cc45a745f78bca15aa18bc3170d36179428b868d0cee19d431680791a06483a18bc69b014a179490283170d1a081c33a81990392135c38c81fd0da21b242fb88f504d61b044a4c1e704c51c6633b86230cea18b437482cb058a01e4368871922a210ec24f43178a322bcc0e583170bca1a6c16391f2862f2bcc0e58519062e179434d91f2862f2bcc26b920503fa062c0e485190a0205f46bf834912920b8482e82d7062d252647a915922ba25245d14317922e04f47008f271eea3e2c75a8ef102920c5a579d205040e146428092050d362c4c8ac88f522ba2e8c1aa8949863e18e40fc82b1179e2524579824f1fe12c4e902869b014a082c03f83530a26082c28c868505ba0c1c0c884d7199e1c9c4ad869b06aa0b2c1628917179e2c4c2f887ef17da18246c6903f073e1ebc8348653036e343639391c497db037421f906902221c9c25391c4962717942258a8301ba109c8fa9069022240fc3938b13238a1fbc7398e191f8e3d547c38fcf0aee039c4294bcf8bca15043a891fe9627345c2258a8301ba12a48348625207e15a252ac361006d24365c784b917451c9e6868ea11b5e0534740468f820e04b20c6c2c705190296052869b031a179428b868d0c5a18bc23f918105ca0e541038d34831b029434d90c90bca063402782070d1e072c0c784d701621a343688ffb0cea188c33b918322a212941f18079006610d48e9468f8406081c027869b0bca1c9c34686750d5e098c36084d70da2456447a8949049e1a6c2f2868d14aa1a3c365815508d22432393c69b0a3202c407a8354831b0294589818f0bca44cc052833f2192144c0c682e505ce18d4314863305ae0b4c5f6856f09ae34cc42b8267058e32948a8852702821c9c7618ebd08522f3a393c727238a34365f18dbd02a63b6a5f1c1470292374a5e7ceab1d423ac47618ec700ba0a4c0d180ef011a42fa393cfa31c323cac7aa87271f0d2e3634d91189627179434d868d0c5615bc699807894af16dc1294a559a661a6c2f280790d1928661b383f8814b2c4c052851708fe1204437c45509a920c690d9201231d203e0649140862b454c27e40a59a1a2c4c2f28315014a12ac8a8857108ba144c589808f0bca15a4312912f093e36fc0dd8ffd02de2922052d21d062a343490b8b130bca15c4289808f012e07e40278203101e3ff48fe921302de119450c8193014a0752407c80f10dd16ce11a85b2862b343490b8b131b1a179490e9225244e146405285690c561a3430b860f08820c542559151244238323bccf571c363e9478187791f110c5631985330c62080c131808f106221bc7fe8a190a5a383426691f517ea18e431f8d0714aa2e343ca8be30c420c5452b4b8d970216745b94a579f2e1a4c7c94a1982d648a40c948318c6618c40fc90c9011e025c4078ffd106206240b5852d1c1a13348fa9219171a295c50c8dd5056a37da418d22b0235203e4188019101e0ad45e7522b8572064a914c1b30235489e912804f242e34d2912cb131f3d383631286311c19488e0dd811aa44344bc0dd852ca43f18e478d521d962632762f28c9ca3ff15042f28d110b9a079c8ff4d0d96261794686521b85a642f290ccf55068a3e8a90bcb13242b179410385709c1f0eec70752138a2611940b7921322f2) (ReplayFast.packedGroup 6 0xcd4420885b1cee351a356d11301a6033c22e852e810b090411c8023019e034c06280d120ee231c04a802d0122021483e84ff0c6218d47f2924f0c1222d42cd86ad1eda15d47b446ad819e03140e9900901a2008c0699077059a348c4284085918e008c06780d3018a034483b8239119a02540498091010a3c747b184dd10c221c41948846810b231c01180cf01a60314068907704722334804809119d6016404a808f010a20f47918f211c8e3b4c21583c301ca123414d86ad103120f6463883c919b024c0488f65107a3c92463ce11109920ee0c18e529047231c426882301a20314747882791760b32411c8231da22fec0499185119a209c436883b049e37a415a887d060e37aa92aced105993a3e76888c69c9f393c747525381a2179429f864d0b2235348994d478fc61ff42d087ea974318a45d04851811e02440c888510ff239dc43348cb9c52156471948c7909a351c46391851195231e42688c70b36461441348c7918e219c708832d10ed49461988878907b0c6442c83311079493e04a809317c1351e6a388bea227034c8894d479a8e2132926c6130b1d351e3268d46873317ac1cc524b8c520b7a924c5eb0ad136a62f48d369a2714541ca8da91a25491e2e9850d0e6149164d8850b174536e62d18db8a4872ebc28389b0a37b26f42838be8a1e314344d84c71a37a31c25fdc093012a2fea13dc27b21e10d5e1bd83569fe73fcc2af501b89e6406a920c6a90ebd35966b283b284ab095440c523fa202367a91ec6b300dd48ee20f8ceca47306ac347523781fe0a323bac5d10ee92e2e19b8b8aa46b12f44ab52338c0a18623ebc0470fad48c632a830499ab08ac66a861897932f24652522f83f644d2916c36709de474a5b8c01f16e148ae01a8224a3170b5416f456b8bda15aa23cc515072a11e28a9d153006d3e2e21f918a86e30dc42848bf98bae168c7524b81958e2fe41278b808577417c11d82ba9b8719dc6e140f1809203c269ac04f1a693c367df836100f136e66dc84b92175392e2a38f8a98d731ac7868e4aa45317ac2b84cf188aa33c2913c5fd19b5489604982ad232131ae0c28e4a98c706140bf8e4692bf31ac4af84b118c5457e14f821ca27f0fb41b54b3797020cdc59b4d9188623642896c4891f613c3e07280729d430ab41324e598a2a120231ec63d0a161cc2726ce4d030605fc72c4e4d9c9a06147874e8f9d1e38d2743ce871c553a4671c8e9103023a8274ace8d03023a72747ce9f03023a3a743ce8703023a523d2ce331c5638d421881db06b60ee43d24e4b9cae05fc7254f0d83063c3278bc18503063c5a879c1df02f541de83b80e0a0bf00fc82f50e7848201da868c02f074107ce0f9825ca17b10ec86e41c3833e05340e1507186ca0e8215dc73d0575417e11d806ea09b00ec0385003886a44b278dc01d1e353ef60dd81429e3700cc1d04cc381fa330a783c5ed0ad10ae607c82b89de706ec8014ee583da0aac1124ee3949206cc0c94d038222340a72ec1430282032400e807c8e5b15dc87387050e5a16aa6d8ccf3075e35de00780150bf135967de85fa8e17177c3854d218bd20a1a115c2af04552116076884500e533ee2a4859086d318c427c84fd06d245e266cc6770a2634da655c43b07f1128e31a86290945302e47c84bd15d923f647b88fc97bb2ee419b8b6496bf0fdc27b48c988c2129245dc30720b922de31c83210a1a37ea458c307195522be34d8354914f19dc826489d8c7214341928f1a9123014c52a4889895e489c683488385262322439c1b101220404868412980b204a2431c03d021205fc0758165217a01c2424c42f21d120ce04982ab01c12066214835f075916d60d185b48daf00f436b47f5835a2d7a3ebc35b077211a41bc47b981ee10d420a80af00420fe2385c5410b911bee28787b88b0b03b4039446fa11e087a17fc5f10fdd070e07581c3224a01c20dfc38f1dcd051e7b8848d1eed03660a481471bad035e6b280728033206406b88bb19b2212400c833110e5006642480d71176006444184c9113a1a5c17f806500c61f5c09381bf0e1633ec77980d9090a3b8a0dfc0d71176006444184c9113a21243eb81270d2e2244258907101b3035c45d806500c619347798ee10cce3b9206bd225116219046058e5d0eb21dcc91288b11816035c06c88af19ae20cc0df851d0f6e17c41808db110e50c062f4869b058e18620dfc5e9244a22c429a8c0b0c82197c3ce87550cb601940df8ef317ba0c3c2c2869b058e43ca0dfc019110635dc26288910956018c3eb80d5018e019432b8d210c6a117418088a720be1dbc08e8377060e1fd444481d51a9d036606b9225181622c4320865f0f2a1ecc3ce87070eb20064441806500c617942228889037e3b9c2b5836d071e07e4448850901b235dc23784ab1dd211ac779844d1a41036637d80d901aa14b422e886324362122237d2251816018c6bb87d7095611ac237844d029234847798244837f150489f915f116d035e9128c0b1162190432f87950f661d6400c888301b2035c031889d245222bc0df8541116e18242f986951e0e12347ea5229a44a22c429a889d0032220c3208c0b088a222404f81f90fae009c032806310923bcc0938ee8837f2274773844506da0e3c4448891037e14246f252278f2e1d646f25225a4422124431c33710c5)) (q (ReplayFast.packedGroup 6 0x22471a857508620f0c353810b047e0794714410b821602240cd80db021937a617482249bb7403c6c74dd9820638ba6e5c023052a0a8c6e5429185220a746e5ce2f1c7e040c21c91cc9b9303ec1538227201e388c0268e330ae600e47138e3d05d2330c71c83c5029e38d424488412066228a53ec0ff04a116ae03282fb0c6e1ebc08a8fe308cd00e66e48e35007238f40118061198638e48378e3306b638c40fe90111196007c00e81e11c4612246e58a7d23d616ac71f4a7d844615b467084a714f9372e808801f1c7a41bc0fe88cb00723b946ed82290ada272a6e4c0391c7a008c03081fd1c5208f471782a70c2633844498e3e8e5b1a4c71f45ad85da1c9438287470912228a01cce2b1c7a03e42d68e3f007238bc1bd8081201e38a41db804d0466232c39645ad9c56184c71780399c6a38f411b8cc31c7241bc719835b077e15e414980f9201e07f401c8e291196076c2d64c8d855e38fc06f80db0d2632326d2c31902d1368e0d5805b05da364c87691172262004410f4d93801600347824d6d890615cc1db8e3500be35b26afc28f054e38ac0ef82ed1a8f087c84c90d89a330a4413482bc99d7044c9014c8d8a5e38ea635c14d027a388a0a2c483091a0512618c3b318170f0c71e4bd98b5e09925b9c06101f6038259bc17d02e52ca6045829b21d92c6e3d78d5e961738c4574c2f51c4527762bc8e3c828b051471141ef83ca07bc17249cb9c5a38a4717828504d208f450949c9803a40d23a6c2f51c6116ae2ba8e3311960eec6ab874d0b55270602e86d30bf2030c00a83ea925f022c88648ff81fa23fc1db82b291ff23fc07781fd1c4d23fe15084310afe23ec466871b1b620ccc16048fb846e38f2466c57f086243ac89883af002a015a463c40f200523160118e3c917f103c71948b9886238d2455c8ab1c4e0f8c45ac111034e3892455c19d199e3892454c10507c5226671e889584660dec71448938d2638ea447c57f06b610c41da488d84fe215a445d0d9236e35aa442c0a3033121fe8ac915b22ba12fc4a1487b91f6176c49f4879897a316243bcc6b1d1521c6120823b1ebd21ae4338b35066e2dfa433c331065a2c823e2cb3706621f12430cb1b23b22cca42ec15102ae056473c485b81d6446a42ccc0b161521562899210874b053409841f1806a07c42fb83a4908f0d6c6ab4841833e1224098483781ca403241ac013075920be417823904663762417cf5b047e377a416cae91c0920960dc84e902ed208e47f8900903f176c3984817864a0c744d84801900223a2409c8131e5e08e46e44813847e08cc6e548118f560d52406cb1b17bd015631982dd05aa0b5c1b58055006d202e1988b1e9003292c0e089728fff14b477580e08ffb36943fe8db3046a3ab23fec823046e368a3fcc7f913ba12ec4e547f9896a12c44e447f788d20ee449747f382ae364a3f8cbd9013227023f6c5dd1c1a180430c47eb97960c9418e89a88fcb061c85047e38bae2b2a3eed2090fb91f86191832513051f76594833716e51f161968b228ea31d441ce47c3882e139c85e476384062cc2397c50b0a1a30c2236c4552121057e22784af08d9008e0118841011e02440c840239082057c42d80230ec61f8c3fb87e50e5e1f0c2d287dd17f63b443f0824f0f891cbe3f28023108220b478c8639018a023c00d809103821fb43f5900f1026364c2d285a90b3e090444a887f11320d1c7688e670e5d1fae42080910fd51fb6048811d0fd70c6474247e58046210441e8f1901a2031400d885d0f9604740e0900f101636842d2824110ce495474c47e3804621040af87631e32216c72a87bf0fce1fc418e84bd0fc60ca43f247e39e321fc433b87e305a6008c2d285a90b3e1fe43f587fd0bca3b446ac8d311cce11341b688390eb51d8e41e87e91caa21643b18bfb1da221ec127882e8ec72164049880d108e2004725824f10f5057e420885b10c2207c41a815f101a20043b187f30fce1fe43f687ff049e0c7c1f08d18901b008c767880c8ec720b4011863910721cac3b188011022205c455886710d6231240bc0230b4a205c41290611015200601188370b4a20020afc861103e20d4011881110aa21040118095012221c42d28817104a202c0af87c290e3025404888ab10ce1f74462815f82be07041f08f1290d7093c4354847804621dc2cb8878906b024c7258846903f2fec4308ed111521fdc41a887110ca093c40f4871911621ae04a808f0126024404c8e651c920f840af886a905b0c941938321105a2162430c44510c10ce619c8e9090c3008c44285a91039216e047850110c2216c0cc87f690c3023c0488f1903221fdc285889290b7141c454481f8046024c45c8bfb1c96207a42ac7f90b4a1f8a428c88b0a0a22a2408c023111a16944084847903e008a397c72f0e6220e6447883915c1210606780c5107a0752406c8770b4a203241ec8bb1099071e0478093038d208e11c82411d4d201e186908c8d5b178c64643358bde3fe2042c6290c66162a011c823117e4614011880b0046231c40383291019008e46380d1019e008c06980c520ee025401680912012021488986ad107a3f9492984fd0d2e144c29781d3066a21442d3884110b639dc3f5483da4a22152356d11320120344067802301a6031483b8095012215cc2d086ad09fa1a24289852f03a6) (q (ReplayFast.packedGroup 6 0x38415d86d301860d7c304805d018232d42d783eb09b2127431b85c1025d127624e853097b3223c44981111c4a022414881a7115638ac02e80330226045401580250182038415d86d3018614848588105006238ec5ec8e3709ba36ec18c8e2d04ca16bc1f5835f1c692f66712871d23a60fec28884f88e3b01742d785c3025f04bc71642bb8576030465a8e350e3a10a471b471d888e16fc31b849d0a5d148644781111c4a069c0448291115638ac02e88930cc200ac01280c1084e03846a98e3b0e3a040442f80fd1c4e38bc2908d8e9127009401580c101c6451a447c0250056030471f888f01c6038421b889294af16bc1328e2c911f38fc0888e25034e22ac715805d01120a4445c90ed21d6295c2418e35111e362c71983b71b7e302c6c74a57912622e471a8fbd115638ac2bf805d022238940448291034e459484782e91136087c3cd8e2d03b623ec7148d7f1c5d22ae3a68a5690832f641f54299996a239c71f84310ae6022471e83c311561a9a148c28f00620a6414882248c0f040408180fd1c4e38bc6c7814d0786439a148c2a31c7e38d44208299020a00ac0608cb505d20b6c62a85730b0e181c4739201022a119471185311c76337c71b85c3052238b262ac299051e2bae018822694af00c411249a5826640cc40c4841851e00c4132884091cf161c62a4299853e38aa148c291053238aa451c0c1027d2256150848d0afe351a420c29b1c591e9e218857f075d161611a85848e2b0b6c08a8e7c8df30aa48a3448781d60564038437b853a295a130c0fd010104c6847889a821708e471e40d5876e0f4c71e89a51c65030606a8e2b0216363c71e80c11c5e22540608e2f0216363c0988e3d01aa38ac1bd8e29053e076c134821882631c143a381311c7a042c6c780d51c560edc1ea83d11c7238d471985791146121424482611c75030671e810b1b1e00e471380d51c56066c11b829301de04c41db83d507a238e471a8e330af20d6c6d880c1085e1c1471d874703760ec42448e2284d315e471a4131821604c46c742618376388a098c0c90101042e71e80d51c5608e413480eb1c4e06cc0d88e231c4a0bb4243810b04c240c400286b90261121e13480ed1c5e1e9c3098e3e84d309a406a8e2b0472066c71a857907860a7c6d8426981aa38ac11c80bb04d20aee6a98e3a84d30354715819b037606d41348e228183030406a8e2b0af210bc10e8e3b03760bb471142859c6e170c132426995d6389a11ec0ef01da389c01c8d8e83df0a5c160413180ea0f0c71a410b836606c471187151c49035606a874d03dd03560858e35050a07bc17480391c4e035471f8e230262372471780ef057504c606486f88217035471f8e231b1e1e9c085823c81ab388c06a80db04d2089409882e91c6a0a146c7814d1c4e38c40d881b51c4a359c71d84870fe90a1671180391c4e053c6618e3884d3032400f900f04d2042c711426983ca07b471680d51c4e06c471283190c2638b47148e2f050a09a450144878dba1b9487c8747090e07640f281ed1c5238b43c4826704d23b547174487844e15cc71a8e3d085e0f0c2c4423d81aa04c471381b11c4a03540f68cb11c59042e6c7814d0215035606a8e230192036c11e8d8f201e007c3a68224847b035471180db1c621ea417a8d4c81ab036c24382e9047a363c06a814d00da389c3d481b1036a3f846b38e3b0ae638d43fa848d085e1b943a383b2890f032406d8225003e079480787a91b1d08f624380c90442049471e8dc91c5e08f450e8e28890f032406d86f9044d035671e8d8f0336036c65a88e7047e090471d8e291c6238bc6a68fe105ea0bc417482f71c46035471381b11daa38946b382790e2a392c71686dd0632429c6dd81690d2638dc26c8f111c7d04c606d82271c7a38d411282e90ae6066c06484871082363c1e188e71c7610bc3a68e23091a1624819813091cf06ec0da8e2301aa389a420ce3d201e421c025856d119623aa243ce3501b6089c71e8e39077e089417485730192121c71d81bb036a388c71380d50912210480786e5009a1d1c4518e32890f38d406d8225085e121424388e70276388a6a9c42f1c691ea6714823f1c79121e243819b01b6089c112857305d238d471e8131077e1b943a385888f4f1e9c0a68e230376224a3d3ce27036a224a2c4c48d076507be06d81ef04490aee0cd82a308620aec2468e3b037238946b3808921890aee89d8d530116003c71683b50ae6401a085ce3d01ab363c075819b01b603540678cb5021638fc15d8589047e38a471881e51a9a3fdc17b82f105d215cc2c38e350c6e0f0c7238e3b037238946b3830320021b948188e330e8e1ae458d807108ca001c1d784291ad1162615d810b1c7e363c075819b01ba036c02c8cb50f520ba448b8e29007e08ac1128ee500de15cc2c481d91c5a1acc89190631c6a0a6c594870919ca10bc71b8e3b245a06e42d787a71c491ea66c780eb1c6a0f0c72380771c761acc0dc90b70606389215dc10b1c7e363c075819b01b638bc14a83450482097c17487a921ad097e6c78241068a0a540758d4d1c5200fc15d826704d238b40f686e104be38d42b985c319ca38da085cd8f01d6042c71281b911251e363c68e499dca022c7164e4781d6066c1e1848d085e3334702c2a3052a38fc6f5c6131c5d042e151819b1b1e) (ReplayFast.packedGroup 6 0xaec664836f1c4e00e46c7833d0ae6015c711805b021a0a9c717823d05220aac716808b035643b48758c311c690dbe086833d01aa38ec1558e2d055e38fc0458291054e38bc11e80571c46016c0d586d301860aec87690cd01be041400e80c119921b6c6468d8f1ada01fa19ec0d51c7604341558e2d055e38fc0458291054e38bc11e80571c46016c0d586d301860aec06f8105006203046648432857701a47128e3509b213cc3c28e36853310ec80d428589e614a2086c0d51c7605840348e2500ae388c1488105004a00ac01880c119c210dc71380e1033e03f46c7814d050a120c29484f31c6e0234086428581aa38ec0348e251c6a015c7118291020a358c666808d077a38dc71984f30a550586012802b0182038c40440d581aa38ac0188161050a08f471782a706de15cc11342859c6a041402b8e2302c21fd486680d51c5606b4246805b0522445c5948e2d0556087c396416181aa38ac17480570a3a01a47128119006208a41128e7b1919035602b8e2305da03547178e3502c238fc2bf828500ae388c0d6848d052204141b78d93222d0a1671a80571c4604141528e2d05da1bbc3fa416181aa38bc02b8e23035a38d42468291020a0aa44498161043f00c4045808d050a38b206ac0571c4606b471a848d00b60a44082801d047a087c6c780391c4e0a6471f82bb1ac61b4c0a787471c72035403f42bb8062022c0468e2d1c6e170c7504299847a015c71181ad1c6a1234148810f8afe23ec087421f847a015c71181ad1c6a1234148823502d32774087ccf31aee0ed2034c069043e38fc012802b01820aa4087821f087238fa034c0571c460a6471582ed1c5e01a411e821f1c7e0a6471580571c4606940448e3500b60a44012802b006203040b491a703c60cf48f38483091a38b471d82bb04ca03842d785c31c6e0d7c1f584d9101d05a602b8e23004a00ac060842701c203f40808d8f1cfe389a034c23d043e38fc14c8e2b00ae388c0d28e350522041406082ad1c5a0bb418c8069067a05a421784d9228638ea10fc2991c56015c71185211c5e08f410f45218a42037c71a82991c5615fc02b8e23034a041406082a51c5a077c6af831905da225424187831c761bf48538cbf02d1148671a82991c5615fc02b8e230a420bb41b7452180ae388c14c8e2b043f0bb471a843100ae388c0d282910112016c369874722ca423c14c8e2b0afe0414862879b043e23ec00a81db1c5e0ebc71483b700da1ba46c7436f9c6a015c7118105004a00ac06080e301c210dc21a8e3b19be38da14cc0310a420a6411e836f1c5d0a660ad85210c0e00c433082ab054e38b47178299067919862908aea8c0f38d402b8025005600c40608427086210bc71f8e3b055e08b407082db02361194230880e8a43148471e433d80ae388c04481a5020a0a4402d916502ce469c8538c9306321ca40be833d067e0744713452182b638d402b8e23004a00ac0608789055e224c290842701c20404303810301fa389c3598e2f1b1e42dc181814d05d2097a290c05702b61e2415788930b0e388c0d280891c6a016c148810500660074012802b0062030465a8661206214843fa90d91c76120c21f853108ca481c1124789a23202142c5863102351c4602b8e230056030408191cd05da38aa377d099113514860188de88867445c14cc2e9045104be6c78cdd1c7901a637781670e221bac89881df05da1e2410b82b50e51015e71a812f00ae38fc1578e2b00d20ab471681df0522007406582a91c5e044c4ee8218822708d46ed4069825e015c71f82af1c5601740888e25055a38b418c81df055238bc11e88b501be0224148810500661bf489890f9214e43b412b8169085216bc14c4057825e044c71782a5054e38b471584330dfa015c2b990f71132042c6c7405788661bf409781131c5e0a9c715805d022238941528e2d0632077c45a8089052222e48d38e350afe015c44c8d8f00d22452219c1111c4a04bc0898e2f054a38b418c82a71c56077c45a80df0522041401990f9214e095c0b485af0b6e0a6626c91d31c6d044e71a84331c5608f42908d8f0e3a38c40888e2502260454148803105ea0a64114471d848238f2290c12f01963282219c8fb047a148471d8433116a01740888e2501120a4487690eb22ca423c0608e350afe015c3cd801505d20ed424181428a4322e402e823d116a044471280890522459438f85211b1e00e43c38e268a4322d402e81111c4a022414890ed018238d42bf88cd0f360f041748b251c71127624e8e3c8577109c018843f087a38d471d8e3709ba0d7c420412f915638ac02e81111c4a022414881050062069c44788930a4242c40978427087e10f43698e351c7638dc06184dd1b760d7c18c8a5707d504be29090b1111e224c0888e25034e22ac7158089022a044c148802b0062030465a812f0ae638d471e849d0e3a38b413282bb0b5e170c71d8e37085e13744e0471d834e0a44082803303be0c6449790f702d210a437e84d91c6e43e48e985af04ad12760608237047238bc5b98d8e857709942e086370ca614ba097c02b004a030407085212162223c44981111c4a069c4558e2b022a044c082803300620aec5ec812f1c6e1c74132902b1c5a13646d2412f911e2f6471a8893022238940448291034e22ac715805d0226045401580250182)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x363c11a823d00b200a471f857f0862043c45985f90f361d2c0028127247900a67118061018638ac14980391b1e08d411e80c11c7a10e42bc83c31166220c3c987911c6e38ec02b80291c5a43dc85486b300ee33746b78e33079e084a014d2250b8600a4443844522f1030e08980610072363c061871d051e0abc71f82ab1c5a078406f823d018207bc0d787170f0e0b04713833f222106be045823d0072363c02c80c10e121cd43a581af034e0cec71d8e250a5a095c2c984d9002a10b471b41ef855e22e471f41e18072363c11e83b70116016401285af0b6e38dc4638e33008201cc35986bb0e3e1e1c7188e2703c2388c0d588b90e95030e08982ab1c5a0abc71f8061047a00e46c78e3d0482030c71488ad1a3216bc2db871b1c6e448c4638cdd1c65030e0308113055e38fc71e80391b1e09041558e2d051e019411e802503ca030c4488e330792337411986bb03de1c7c15e824f146108ce725825f14b907be01c8d8f0482231c71983c914bd030e0f280610072363c1208113055638b41578e3f051e037c0688065004a38dc2db80c319ba38cc029803706ca38d42e783c314bd059e75d8a82828b0b7458d411380ca03048698e371c6a019406081131c7610dc46280e08227019471e80610072363c060802301c210e471f8575052e06bc3c940619c5e018471e410d98d6389a030c0391b1e00940608023021a15cc03081131c5607bc7fb82851c5200fc71a8575078638fc039843d087e1acc71b8e3b0d522064718848d15d20512089c269021b00e46c7811300ca38ac11c8821022600e46c780651c5608e4031810d1c4600940609221035635d463582331c61044e01180391b1e00940608cb5022608e411f8e2b1c5238c48e6891703ca0bdc21382f1021a2c6c7198e3510a6059c119c8c11c4d044e11981130b1e008c06091cd084e38d421a84371b9638dc71d80391b1e02341e181af021a1a9a089c023022638ac0f78ff71c520a1471a80391b1e0f0c01f8427004a030467280731c6e1acc21d86a91c760ecc2c48b0b0289044e1198e3f0072363c15081131c6a10c4148c3c30d3d0a1601c81128467008c15240618072363c11c823f1c563fdc714403980720aec717403981fa00e42b98e35046638fc71e802300c20094060843920de038471982af055a0eec1ad8e2b1c5a330c11b90f71c721c142d687471c4632141d8403981fa38f414882331c7e008c03080c1007201a471740399c5608cc71f8e3d0046018406091471c7a08dc71a8579046638fc01c8e27055a38b414290f6857708cc71f8e3d00460184152c0c100d10a461198e3f23d6007c89c4285a2621c6c3c342339c7a08cc12fc5751c6908ce71e906f198638e412f8e2b050a38a411987a4850b38d42188e3d20de38cc1dd835b075e1d14847826104be38ac07e8061018223fc71782851c5a226487b42858886479212fc2851166098471a84311c7a41bc71983bb06b60ebc3a380fd00be008c01c8e270182401c716829d03421b4c11e825f1c5d0a1671a84311c7a41bc71983bb06b60ebc875805f0be2008c01c8e2700c20094060858f050a012c0f280370a92162c17e86551c46245c772819f1c5e38b411e8b28850b17c42c7826120de03f403080c10ada0a142218832850b38f483788cb04c203f401180c11396097e22191cc843f0094451421d8346389a0f7c0c1020647320b3c14d1615058601f80e3090e01cc713823b01fe38ba099c13f027a124c24c91f882630f3c22541139b1e04360758e27047a38bc06088c11c6103561e18d568187030403286bb0e3e1acc02c802301c247341578e2f1c7e08f41208cef066607ba034c1030df1015e7138d8f00d2015c6f54069918a030403482a910bd015e032805680d3389c6c78e2f1cfe38ac06a82e91c4e0d146c78069017e109c0608cb50a5e14b406184830cae117471283a520c61b8c0b387291c5a09942e08e8105e238c206acd8f00d2053412f8e3c8187164c71b84291c6901a615780579cfe38aa012ce3500d23894012842f085238ec2c98e36804b01a471280571c460a4408280250056030406a8e3b021a04c40618e3f043e10fc0708101062603f47138e2f1b1e053426f40c38262035471d810d00ae388c0618e2b02c20a440898e34826304340618e2b1c6a015c7118291026208740898e3e8263037c08680c31c5638d402b8e23020a02dc11e8e2f0e220aa415281331c7e38b4371857f0261087608680c31c56015c7118291020a0ab471681ab05da33e2089c57f1b4504360618e2b01aa38ec71a80c10906043411e81611c5e037c38882a9054a14a471f8e2d0afe226c89582ba821b015c71181ab1c6a015c7118483018638ac06a8e3b05da04340898e3f043e10fc4ee8291018638ac015849d0f35044e08680c31c56035471d80691c4a38d414880250afe044c3cd88fb062638ba089c0d51c7601a47128025005603040468e37087613cc40780e0821b035471d80691c4a030406f810d011a0a1471b410d821a38bc06580c31c56015c711805b052200748769131043a38fc1568e2d02261c9210ece35052215fc47d821c821b030c7158e3500ae388c02d829105520a9471f8e2d0afe022c845889a8187035471d80571c46016c14880c1021a037c15582a7055e38b47178e3f011606ac11e86d30186) (ReplayFast.packedGroup 6 0x36223c4c4291eb10cce34d833284af194c12b427d84fa415a3c3c1b322211e1628a91b08f070394826476b858e34823b0c03b1e1d1d5e3298cfa8e9b1214424406580ca20ca39ac4c51a3d06362f4818c8e5b143c67f47298bba489a392c1b721091c7607b923a8e37041c3da4717887e3b12388c01d24251c2632490448e0b03b4673470382962f8a380c6771d010b6616c90da8dfb168c54946f981e633b2377c0f30f8d1ba615685c319ed1b8e1dd88468db7193c263866a8daf17a465b46d3883632b235dc64d1cb643d489982af1a991a9e34d8dc28d3f0e4423e461f8a12187a330c65308aa127a308c6391bf5183669d88c719fd181e19386a48bf30e546c645cf8b4208547c2437189720dc229ec67708ae3f4c5b142138d36084a1fac53d212d0c5e18b83f501c2149442a45c5864e02642868fef04ed17062a080a50b770e3477342ef842a049c17745b586323d822d6c2d310611626168878e8a5f06ec2974585a08e22ba2b7c57d17c115b624b8d028a530b4c31b45218d3609a2273c19f0389137e308860c893b054c431449b8c660b6c16c90a51dcd12661c692288927124c4c0831d12fd124e191831f134d11ae1938325158508f621d823c886705cc0bc81b909ed10b6065900a873300c401a916307320e8a05dc4c10ebe1d8435486f5075a02fc05d81c4881710bc24283ad07d7490426043b18e7e1ad41d680bb00e10ebe21a83f8874b0f1c2da9125090d0dbe08486d6867b013c0cb433b85a63e8c8dc43338bd2370a189cd011e0d0c0e34585451a5a0b9217ecbb50cd90bce23284631ff90bb68fe8fbf0c6d0af68e38b2e8577176c2eb8afe855717848414263806a097413182ad07510a9e018801d04190a96025807e852f0c8481e42918a2a4662142c5dd244e171472542698cea34e212fc601190d095e2a4858a847f0b4c29f883122c108f61b091d284770c9418e89ae843b08bc10e84bd18a108ce91a8c5a843f025421d8d82843b08bc634421992b6467c4a142178b7614f43b54213858e0d420f7c5dd1a2241c42e3402980ca00a20f6c45508f1078616b8d22835f0c9c2ed840a83570c9c2ed80990a1a1d5a0b4c38b1cb105861c7847d0c623b9a097c5ed0add044e7c482ed1e05043e19b8ba2821b169453d410b895e018a07fc6290c4e3e0c172836d231d031e28b914c8187135423d40c18a2e11ec1e78f8280ef2d94039c5a5144d018e22783770a1211aa030c3231f85015e00e9168807308141724025a2ae317a00ac0f70159003e28b80a9072e1092006c8230662002e19b8908800f1a240cc4003854e209c48b40019c0a000471a80071c46000c01c8431085e040471f80571c7500060038e230006038c01c8d8f0356000471780ff1c4e053400580151c55002e0038e230072363c00180011c5e03fc713800b122e38a43c680391b1e245c3d44001801600e46c78001047608d403b8e2903ca38aa000c00301c600e46c78059000e388c0d5800121da43343a586f1001a38ac1768060801b002c01c8d8f001a00fc71481e50006032c112400d8016001c71181ab0072363c02c800301c6000401280c100c642ca000c00b000e388c00180cb011600040068e2d001e38a40f3807700e61acc85480c31a9a38aa061c2ed042d01de00180cb0072363c11a82251c5501ce00180e30072363c01280c100de018e080810c801f002c0038e230072363c11d800f1c560bb4402400f9c92002e0038e230356000c07180c70072363c01282e9001e38ac031808b011a002c7168e3703da01cc71988911c5204040818e271c5e0534095909520bd01ce0018dd900c6022c716800301c600e46c780730d761c7c71e8241057a099c3814073807204ba031c2e9000e388c0d5800301c600e46c780590e9643b437890cd00c3001c71181ab000600e46c78025018204040818e271c5e0c0c1a28e25166e216a014c1e51635003e0038e230356000c07180391b1e003c00ac10b1ae9003e0038e23000600e46c7814d00c5001e00181031c6a38bc0148e2b052600e46c78235043e120c00386b30d5242a400789dd043200541d8400f800e1acc71780291c560a4c10f84830072363c1e08e3913ba125c0078e3a800f0094060813d0072363c71780291c5608d410f84830006038c06380c5004a32d432b80611c76126c24b8e39078205840398e290082001c0f48b1b1c65018614980391b1e08d4001842f00c2068c031c1011c4d018600180e302d100a601280c10e9a04f2007c42f0d52000c07180391b1e01641da800f020208743a54003800638d2003c025018204f41798e30800700940608007017e000a003c0391b1e018411e80c31c560a4c11a89dd052238f2002c4370f15000e0018c850006018c0038429085e38dc0028e3a800f01840618e2b052600e46c78235047a05a2002c4370072363c06090d3000a0edc1de88bf0895001603080c31c560a4c01c8d8f046a08f46c88e3f1c7a0ab42bc8e2d21ee1c1485487470d660ec40038584800701840618e2b052600e46c78235047a388c0028573005238fc71e83c305221e4c2178e371c76015c03b823505da457c38090a920621acc86580030b0901de241901d0532139c0cb8ffe805301840618e2b1c460a4c11e80c10862043c241848d23c238ea002ce2300c2030c71582930072)) (q (ReplayFast.packedGroup 6 0x291c1968baa91270b4c17080230e02208c22284490a923b6431882d30cb6134444982230b0e0bd407084010eee00e41668d8909ee3672200c01d08021f1a6cec65b00460b346c48dab037a07446ce81969b57196c6d5914f02f136ae0d8816b0332473c027877691271c0441184450892152476c82d30b1e1814307860b112648c26ced1cf009e203a449c02301c218ac318865b09a2340c128813509fe1ddc346851b2306224c1ee83d6892711ac24947019046110c6d582230046208c32a8dbb1b1e161c3808445186608846d885fd1b3a18b410e84ab0cb6473c1028ae320da370c52585a517dd370e1968323157136766ce84a89b1f088c0118d8f1d9536ee31a82fb095136c601184a7027632126d5c8230046163c8b586051b1f18c46f98c8588920382523ca470b4a2f9a610cd8f190a30826d2c5171b4718c423d49dd92ca16944d9482390460cb44ee8b8e9b3b0bd482e4d938b4a2ee26c8c503175d363e64285d317fd362e2c388c302760bec38091429b131a2c34486189b0b18c48b547178a4a1c5a6c1c6030b1d35de2ed85c49aeb12dc257894486d3151c1b44d73844245aa16cc67708ae0b647c1839107160e0401b8cf90a8e00c26b7c5171a2933fe3bb88ca8677231419d4c81999618da22fc45f19fd301e6408c068aab11442aa4d6d8cea0e9a6b4cb43066e2e3a608c31f1f853036608851f1819359e33b904a9ac7340423d4d5f9dca163a272c51909c9355e0298c86983f167c60f4d5388aa33fa6a7cc8708f52ff64e6850d17f9351e23f8a9908b6116410281ff006d35166fc83451bad34e678d8b1a9a5b06cc0a14d25819a03740e64d218a2e34a423d845b05930b240cb486f88fe21bc4c04d1983fe321a685cd031dc523fe0d6810711fd340631a919c81eb03d405948fb83f2352a00cc01911f522ae00c88aa9213006448447ff80321ffa465c0191195231600c88c4901f0064407421d80320872100c01904010c5e00c83168adf00642b7449b8032126a11fc019047d0bce00c82f286270064189421f8032087a1ccc01907311dde00c877699ff00648dd430380320c0a176c01905d90cee00c833a8b0b00642c2425f8032097a67dc01921a52c6e00c8b1a828b00640a2489180322242034c01900d133e600c920699ef006468040558032015267ac019232121ce00c887299e700647c54ceb80323fea52ac01914a9339e00c8ec299cb00647f845ad803216b2670c01923a9337e00c91fc8a8b00642a24cdd8032477a665c01923e11df600c877c999300648524cbf8032479265ac0191b0932c600c8ce0994300648234c8d80323ff2070c01901c100de00c8036990f00647f14ac180323f921a3c32503820d1a4dcc643095e33d23f0c7e113720c9c56047e38bb21f8a642c5d70ba2300a640c50b13991d6e3ad861d207931ae2f78d4898bf187c6f644e5815633440cb83d909c916262a38e0e8aab16242aa876e98ab17bc055828a986319144564c23831a428c1444c0b8b4a165c52e4be3863e22b25afc019118a2d7c01b4bd98c6e15f600c857c979b178445342c9a04a0662161c0190156297c16182c90a32353c0cb844112112ed6675813e8bdb081c2f6908896e7175c9064a9995320b9259bc2e50c6a3e0a597c2e50c6a11ea594c2351dd12c9634d8d269617179c6824aff8c7e2bae28688ac8997132c3d6c30d0f592ba628d868c954f12c46f248138a1e3492118c8131e62375c1188f38953318d423f4a9781620642549cdb50296368252fc0ab0bde0a3252bc0b700e129167f68f828dff115c37f46c58d8a291464085a7184929162d0859b18451b165308a970b322a62042c6330c5218bc31a85910d8a0212520c0531995286618f8321130507ce2e385cd055a07ca4eec5a30b5228f24c9ca9b064e264a3ffc441088e1ffa4e5c5eb072a14546d549c1871e132c33586870d1235124d2c2150b42379a4c0c517090124be31286270996342a48ac337154d13c6278811a921302446fe44ef89de10ec50c48ff891a269247dcfe308fd087684e91528433087410c48cd89fe146a1bec469008e0df2465c6770c6e23162328463006d0d9e1b38fa2901f18c440748c1895e29ea45fc265051122e68f78e1e916b178c2a7825b0b9122b631c917c9157024c6b948a39f963e3c2db8fc491330c9c55a4895836632a45894893832243bc392488fa28a3072104c78923d22062100c5ed0412080485244f189e2209423d458d8c5218cc2c648878bb2175c5704883887a4372431c1791cc6046425447758c761dd242fc1b902ed216e00d90d0909319042cf865e908f10f41fc4841829e3672104c2090ad120ce12c85ca904f04e408d4823904e208a418c2491c95209e2d285a91799208e5228a4c8413340410485708d8f208c36346b183061ac2411c32d066e2652410c0e520cd203e08d877690133a8c06c8ede900b2f7c28589bc8feb12f461647c7a01e0f5a3dac9550ba225623d4ca3d0ba229023d2ce0317e51e6e0e089b08f273c6c23f429b853e0a6c7b046e197e627e40e08958845b1b8411682af0e1513f6314862f0c6a4862219c43309f9123e229851f091d191e28a90488c1b143c306461f8bae187a1fac64707e912760ce849c874b01041d24791861a4502388c1b503a900c601887108d63069c358478d846a) (q (ReplayFast.packedGroup 6 0xa60608029032206fc1c7863108fe22ec7cf82070a02327423e84ab1f0611143fd4191818200a4222802303222cc464e82030706332415b82071a6a3aac1d791fe856f196c0608029093e22ec0c88b31004619d42a085ad09a2080c64e8cc9040e082c3f784450936074405a82b7022a307c31b82f91e8620042cf89f687af271c5f842b7818200a424f865b117607440c88b31004619d42a085ad09a218fc64e836d0fde111452d83d10e4e413c3cb875911d2167c4a38de5129d089e41688e88323127c06080290cb622ec3f784450bca008c5d0820b040e080c5bf8033181613445fb8ce5044e340c17c8ee3026a1a145da856507ae0f740fe8190844f17945bf80330062110c2248d35201e0f5c11381d501b606c458986091b1245fa113c527000e1c9c11391c51f0e39cc70c8f011eaa039c11c82b6983f340c19c4c0b818217940148ba10416080c5bf8033088a008c24d84610272046c5fb803102d6110c2968e0697ef030424f80291742081c45d87ef088a296c3fdc4930ff52dfe0118b7e974348140604b7f999233dc2b44ae98bfe437252dc6df08e214242cf8c448ff72c248364227844e47ac87247ef8466167c8da86df98b6167c539449f8cb6030401484450046126c2f28d31243a19548b0853f08860db41c9914b0406232c619849f09a208643688d59089a1fec2f886de893f3c3424f46df9a0e1fbc3cb86df18ad271e4fb81c112ad260e4c185db138d275e4c785db13ad29362398636805300a412b8c1891ff40dc3d545ab804633dc58d8ee688f322244b74387854a36fc2b842fb872a34fc23c42f1888e110407042578b52167454640298cb603042f280230caa36348b0853f00a600a426a914504ae43842c8822122961b4423342578052196c06085e51b1a458412b914509aa014c29f865505d21d4468b807f0da243d43fd8d590be20bc417d8fad1f6a380475a8ef10fde0f0c47f42578052196c06088bb1b1a4584029853f0caa02940118395070e13348a88591199608848a588cb006e1b442938d590b5604640e88d0d1eaa3b1c795880102fe16a44e640298cb603046c6916100a614fc32a85e5004614bc014825721c211547868cf8893f14fc01185ac84af19541cf8d1709ae1d5c12b8d8b093d00a66c69161072a135c43f8029054a1b42014c0231b1a45840298387199614fc32a8d5923b600a46c24a479aea3192475c323064a2632449c89318a612dc4a34893897a12bc4a748238a12275a407cac5063e2dfa3becbf70b3e29323bbc035004208323b6c5970b4a175c53647698a1a30ba060c0c10cff468433f8a8a8ecb435463647178a123162380cc4b0b3e29aa37ecfeb14d919fe2cf8c7682db0724289816d03251836119859f0b2e21e447545878dfa302c37e8c1f14b5158618382128a5f180c2c540c191760302271c69b0046328491980e0892332841aa44718a1229a2166c0c92325056e0e581928183030416982cd104619540ad84530a4e115426281bc82b7030416688230c620b641c5815a85b311f423f84c50a1e149a0adc2cd104618c431580c105a6008c1c8877d02b6149c262918082b7008c166882306da151c299865b1a520b64255863f02b50c4601c8d18837b18dc342847a82b7473c0fc904f0f2e1dcc0ad904f0f2e1dcc0de8561207a2ee418e8bee837b1e9477a832d1779056e33d85610f01030616982cd104619542228443018217f4307860b02b606f418884538cee115c31b431187fa01e431b84710d1906f6166882302b6131431f84ab0182111416986550b0e16fc3968a47209e1e54248852e82b70b344118443088a03042fe860d07fa01e4011860506d2056c6b982cd0caa0b4c4118443088a03042fe860d07fa01e4011860506d2056c31b845b190e0e444c081d102f20b840de82f522d5056e16986550c62161c182847d026a0e443be40c19046110c22282d3059a1954011858f04460da41888d8f079e18fc2c586310a66151c2a480c11db20744396847f0a020b8417a815b03790c4601188230caa0b342c782d30cc218fc2c586310a66151c6d1860d0a0211f4170839105ea203c0adc15b0cfe18e4297869f08a6147c271876922ce1db47f48311122119fe31c852f0d3e114c28f84e30ed21d948b3867f1fd21ed234fca7b0b4a3192297cfa718d913ae318869f101d030631880c088cf321c67c43698886321217fc32d17dd04360868a730b4a3162086cf0b095e0432166c8230886119c28e86550cb614bc10c82cd0c660bfc2c542cd8cb614bc268821909d6088c233851d1046195401184450892038429381b908020bfc2c583690eee00e416643699b120da42c5452f85a6208c27582210446119c32a8023088a112438880e1027614940dc828507fa01e4297821d0b16183c3058ae905ca013c0c8452f9046111432a828508ce112438882230046161c89784ab101e00e46d88c3300722b8c0c9849320d913ae23384eb05a61954297830489d7208c011858f1742181438b8c8488cf208c2218655050a0b4c17088230cb61c042688445089236744498023044603846dd84010c16183c11082d30caa0bd42338677119618dc0108ed909d606f427d851303a113ae33b84eb0d19119e1fe80790c6e119c0108daa9b7719542c54db1859a36226d5c3630f8d3676449916a948f) (ReplayFast.packedGroup 6 0x14944c7832115791496193831f136910360148a270b3e2d9a0c8d06d081a167c275819114de176c50b44eb92d6174c4bc4273805209cc43044a190f22552206c9d7132e0644627427384ae110c40880730bca00c427582731a0a146c2248efd0c72008c248858506da231c1e784a10dbe2224633859f0819128622e852509fe334c25044918d36073c248458580463e7c773820b05ba150c67b8ed9155909ce3158ee7070641bc13944eb8bca4224105820323e62dfa139c67707fe1b3a039c67f006300a412b82730062145c32d802300e612ac0b484eb08f6100468044eb93023f9c69044a5863e2df20f8ca4505c201de1c8838119bd01ce31f881104ae09cc018921d0a2e3454571807303e240f403b8f9283e3341c3ca875d0b0a13ac18f8d93021b238c51b8709147101ce69483cf102500c6039916104ae36341c182731cce07c40118c3300623232039c073095607c42808273005204343298085102230cc33b845d094a18dc2a4854b006233ac17283e3129d002e00589008f8f2d3c2848b5288e311c45394073902218fc0148085209e0b943cb81f90ee61f1c5ee833700e51ea631a8bc883e328b4408827304ae008c20081f10bca110c6c6916109c60e0c7f381c923ba32320f8c2731022095c01184010f5200a4255810d03e2194c1538a808f531ea42c286450052413c3cb87731022021417281f9066e1f1e5cc8ba31772225c5de458594420c7c50d4401819203340e5858483e3194c2008ca50c622b042c8801f03e21f1a54dca9d06460c7454d4a9d962a0c7c54e4811888a095a23cc9a10a1a2d3a139c27304ae2b5c139825708f2399c77e447984e62b2c40283310052204423c4acb84ae09cc5658ad7a43a11143c085a5159f3fac5344acb84e6229e4538efc93bf142c28489d4914f1a6c2f388a713bd2b1604282e084e709cc516c02910c109ce1398257243a399c01191611b1a0e4c1c1844307f6179422484e30052080c34d8a2d1446337c5bf865b201e2ab426882190a361b446824aad85e605c491184fe946b337c1704a05940a2aa42e88aac940b17542ec8b6e93bb0cdc5bb4963849e2812139c2730e5700a434f821a80ef0cdc03b469f8b4a21aa139c2730d3e0cdc4ee469f8052258c2d289a284e72b2c13944eb9422169458242738e5609cc12b8acf088a2b8c03b86450d3600a481e84ab146a0a9c16e8d2906aa40dc1f183fd00f212ac694802302f213ac236869f096e0cdc488472b84e6171634d835084e7095c222807704e628d22bdcbab096e2442139c2b103f22b8c31c872b0af609cc19b8ac484e718e42e282731732093c53785a518992b3e3d48acb864e0c84562ca030b4a2aea3d4c0770f522b12564c2d505c91ea601483370f5216945ee4ac580ee19140148a35054e40f4255810d0ca62a066528631149b45ec5604077805201da51ac029144b02141724a1b8052286c2d28b20933700a485a8b508ff71fec5a4850d13351fee28585091331127e3fd850b093d288e32990f4944300a455485a5140111e601491a516a9095e12b84791831265e2ed85d3162125de193897684af11e412b41918c72413c0c8879688f300a423c8d6892df145c7cb8b2f08f6116c64648c5918a2b2c2e98ad6918b17542ed8c028eaf17bc64b460781ee3bea206ca0d12de1034532447988f216a4014821a88f3265c23c853f118a196c052802911fe1a6c8b085e506aa184c303452f864e2b12266c30f19c911e65268b3b099a11e40148a210b522f1c1988b3e88f32934014865b0a5e45440148a4d099a14bc6c6836d0cb60294511867d0fc216a43ab8478944700a4526852f0c7e36341b6865b014a288c82785a90f2e301c56487591bca2b3c2ea8c0e8a5f45841018d8d004614fc32980850a5e3c3431b84611635288e32d8a4d014a28d46c6836d144618fc3cf8a24946b142c4b94a258eb6379450685d51501288e0148a25144d1d5e19383251409181e30c89170b1d133601484cd0eae181c59f833717111d5e59d8a4c8c0f00a452685e522c21a6c1018a2d099a36341b6865b014a1d5c87a86230d1a140430388891715181e5a28a9f0baa181a3abc029149a17948b0869b040628b46c6906f00a614fc01186530eae360c04288cb191a474c23086cf0c6d133626685a90052288651183371469204628589a0899b16a425c8a210d3629348b08d8d0cb61794014906f040628b434d84cd0da21a3420d869b0b1e180c3098810945b245c9198224944329346c6865b014a179451082c70602181438e8f9b05112886526869b22c207e46c6836d0cb602942f28029144228960118a4d0ca645846c6805306da196c052853f0052080c04288cb13be2a3c3228a2512c240f42ea8a1092c30c8418f8960944b280c4b28a390baa0c9c7d54a218c7228b45008a1b12c6175418f824f1f5606ac51288a71441293601489971ad126e618e83231575265e2d48a4d1515181e31c8b3f153e2d044cb850b1372181a564cc072079293601485a31ad115a629f80230ad2164411082b6938f1594526496d95da140c57e494f809e06624a3cbdb15c2174c5644825904a046a15bc389056d23161ca924889ef231427b48c1988a142462d47fb94c614344b6449f8a1225aa1d7c8c114e50ade29f839b08cd064639892471811030633a854123b5)))) (q (q (ReplayFast.packedGroup 6 0x233a46ac4ab20a51ed605a81e108d60d1c03986451259095e32f91670f2e18e412b8d7906da34ec3da92470a0e24ea3dac8d9241a23521a3c0b50956196c1a3446b83c204bc4788925236623920f0c331016a12fc25b812f0c8a12ac03986390cbe1e5c5e58be51916414c5ea846b248e26f2097c65b14fe04bc48e81e1016a01cc46d84a10ba2248c1928c310a16250a097c65b0f6a081c768812f07120e6c66f91c08f6b24740f08645016a12ac0398923125a115446d832512fa1ed4618497d8a02430c4aa4953a48e24f2496c4ab237e17446bc836d1a76236c19288ad0a0e254a48ec0b5097a24741988bde923b0cc405a84bf096e0784322807317ca2f2c645906b17aa174c4be47cd927212cc49645bd91ae12cc46941e183c21914039865f0f2e1dfc32d80b509560d1c10c87cd0942174429b8d791fea0db40fc85bd127a0ddc4a147cd840e25d48e041e183c20ca405a84bd0cb612ac1a38ba283c302d403989ad0cb612ac1a391c90f9a247432287990f2e1dfc4dc81e1124926e62e885371af23fd41bb836d03f216f448d49ad8cb602d42558347097a2cb21a3c5171ac502d605a8b6906620d1a4d1c5d7188d264631e898e868f2fcc05ac0b5120a01cc4d186630f421ccc05a89ad144e264415a83470d8d26464c8920a935b264405a865b061e289c32d89ad0baa28142e98aa1136f111405249ad80e6196c4d6863d1536487c05284450f8d26b603989b7135a2d924dbc073155214dc77781f905cd26d601a80330a8613324d6c5d51d11268e05a8b329323196c2f68073016a196c18786630f2e1dcc17381f9226a2d924bcc53f08d9258e0938a0c8fe3135c652463d948a327c1c487a4832302048649196816b0cc4039865b12f2258c05a8a7f0321091610a83f48323196c18789910d8e248c322865d14961e743838ac30baa0c9c5e5806d032241ac90f41919a260e540fc8d8d048a08545f840b5866225e432d830f12c629fc03981d11e8a200405a89bd0c8a19743cb846b15862f7c2ea863c816b064490e844504162ea405a8dad1cd21fc4563499b8712337a4b1c9790cb6029432d830f12f207c42f689971292080c0398fbb1f1a134438b8ba91ef20cc45c0821512c628ba4cbc5e50cb60c3c844499189ae3eea4c7c2e7148229124bcc97910d526360fd8ab2930f07ec525497d920e22b24bcc0730cb6191432e87970ee644d40fc91ce89fb13f417249758c521ea2489c329122525be0fc836d0b7925ae78181431cba06cc4b2cec91c36054c7ab47698286355406481b3152d080676881e183c20802189cb9f157d04be8568313025e18cc01c46c593ea3adc5f746498c6a1da22c3c5870d89123e324848e873300b41cc45458a8a45220f8cc9f03e1258664f896e92bf145c597471182021c423c2c4590f09015631a805481af016406b42178be6085a0d7c50d035d1c6e01e871a862f117418b4399803e0e621b7c15706dd224e449895e86273b4418947a599ca0b9a2decc550b7a3342370c6e10ba227d475b87a491332584190889892c326b418f8986926f24dc193831f136d24fe190897c926f2afc1908990923f234419388f088d711ac4de4907937a0c845be4545993e151243cc4bf10f124064808b830642270a480c325063a26da475c65308aa1314652489790d6176490548798966247a41dcc9f10472cdc03b82e490230524781480f83f2433c2b1423d80f208f425447ef8a0e22b23bec6350f0a1da23b6cfb918b91da67388cde8e6b27e42868c468e5f01cc308472b92c225941938a0286af07f41ab44e586da1392231c46313660c9c55d4463863e0c844c6437f8a920dfc231913e8e2f288c8b991768e0324dc25b8c2884ff09fc6a8467f8232323401a8ac08cc3131433045eb8e6a2d4a17dc5eb05f51036206872f1045138e4ba850d14d5110e5a8850d134509ce5ae84b7120d095e46e850d127d01ce12b8023006201cc13985171a8e0e441c08cdd03fe0f3c67041c9898a34720c8c38f1f3d01ce40881c90062095c221807306020f6c3b582070cfd01ce0e48a5b00621c5c30681910b0a0c74039876d0e02174c54a859f18fd072612b8443006209cc2f4825708921cac27181c917191cae0188b3b0e551cd62578b5a84e7095c2248257088609ca38bc0290cb617b618785ec84e700c4014865b0e2e2cec2f68273061d1c5e38b867e84e7008c13983008e2f00c412b80290cb602148ce80850bd20b1c1808605088a00e40578c228c3b3a1c631883b1e1112464dc880e821b277c2484073805240f430e86450c822d5c4cd8fb716d900c612b810d00e600c424cc1bf071e18c47c14031806218fc24c87ef14b62c2481e8717066e1cd42cf8a3a8e6b0cdc5dd471780521c5c591831f15551c5e2cf8a268dbf241425e8b528d9f382c63742d58c660b5416b84cd99923b9a24cc073021a095c014865b0046146424c85bb0c56150c59284cc8b0b161451e8597147d16162d2859f178114be38b8c4289231da44f0440d8e5e278a139c60901b612420b0c8eb0a5e26fa086c2730062095c08684ab02c219fa0c8c77d0b2e1694527410d84e600c431f825700e606fc1c78631021a111423f850109260642086c07304ae09cc0df862b006218fc2228b250a02143c0c8904f0f2a1d7439a840d0a4a167c4b0810c8a4b) (ReplayFast.packedGroup 6 0x8ae181839d10b62dc44af8d5708f5007e001869b04561354186801f0c7a19ca00fc01f000608ac26a84cf06060c3464f82e7016a0b848d6862f1b5108ae3d6822a8607145c28c839c8457007c34d800304560294181895f10e211ea181c003014a007c34d9151073a1b44824422b803e000c28b8519014a0e7200fc01f000613541868a45099d007e001801f0f5a29148a88e09117635a200fc0030f5a0c1c4c091511241000e001822b061a007c26a87b4803f08ac18684d50aee007c029869b00060c0c23d862d08b2191c69383a086071a14001857708ea08ac00f82dd060e0c3469485150606159431b8207084a14046de81430f621c9c32c8425111e149c8e28fcf06490c0e8d6830108721eac5c6401f800608ac18390ad028215dc34d830d09aa10943688647003e0c0c693868d074e427c3ea86d10c1618542c785870f991f5649989028607000c115826d061a109426a86d10d36191c18390ad02821a2c18182e5084a135434d8dbd010a1ec466a85870e4e410447440d981b237022bbc22b0aee0c34183800309aa11f43188ee710f21f522bbc22b061a1094115830d09aa08ac0018f9f061a34ec704852709aa30342bb8fc71eba401470c488f8bfa357c72548718c5a116402987cf8c8e0e8200fc01f006a1f3a2c4c5fd0b111de65298a0714c225a428683270c21044e08987788f9b39d47d28f5f1c363c0c137887111bd08ae3e6822a907b234404a8361146908ae17380030d36108426a84250da2191c109822b00a646b41c4883d146908ae001842109aa08aa210c42120e91096212888e8fab1eb42c38d3b0aee10947044577911e30342938fda884b45143ea422b9fda11f2037c515084900fe01f85770af23eca01fcf710aea3dea001c57100060cfc34d8269123a22c448d8b3109a6454448f8d890bfa08ac2c38e1b1ebe3e247d2803f05262364037491f923a246c0018b31123d2476001869b04d2247449d8307061a0d2426991511b1217fc3d5841b124124ee34d8351000617746bf86131275247634d835500060b1c1628ca9060e0c34309915109a635f4385891c927732442e449358bba07d42e349138fa2242a46cc9131c35235e19c8fcf11ae147c46c492d855a0972485c5c90b9602542be4003800615c634d8081059603e41aa4003925a000c48d84d322a21b4434d89350bca242c2b849358006246c4588d6909a64544368869b126a0e742f39106926b000c48d84d322a2382246fca0112c6237a499c8cf044924b634d892d06aa000c48d891f9162247a496c003240924967ab8e1b029a3c0a48fd15109a624766b486d10c2a2474704491b861a492c83a49038e1e0d52132ca9f066e2ac2092c1250f61000e152800304ca133c3d691510d361b44481891b1c120c1c6b4491b80a6246c485cd270f62106c6de4903899e1eb48a8890b0bca179c170839d1205242e00184cf0f5a4544368869b0d1a1ec46de841b22a20b84481c2d312410996001869b058e07fc1028213061a134c8a886d1074e32cc46782651c81108631482e080071a6c0018354824b10846de400399520c348a884d31176000c0298920800732a416382cb00060c3426991510da20b7445d8615249a0492479c90b066e240a092c501058e134c8a886d111e6382460e8325006225ac092872691e7196448f4325926a00c419248d3852601ba192c93311a623cc49a8327064924867048d68923f106c65741f5882207d248ec41b07391cf62088ed885830854600406f81da08d4160873d00dd244e4898ec8923746ac1d14919922e0d42489c14912d516de2db8fdc919f032c06d81ce9147233c45183bd0fdd23c6448836104060e8a472c03d0076000246acdef1c3a16dc70a48d180a60b9a467ce171be216dc71048819baa3f42136c30704d921e63188627149921467ef8f990b6e3f623f7cfd51f9a16dc7c840b5870a02d23eac95b096a31a23e7c30704da33723e6c2a505cd1ed61528dbf0eeb0b9431a847c8cbf049c77044b391021f5425987ce8a0b141428689ec8c932e6c28689b28a0f141c28289d28ba725cc2838a848ba32f541bb8bde8b7b2cac28689948aab31742848c4689cb1d642aa44a589ca1dba235d0c91bbd0d1e29b8d7912de44d2192c5d5243d04be6e1812e85f731642818c6c84e72e8c62f8b9884af174c55941ed9e3221420f0c50915c104be2528ac2816b1924170400b80162da41988bf30017002c482800b016a1b7c05a84bf001612ac09781e11a3e2d0a0f0c4b716b504be0f080b5097e12dc00584ab00e62ccc0f68b65134204bc19285010eea0db468e41ed897e12dc255899d168207b42868507169634f45ac41ed864a09cc2e8861083c302d400583470dbd04be5ad8d151685002e198800b03c202d409784bd06522e8a0f0c0b5097a2774097c12f0c8a02d425580730c72078412b846b0f6a233c32f879705f607b44a988da85f71914039865f0f2e233c25586390fde16f492382fb0f991fbe03988cf095623e42ea8c310a02346a3dac46b04ae07840978645016a01cc47888d1123e175425587b503da2bac48d47b5895621e448c838f1a761fbc490446b84ae02d4255896084af07840978645016a12ac039846b0cbe1e5c3b987b508aa235412b906506da42e44894257919e19140398ae304ae30c2467c3250646)) (q (ReplayFast.packedGroup 6 0x11d4193832115651e9612e8d7d15911e4e1148ba923150bbe4fe89eb05de23720afd04f0f2e1d640af879315f22b742d2861e8f2717642ed8c38899b080c26644b794f612dc47443af875e2a423bcca8b14d229cc8d08c5e899b33dc266472d854e244a369c51116151b2e64e8072852f2ae414b898a8b6f080c1058019190e0e3c06142d7859216dc8bf4263a15a23aa0f9c2e50bc2146431a86290c660b5c13181f301520fc416446a38f921efc73b87ca8d23115468a87928003393474a80008ce70e4440946478a82177c5fd87a505be0d841b1862903e5187612f85c889d73c64275461b8c360b9a285c97f0a162ad22dbc051074d16662848ba28aef07044c545718bfa151c765456b813232ea2adc59901b1148e15d8c3c89d715f4229431592560c544e243e1984e30141f08c1489b7194c26287a907c512a66cb872c829b2bfc1e540d9829a03646d944a3801a0504393446d82e2046a22fc3750f8a2c9c006886b112e156c31f84bf21750ffe255890f08490fde0b884f887e70e6c4cd43ef866e2dd21e5c3cb066e0cc45ba43cb96320cb459543a7874e0b2214fcdcd053e3cf21d3c0b1019241a21a9c39d0ef90d4633b90fe857b0af419b91c716f10d2e1a585d70bb22b6a1a6c7e317fe176c569434b95de176c61743258bc2328c49685c685971e1428782cb08660fcc6cb431583822fd214fc3bd1e7d098e66f8263053d0b9e31d8ebe859700cc28783f708650a7e319829f19bd0ac625e8700853f0fbc6514265862a13e200fc2a505c9000e2b888bb003e084c00141e385ce081451a400383c6007c001829f04ca029214fc01f05c2007c15886290c6a0a9c165829f00050b2e0f1801f131d0ac600f82e6853f41d43f84271991a43843458f9683c7078c00f800304cb193c83a41e39176078c165869b003e099406e904284cb078c4268265003e000c16382c50596038444a869b06a6135c65a84a684cb1a6c00f8265206e0d4a132c1e3003e000c22a82cb058e2134162869b01c20b84314889506a632d42544209880a08220f1c69b003e0d42018c19d033e17d484086a2803f00c40f1801f061a000c13284d70c5a3e0c1c28e710c56188c136844105d90996829887f0da100c60f18307000619dc31686750c4600c403c41e3803e078c121c5191615085e76488111c35078e00f81e3061a02920f1c01f03c60c0c78d80031b7a1a6c1d3826922fe215c46390690332148c3d541e3803e191c186800309ae049622a8f82803f0c1c092801e82cf1b3436583bb0b7100c6737803307fd007e00f803102ce107436941678c8e00c400f834b061a1ec207acfd70b6e3e5202acd23040e18cc2b5403183c600c40b3801f061a01542b38cad08ee135a02ad20502cd00c60b39215003e059c64e8055040644dc001826d05ba082c22f830703f2078c1a58349061a32746938ee70c6218942a18cf704ca333c24b80f509560ac4309873d09fe085c01884a3183a0604339421784e215dc462834d0ef2214410b89cd0d22090c32e42718302228c4fc4265904a12a20b3c1e302ce0e7400f84770c29059e00f82c7061a078c00f810300aa059c183891723120d240018483054e185430984d71b7a07d42c78813027a161c0ba846d029a35a40c088da80ab007c163801f020609b4450861503ea015417241e38f9a1ed400f826d00061c7430a868b20760b7410582030aca117c00f8003060e1a2c81d82070c26080c48b850102060d24186833f150607d449a84a71b02333c0f188f309b6273430e826483c7078c19283cb19060f04794829f1d823d447c887ef063209c2192c33911b601b4275897b00e60c923dac01f0f6a1f3416391ac8f9b1ed400f810300063474183918906920c3477e887f15061df416384a7199e136a3dac30700061eb64ba82e48c8f0c1c160c77d1ad1090e3cb879d0e261c1c121864705820c9c04c91ec8c8f2b5410a8a9e89b70ce44d48983139e2864836447593aa27644c289db2366266210bcc25168e30543258215042d0d3659e8337170d0c96395847483c736540f188db097e27ea0f1c8d50f59007e183801f024b01e436685b90cea35a41dd88c70d95007e00f832504da0c3400188af024a082c1018207222a136c46784d705e2106c65881b3203e4922092c8af069a007c192826d061a0c1c0018483067e179c6828647119e40dc223841b024a104426b887f1a9a32c480989091ad2078c2c3888f00e61ed447283c91df23ae47ce8f7f0292234a0f1ce1b1f4a3e247eb8fdb1e063cb4076842b03c51ed66d78df71bc608dc4768a79023a25ea0a6c80902a60534741446d88da387a3d8c64709ad11b66d9846d1bad1eb66d78dc51bc637bc8798d9a8efb38246ea8fc111011ac67d28f2d1f2a3b243588e748ef32d1419b8b9285830b0459e461d8fe6393c30e80011d2615fc04c8c0088bf14fc22f46738b4227fa2c0c6891a65128e530818112f5085e1f082168303393c6ca83bd1c9a000425181811d19117e721845f006d048e08381228aef281c3bc85db14a5128e74e83bd1d3d11d690f897a88db371c70b85811b810f8e33a854708d90c9634d830d003e09b4172877d09ae0c1c16b800306aa233c1f18cb10945072e01983a2803f1a6c47f83548007007c00180812192072c07d800706a902d664f80b51489) (q (ReplayFast.packedGroup 6 0xaae22b82ab1a1e17c48e8421b8aa60b5418085a504360c04177807309f64682177c3010b4a165c03983af111e25dc17743af80060c042d28acf0bae289c32283af00e6196c25b84db23410ebe18085a5159e169403985d70cb641b43068571075d0c0643084f709fa0b1c2f483ef03fe175c0fc863f1a12027c29b8c7b0602181c30288be89fb13ec2eb83ef03f234244fb88b7177513ee2fe830089ef13dc1f785d703f218fc04f85370e6a24dc30844f78a4214041f781f90bae1844684888f0a49127e1ec82490b990fbe01383ef01e6057c435447980523d5a1f7c02707dd1026014861087df0fbc40b80f3120e0fbe1f784090e310fbe20480f307de2caa204c409093e0cc423c449f81e6127c204850d066e269a204c4090bae1694308449f8bae10242d280f30b7a1842204c0f30435101e2eb86108797310c2ed8b0486670b4c4ba42cf8cee1b4a156c92f1381012e807804b22d9043627d8b5e81e704341e580f302be16942cb807311620c042fe849e81e70f2c08680f306021dac15684fc81e7043445880f3059e0b565cc8337169d0b3e33a869b0dae0b5474b83330006063429085010bd21e643ce87550f2e1d4c31f86390bae184420385f10bfa1edc172847d059e131436785350b061e3c24587a881e70b1c34d85e90c3206343b582590a4217c42ff85c30f6e14745c680f312120b9431a818f1199101e280809708120b941ec86330b8d0f2e4588584852f186c45642338a120ddc5c28c5e821b22c40868233111e01ca119c00304660f2c203847102be0a5c27b831f1475101e1e5847102be284c14b831f14790f2e08683cb0bda191c61687990f2e1dcc2f68edd0bb218fc7d481fb0e26192433e8555080e20c413a46498f321e5c2f6863f1f5230444478ba68c8f1e643cb87731dba0ddc32387c7066e2e62323c7990f2e30445cc45ed95da196c42c863f18be2b821e5c64702be14bc2f68b510796184418f8b9a8bdb057c2ed85ed0c21191e0af8b0487970cdc1e544f79412282c31f8c5f09561eb447b44a186ee158a177ca130b2e2852119c84d104613da086c2330cb6000c4268823021908ce31f815f04661de403986750d361774346850102be16942cf8b0d189631844ae85db097a1f8c83642338c7e057c3bc87990f2e1dcc0af865b05de12843ea823285df1e643cb858505de1dcc3238af1174a2304608464799ae2a8c19b8ab485df1e643cb861f0ee60bbc4608ae518222e72177ccd705dd17b618f8bb88b132aa419b8aba8b0b057c5ee44fb8122025427d450b9a0e1e5c3ac850b0b2e1694544876f14ed142e3f7859f18c21dbc63a44f78cb60432271c6771e32115c67c447594aa13da231c5db0c21110e2a085df0b9a2ba438543db8a2e0074164439383761bea158c701056212bc49c4383975e1dbc5d1431388720f6a16ac69b058e063437c835481f703ec1464263857a1f741d587c482bf196c17282d3029a3b4416a80030bd905367cf8027109a05340018393070633720a6c65b2382002c187862f0c8d04360af88a3021a053413185a50b3e01cc2b88c7684c704340a6844308c60c4c3cc87970ee6098c44c84751566187c25e88ee88eb0c9c76e83771355098e3cc87970ee6000c131852519ae2ae2231c4430c7e118c4568871066e11e2231c5d70bb20bbe1778ab2888718fc2318443115a0f2c19b8aa90bb62d420a6c72b029a0a5c03984750b2e138c19b85711455138e03985710b09127e2c28337145511d651e833714510536001867b0a02127c2718cf106da098c10886fc821b086c23a8501029a16a42d28d691a2a0432221c649066e110a23ac493112e1a7c30843cb9736176c55d42978c7e1e644568797052e3f0c2eb8a0886270cdc3da425786262e7c12b414d8926482c36383cb0bb60532206c5dd0b11057e0af834b977e0cdc5b542979426176c535415f85ca228c8e7829702be103431f834b0a161a6c3d2847511fa3ea44a8447588ea3bf481e44758b4a226462f84748a17103424f872b115a1a6c3d28072881b2b8c34d87a482bf0b3c0af834b0e42103424f87fb1a120cdc0fd850a8e4318fc390889911021ed2390d03d115a165c449434b88c60434523906c82bf18fc1a58219110e057a177c3371541057e5b2887b209e1e54390867b1516057c08e82ee852f289417288a3239e000c31a8077052d12de456903d237e169425b42978c7e2a6423e8501095622bc83684630e56149468481fb052d22be4438bdc91470b944cb82d500052256456860d20d9220639585250422342419b837713191e962a38e4b0fda1e92438d0f11731214633a8bd8847308e47b543a7819e024445d83a6904b0b9431e853c9023145c172863d10130a9c19e43a7811e031460d433d867a0b2402783a68fe71ebc2db47f191ce47aa25bc4b715211fbe53a876f150d16de0f48cbc867b0cf48b4416f8a2605bc02b454583fe081416e88ca82b7145c2a285b705921f24064906902b51f260588fe70f911f8e586831f178109fe027827e8fab335c42c477991d229cc25e87788f9b316c62f8c4484e7191413947cb96a6317c5a747c9809e2cda2dbc2a72159151600185450a2e258426285b68c7b151431e896122920b744e340b5861e02d23dfc4bd12211ed64c9831f127d1ec610a8bb28f532eac19089e888eb) (ReplayFast.packedGroup 6 0x145c2a9865b1176473c14282a70a7a0cf2142c65b045209cc45d91cf03f20b4c64f81ff032200e4643836d20a212ac84385b90c6e14cc14242738096002a007c5e70452003c33b84570d4e3c64738800b04e633e41f6828a801f003c139c6310a6618ac3198e711b4a12ac3de836d04e60b0c0fc82859fe6198a139c55316c60b92007c00f04e60a141458c9f1ce233e405a428b870a0daa142c00f045209cc22091d306ce02d2139c4451ce2111c03e85b884c7180c2ca400f88b2179c114844123a6003c1318c9f190d098e6b980b48453223c13982290a8e195433a8528845319542a3924f0bfa115c20685470cea22d4141846683cf0a1432a888e82a308a422280cb85221f4402781e704ba098c06580db0d360a2a0a7c14f02a2375a148c2290126079c4a48c9d199247fc0b7852a8517075400342298452252213ec887079508a614582290a3202943e882a704fa014c6db82c88517098c3448229014a1f444a7869b1db5098e0f3825d1afe252430085dd0c31007e00f83bb07923742114c2290d2e079c12e894901be19d42ee8ff9089508a60658d7c83d715042dd41798cee090a0bbc8e9097a29ca0b9c64f0ce1050e85b86a9091a10bc41a87ba82832d441988bd6818b1c9c42e80c50e0605546da40c590ba21046d0401584b20a2a000c003061e000432680150c5601e47288591087a0abc91591d6802b000c18780010c9a00543c881410c7a14fc06282dd02f2164431b868920e619fc524414180060c3c00a8001028228943c8864d0286014c192820d068607ac2c841439f0605cc318866902f10056001830f0002193400a8669028605e4318853f0a9205040bb805307421d5c5b1417780060c3c00080150cd2050c0bc863102821ef4409800303a20a946b486071b7a05dc28241798c9a21e417e4143944a00020a0c4cf002903163268f9f21ea0e6411282af1cb500ae0198460803f3d1c1e18dce802b000c18786ed0003000c000862f003e098c366400180060c3c00087910002033c001802b0282006c03f802d0452008c06281cd01b21a8a000c003061e005434b82cd0002466c0a186d70a2e46b415388130679050e26782cd00060c3c000919b002a0e7415282c0823b3d247a683bd1ba50006166801500060c3c00082a50006133c14881d102861f72000c2cd054a000c18780150002047414887dd03a20e541cb411d839605040e884ad001900061668003061e04741488d2908fa116c0e881790fba181c00086c6823b000c08e87dc859b000c1878697002a0cd41cd919b166e1b5c28b90ad04d22dc416b851707e606643e48051059a11d21f9d0e30f1612a21cdc26100060c3c0e883351ad2005414881439b7a050c00687c50ab621aa1cbcf1b09450e5600684b505790cd6001830f099e1a5c17286290cd50c9616e805303fe0c943348667066a34e2192c30304560e5c19a86651825064628b8d4681f30f74040819105ca032407c851317d9072e00e81ca82e711f4240862701f71a24335406f87ba03ec040401580060c3c00a85e500de33648cd80551a6e145c81f88571b7a3b6c87e406f80060c3c00a806f0cce133c23b83f307120e6c1ca8473138e18dc5988cf71db236f40a191e1198e046a037c003061e1a5c2f280150cd634bc3128203040e34dc03787ed02e62bcc20b832482e7081c1ca8d291afa110a037c5e51a6e1a5c697866b0c52189c463841b00de40fc28d8dbd02e6478427f406f84e234a42854015802a45242678502802b4854001830f0a0632747cf820b05ba179469b8ee70c62150c67b80150e7a133c03788130a1736f40a181770235141e0658c988a0b0604363450380060c3c34b8d2a823b1b1c00687c5101a0af41d5811d09763af2256c727095a21743fc81c1152513f64e681c1179513ee7b8842f1eed13de43e832d10d911e64e78ad907530ad46bb433983a2200423c8a908003000419c83b91c9d0b6e16d83a889cb19441cd84730712320226dc6550819117e53985031509099668182648727340c1c9845e872f33841cb848088c32f0c1d0847c85e30bc45e641e183c22bb222fc50f08bd1006282840088bf115c13244018a0e30ea1d7d15517bd0cee33b833a8753118441342898126023c1444283814e0f6a139c67506ce1ca20adc50917bd02d616a80b50a32012c00586750cb60cd430a860f038e0ea411940b58cb60b54025800b088a35a42d180b5111e056a119c30f03c5056e2a9845f101903ce75d8e5880970b542a9804b0b2e1694039869b04d2144c28b8519111e183453b8a6d06ee142a025c69b00060b5432d804b095608cc64f8517107634a4079847b1a42056c31682828467012c25b83370dbd012e34d800305aa012c0f88517107609a40fc863f0cba1e5c3b9913501e6268c0fc82dd0a2e327c2b1880f01fe0db431684571a8e2042079c69b0bce0e2c757404b8d360b5402580f303f208cc1348513111e18fc32e87970ee610041d785d7185a18ec26d84e504e5136e19b8b968803352c3e6423385aa012c07981f90c7e19743cb87730eb244d41198c5c80971464585884d0802012c2dc42338466311a086c51315ea043225bc7bf17450ebe31f87ca85ab0b5443042f187e21444775845d2042343c0dc85e10c1e20cc1784301888a35a2177c321156d0b5610d84450005))))) (q (q (q (ReplayFast.packedGroup 6 0x3dd40a58ee104263b8a132c14d1e66038c0e783dd1bbe053479981b305ae3b8208ac1b3022906a60a68f33036606a47bb8115a35e125c08a82650a4d0b7600181d0839b1a4c7bd4155917607320a6c14d1bbe3aa40aa80819eea0f54071808085af052475442cf99a63b82166cf7502ae3aa2119c78d0ec1054e6df8f6e81ef3c7c2b68ee081c7040c07b80fd1ece39846ef815301c61e3441041f387823dc2022c837008a099c1358f5b0dd23d82071c15302023ccc07b8e6101c6068475486b90dee06140e241e18b263c7a0a9c0fd0202054a0bccddf1ee2059e1e18f7882b7125c77041539e66377c0a6c1531d5100960a68337029a00941988b7c829b053458f832d029a0094599414d82b646140a682cd136e05e42808eeb03c208cc166814d07e2059c13386770bce140413481f302a2183c2e54233804a2ef41968bf283c300940b381e10c7e3ea416141e1804a0c920bcc02502db28ec1968a4a82b700941d7832d05e505360ad802582da053432d80250cee059c280869b164a14bc025802905ba1e5c3b9826908e248bc2aa416d859a05e4012414d804a05341678f26829b053401286770a020784592830d211a230440182cd004a059c133816f02da04fc23886790a5e461429a8cd70f8e1e4c3b882d10c96085431082330a12113c61b42339286197c62841e1859a009433b919a829b009433b82cd177e466c17e402582ce099c28081e1116208cc16b80250096053417d42d7861a352431782de8467179c61941e19866179c0f082fb0d360b346198003071a21a20f0c50103c2009434c830d1a920d5c1a041e188be059c280863f1f5214843b64167846622ec0b3823303c2012c1a541e183c201545ee41e184661a6c16b416782ce08cc34c82d682cf0784119850118d601e4109844508820c2c0b391d683c308cc0f08501186619dc6d48f271176012c0f2852e846708cc0adc15b065a0bf216ec7991e4d08ce16e8315060208cc05a8b2684670b741198325977e0cb45fa423385ba0c5418082cd015608cc33d8325075e18fc3cc87970ee61dfc1a38bf307e236dc394836d04222fc2192c2dd062a0c0416680ab0cf60cb417988651d56473c0fc820503fe342419d8bba86030154161cbef065a2ee2119c30100aa31e416683011e4e02ac012802304660b4c7558a910b3631f432a82c3040a07fc67f423386023c9c01280231522166c2d38c7d1ad20dfc119430180520c940ad805517de168c1804325864a0cd402a852e866b0c942d28470864b00a402a80b510cd0c5655c832d1585056e0ad8bd485fb16645cc42dd8a021a5c16b8da90cee0b74179cd9117450b762808da90cee0cb41d742d7859a25b46b381e0859b4914453832d10090b063288f7c806300c435742bd8b82110c64e40a38d121a1c0519237110908061008002855f05447254237964e02d4435422d89e632aa08dc6310c66046a113c3b71dfe34b472e8f511d82054c709422588e60e8a10cc1510bed059e010807f043201e40108033006a29540b34219804201fc01a82250d7e089c1168218844f008403f8035044e089435f862b0c4608dc1ef86c10d9a1f742c88579058e45d41278ad4846f089c010807f0d9208dc19b8a1e844b1a04341870f22e20892116c62b0c46083c2c84227804201fc2dc4219962e28c410a8b9083cb081c0af40018c9a4614000417180e637d2000c697000219b209acbd1065a2e5208bc9830c21043647a83148187239403840658bca0b0464e8b3106c210d486e82af012a030c08b817103ca224464e8b3100a6043432886270a82339c24d8449037e0f3c1e885e5026a0da412f861d0fda38346c480650d360b8427c8de105f208647228339022608dc16b4135826a11b20f2c5e50ec60b020b8cc9d1662014c04a83610a8210d40b84117812a10d42f282c10a822cc464e90dd06c2014c08b817185e60bb208bc0c3089217941608541037e3274598843521ba0abc313811704061f043138449079e014c21a90dd012a2244086871d02e213e434487ed06d24464128813703ca184c5e741e58d120d54406800d057a1b1c2588c1e82e305c40888369094e1fb434b8658822f245c0f2822d1122326c725868907ee0192061c5e505823274598805306c210d486e85410cea02543a8850708ae143c061847b1a9a139467384d48187089c2f282c10cea150464e8b31086a43743a88457055e1bec08b865100a602541b08ce70a1e030a113c5e50582327421a86750a822cc486e875108ae0abc37d81170f82112c08180fd0f560b3432c86fb1aaa34a43338da7044d0b5e1208de2859b17941608b310406179416086750a823274598843521ba1d4422b82af0df6045c327844b020603f43d5889102220b5c4168da705990b5e001830e859b238c19b88e0822f18dc0f4811711210b0676c88c721f50abe64e8b3100a610d404a83610a820abc8f084ef0582125417642c1886a327486e85e50a820b04694875085830abc21a8c9d21ba2cc402983610a8202541b491e10fda339c34d8860855f32743e18675055e183c69342af81b62cc42a085e50b92081c6be429194a20cb4521428b9dce150c2a08ed88453017c046842921d903e615280f8801f003c0398029111d003e11482730caa003a142c5171a5241444c0845b05ad003e007822904e6) (ReplayFast.packedGroup 6 0x3bec7b783ef08d236a44f240bb822a013473080d71eee105421a8f75012a0f640c48af51e66068c05d83fb0242377c0758044824316bc147804901e200dc133825903b222d47b08253159a0b1205dcea900120d641b08f6f1ee211a41dc8485017504560268e6101ae3ddc20a84351eea3aa400490df07f23dbc7b8835908d2045206bc41509e606e4116803320d101360268f3303363ddc0f0804d1e66066c7bb8ea9030a3dd413281bb00fa1b64137407d8dea0b32026cf751d5200240268ddf01ca3dc41e0878300fa3c7c0c1836f02ca09ac7b7407d87b2013406b81c51eed013616e8f711eea04840268ee10772048a026cf751d52002407181b300fa0074026813f1ede34743fb41219ee23dd47548009076e0a2c7b78f7908d2048c77082cf1eee12143a6873f0e86424c3a0812109863c7c0148cce859f1c4480a90191302252c0148073009632744a241239ee23aa423480430012122416790e9017e048a167c46907d50716279843b205d066e1ec80d71d523dd400480e7034606140e2828b0dea3dbc87581cc81af377c07280459ee614747ba8ea91bbe00f400480e3086a011422583b700e21acc35482cf118e3dc427d8f79090a035c1d9819b007e33342e1829a859f3dd47b781cd8e9a3dc2022cea9007a00240718d4108061054208840f082639847b783c700e205a435a817d030a060c8808f331e3e37841a78f67008a073212ac25500e10ae620d844a84bb2f1478f41e381c6106404a836103c63f9a125c3cf086a103c03387ab1e65020e071808282cb3aa40c181090d6601ec0a3c1a702c903567548f1f0306377c01e8059021202240048f6f1ee2426c1ad877b0f063de435986a900f61a7406a81d9034e3dec0b281630b7e183c26c824b241e1fb412e8f6082873aa40048ee1033e050c20187d282873b840a186d9023e3aa40838185001241bc7b78b391eea0f54098c0e30261050e08f8ea901c61b0c6cf8403080a3dbc1e881319506051a08fcea9020e06140218009023e3ec2033c43501c6019c1798dde80cf0bec7b88ea90012019c17e86b30d721aa437b813102fa061473087b90e3a13cc84d8f7702860b3a098c00902623dbc7bc86e31ef6184c0d082b8826310d4071813085fb03ac754803d1ee200240b3807085f73aa40048f1f021205fc0ce82fb1bbe00f407582fd0dea1bcc89190a700e20594135909a85fb0bec6ef80eb1d523c7c0ce817f0012071217dc43501c60bce1ea844a84df3aa40bf810900123dd41378b391bbe0b761458f6e85af367c73042cd81c610d475486eb0b620b347b38cbf0b690b360ce800904650b1600482a9057308cc7b3428b86c201341e883e484df3aa4075836f1ede14ac7b884d907821272132c19d1d52042477082651bbe03ac38d836f0dd63dbc0b2826b89b214aa132cee11d520424004906f1ede2ce436a90b7225a3dc2119c0ef107d08be3a69187167108267548009037606d40dc8ee11e663c7c0bf84e6839f0f147bc40418082121a0e1d06f1bbd06a60cf84e70912004c378418ba0de3dba0b4c78301ca329a0a6c6e31ee1016e21b80410046016c00480e301d6067c0e18d430d6601ec3a5828f01c20cac0dc8d6b1e3d04b621b907880271aa485b83ad002604b20a5cd431ef104a60b3803a822b0ee420540d78b5e008c7b880e301c2097c1478f7b007e10c46b2409ba482130a034c3c1091200ee12a8782801301a46ef82cd001239840348ddf01ca0164043814d1e66038c01d81cf1ffe066c0d98f771dc2026c1db83cf1ee213ec7b7848d06b60eb487590ed05460a547bd80cb8c263d9a04dc14d1e660b7401dc0691bbe3de401d83c31ee100ee04d817d00763dec7bc802300d20534799858f007e297441686931eee1c441628cb08077002473080691bbe00ec072814d1e66184c21c8f670f5608cc2018ca68137002473080691bbe00ec1db83cf088a026c3098f67105a0a54422826704d609bc7b080cb1eb5026e2228f6f1ee23de41db817d001239840348ddf007603947bd803f08621b8c39f87450e8e44043a786bd013a026c3b0840504ce20bc7b9815105160a6c3bb85fb0b5e3b62034ccc31d523dd48378f6f029a3ccc0a584691dc206cc80a82b9130201a434485190a26062c78f80d71ee6025421a8ca10b89035e7ba80091cc2101461587f509ba31247bb90290cdd01a6837814d1e663dd40a58ee1202a260415c8f6f001239840cb8111199e340c82d8483059221fc26c845d076e42bc7b8859304123dca004c14d1e6635041328189031e3aa4034840301521054211841f1ee63dbc1ae80091bbe432481383b71eea05a47b8814b08521f5c77087371dc61aa46a4822f0759002603484151ee6108c201814d1e6609940c48f1f1d5204240c7817d1a8205240ab8ee11eea1e1c0d48115069e3ddc7b3842b09ba0a54076800880d3053479982651d52063c0718d4105ae377c01e8f7100d2112c21a84390c2a3dcc7bd8f791ece15d43824069829a3ccc132818f1d520b5c6ef81491dc2055c7ba81151eee06cc04780d700d2073206bc14d1e66099475482d71bbe055c7ba8f71079e3dbc1ad8f79076e063c0a48ee1022a13ec0c48f1f035206cc01e80890212023c7b3882d01da035c0948ce3051e33d401f42d7829a3ccc13281891d52063c86480f107aa)) (q (ReplayFast.packedGroup 6 0x1c440c804d1bbd016620287d2808b3dd4022875f1d5200440208f6f08d2002402c81cf098101662428f70808b01047b780110d52073201fc045007e377c7b8804d80221214040403f80823dbc0088f71001202e400b8f730856214c14a8f670c2600fc7bc404581723aa40208f6f008e005c7b98009008a377c7b8909b04a901160228ee10022147400b8ea9009a04140848f1f036e1c9466991f7027d013614a8f67009a3d8414e86131ef5013614a8f6700823dbc00880171ee63aa400486131ef63dc4026822f1eea1f7c73084051ef2367c67486e2809b3aa40be818504f63982022c0411ede3aa40088fb1008a377c08f8e6121923aa408380171ee610ac00483b700f63dc2022d0310d7202e40208f6f0012052a020c04120de05e2020c041038600440d18ea9001200f407581d680833aa40be81850e3a3982008c0171ee600442148f70802301147ba801103e6377c0c580451eea073c008c0111ef606840228f751eee005c7b9808d1d52038c0208ddf007a03ac24380590d720a6c37b8209115501067548f7700223dec071805b0082013414d88ab03723c7c0bf81bb1dc201147ba800903523dc202dc0ef019501367bb80111ef610fc0d080171ee6023475480e322ca1d2c38f86f100b639840478049009a05f40bf80ad1e3e099c0dc80e105523d9c1a282be809b068400b8f73011a1d2c37880090099016e0d08ea900120614026c233019500460d080451eea005c7b9808d1d520a8c0088f6f009a398402180e700ce070c02cc05900b5019e0228f7500ce07cc6ef4067876e00440a9404d808a3dd402681f30135013615181a1008a3dd400b8f73011a3aa40268ddf00b200f4075805ba0f6121a026c0111ede3ddc0718437083e0f4422540118022010602f8f708023005c7b9808d008a3dd40d082a30082377c7548011012e39840738405247e469a008c0451eea004407380ef1cc23d9c7bc804d0e6e1aa40a6404d802e3dcc1ae8ea908d2011c1be83790ab2100c13f8f5a8023005c7b9808d03420a8c0208ddf06ba3aa42348047001243b48d38cef0db21cec87c86f106f2100c2028e6100921f6c078817d04ce08cc59c8f670022361c1bd8f60808301641e380eb20f60102022c0451ee2013403e8f6e809b01147b8908702ce377a022cf77008a3aa400480e3009a016c6ef803d01d601c435a9101086e112c201841f05ad016e026804501050136022804d009f039c075846b1cc1013621b80171ee63dc4214835f008a013402786f30dba3aa402f808d0012038c02d91a7051e019c7708107025601d404780e103723c7c197912080eb038c026843700123aa47b78047002e3dcc7b8842906be011402786b500e2377c02f808d00b6469c147806702863982033c1bb218d016e0ce819f01ed013e8f380171ee6038c21b844b080633041f3404d9ee2005c7b9804d1d5101161e78044809b120c24b881900ea3b82022c3b7002e3dcc7b8842900be0234754800901c63dbc21b83d51bbe3de40758d4300461acc0d0874b051e03840dc81bb1e3e3b840bf805a802f013c730804d1e663aa40c280451ede011c00b800900ce100c6618ddf213605a204dcddf012f0edc864404f882a013a03ad0331f61013e0268f3300ce005a026cea9008a3dbc02380170012038c6a0804d1cc210d420a87ab1ee20edc1ea805f1bbe3de402780db051e025c7bd858f007e1b8c21888b310a602dc03a4097882a10d404a860f0c16097c8e18ef707f501d66ef800921d61d1c87686bd01da01d47b3827f105d013e21a804d1cc210543d583b71ee201147b780951d520024071821f10e609447bb84fb1e3e3b842468109009e1eea026c0171986013404b8ddf01ca377c24180451ede005c75480091ee2426c06186b30d5242dc64480bf09f61a3c0ad404d808a005c661909b002e0114754804d1e3e060c6618ddf1ede011c00481690ef6100c13380d4809b01147b78ea900120134770810705323ddc7b884fb0f7612343728747191201f61dd8f7880f71eec246804f8dca1d1c644404d82223662022c24b002f013473080450092038c00b8415015d005e00b8f771eea3dc475480bb1e3e04240268e61001205f411781e31edd011600b8f77009a39847ba83d91a82377c02280ed01d63d9c799841504fe3dc41e0804f031e1852027c4851d52002438e83ef1ede11a404d874c802f0134730841508763aa405d8f1f021201347308f750012038c06b8f6f002e02cc05880f102fa00846ef8b3906de0fe436a80b709b21ce200bcea901ae3dbc023843b01763c7c0848089009a39847ba80e304ce01ec0108049009e0fe48bc8ddf1eb613642d78059078e1274799821f051e09647b081dd04a61c3400b835b1ee101ee06b8f6f08763aa405d8f1f021201347308f750012038c057817d16721b5403d807d1e66063c08a83fd09b2051a03ecea91eea02ec78f810900122ce436c807d0376099208ac5af02fa3c7c0718193043e096464a8f6081af01340f18e608177013473083d901c6350421a841501ae3ddc08a84ed017605f43ed80af1142377c022802101da03ac1fd8f671e66178c1a78de08177045427a804d1cc2035c7bb84151eea02ec42a81b10fb61c747998ddf074a3dba05dc11509da34a46a080e3009a398420a8f751d5233ec05d88a10e3a) (q (ReplayFast.packedGroup 6 0x19545dd407b800201b604f84451731018e55c82af19ae2eea01fc6310c4e0b4c4328545040a07fc5d78c87043a004401284b71756018c01f8b98800328ec0368bbf00f624345c7807d17761674320865d0f421ccc000800302be081c5be8ab9014a24443cd91a280fb01ec0368bbf121a0094008800110ca36341b68d0711121e5c5d587590706000c33b823f10c101b603d80010d2e01b45dd91610102020c160406d971e01f42b980971476244400085e5171e01b404683870106377204bc1f9240a000203ec5a1147501ee04b8bbf171e28ec2d4807d01362eec320865d0f3a1c1c000800303ca057c5be8ab903f20ad403d82468137026c04b8bbf171e28ec2d4807d000221940af81f90cc61e74383800303ca0b4c105820316fa2ae464382b51ab202f41234097800217948c286bb012d01f603e8bbf171e244425a8099175501f65c784bf122101865d5872907b23a6a000cb8f177228ec2d3891100da01848c2800100220dd425d807d1732187c3a483cc8003000404b4061971e28ec488800316fa2ee42d38bbf097e198c3cb806101420db41b980f3173102860018b7d177e2e3c51d85a7122212fc33187970ee618fc03688651af23b745de8ab90cea02845cc807d05a600e403f80ad055643045d785271756135428f8e18815b14cc2be91fb0abd02862eb8ecd113a2eec00789b080c3244425f87590c7e2ee4008802506ea0dc46dc8aa700c20e0c5cc8bbd17560bc455c409d861219441698dbf06822344609409792221a5c5dd809d17721b6c51d859b012e132c430409797562eec58f8b8f0756025a04ec69717762c7c2f282ad0db62e3c5d583ab147633542e7407d816a2efc2f3807d0d2e28ec58f8807061a2eec66a804080032b9c000409b8006218204cc4c71e75025e0938226811b2eec4888a3b175617945c783871e9d020e34b864f0cda0c242648b8f1476244403682a5163e02045dd8ba9134902062f286ba80fb202c5be407b80da244203acf511e960ef46eb406f861e07c2035c38b0a2a131441d83430f7a342c035406980d2016c4aa806f0052165c05a821b001e255a037c0690cea01d428a8b0b00dd01d625584c5129a449c3cb877300d2016c4aa893d0bae01c4491889d11b6003c41d88fb12ad01c645d804a80d301a44aa921d12ae06fc31286330a6613144a68643095601cc32e87950f661e743aa89590be60fd434a80710b06122c48282eb1bfd01c61fa8695041e47141c9830480df248c196891080d3256403984c5129a190c255865d0f2e1dcc89a81f9088a20ec1f74067871e1b2a02dc38f193901662ea861080a303440698608809f14342ed86a4809b301456c89cf17a2026415a8cc508f101267d08f851dfe3d4473f8e12808f194c47584c51191011603985b880870db43654041842a001201fc451094900f63d3857f08de1d12009c7cf1f5d0046009801080771e4c0024017854a01ba009c8bb1dae2f7a008c10f16a5002606781b9023600da002c0111e66005c7b98ea900123dc42148005002600fc0be803b20de3dbc6618f75130211a487489410e7e3de40b9909312962ce401488a880773dc46ef81671d5200f401f817d0026005c7b98f7106be0044799800900760ec473090930312097201fc005007e004479981b3155d00fe0088f3301c600140d981548027120c0088f33000a22946cc40059ee23b84002801309120202009c00500263aa47708107002e3dcc7b8835f0852017c0088f33011a00fc40c80410dba479c880878907d213642d780451eee137478f804702fa06247308043013a03a405086a11ece099c0ec824d226e3d82023c0111e6606c41db89c902e901167b880171ee63b8400980410dba479c3c484d92202429c00280111e66038c0da804711563d8402680450092217c78f404980223ccc754800906323584730804904263e02026c0111e6606d407188ab1ec23aa4083817d009a324c78f404d82fa00447998ea9012206246798e611ece010c074809c808f3dc400b8f7306be10a47708013007e0ed402086dd23ce0fa42f98f7a808b004479981b501c6074a020cee11d52002491c403f9d5200243a19031247100167708f71002e3dcc75480091bbe00f4002817900822062002cee11ee2120c2468f770022001479940139d523b8408380171ee63dc421480111e660024201803f1ede101473080131bbe426c03d8f77036a04b40238c8900831d0c3a390310d7a295c34740139d52041c00b8f7308520044799800900921f6c377902702fa3c7c7ba81a50772122459c80130da900fe77084031ee2038c01f8e610082377c1e88a831eee06b40088f330082377c3738f7509123aa400b8f7300121a3c372874710320efc7bc4041802e3dcc004804100d23dd2020c0171ee600241e78131025100fe7708403002e3dcc7b8842900223ccc75480091a821c7442b8189031e3c7c0d2803f1ece41bc6ef803d01da01047ba83cf0f5610e46d4858f1ef202942c340418782122403880130d6500fe38e80510502323a008c0110346005c7b98ea9001201047b78047007e011402683b707aa377c7b880eb00e2448c114404d80823dbc00881a3002e3dcc7548009009a0164730404d808a01047b8804d0fbe426a026c03f1d5201047b780470022068c00b8f730012013c11490eb2246) (ReplayFast.packedGroup 6 0x1c402385d904ce196c01080990052025c3cb87730166145c2a982d301fe473c05781f9054e0b242b180a906da2604035886e8167026404b87970ee600a402380210a2e176413385530cb60b4c07f91cf015e202204cc021008e099c32d830f1321008616a80970f2e1dcc2ec863f0052099c24988ad008e00840598967237a026476e40b3804225cc16a80970f2e1dcc0148047065a3b74921809986da204a023c047011b0c7c00040478cb601c4133808d05aa09cc02385fd1c960abc772858d2381023601480250bb21842023c04b008e18fc01285d90aa62252023c5d906462fc44c38d08804305f416a802103f607e4458816c804305f416a82670aa6011c45d8020808f0b5401483270bb20a5c01288b107de1e643cb87a10ee61ccc89a855d0a66011c04691bd05562fca023c0250052174c1558a8e80430c9c2ec82d500520a5c68487770f3200942ec87970f421dcc399855d0a66011c04691bd00422fc2046c0cb2345011e01285d3151a00867e984e2802b135c1a9400d802a002422a8099016600342878432801b00240238015061e0744046802101323d0405980c91e7a0c3c0e88dbd20de0032064ce57080a36f40ba887702820b544ed40b3861e47ca04cc009008e0054059808d03a20c3c22a852b08fe07d407e809881670c3c41e8812804300241878015008e00243ed81d10042023404cc29f1ad100860e887db1e3633b4064800d827a369c0064015808e000c00a80090a2e41540058b26802b145c82a84551f06011c6b6807d0132005401083610c1e07ba00ac4551f06011c00a83a08133145c82a807d001208da046c10d05aa1b12023cd6f0392131400484550e3a0ccc02382df215a3294327818d061d011e26281c9066635bc38e83910702322c004845503fe34a468a82e101321a2c187826d006e011c04680b3094e39ac09b801b04b20da2059cef309e1011e0238ef30cc1023618786890d1602341638e40806b00d42f1854f04b6006a004c4550cae0b4c00484c5016618ac0de40b3804e02cc16980e30012072432b845503d213143f988c302722c6c78c8053070240b4330813b0a59028e34d86d68013002401380e301460b4c059865708aa033403f87f2819b034c00184550cae02cc16980e3004e0024051807f0fe6074486085b703d2154429981f9054a1e1468e88130956161c073801f1ea6305c6108eef07c101fe2c382a50b710026013820505a6195c03f800901c901fe066807f0bde14541698d5301d31854144407f88aa0b4c0668d5d01c60e8403f847e81cf043436286e102e101fe05980cd05a6145c28084551aba038c1d08009218214cc01381f9000601fc0e8860701ce354c048802301d206043f4832d0fcd03a660b8c210fd60b9a073c65701cb04e41824009819a0b4c86080090a2a143c17082f5227a40e4541400988aa11fc0668657004e11540f480e31f920b4c8608d5d0742009c22a8fc904460b4c17082f5227a00243ff40cd804e02cc22a868501ca033423f40e588aa1a14786847e819b19dc3158657019a0acc1a0826305ea08f2071c2d31a45028e82a84c70cae03ea00dc5c9108e173200ac01b0bc619d465b80a707b63f4c0518015062d02ce2f186750cae1154169803924360f8c2a7854d0166038c09c82db0b260c1433a90070fe2172a059ce070cea115490d85410a9e0b4c01c865710a2327c16984550072178c32b80b31c0e214404981c70c26242a059c67508aa486c2a682d30072195c07182db016613a4178869081c72144275911c81c324940a780e080a3008c26b887f00a103866e081591dbd035e5d6832d17cd00f6150803c81ab23e42bb8ac281a7327c0c840cb8646176438987e5242d00ae69486ff005605d2028cfbb09060ba40488093011e02547968f951cea032c78182f51f12478c0ef81a71d9204240c1817b02c616bc07a86eb226201442b9889a81973b2417480911e5a023c73a80930306478c44540c38122024c0478eb10d6102fe0328d1080eb12e4752401f803e01d205ec363044900562f18014813f115c04f40bb8a9635ca05cc1ed004902de32a85688167217c43140af8cee2092056c20b099902861ff887e813f00cc165409b80a623c204bc0290f31023613c83130c31020e57d8b6a81030cb40004043808601ea03ec05b014901ee0d5849f035d01862ee854104320d4415e40559dda37e40a48eb2807f3b247d28f891c3639d47ab81850b65000601f8b7d00c22efc00080711771000601f8b7d117601845df815f0406000403d8bbb0e2e2eac7338b99163e082c02a8ab90c722194488857b1fd2049c3ca91670eba1c245d7804f136212643b4816f09a233243658f02809f0c9c027407b80c22efc51d8b1f02be015400088490b3e1e743aa8245177a01b6222806380ca47fa030c03f16fa28ec403830d1776384458f8793008100fe4058a3b067e00048c28bbf00521e643cb87a10e261ccc01f8bb902be07940fc8ab9025e0ad48d180610c2209dc0128187093226c2030c0010baa176c5de81eb173100fe82e82d312520b4c1728a3b230a2efc01487990f2e1dcc89a8bbd12221e8439987670eb218fc000803f0f36468c55c8061177614d4036406190ca19542b885470a8a2ebc9218060807f00a489a8bbd0cea0b4c51d8063007e01ec29985350c6e)))) (q (q (ReplayFast.packedGroup 6 0x10618f8327135d00fe34d8086806716bc039831f00b100be29182bb0bb22b7a015c0030055004e0098d68805b1ff40a48b2900a900ae0098860803f007c1868420803f4614430401785a601bc03a400f801e42fa00ac00f20fd004e0098027002e00548c282a51262000c0e884fd0056007c6eb8f5702ae3a8a015c08909a9005e00a9185004e004c016802f005200ac00b402f8026461460e402d802a461401381f9002624c452c80031e2a00bc5e889cf009a070479a802c805f004c00a9185004e00a40018f150fc20a9449881d109fa2ff46eb8e5f022e036475181571e2e3d5c90f80910222135c138834c805b2f444e78c0515b215ac1d4402b8006074415289311396135c43f8964802b461401382a5002a46140148013000604d200fc0291839005e60b802115a1005600989310b7229640018017002a1094829887e802f135426b865708aa0024092863d2351005670d8fbb074e085c4b282f51972438c53e804a802741741848013002a18b4342801708fe135a00bc01320ba0c2400a86850142098436840158026005400b82a50ef9005e00a8013002e03e43be4017a0ba0c24015887f002a004c00181d1005a043400f83ef0bde005c3be402d8026098408e402b802a004c3ba4015a0ba0c2400982d309aa135c00490c1002a0b9200fc10d02be00aa00ac4d509ae0a9475d845508fe1a2c001812503a2141c587801f005625e42a085808027005401686550026417417a90f480270b4c170802d002a0bd42c7916b06ca18ac01780030c1e004c8e7402f8caa36fc1698309013a405c1a08473192218da016cdbf002a0b4c0019185005a029401782e1040615940019185014a074453f8dbf05a60be417a8033021a00a42dc87151636033c75887d90266023c01f403385f2080c2b280530006461405281d11b7e0b4c3578715163616ac06784f70fb204cc7ab402f83a20b4c171815f05ea04341188290805b46146df801505a6161c2dc905d05f21ebc0168faf05c900b600a905d05f236fc8c285870b720b4c016800908aa46a4172402d8006340c01685171dc500b668185871b7e000c26a8d2900921c742128ef312ca235a009c053002500ae08680d500421b1200ac02720ba0c2401686270c46195c32a82f7005e13542c38dbf0006005402080030e22040421281d103aa085c7e78855238900566df80530006223430a81030c2e0ae4181841b0026037421b8d25002a027c01580c5084a235a017d05d061200b432a82f70cae36fc01780a509aa184c019402fa0ba00b432a82f70cae36fc01740338006074406280410052256a017c3090006029426a842503a21c9c4ad8d7b12ad00b60018dbf20ba00bc184802d0066080c2b2805305a60c147f091eb01a2036c06f88cb1e1a18dc0a285ad195e046426991510a6247d420d841f0052065c4ad842d018900ce101856500a60b4c1c483051fc2034406f8c8705d900b682e8309005e014c169807f0f5e0e8420782d3005e4174184807f1ae2014c3d783a10b0e36fc01683430fa22d8c05e8455083e107464b860f0a2a18542128fa5042e3e5407a8e1b1f1220ac73a402d85a601fc6b880530f5e0e8428a802d001207fc26a8d4e805f014c169802f0066072c0458c12806700bc82e805306120b4c0168047001207fc03a803306c21354230404780a602ec1064033a0ba00bc01682d303fe00cc78d8079163500ce16980750612002426a8bc2805b014c016809510b6083403c85150bde03a2017d05d06120b4c00185650406159c103858b005e114c2fc888300f20adc4bc89c7016e13dc25980c2805f1594103805320ba0c240018033005e008c1cf804700a2135406140338aca162c10182d300662c6c045c09b00f100ce019808b00f210f47df408ba07e159c88f40898012135a043c0371a4d01d601c8c8680df07fc110825b03ed01ae18688070075012e025823504823e22025c2391f4901260809022808f16ec43f404181c2044c024893107823514493400f80020cb4007403586da034a007c8751176206c00780350f322124039888f116500d643a80350002003c45d804b066e213a01bc54100b616ec28d40358f2e22ec00781e50e461c4c000800f0006057c0fc8035066e20a201ac089010e022c18f831b04ea0b442ed84451085003e007808110e9003e45e830d100e38443c9881b11660104425400d8aa6011c32d804b04e600dc03582d5016a003464f8035018e02a42eb836d042200040078bf106522d9a007c06b001e0b5201bc0a90bae008416a806b008e2b441b98211001e2c1a01ac45b08ae116401a8283006d01ae0358099016a00440239059004a175c6b485a300e901ae023804b0cb6472c01280b517aa17440088bf91795011e037806b008e02d402580af17a901ae025806b008e2f92037c06f05a9011e16a804700df012c32d806e808f01ac05a80470b4a02cc1588a65224e1e5c3ac80b50b4a009431c80c9063a1cc42ab8de514c5032605a85a5146502ce2d280b3015f02bc00840b394e2175c0128377146e0c743ad83290bd502be321810b095e1e7a023c025008e101c04c406b84e615c405980af015200942eb91a100d502ce6b782d4815f0b546b780110152175c0258377042209cc2b88bf08153012c05a8bd5013302d438c406b8c22011e18e80008043) (q (ReplayFast.packedGroup 5 0x82c0af40098042008c00880090c6218d422c845700620fbc00685e303fe009c00d400d80e2003401480970f2e1dcc011803107de07e489a91670022002422b8003001e18e44808b72806300d40fc8030806b003c0068097002200843cb87730052175c01a856280633a5c004c00d20ba0084008800f0bae00a404b87970ee600ac018803700460fbc0fc856306da07442ae85390a7614cc6a583b705a61e543ae87b300120ba4407881308fa0b643428003095618dc32a82f707ae319c3678f37220a00f424740318a2e203c41d4027812601d2007c0810022008c010802717aa003c051402785aa008c01080810ac22f52008c00d006e009c0fc80110052025c3cb87730062008c0408bd4806f1584010c07100420c52018c5d7094100560318b30801f003c34182c7051a0f740078683058e0a1c8ca828d014e297c133833f0d921adc35f805d052644a40ed80370062442c88480150f461aaa01bc6770cea0cfc37780790bea0ff488781a7084e0052007c00f0d0a07f41ee8198801f0d0419f8079001e1a141a4916e801f1b3402f86770cea099c3648295221e00dc1fe918d084e057400740378d0a19dc33a80ab215639b416440339302257c8288285045601dc188402f893200aa001c01f0002000c1968be8800731cc038800280271a6c03040038006004c01780330b8200cc0178013006e2fec4da85410bbe086400d4033805e000463980730f321e5c01b86390026029434d889f00662c0c6388c41063e207a019c037002631cc34d815f02a2179457e824f0066356c67e403783ca31ca017cbb11176012a009c013003e31ca009c013004711140154013880200bc1f781f9009218e402084090e5e184416a85dd111e004c5438971141e299c2a080428027008c33a82d50b3e16a463a8013007e011a017c02b009200bc41c804d006e011e023800a806f0fbc224869b143a011401b8b08808b349c1348044809b22ec024802f1072011c584404b866e2d82024c1e500920b546364049810215845f4404782be07e42a085df03ca18e477380ad00b616ec1b6844303ce09240238971141e01ec53340478c72011c2cf8b0113e22fac1d48c3e808f100431c80410f3218448b388151112011c0608049009626242ed89d080972bf431c804f06622f4a024c99f154a06ac5a6404793ce2bdc0d58c34808308ec023832114722dec0208bb7230a01ac40387b116390106023832100822ec411d804916f5011e11d8041137627bc02389f3009322ec16a404792e246140358807133e08544f84041847601040f28207008e0c844dd891b13e5011e5bd891b176d010602082ef1311) (ReplayFast.packedGroup 4 0x1a00cc015060e417400a4017802a00240f285610585005600d815f03ca001c036802a801b0cdc00040038006223c003400385a6000a005c00902c20082001c00309b6001a001c0070bc600342a386550cea18dc22680970016005401280030a8e195433a863708ca1ab403780390675000e3ca87b30f2e1d9c00480030eca13841ec910319b5005635685470caa19d400b8636801b15c4003400b800e17f40158e67017d001e005801503ca0054003802f002a001c0158445003210040064019871e204a003c0230016009400380150402003631f8001161201cc5f18914801722ec003c00b002a079400385010046003420481e5025d00364a3832d04ad001e0158445000e00540af8203001a07940158019092607940058b090811006605c8018800f00540af81e50046001c07881fd0331001e00384490055001e0ca8023002a07940af800d005602c4056804500ae001c0b581d480431e043084015802a006e0048bdc802b002445d82c28023002c2a0802b0b760052007c02b001200445258a8b103a057c0f2820b04062844191801b151e17540078501003300941c7801880370024545854100b616ec0128a690bb6003a008c69b00560024545815f040211242228a11143a29a402285db0a020234007c63f115a41b40338176801b))) (q (ReplayFast.packedGroup 3 0x4400a800b0006001c33a800f001200345908b6d063e167c1968b350a42090c280846316a1004e008801500121622008c00b000e196c0098011002b002c003865b002a15042e0821900ca2f8200ac0010012002c00380150a32148417f4015801222ec2488015012e1e5c31c802504fa1cc200ac0150016007428b802b10761114339833c802b002c28b80070a42008c003800b0cb601f42ee8517005219d40078009005620ec6b78c9f0066342c153815106860cf43969169102601a42b784df07a613cc01688b901ad002e00a800b0ac2002c0f280090585002e01180150052006400d827d0015006e01183ef00c6) (q (ReplayFast.packedGroup 1 0x2b14004869b1232000c002400785be0214001803a800300241838001066e001a004c001065a0022001c003010500260018bf4800f2dac001c0170026) (ReplayFast.packedGroup 0 0x3e000400488bb000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35118 : (runProg 6 (evenMask 217) (s35118,get4 s35118 0) p35118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h48 h63 h64 h74 h76 h84 h90 h93 h94 h99 h104 h112 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35118 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4124 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,(R Z5058 u84 84),Z897,Z897⟩,⟨Z1923,Z5658,Z1923,Z1923⟩,⟨(R u120 Z2855 120),(R Z6844 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4480,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1118,(R Z5161 u84 84),Z1118,Z1118⟩,⟨(R (R Z2188 u74 74) u122 122),Z5855,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u126 Z3195 126),(R Z7049 u74 74),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4800 u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1391,Z5287,Z1391,Z1391⟩,⟨Z2348,Z6240,Z2348,Z2348⟩,⟨Z3503,Z7287,Z3503,Z3503⟩⟩,⟨⟨Z654,Z4924,Z654,Z654⟩,⟨Z1740,(R Z5516 u93 93),Z1740,Z1740⟩,⟨Z2633,(R Z6652 u99 99),Z2633,Z2633⟩,⟨Z3805,(R Z7610 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4170 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,(R Z5091 u84 84),Z958,Z958⟩,⟨(R u104 Z1965 104),Z5694,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6883 u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z272,Z4598,Z272,Z272⟩,⟨(R u7 Z1148 7),Z5211,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2237 u99 99),Z5984,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3319,(R Z7078 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z462,(R Z4830 u76 76),Z462,Z462⟩,⟨(R u62 Z1510 62),(R Z5425 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 Z2415 63),(R Z6324 u99 99),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3572,(R Z7325 u99 99),Z3572,Z3572⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R (R Z4959 u48 48) u112 112),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1761,(R Z5543 u93 93),Z1761,Z1761⟩,⟨Z2676,(R Z6733 u74 74),Z2676,Z2676⟩,⟨Z3864,(R (R Z7716 u99 99) u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4324,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,(R (R Z5111 u84 84) u93 93),Z989,Z989⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5728,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u57 Z3020 57),Z6901,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4674,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1207 u56 56),Z5235,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2264 u48 48),Z6052,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3373,(R (R (R Z7156 u74 74) u99 99) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z543 u76 76),(R Z4859 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u31 Z1608 31),Z5445,(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R u121 Z2538 121),(R Z6412 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3645,(R Z7447 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z770,Z4986,Z770,Z770⟩,⟨Z1827,(R Z5572 u93 93),Z1827,Z1827⟩,⟨Z2758,(R Z6762 u116 116),Z2758,Z2758⟩,⟨(R (R Z3978 u76 76) u84 84),(R (R Z7801 u99 99) u116 116),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4392 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1073 u93 93),(R Z5136 u84 84),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u121 Z2125 121),Z5774,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6961 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4753 u76 76) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R Z5261 u48 48) u112 112),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2316 u61 61),(R Z6148 u74 74),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3427,(R Z7217 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z615,(R Z4904 u84 84),Z615,Z615⟩,⟨(R u65 Z1692 65),Z5482,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,(R Z6508 u99 99),Z2585,Z2585⟩,⟨Z3727,(R Z7568 u28 28),Z3727,Z3727⟩⟩,⟨⟨(R u1 Z828 1),Z5015,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1879,Z5613,Z1879,Z1879⟩,⟨(R u126 Z2806 126),(R Z6811 u99 99),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4036 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4134 u84 84) u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z909,(R Z5062 u84 84),Z909,Z909⟩,⟨(R Z1948 u40 40),Z5667,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2877 u127 127),Z6859,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4526 u48 48) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5167 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2198,Z5898,Z2198,Z2198⟩,⟨(R u126 Z3202 126),(R Z7056 u74 74),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4813 u76 76) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1424 90),(R (R Z5294 u48 48) u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2365 62),(R Z6256 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3517,Z7294,Z3517,Z3517⟩⟩,⟨⟨Z680,Z4929,Z680,Z680⟩,⟨Z1746,(R Z5522 u93 93),Z1746,Z1746⟩,⟨Z2657,(R Z6704 u116 116),Z2657,Z2657⟩,⟨Z3824,(R Z7628 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4195,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R Z5096 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1990 7),Z5708,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),(R Z6887 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z291,(R (R Z4624 u48 48) u112 112),Z291,Z291⟩,⟨(R u71 Z1165 71),Z5216,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2241 u99 99),(R Z6004 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3324,(R (R Z7097 u28 28) u74 74),Z3324,Z3324⟩⟩,⟨⟨Z509,(R Z4834 u76 76),Z509,Z509⟩,⟨(R u31 Z1554 31),Z5431,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R Z2449 u112 112),Z6348,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3610,(R (R Z7381 u99 99) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z720 7),(R Z4967 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1770,(R Z5551 u93 93),Z1770,Z1770⟩,⟨Z2686,(R Z6740 u74 74),Z2686,Z2686⟩,⟨Z3874,(R (R Z7741 u28 28) u99 99),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4342 u48 48) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z5119 u84 84),Z1023,Z1023⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R Z5736 u48 48) u112 112),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6920,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4702,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1224 120),Z5243,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2276,(R Z6076 u99 99),Z2276,Z2276⟩,⟨Z3382,(R (R Z7168 u74 74) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z548,(R Z4864 u76 76),Z548,Z548⟩,⟨Z1649,Z5454,Z1649,Z1649⟩,⟨(R u121 Z2547 121),Z6440,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3653,Z7464,Z3653,Z3653⟩⟩,⟨⟨Z787,Z4992,Z787,Z787⟩,⟨Z1834,Z5589,Z1834,Z1834⟩,⟨Z2767,Z6779,Z2767,Z2767⟩,⟨(R Z3992 u76 76),(R Z7813 u116 116),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨Z158,(R Z4402 u93 93),Z158,Z158⟩,⟨Z1077,(R (R (R Z5141 u48 48) u84 84) u112 112),Z1077,Z1077⟩,⟨Z2151,(R (R Z5800 u48 48) u112 112),Z2151,Z2151⟩,⟨Z3116,(R (R Z6999 u28 28) u116 116),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,Z5268,Z1341,Z1341⟩,⟨Z2325,Z6176,Z2325,Z2325⟩,⟨Z3443,(R Z7225 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z625,(R Z4909 u84 84),Z625,Z625⟩,⟨(R u65 Z1704 65),(R (R Z5490 u48 48) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6528 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3737,(R Z7581 u99 99),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5022 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,(R (R Z5625 u48 48) u112 112),Z1894,Z1894⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6818,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4148 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z918,(R (R (R Z5066 u48 48) u84 84) u112 112),Z918,Z918⟩,⟨(R u104 Z1952 104),(R (R Z5680 u48 48) u112 112),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u120 Z2913 120),(R Z6866 u99 99),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4562 u48 48) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5176 u48 48) u84 84) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2212,Z5950,Z2212,Z2212⟩,⟨(R u63 (R u31 Z3230 31) 63),(R Z7064 u74 74),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4819 u48 48) u76 76) u93 93) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u31 Z1448 31),Z5303,(R u31 Z1448 31),(R u31 Z1448 31)⟩,⟨(R u126 Z2382 126),Z6284,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3524,(R Z7300 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4933,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1753,(R Z5527 u93 93),Z1753,Z1753⟩,⟨(R (R Z2663 u99 99) u116 116),Z6714,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3837,(R (R Z7671 u99 99) u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4206,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,(R (R Z5103 u84 84) u93 93),Z973,Z973⟩,⟨(R u7 Z1996 7),Z5712,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),(R (R Z6891 u28 28) u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z296,(R (R Z4654 u48 48) u112 112),Z296,Z296⟩,⟨Z1182,(R Z5223 u93 93),Z1182,Z1182⟩,⟨Z2246,(R Z6024 u116 116),Z2246,Z2246⟩,⟨Z3337,(R Z7124 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z518,(R (R (R Z4842 u48 48) u76 76) u112 112),Z518,Z518⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5435,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R Z2453 u127 127),(R Z6364 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3616,(R Z7409 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4972 u48 48) u93 93) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1789,(R Z5560 u93 93),Z1789,Z1789⟩,⟨Z2722,(R Z6745 u74 74),Z2722,Z2722⟩,⟨Z3878,(R (R (R Z7752 u28 28) u99 99) u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4348,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,(R Z5125 u84 84),Z1044,Z1044⟩,⟨(R u57 Z2089 57),(R (R Z5754 u48 48) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),Z6928,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4738 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R (R Z5251 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6100,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3388,Z7174,Z3388,Z3388⟩⟩,⟨⟨Z555,(R Z4872 u76 76),Z555,Z555⟩,⟨(R (R Z1654 u94 94) u95 95),Z5458,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2556,(R Z6456 u28 28),Z2556,Z2556⟩,⟨Z3670,(R (R Z7472 u99 99) u116 116),Z3670,Z3670⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z5004,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R u104 Z1857 104),Z5596,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u62 Z2777 62),(R Z6786 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨(R Z4010 u76 76),(R (R Z7828 u99 99) u116 116),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨Z163,Z4440,Z163,Z163⟩,⟨Z1089,(R Z5148 u84 84),Z1089,Z1089⟩,⟨Z2163,(R (R Z5819 u48 48) u112 112),Z2163,Z2163⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7021 u99 99),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4771 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,Z5272,Z1369,Z1369⟩,⟨Z2334,Z6192,Z2334,Z2334⟩,⟨Z3469,(R Z7253 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z638,(R Z4913 u84 84),Z638,Z638⟩,⟨Z1723,Z5499,Z1723,Z1723⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6604 u99 99),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3775,(R (R Z7590 u28 28) u99 99),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z853 65),Z5031,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1905,(R (R Z5633 u48 48) u112 112),Z1905,Z1905⟩,⟨Z2825,(R Z6827 u116 116),Z2825,Z2825⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4162 u48 48) u84 84) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,(R Z5071 u84 84),Z940,Z940⟩,⟨Z1957,(R (R Z5688 u48 48) u112 112),Z1957,Z1957⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6878,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨Z267,Z4572,Z267,Z267⟩,⟨(R u7 Z1141 7),(R Z5185 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2225,Z5968,Z2225,Z2225⟩,⟨(R u126 Z3303 126),(R Z7071 u74 74),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4826 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u31 Z1461 31),(R Z5420 u93 93),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u126 Z2394 126),Z6300,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3546,Z7307,Z3546,Z3546⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4955,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1757,(R (R (R Z5535 u48 48) u93 93) u112 112),Z1757,Z1757⟩,⟨Z2669,(R Z6724 u99 99),Z2669,Z2669⟩,⟨Z3860,(R Z7685 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z35,Z4240,Z35,Z35⟩,⟨Z980,(R (R Z5107 u84 84) u93 93),Z980,Z980⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5719,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6897 u74 74),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4660 u48 48) u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1199,(R (R (R Z5228 u48 48) u93 93) u112 112),Z1199,Z1199⟩,⟨Z2256,Z6040,Z2256,Z2256⟩,⟨Z3355,(R Z7148 u74 74),Z3355,Z3355⟩⟩,⟨⟨Z535,(R Z4850 u76 76),Z535,Z535⟩,⟨(R u63 (R u31 Z1568 31) 63),Z5439,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R u57 Z2515 57),(R Z6396 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3633,(R Z7421 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z746 71),Z4979,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1820,(R (R (R Z5566 u48 48) u93 93) u112 112),Z1820,Z1820⟩,⟨Z2738,Z6756,Z2738,Z2738⟩,⟨(R Z3895 u76 76),(R Z7763 u28 28),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4372 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1053,(R (R (R Z5131 u48 48) u84 84) u112 112),Z1053,Z1053⟩,⟨(R u121 Z2117 121),(R (R Z5768 u48 48) u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3069 u127 127),Z6938,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4743 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),Z5256,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R Z6120 u74 74),Z2295,Z2295⟩,⟨Z3415,(R Z7195 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z564,(R (R (R Z4885 u48 48) u76 76) u112 112),Z564,Z564⟩,⟨Z1659,Z5473,Z1659,Z1659⟩,⟨Z2576,Z6484,Z2576,Z2576⟩,⟨Z3708,(R Z7486 u116 116),Z3708,Z3708⟩⟩,⟨⟨Z811,Z5008,Z811,Z811⟩,⟨Z1871,Z5603,Z1871,Z1871⟩,⟨(R u62 Z2790 62),(R Z6796 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R (R (R Z4024 u48 48) u76 76) u112 112),(R Z7840 u116 116),(R (R (R Z4024 u48 48) u76 76) u112 112),(R (R (R Z4024 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4452,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1103,(R Z5155 u84 84),Z1103,Z1103⟩,⟨(R Z2183 u122 122),(R (R Z5841 u48 48) u112 112),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 Z3189 62),(R Z7038 u74 74),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4777 u48 48) u76 76) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1377,Z5279,Z1377,Z1377⟩,⟨Z2344,Z6224,Z2344,Z2344⟩,⟨Z3488,Z7268,Z3488,Z3488⟩⟩,⟨⟨(R Z650 u93 93),(R Z4917 u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1734,(R Z5512 u93 93),Z1734,Z1734⟩,⟨Z2623,Z6628,Z2623,Z2623⟩,⟨Z3789,(R (R Z7595 u28 28) u116 116),Z3789,Z3789⟩⟩,⟨⟨Z864,(R (R Z5038 u48 48) u112 112),Z864,Z864⟩,⟨Z1919,Z5643,Z1919,Z1919⟩,⟨(R u63 Z2842 63),(R Z6837 u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4130 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z899 90),(R (R Z5059 u84 84) u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1924,Z5659,Z1924,Z1924⟩,⟨(R u120 Z2857 120),(R Z6845 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4486 u48 48) u112 112),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1121,(R Z5163 u84 84),Z1121,Z1121⟩,⟨Z2189,Z5874,Z2189,Z2189⟩,⟨(R u126 Z3197 126),(R (R Z7051 u74 74) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4801 u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1392 u95 95),Z5288,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u62 Z2354 62),Z6244,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3505,(R Z7288 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z657,Z4925,Z657,Z657⟩,⟨Z1741,(R Z5517 u93 93),Z1741,Z1741⟩,⟨Z2634,Z6664,Z2634,Z2634⟩,⟨Z3806,(R Z7615 u99 99),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4172 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R Z5092 u84 84),Z961,Z961⟩,⟨(R u104 Z1966 104),Z5696,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2954 121),(R Z6884 u74 74),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z287,Z4602,Z287,Z287⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5212,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2238,Z5988,Z2238,Z2238⟩,⟨Z3320,(R (R Z7080 u74 74) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R Z464 u26 26),(R (R (R Z4831 u48 48) u76 76) u112 112),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u62 Z1515 62),(R Z5426 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2438,Z6328,Z2438,Z2438⟩,⟨Z3591,Z7326,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z714 7),Z4960,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1762,(R (R (R Z5544 u48 48) u93 93) u112 112),Z1762,Z1762⟩,⟨Z2680,(R Z6735 u74 74),Z2680,Z2680⟩,⟨Z3866,Z7727,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4327,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z992 u28 28),(R (R Z5113 u84 84) u93 93),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z5732 u48 48) u112 112),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u57 Z3021 57),(R Z6910 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4676,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1212 120),(R (R Z5240 u48 48) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2266,Z6056,Z2266,Z2266⟩,⟨Z3375,(R Z7159 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4861 u48 48) u76 76) u112 112),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u31 Z1609 31),(R (R Z5447 u48 48) u112 112),(R u31 Z1609 31),(R u31 Z1609 31)⟩,⟨(R u121 Z2541 121),Z6420,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,(R Z7449 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z779,Z4987,Z779,Z779⟩,⟨Z1828,(R Z5577 u93 93),Z1828,Z1828⟩,⟨Z2761,Z6764,Z2761,Z2761⟩,⟨(R (R Z3980 u76 76) u84 84),(R Z7802 u99 99),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4394 u48 48) u93 93) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1074 u93 93),(R Z5138 u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2126 121),Z5781,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6964 u99 99),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z334,(R (R (R Z4754 u76 76) u84 84) u93 93),Z334,Z334⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),Z5262,(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨(R Z2318 u61 61),(R Z6160 u74 74),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3428,(R Z7220 u99 99),Z3428,Z3428⟩⟩,⟨⟨Z620,(R Z4906 u84 84),Z620,Z620⟩,⟨(R u65 Z1694 65),Z5483,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2586,Z6512,Z2586,Z2586⟩,⟨Z3729,Z7572,Z3729,Z3729⟩⟩,⟨⟨(R u1 Z830 1),Z5016,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1885,Z5617,Z1885,Z1885⟩,⟨(R u126 Z2807 126),Z6814,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4136 u84 84) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z910 90),(R Z5063 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1949,Z5668,Z1949,Z1949⟩,⟨(R u120 (R u104 Z2907 104) 120),(R Z6861 u116 116),(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4528 u48 48) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u94 94),(R (R (R Z5172 u48 48) u84 84) u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2200,Z5906,Z2200,Z2200⟩,⟨(R u126 Z3207 126),(R (R Z7058 u28 28) u74 74),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4814 u76 76) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1427,(R (R Z5296 u48 48) u112 112),Z1427,Z1427⟩,⟨(R u62 Z2367 62),Z6264,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3519,Z7295,Z3519,Z3519⟩⟩,⟨⟨Z682,(R (R Z4930 u48 48) u112 112),Z682,Z682⟩,⟨Z1749,(R Z5523 u93 93),Z1749,Z1749⟩,⟨(R (R Z2660 u99 99) u116 116),Z6708,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3830,(R Z7648 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4197 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z968 u84 84),(R Z5097 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1992 7),Z5709,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2958 121),(R Z6888 u74 74),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z293,Z4628,Z293,Z293⟩,⟨(R u71 Z1167 71),Z5217,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,Z6008,Z2242,Z2242⟩,⟨Z3325,(R Z7103 u74 74),Z3325,Z3325⟩⟩,⟨⟨Z514,(R Z4836 u76 76),Z514,Z514⟩,⟨(R u31 Z1555 31),Z5432,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6352,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3611,Z7392,Z3611,Z3611⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z4968 u93 93),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1773,(R (R (R Z5552 u48 48) u93 93) u112 112),Z1773,Z1773⟩,⟨(R Z2689 u56 56),(R (R Z6741 u74 74) u99 99),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3875,(R (R Z7746 u28 28) u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4343 u48 48) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1028,(R (R (R Z5120 u48 48) u84 84) u112 112),Z1028,Z1028⟩,⟨(R (R u104 Z2078 104) u112 112),Z5738,(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R u57 Z3033 57),(R Z6922 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4704,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1228 120),Z5247,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2282,Z6080,Z2282,Z2282⟩,⟨Z3384,(R (R Z7170 u74 74) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z550,(R Z4866 u76 76),Z550,Z550⟩,⟨Z1650,Z5455,Z1650,Z1650⟩,⟨(R u121 Z2548 121),(R Z6444 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,(R Z7466 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z798,Z4993,Z798,Z798⟩,⟨Z1838,(R (R Z5591 u48 48) u112 112),Z1838,Z1838⟩,⟨Z2769,Z6780,Z2769,Z2769⟩,⟨(R (R Z3996 u76 76) u93 93),(R Z7817 u116 116),(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨Z160,(R Z4408 u93 93),Z160,Z160⟩,⟨Z1079,(R Z5142 u84 84),Z1079,Z1079⟩,⟨Z2157,Z5809,Z2157,Z2157⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7009 u99 99),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4762 u76 76) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u31 Z1352 31),Z5269,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2328,Z6180,Z2328,Z2328⟩,⟨Z3445,Z7232,Z3445,Z3445⟩⟩,⟨⟨Z626,(R Z4910 u84 84),Z626,Z626⟩,⟨(R Z1706 u99 99),(R (R Z5492 u48 48) u112 112),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6532,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3739,Z7584,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z847 65),Z5023,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,Z5627,Z1897,Z1897⟩,⟨(R u126 Z2815 126),(R Z6819 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4152 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z919,(R Z5067 u84 84),Z919,Z919⟩,⟨(R u104 Z1953 104),Z5682,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R (R Z6867 u99 99) u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4564 u48 48) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5178 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2219,Z5956,Z2219,Z2219⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7067 u74 74),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4820 u76 76) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u31 Z1450 31),Z5305,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u126 Z2384 126),(R Z6288 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3528,Z7301,Z3528,Z3528⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4952 u93 93),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1754,(R Z5528 u93 93),Z1754,Z1754⟩,⟨(R (R Z2664 u99 99) u116 116),Z6715,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3854,Z7682,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4226 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z974,(R (R Z5104 u84 84) u93 93),Z974,Z974⟩,⟨(R u7 Z1997 7),Z5713,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z6893 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z297,(R (R Z4655 u48 48) u112 112),Z297,Z297⟩,⟨Z1187,(R Z5224 u93 93),Z1187,Z1187⟩,⟨Z2250,Z6028,Z2250,Z2250⟩,⟨Z3351,(R (R Z7126 u74 74) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z519,(R Z4845 u76 76),Z519,Z519⟩,⟨(R u63 (R u31 Z1563 31) 63),(R (R Z5436 u48 48) u112 112),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨Z2507,(R Z6376 u99 99),Z2507,Z2507⟩,⟨Z3619,(R Z7413 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z736 71),(R Z4973 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1790,(R Z5561 u93 93),Z1790,Z1790⟩,⟨Z2729,(R (R Z6746 u74 74) u116 116),Z2729,Z2729⟩,⟨Z3880,(R (R Z7753 u28 28) u99 99),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4350,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,(R Z5127 u84 84),Z1046,Z1046⟩,⟨(R u57 Z2095 57),Z5756,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3058 121),Z6933,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4739 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5252,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2292 u76 76),(R Z6104 u74 74),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3390,Z7175,Z3390,Z3390⟩⟩,⟨⟨Z557,(R (R (R Z4876 u48 48) u76 76) u112 112),Z557,Z557⟩,⟨(R (R Z1655 u94 94) u95 95),(R (R Z5466 u48 48) u112 112),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2560,Z6464,Z2560,Z2560⟩,⟨Z3672,(R Z7477 u116 116),Z3672,Z3672⟩⟩,⟨⟨(R Z808 u112 112),(R (R Z5005 u48 48) u112 112),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1859,Z5600,Z1859,Z1859⟩,⟨(R u62 Z2780 62),Z6789,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨(R Z4014 u76 76),(R (R Z7830 u99 99) u116 116),(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4442 u48 48) u112 112),Z164,Z164⟩,⟨Z1098,(R (R (R Z5150 u48 48) u84 84) u112 112),Z1098,Z1098⟩,⟨Z2164,(R (R Z5821 u48 48) u112 112),Z2164,Z2164⟩,⟨(R (R Z3123 u116 116) u122 122),Z7031,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4772 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1370,Z5273,Z1370,Z1370⟩,⟨Z2336,Z6204,Z2336,Z2336⟩,⟨Z3470,(R Z7254 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4914 u48 48) u84 84) u112 112),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1724,(R Z5509 u93 93),Z1724,Z1724⟩,⟨Z2613,Z6608,Z2613,Z2613⟩,⟨Z3776,(R Z7591 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z854 65),Z5034,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1908,(R (R Z5634 u48 48) u112 112),Z1908,Z1908⟩,⟨(R u63 Z2836 63),(R Z6829 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4163 u48 48) u84 84) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R (R Z5088 u84 84) u93 93),Z941,Z941⟩,⟨(R u104 Z1961 104),(R (R Z5689 u48 48) u112 112),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2939 57),(R Z6879 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z268,Z4590,Z268,Z268⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5208 u93 93),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2228,Z5972,Z2228,Z2228⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z7072 u28 28) u74 74),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4827 u76 76),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1472 u61 61),(R Z5422 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2396 u112 112),Z6304,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3547,(R Z7318 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z705,Z4956,Z705,Z705⟩,⟨Z1758,(R Z5536 u93 93),Z1758,Z1758⟩,⟨Z2670,Z6727,Z2670,Z2670⟩,⟨Z3861,(R (R Z7695 u28 28) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4248,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,(R (R (R (R Z5108 u48 48) u84 84) u93 93) u112 112),Z982,Z982⟩,⟨(R u71 Z2018 71),(R (R Z5725 u48 48) u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6898 u74 74),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4666 u48 48) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1203,(R Z5229 u93 93),Z1203,Z1203⟩,⟨Z2257,Z6041,Z2257,Z2257⟩,⟨Z3357,(R (R Z7150 u74 74) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z538,(R Z4851 u76 76),Z538,Z538⟩,⟨(R u63 (R u31 Z1569 31) 63),Z5441,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R u57 Z2516 57),Z6400,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3635,(R Z7437 u99 99),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z749 71),Z4983,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1821,(R (R (R Z5567 u48 48) u93 93) u112 112),Z1821,Z1821⟩,⟨(R Z2740 u61 61),(R Z6757 u99 99),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3899,(R (R Z7764 u28 28) u116 116),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4376 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,(R Z5132 u84 84),Z1056,Z1056⟩,⟨(R u121 Z2119 121),(R (R Z5769 u48 48) u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R Z6939 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4744 u48 48) u76 76) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),Z5258,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2304,(R Z6124 u74 74),Z2304,Z2304⟩,⟨Z3422,Z7198,Z3422,Z3422⟩⟩,⟨⟨Z599,(R (R (R Z4887 u48 48) u76 76) u112 112),Z599,Z599⟩,⟨(R u1 Z1663 1),(R (R Z5474 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,(R Z6488 u116 116),Z2581,Z2581⟩,⟨Z3713,(R Z7491 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u1 Z814 1),Z5010,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1874,Z5604,Z1874,Z1874⟩,⟨(R u62 Z2792 62),(R Z6799 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨(R Z4026 u76 76),(R Z7849 u116 116),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4456,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1105,(R (R (R Z5158 u48 48) u84 84) u112 112),Z1105,Z1105⟩,⟨(R (R Z2185 u74 74) u122 122),(R (R Z5843 u48 48) u112 112),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u62 Z3191 62),(R Z7040 u74 74),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4778 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1381,Z5283,Z1381,Z1381⟩,⟨Z2345,(R Z6228 u116 116),Z2345,Z2345⟩,⟨Z3498,(R Z7270 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R Z651 u93 93),(R Z4919 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1735,(R Z5513 u93 93),Z1735,Z1735⟩,⟨Z2626,(R Z6632 u99 99),Z2626,Z2626⟩,⟨Z3799,(R Z7596 u28 28),Z3799,Z3799⟩⟩,⟨⟨Z877,(R (R Z5040 u48 48) u112 112),Z877,Z877⟩,⟨Z1920,Z5648,Z1920,Z1920⟩,⟨(R Z2848 u56 56),(R Z6840 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4131 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z907 90),(R Z5060 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1931,Z5661,Z1931,Z1931⟩,⟨(R u120 Z2858 120),(R (R Z6846 u28 28) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z194,(R (R Z4488 u48 48) u112 112),Z194,Z194⟩,⟨(R Z1123 u94 94),(R (R (R Z5165 u48 48) u84 84) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2194,Z5878,Z2194,Z2194⟩,⟨(R u126 Z3198 126),(R Z7053 u74 74),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z387,(R (R (R Z4806 u48 48) u76 76) u112 112),Z387,Z387⟩,⟨(R Z1393 u95 95),(R (R Z5292 u48 48) u112 112),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u62 Z2356 62),Z6248,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3506,(R Z7290 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z663,Z4926,Z663,Z663⟩,⟨Z1743,(R Z5519 u93 93),Z1743,Z1743⟩,⟨Z2635,(R Z6668 u116 116),Z2635,Z2635⟩,⟨Z3820,(R (R Z7616 u99 99) u116 116),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4176 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),(R Z5094 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1975,Z5700,Z1975,Z1975⟩,⟨(R u121 Z2955 121),(R Z6885 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z288,Z4603,Z288,Z288⟩,⟨(R u71 Z1158 71),Z5214,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2239 u99 99),(R Z5992 u28 28),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3321,(R Z7081 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z493,(R Z4832 u76 76),Z493,Z493⟩,⟨(R u62 Z1516 62),(R Z5427 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2440,Z6340,Z2440,Z2440⟩,⟨Z3608,Z7329,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z716 7),Z4961,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1763,(R Z5546 u93 93),Z1763,Z1763⟩,⟨Z2681,(R Z6737 u74 74),Z2681,Z2681⟩,⟨Z3868,(R Z7728 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4334,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z994 u28 28),(R Z5115 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R (R Z5733 u48 48) u112 112),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u57 Z3022 57),(R Z6915 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4680,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1217 120),Z5241,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2270,Z6057,Z2270,Z2270⟩,⟨Z3376,(R (R Z7161 u74 74) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z545,(R Z4862 u76 76),Z545,Z545⟩,⟨(R u31 Z1614 31),Z5450,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u121 Z2542 121),(R Z6424 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,(R (R Z7451 u28 28) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R Z780 u48 48),Z4989,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1832,(R Z5582 u93 93),Z1832,Z1832⟩,⟨Z2764,Z6775,Z2764,Z2764⟩,⟨(R Z3984 u76 76),(R Z7806 u116 116),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4396 u48 48) u93 93) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1075 u93 93),(R Z5139 u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2128 121),(R (R Z5796 u48 48) u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3104,Z6976,Z3104,Z3104⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4755 u76 76) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5263,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2320 u61 61),(R Z6168 u74 74),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3430,Z7223,Z3430,Z3430⟩⟩,⟨⟨Z621,(R (R Z4907 u84 84) u93 93),Z621,Z621⟩,⟨(R u65 Z1695 65),(R (R Z5488 u48 48) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2596,Z6520,Z2596,Z2596⟩,⟨Z3733,Z7575,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z840 65),Z5019,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,(R (R Z5618 u48 48) u112 112),Z1888,Z1888⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6815,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4140 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z913 u84 84),(R Z5064 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1950 u40 40),(R (R Z5673 u48 48) u112 112),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u120 Z2908 120),(R Z6863 u99 99),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4532,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u94 94),(R (R (R Z5173 u48 48) u84 84) u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2207,Z5910,Z2207,Z2207⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7060 u74 74),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4816 u76 76) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u90 Z1433 90),Z5298,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2368 62),(R Z6268 u99 99),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3521,(R Z7297 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z687,Z4931,Z687,Z687⟩,⟨Z1750,(R Z5524 u93 93),Z1750,Z1750⟩,⟨(R Z2661 u116 116),(R Z6712 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3833,(R (R Z7650 u28 28) u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4200 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,(R Z5098 u84 84),Z969,Z969⟩,⟨(R u7 Z1993 7),(R (R Z5710 u48 48) u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2959 121),(R Z6889 u74 74),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z294,Z4630,Z294,Z294⟩,⟨(R u71 Z1171 71),Z5218,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2244,Z6016,Z2244,Z2244⟩,⟨Z3326,(R (R Z7105 u74 74) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z515,(R Z4838 u76 76),Z515,Z515⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5433,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6356,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3613,(R Z7393 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z723 7),(R Z4969 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1787,(R Z5553 u93 93),Z1787,Z1787⟩,⟨Z2690,(R Z6742 u74 74),Z2690,Z2690⟩,⟨Z3876,(R (R Z7750 u28 28) u99 99),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4344 u48 48) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1030,(R Z5121 u84 84),Z1030,Z1030⟩,⟨Z2083,Z5739,Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z6924,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4716,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),Z5248,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2289 u112 112),Z6092,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3385,(R (R Z7172 u74 74) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z551,(R (R (R Z4869 u48 48) u76 76) u112 112),Z551,Z551⟩,⟨Z1651,Z5456,Z1651,Z1651⟩,⟨(R u121 Z2550 121),Z6448,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3663,(R Z7470 u99 99),Z3663,Z3663⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4995 u48 48) u112 112),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1844 u40 40),Z5592,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2770,(R Z6783 u28 28),Z2770,Z2770⟩,⟨(R Z4000 u76 76),(R (R Z7821 u99 99) u116 116),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩⟩,⟨⟨⟨Z161,(R Z4416 u93 93),Z161,Z161⟩,⟨Z1082,(R Z5143 u84 84),Z1082,Z1082⟩,⟨Z2159,(R (R Z5817 u48 48) u112 112),Z2159,Z2159⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7016 u99 99),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4766 u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u31 Z1358 31),(R (R Z5270 u48 48) u112 112),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2330,Z6184,Z2330,Z2330⟩,⟨Z3446,(R Z7246 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z629,(R Z4911 u84 84),Z629,Z629⟩,⟨Z1712,Z5494,Z1712,Z1712⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6560 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3756,Z7587,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5029 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z5628,Z1902,Z1902⟩,⟨(R u126 Z2816 126),(R Z6822 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4154 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,(R Z5068 u84 84),Z926,Z926⟩,⟨(R u104 Z1954 104),Z5685,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6870,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4568,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5179 u84 84),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2221,(R Z5960 u74 74),Z2221,Z2221⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7069 u74 74),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4821 u76 76) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u31 Z1458 31),(R Z5418 u93 93),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u126 Z2391 126),Z6292,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3531,Z7303,Z3531,Z3531⟩⟩,⟨⟨(R Z702 u94 94),Z4953,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1755,(R Z5530 u93 93),Z1755,Z1755⟩,⟨(R Z2665 u99 99),Z6716,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3858,(R Z7683 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4228 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,(R (R Z5105 u84 84) u93 93),Z976,Z976⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5717,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2963 121),(R (R Z6894 u74 74) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z298,(R (R Z4656 u48 48) u112 112),Z298,Z298⟩,⟨Z1193,(R Z5225 u93 93),Z1193,Z1193⟩,⟨Z2251,(R Z6032 u74 74),Z2251,Z2251⟩,⟨Z3352,(R (R Z7133 u28 28) u74 74),Z3352,Z3352⟩⟩,⟨⟨Z531,(R Z4847 u76 76),Z531,Z531⟩,⟨(R u31 Z1564 31),Z5437,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u57 Z2509 57),Z6380,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,(R Z7416 u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z740 71),(R Z4974 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1791,(R Z5562 u93 93),Z1791,Z1791⟩,⟨Z2731,Z6749,Z2731,Z2731⟩,⟨Z3881,(R Z7755 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4352,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1047,(R Z5128 u84 84),Z1047,Z1047⟩,⟨(R u121 Z2112 121),Z5757,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3059 121),Z6934,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4740 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5253,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6108 u74 74),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3412,Z7185,Z3412,Z3412⟩⟩,⟨⟨Z559,(R (R (R Z4883 u48 48) u76 76) u112 112),Z559,Z559⟩,⟨(R (R Z1656 u94 94) u95 95),Z5467,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨Z2566,(R Z6468 u99 99),Z2566,Z2566⟩,⟨Z3675,Z7483,Z3675,Z3675⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z5006,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u104 Z1862 104),(R (R Z5601 u48 48) u112 112),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u62 Z2781 62),Z6790,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨(R Z4016 u76 76),(R (R Z7832 u99 99) u116 116),(R Z4016 u76 76),(R Z4016 u76 76)⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4443 u48 48) u112 112),Z165,Z165⟩,⟨Z1101,(R Z5151 u84 84),Z1101,Z1101⟩,⟨Z2167,Z5823,Z2167,Z2167⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7032 u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4774 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,Z5275,Z1375,Z1375⟩,⟨Z2339,(R Z6208 u99 99),Z2339,Z2339⟩,⟨Z3471,(R (R Z7255 u28 28) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z647,(R Z4915 u84 84),Z647,Z647⟩,⟨Z1726,(R Z5510 u93 93),Z1726,Z1726⟩,⟨Z2619,Z6620,Z2619,Z2619⟩,⟨Z3778,(R Z7593 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5036 u48 48) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1911,(R (R Z5636 u48 48) u112 112),Z1911,Z1911⟩,⟨Z2837,(R Z6832 u99 99),Z2837,Z2837⟩,(R (R Z4094 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4164 u48 48) u84 84) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,(R Z5089 u84 84),Z942,Z942⟩,⟨(R u104 Z1962 104),(R (R Z5691 u48 48) u112 112),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z2940 57),Z6880,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z269,(R (R Z4594 u48 48) u112 112),Z269,Z269⟩,⟨(R u7 Z1145 7),Z5209,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2234,Z5976,Z2234,Z2234⟩,⟨Z3317,(R Z7074 u74 74),Z3317,Z3317⟩⟩,⟨⟨Z453,(R Z4828 u76 76),Z453,Z453⟩,⟨(R u62 Z1504 62),(R Z5423 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2401,Z6308,Z2401,Z2401⟩,⟨Z3548,Z7320,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z707 7),Z4957,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1759,(R Z5537 u93 93),Z1759,Z1759⟩,⟨Z2674,(R Z6731 u74 74),Z2674,Z2674⟩,⟨Z3862,Z7708,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4316 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z983,(R (R Z5109 u84 84) u93 93),Z983,Z983⟩,⟨(R u71 Z2019 71),Z5726,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6899 u74 74) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4667 u48 48) u112 112),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1205 u56 56),(R Z5230 u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2258,Z6044,Z2258,Z2258⟩,⟨Z3359,(R (R Z7154 u74 74) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4852 u48 48) u76 76) u112 112),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u31 Z1574 31),Z5443,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u57 Z2518 57),Z6404,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,(R Z7445 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4984 u48 48) u112 112),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1822,(R (R (R Z5568 u48 48) u93 93) u112 112),Z1822,Z1822⟩,⟨(R Z2744 u61 61),Z6760,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨(R Z3974 u76 76),(R Z7797 u99 99),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4384 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5133 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2121 121),(R (R Z5770 u48 48) u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3092 u64 64),Z6942,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4745 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1316 90),Z5259,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2310,(R Z6128 u74 74),Z2310,Z2310⟩,⟨Z3424,Z7199,Z3424,Z3424⟩⟩,⟨⟨Z606,(R Z4889 u76 76),Z606,Z606⟩,⟨(R u1 Z1666 1),Z5475,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2582,Z6492,Z2582,Z2582⟩,⟨Z3716,Z7561,Z3716,Z3716⟩⟩,⟨⟨(R u1 Z817 1),Z5012,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1876,Z5608,Z1876,Z1876⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6804 u116 116),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨(R Z4028 u76 76),(R Z7851 u116 116),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4464,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1108,(R Z5159 u84 84),Z1108,Z1108⟩,⟨(R (R Z2186 u74 74) u122 122),(R (R Z5845 u48 48) u112 112),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u62 Z3193 62),(R (R Z7043 u28 28) u74 74),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4782 u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1387,(R (R Z5285 u48 48) u112 112),Z1387,Z1387⟩,⟨Z2346,Z6232,Z2346,Z2346⟩,⟨Z3500,(R Z7275 u99 99),Z3500,Z3500⟩⟩,⟨⟨Z652,Z4922,Z652,Z652⟩,⟨Z1736,(R (R (R Z5514 u48 48) u93 93) u112 112),Z1736,Z1736⟩,⟨Z2631,(R Z6644 u99 99),Z2631,Z2631⟩,⟨Z3800,(R Z7605 u99 99),Z3800,Z3800⟩⟩,⟨⟨(R Z885 u26 26),Z5042,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1921,(R (R Z5656 u48 48) u112 112),Z1921,Z1921⟩,⟨(R u120 Z2852 120),(R (R Z6841 u28 28) u99 99),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4132 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z908 90),(R Z5061 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1942,(R (R Z5665 u48 48) u112 112),Z1942,Z1942⟩,⟨Z2863,(R Z6856 u99 99),Z2863,Z2863⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4494,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5166 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2196,Z5894,Z2196,Z2196⟩,⟨(R u126 Z3201 126),(R Z7055 u74 74),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4807 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1421 90),(R (R Z5293 u48 48) u112 112),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2358 62),Z6252,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3512,(R Z7292 u116 116),Z3512,Z3512⟩⟩,⟨⟨Z667,Z4927,Z667,Z667⟩,⟨Z1744,(R Z5521 u93 93),Z1744,Z1744⟩,⟨Z2652,Z6672,Z2652,Z2652⟩,⟨Z3823,Z7627,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4184 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5095 u48 48) u84 84) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,Z5703,Z1977,Z1977⟩,⟨(R u121 Z2956 121),(R Z6886 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z290,(R (R Z4622 u48 48) u112 112),Z290,Z290⟩,⟨(R u71 Z1161 71),(R (R Z5215 u48 48) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2240 u99 99),Z6000,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3322,(R Z7096 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z503,(R Z4833 u76 76),Z503,Z503⟩,⟨(R u62 Z1520 62),(R Z5429 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z6344 u116 116),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3609,(R Z7358 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4966 u93 93),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1764,(R Z5547 u93 93),Z1764,Z1764⟩,⟨Z2682,(R (R Z6738 u28 28) u74 74),Z2682,Z2682⟩,⟨Z3873,Z7729,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4340,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z996 u28 28),(R Z5118 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R (R Z5734 u48 48) u112 112),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6919,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4688,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1223 120),Z5242,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2271,Z6060,Z2271,Z2271⟩,⟨Z3378,(R Z7167 u74 74),Z3378,Z3378⟩⟩,⟨⟨Z547,(R Z4863 u76 76),Z547,Z547⟩,⟨(R (R Z1632 u28 28) u64 64),Z5452,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u121 Z2544 121),Z6428,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3651,(R Z7461 u99 99),Z3651,Z3651⟩⟩,⟨⟨(R Z783 u48 48),Z4991,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1833,Z5588,Z1833,Z1833⟩,⟨Z2766,(R Z6777 u116 116),Z2766,Z2766⟩,⟨(R Z3990 u76 76),Z7812,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R Z4400 u93 93),Z141,Z141⟩,⟨Z1076,(R Z5140 u84 84),Z1076,Z1076⟩,⟨Z2131,(R (R Z5797 u48 48) u112 112),Z2131,Z2131⟩,⟨Z3107,(R Z6985 u99 99),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4759 u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5264,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2323,Z6172,Z2323,Z2323⟩,⟨Z3441,Z7224,Z3441,Z3441⟩⟩,⟨⟨Z623,(R Z4908 u84 84),Z623,Z623⟩,⟨(R u65 Z1703 65),(R (R Z5489 u48 48) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2605,Z6524,Z2605,Z2605⟩,⟨Z3735,(R Z7578 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z843 65),Z5021,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z5619,Z1893,Z1893⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6816 u116 116),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4142 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R Z5065 u84 84),Z917,Z917⟩,⟨(R u104 Z1951 104),Z5676,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z6865 u99 99),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4540,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R (R (R Z5174 u48 48) u84 84) u112 112),Z1129,Z1129⟩,⟨Z2210,Z5942,Z2210,Z2210⟩,⟨(R u63 (R u31 Z3229 31) 63),(R (R Z7061 u74 74) u99 99),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4818 u76 76) u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5299,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2380 126),Z6272,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3522,Z7299,Z3522,Z3522⟩⟩,⟨⟨Z693,Z4932,Z693,Z693⟩,⟨Z1752,(R (R (R Z5525 u48 48) u93 93) u112 112),Z1752,Z1752⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6713 u74 74),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3835,(R Z7665 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4204,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,(R (R Z5102 u84 84) u93 93),Z971,Z971⟩,⟨(R u7 Z1995 7),Z5711,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2960 121),(R Z6890 u74 74),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z295,(R (R Z4650 u48 48) u112 112),Z295,Z295⟩,⟨(R u71 Z1174 71),(R Z5222 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2245,Z6020,Z2245,Z2245⟩,⟨Z3328,(R (R Z7116 u74 74) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z517,(R Z4839 u76 76),Z517,Z517⟩,⟨(R u31 Z1558 31),Z5434,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6360,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3615,Z7398,Z3615,Z3615⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z4971 u93 93),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1788,(R (R (R Z5559 u48 48) u93 93) u112 112),Z1788,Z1788⟩,⟨Z2719,(R Z6744 u74 74),Z2719,Z2719⟩,⟨Z3877,(R (R Z7751 u28 28) u99 99),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4347,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,(R Z5122 u84 84),Z1032,Z1032⟩,⟨(R u57 Z2086 57),Z5743,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),(R Z6925 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4734 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,Z5249,Z1235,Z1235⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z6096 u116 116),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3386,Z7173,Z3386,Z3386⟩⟩,⟨⟨Z553,(R Z4871 u76 76),Z553,Z553⟩,⟨Z1652,(R (R Z5457 u48 48) u112 112),Z1652,Z1652⟩,⟨(R u121 Z2551 121),Z6452,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3666,(R Z7471 u99 99),Z3666,Z3666⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5000,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u104 Z1855 104),Z5594,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2771,Z6785,Z2771,Z2771⟩,⟨(R Z4004 u76 76),(R Z7827 u99 99),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨Z162,Z4422,Z162,Z162⟩,⟨Z1088,(R Z5144 u84 84),Z1088,Z1088⟩,⟨Z2162,(R (R Z5818 u48 48) u112 112),Z2162,Z2162⟩,⟨(R Z3120 u122 122),(R (R Z7020 u99 99) u116 116),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4770 u76 76) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1365 u28 28),Z5271,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2332,Z6188,Z2332,Z2332⟩,⟨Z3447,(R Z7249 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z632,(R Z4912 u84 84),Z632,Z632⟩,⟨Z1714,Z5495,Z1714,Z1714⟩,⟨(R Z2611 u122 122),(R (R Z6564 u28 28) u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3763,(R Z7589 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z851 65),Z5030,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1903,(R (R Z5632 u48 48) u112 112),Z1903,Z1903⟩,⟨(R u126 Z2818 126),Z6825,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4160 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z938,(R Z5069 u84 84),Z938,Z938⟩,⟨Z1955,(R (R Z5687 u48 48) u112 112),Z1955,Z1955⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z6872 u116 116),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨Z247,Z4570,Z247,Z247⟩,⟨(R u7 Z1139 7),(R Z5181 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2222,Z5964,Z2222,Z2222⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7070 u74 74),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4822 u76 76) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u31 Z1459 31),(R Z5419 u93 93),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R u126 Z2393 126),Z6296,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3545,(R Z7305 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4954,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1756,(R Z5534 u93 93),Z1756,Z1756⟩,⟨Z2668,(R Z6721 u28 28),Z2668,Z2668⟩,⟨Z3859,Z7684,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4232,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z977,(R (R Z5106 u84 84) u93 93),Z977,Z977⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5718 u48 48) u112 112),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6895 u74 74),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4658 u48 48) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1194,(R Z5227 u93 93),Z1194,Z1194⟩,⟨Z2252,Z6036,Z2252,Z2252⟩,⟨Z3353,(R (R Z7145 u74 74) u99 99),Z3353,Z3353⟩⟩,⟨⟨Z532,(R Z4849 u76 76),Z532,Z532⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5438,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u57 Z2512 57),Z6392,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3632,Z7420,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z742 71),(R Z4975 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,(R Z5564 u93 93),Z1818,Z1818⟩,⟨Z2735,(R Z6754 u28 28),Z2735,Z2735⟩,⟨Z3883,(R (R Z7757 u28 28) u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z88,(R Z4371 u93 93),Z88,Z88⟩,⟨Z1049,(R Z5129 u84 84),Z1049,Z1049⟩,⟨(R u121 Z2115 121),(R (R Z5761 u48 48) u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3060 121),(R Z6936 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4742 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5254,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6112 u74 74),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3413,(R Z7192 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z561,(R (R (R Z4884 u48 48) u76 76) u112 112),Z561,Z561⟩,⟨(R Z1658 u94 94),Z5468,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2572,Z6472,Z2572,Z2572⟩,⟨Z3677,(R Z7484 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5007,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R Z1868 u99 99) u116 116),Z5602,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u62 Z2789 62),(R Z6791 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨(R (R (R Z4022 u48 48) u76 76) u112 112),(R Z7838 u116 116),(R (R (R Z4022 u48 48) u76 76) u112 112),(R (R (R Z4022 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨Z166,Z4448,Z166,Z166⟩,⟨Z1102,(R Z5152 u84 84),Z1102,Z1102⟩,⟨Z2173,(R (R Z5838 u48 48) u112 112),Z2173,Z2173⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7037 u74 74),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4775 u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1376,Z5277,Z1376,Z1376⟩,⟨Z2342,Z6212,Z2342,Z2342⟩,⟨Z3472,(R Z7265 u99 99),Z3472,Z3472⟩⟩,⟨⟨(R Z649 u93 93),(R Z4916 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1729,(R Z5511 u93 93),Z1729,Z1729⟩,⟨Z2620,(R Z6624 u116 116),Z2620,Z2620⟩,⟨Z3787,(R Z7594 u28 28),Z3787,Z3787⟩⟩,⟨⟨Z859,(R (R Z5037 u48 48) u112 112),Z859,Z859⟩,⟨Z1914,Z5638,Z1914,Z1914⟩,⟨(R u63 Z2839 63),Z6835,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4096 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4168 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R Z5090 u84 84),Z943,Z943⟩,⟨(R u104 Z1963 104),Z5693,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2945 57),(R Z6881 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z270,(R (R Z4595 u48 48) u112 112),Z270,Z270⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5210,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R Z2236 u99 99),Z5980,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3318,(R (R Z7075 u74 74) u99 99),Z3318,Z3318⟩⟩,⟨⟨(R Z461 u26 26),(R Z4829 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u62 Z1509 62),(R (R (R Z5424 u48 48) u93 93) u112 112),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2413 63),Z6320,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3550,(R Z7322 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z710 7),Z4958,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1760,(R Z5538 u93 93),Z1760,Z1760⟩,⟨Z2675,(R Z6732 u74 74),Z2675,Z2675⟩,⟨Z3863,(R Z7710 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4319,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z986,(R (R Z5110 u84 84) u93 93),Z986,Z986⟩,⟨(R u71 Z2023 71),Z5727,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6900 u74 74),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4668 u48 48) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1206 u56 56),(R Z5231 u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2262,Z6048,Z2262,Z2262⟩,⟨Z3372,(R (R Z7155 u74 74) u99 99),Z3372,Z3372⟩⟩,⟨⟨(R Z541 u76 76),(R Z4853 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1606,Z5444,Z1606,Z1606⟩,⟨(R u121 Z2535 121),Z6408,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,(R (R Z7446 u28 28) u99 99),Z3644,Z3644⟩⟩,⟨⟨Z758,Z4985,Z758,Z758⟩,⟨Z1826,(R (R (R Z5570 u48 48) u93 93) u112 112),Z1826,Z1826⟩,⟨Z2757,Z6761,Z2757,Z2757⟩,⟨(R Z3976 u76 76),(R Z7799 u99 99),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4390 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1072,(R Z5134 u84 84),Z1072,Z1072⟩,⟨(R u121 Z2123 121),(R (R Z5772 u48 48) u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6944 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4751 u76 76) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5260,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2313,(R (R Z6144 u74 74) u99 99),Z2313,Z2313⟩,⟨Z3425,(R Z7200 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z609,(R Z4896 u76 76),Z609,Z609⟩,⟨(R u1 Z1672 1),(R (R Z5481 u48 48) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2584,Z6504,Z2584,Z2584⟩,⟨Z3725,(R Z7562 u116 116),Z3725,Z3725⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5014 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1877,(R (R Z5610 u48 48) u112 112),Z1877,Z1877⟩,⟨(R u126 Z2803 126),(R Z6808 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R Z4030 u76 76),(R Z7852 u116 116),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4476,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1114,(R Z5160 u84 84),Z1114,Z1114⟩,⟨(R (R Z2187 u74 74) u122 122),Z5853,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7046 u74 74) u99 99),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4799 u76 76) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1388 u95 95),Z5286,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2347,Z6236,Z2347,Z2347⟩,⟨Z3501,(R (R Z7276 u99 99) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z653,(R Z4923 u93 93),Z653,Z653⟩,⟨Z1739,(R Z5515 u93 93),Z1739,Z1739⟩,⟨Z2632,(R (R Z6648 u99 99) u116 116),Z2632,Z2632⟩,⟨Z3803,Z7608,Z3803,Z3803⟩⟩,⟨⟨(R u90 Z895 90),Z5049,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1922,Z5657,Z1922,Z1922⟩,⟨(R u120 Z2854 120),(R Z6842 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z4108⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35118 ok35118)
