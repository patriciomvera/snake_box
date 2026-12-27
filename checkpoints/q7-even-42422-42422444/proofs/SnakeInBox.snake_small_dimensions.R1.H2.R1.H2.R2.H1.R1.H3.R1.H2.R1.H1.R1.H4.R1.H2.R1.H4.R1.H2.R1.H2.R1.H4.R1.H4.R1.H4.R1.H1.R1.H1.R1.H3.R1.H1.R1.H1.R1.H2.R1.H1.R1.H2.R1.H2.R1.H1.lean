import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s34139 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035927978913873974) (lf 90117) (lf 90117)) (node (lf 10773132750418740527108) (lf 119858847760436) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161600707) (lf 15704342614) (lf 14161600707) (lf 14161600707)) (node (lf 57731139264549) (lf 7305703368091958116372) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 918828892453732493) (lf 16107044875) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26391299309604) (lf 8486529194683838267446) (lf 26391299309604) (lf 26391299309604)) (node (lf 13490512069) (lf 101165002031112) (lf 13490512069) (lf 13490512069)) (node (lf 13503516619794991923246) (lf 891797395594592282) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12147990677) (lf 119857237147676) (lf 12147990677) (lf 12147990677)) (node (lf 12550856883) (lf 1116998268757917760) (lf 12550856883) (lf 12550856883)) (node (lf 13758963857) (lf 101166881308680) (lf 13758963857) (lf 13758963857)) (node (lf 3293443) (lf 7453340383171314171946) (lf 3293443) (lf 3293443))) (node (node (lf 10537361549) (lf 119858310889516) (lf 10537361549) (lf 10537361549)) (node (lf 34088820293674) (lf 119860458373196) (lf 34088820293674) (lf 34088820293674)) (node (lf 16711885013) (lf 693631315408535564) (lf 16711885013) (lf 16711885013)) (node (lf 3342663) (lf 972885278631592004) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335431) (lf 954873081225707592) (lf 1335431) (lf 1335431)) (node (lf 10846928735012479320070) (lf 131953475846196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907840311491) (lf 8634103170363527299168) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 891794097059708948) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302663) (lf 8412526031313100505116) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 9150449853951027707962) (lf 3288719399) (lf 3288719399)) (node (lf 120410282221763) (lf 891795194289242120) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584202856) (lf 7305766425083811184672) (lf 7584202856) (lf 7584202856))) (node (node (lf 100615985488019) (lf 9150638988642703196188) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416622757) (lf 9150503904843137646664) (lf 12416622757) (lf 12416622757)) (node (lf 6107603027) (lf 972881979022753800) (lf 6107603027) (lf 6107603027)) (node (lf 3326223) (lf 7305793455477668479024) (lf 3326223) (lf 3326223))) (node (node (lf 10805829783) (lf 131952938975276) (lf 10805829783) (lf 10805829783)) (node (lf 1581229) (lf 1008922871206690900) (lf 1581229) (lf 1581229)) (node (lf 122060489244826) (lf 8191102043237306908684) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260783) (lf 1071975465952804952) (lf 3260783) (lf 3260783)))) (node (node (node (lf 13221601413) (lf 1117009264881107028) (lf 13221601413) (lf 13221601413)) (node (lf 12416589991) (lf 109963377180726) (lf 12416589991) (lf 12416589991)) (node (lf 8412670172896167501956) (lf 9150639028225121796196) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755045) (lf 101165136936982) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187981) (lf 102265050841116) (lf 1187981) (lf 1187981)) (node (lf 12819226791) (lf 1116994970223034426) (lf 12819226791) (lf 12819226791)) (node (lf 42336164282380) (lf 101165807435784) (lf 42336164282380) (lf 42336164282380)) (node (lf 1859763) (lf 891802893152731172) (lf 1859763) (lf 1859763))) (node (node (lf 118759605141652) (lf 8633895976193365557292) (lf 118759605141652) (lf 118759605141652)) (node (lf 135802102669479) (lf 8486484168583169130568) (lf 135802102669479) (lf 135802102669479)) (node (lf 48384216432660) (lf 111057654333448) (lf 48384216432660) (lf 48384216432660)) (node (lf 3178785) (lf 1071964475802632260) (lf 3178785) (lf 3178785))) (node (node (lf 87046201075363972919820304) (lf 9150449850652492824628) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105015911309487) (lf 9150611997831264501844) (lf 105015911309487) (lf 105015911309487)) (node (lf 123160269373598) (lf 8191210129628363997196) (lf 123160269373598) (lf 123160269373598)) (lf 1035913685262712860))) (node (node (node (lf 1188989884648439812) (lf 1026943867054456843) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 129204227498147) (lf 116560447045686) (lf 129204227498147) (lf 129204227498147)) (node (lf 927851487757353094) (lf 738667307118723080) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 60480320782378) (lf 7305649328194964455450) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 14161240211) (lf 112160655638556) (lf 14161240211) (lf 14161240211)) (node (lf 16174686381) (lf 8855337980866691924032) (lf 16174686381) (lf 16174686381)) (node (lf 1827023) (lf 972867685371379720) (lf 1827023) (lf 1827023)) (node (lf 66528373178456) (lf 882796793409601574) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 981871590655615122) (lf 9150485875051465343020) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526455) (lf 8855491107652069310536) (lf 12953526455) (lf 12953526455)) (node (lf 4353827965996922093590) (lf 7305577262904345001996) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 3178801) (lf 882809987549134910) (lf 3178801) (lf 3178801))) (node (node (lf 2886000675) (lf 8855355988668131672116) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389105) (lf 14630469718) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 675621314945531924) (lf 1859683) (lf 1859683)) (lf 98965106901044)))) (node (node (node (node (lf 155659) (lf 12214255627) (lf 155659) (lf 155659)) (node (lf 15369281699) (lf 8855446060660679245876) (lf 15369281699) (lf 15369281699)) (node (lf 1613893) (lf 8412724223781565628506) (lf 1613893) (lf 1613893)) (node (lf 55531914428452) (lf 101165002719252) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 647185) (lf 6715389547731715719196) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 125356540198966) (lf 97318390292645) (lf 97318390292645)) (node (lf 118760746303684) (lf 972858889278226440) (lf 118760746303684) (lf 118760746303684)) (node (lf 132507192058063) (lf 7305649331493499338784) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14295670933) (lf 8855446047466539712540) (lf 14295670933) (lf 14295670933)) (node (lf 12550824083) (lf 123158187999296) (lf 12550824083) (lf 12550824083)) (node (lf 16175079625) (lf 909823886718533640) (lf 16175079625) (lf 16175079625)) (node (lf 3227913) (lf 7305793452179133595690) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 9150593961442522431532) (lf 1302559) (lf 1302559)) (node (lf 12819325099) (lf 8855446073854818779212) (lf 12819325099) (lf 12819325099)) (node (lf 16711885001) (lf 7231844329804901122060) (lf 16711885001) (lf 16711885001)) (node (lf 3260747) (lf 8191264204709729747014) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597603) (lf 1035937874518523976) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 102266795671606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377215173) (lf 8855473106447699329120) (lf 125908377215173) (lf 125908377215173)) (node (lf 127008828350631) (lf 1071938082557460500) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695903) (lf 9150395794262824747036) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 8855337977568157040698) (lf 4228243499) (lf 4228243499)) (node (lf 129206509461699) (lf 82470351585288) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175186096) (lf 882793494874718240) (lf 16175186096) (lf 16175186096))) (node (node (lf 12416458903) (lf 136349911810076) (lf 12416458903) (lf 12416458903)) (node (lf 1499191) (lf 8486457146985404858440) (lf 1499191) (lf 1499191)) (node (lf 14295916739) (lf 891820483057057800) (lf 14295916739) (lf 14295916739)) (node (lf 3162391) (lf 972874283515314224) (lf 3162391) (lf 3162391))) (node (node (lf 12819095707) (lf 819754093999734836) (lf 12819095707) (lf 12819095707)) (node (lf 1417373) (lf 1080980466318360660) (lf 1417373) (lf 1417373)) (node (lf 1826911) (lf 7305676342096147333132) (lf 1826911) (lf 1826911)) (lf 3252619))) (node (node (node (lf 882795696851353733) (lf 123154362794070) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11812520100) (lf 8412634131997808754742) (lf 11812520100) (lf 11812520100)) (node (lf 47834058006599) (lf 136354743648356) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755017) (lf 7453376400973216923670) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1204243) (lf 900805693153017884) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 9150611983537613340730) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 909815090625380360) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 891813892429758502) (lf 8121147495) (lf 8121147495))) (node (node (lf 85231410240267290920763402) (lf 837764094462738476) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802505322663) (lf 8855446071655795523656) (lf 135802505322663) (lf 135802505322663)) (node (lf 118761551708356) (lf 122052770775048) (lf 118761551708356) (lf 118761551708356)) (node (lf 3195173) (lf 108864000032838) (lf 3195173) (lf 3195173))) (node (node (lf 15100813471) (lf 900818887292551220) (lf 15100813471) (lf 15100813471)) (node (lf 864796144299327646) (lf 9150621005030519259220) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843297) (lf 882782499758440460) (lf 1843297) (lf 1843297)) (lf 10469212171))) (node (node (node (lf 352267) (lf 15033491552) (lf 352267) (lf 352267)) (node (lf 129205167055019) (lf 1053942375477067830) (lf 129205167055019) (lf 129205167055019)) (node (lf 1035941177349128326) (lf 101164465094664) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411765419) (lf 7969759136447480545306) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46732801122323) (lf 8486457122796149047324) (lf 46732801122323) (lf 46732801122323)) (node (lf 8855301943827497320592) (lf 8412634137495366893632) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040714443) (lf 882796790993436680) (lf 16040714443) (lf 16040714443)) (node (lf 136905775325369) (lf 891803992664358950) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1286173) (lf 112161729380396) (lf 1286173) (lf 1286173)) (node (lf 16711622839) (lf 131954818023496) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882133) (lf 666609717644263436) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309873) (lf 891817186803892286) (lf 3309873) (lf 3309873))) (node (node (lf 15235063971) (lf 8265096207105371308084) (lf 15235063971) (lf 15235063971)) (node (lf 12953526433) (lf 1080987063388209238) (lf 12953526433) (lf 12953526433)) (node (lf 7181459523) (lf 7969687075554907602964) (lf 7181459523) (lf 7181459523)) (lf 1116991672695062580)))) (node (node (node (node (lf 548883) (lf 1116994971229945914) (lf 548883) (lf 548883)) (node (lf 15369347237) (lf 8855464075059188760628) (lf 15369347237) (lf 15369347237)) (node (lf 55530505183301) (lf 125358956118106) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369781412) (lf 8191210134026410508308) (lf 15369781412) (lf 15369781412))) (node (node (lf 385055) (lf 8412490002516081475612) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 126456051843126) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829979623499) (lf 693636807732150280) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080995317913796814) (lf 7305676353091263610912) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1237015) (lf 8634103132980131954716) (lf 1237015) (lf 1237015)) (node (lf 3557179428) (lf 9150620994035402981440) (lf 3557179428) (lf 3557179428)) (node (lf 1080987069697327304) (lf 107764488110088) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 3178765) (lf 8781541985277836836906) (lf 3178765) (lf 3178765))) (node (node (lf 6375612447) (lf 125355869110316) (lf 6375612447) (lf 6375612447)) (node (lf 12550758555) (lf 8855464088253328293964) (lf 12550758555) (lf 12550758555)) (node (lf 51683154083914) (lf 720652913172807692) (lf 51683154083914) (lf 51683154083914)) (node (lf 3318163) (lf 972886378143219782) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 1026932874287022156) (lf 1409359877) (lf 1409359877)) (node (lf 12282355879) (lf 7527172402059630149686) (lf 12282355879) (lf 12282355879)) (node (lf 117111747289221) (lf 9150666047623862812768) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805189808295) (lf 7305631311597431685142) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1140957193) (lf 7822239228152575868956) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 9150503897146556252218) (lf 7449600047) (lf 7449600047)) (node (lf 1053955576194228418) (lf 101165404733448) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 811091) (lf 7305658340891777351716) (lf 811091) (lf 811091))) (node (node (lf 14563942549) (lf 8633886968994110799916) (lf 14563942549) (lf 14563942549)) (node (lf 531458844581576726) (lf 116561655005256) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 981901281160872082) (lf 107759119400968) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293463) (lf 972881985465417790) (lf 3293463) (lf 3293463))) (node (node (lf 14966841503) (lf 8855256909476329340980) (lf 14966841503) (lf 14966841503)) (node (lf 35738356244527) (lf 119860995244116) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232909938767) (lf 7969786150348663422988) (lf 52232909938767) (lf 52232909938767)) (lf 126452897726475))) (node (node (node (lf 319495) (lf 136347495612427) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 112162400469046) (lf 1400875) (lf 1400875)) (node (lf 98530627489893313900199942) (lf 136354877866086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 972859989864153110) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10134659219) (lf 8633977032190565351452) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 9150639005135377612858) (lf 62126769446957) (lf 62126769446957)) (node (lf 5302214727) (lf 1071944679626637320) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 101166210678822) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407194837147) (lf 8633941012189639344172) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925158) (lf 8634103157169387765832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118761551593620) (lf 5903624713299868942348) (lf 118761551593620) (lf 118761551593620)) (node (lf 3260711) (lf 999917876880851032) (lf 3260711) (lf 3260711))) (node (node (lf 12953329809) (lf 8855337974269622157364) (lf 12953329809) (lf 12953329809)) (node (lf 1581121) (lf 128657088397396) (lf 1581121) (lf 1581121)) (node (lf 6510329888) (lf 891789699013197836) (lf 6510329888) (lf 6510329888)) (lf 1035922481355735084))) (node (node (node (lf 80999653353768227677749252) (lf 1117018060974129252) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053944579064430763) (lf 8486484158687564480566) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 40136939708425) (lf 972854491231649800) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857655943338) (lf 891813891624452122) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 10182836931262867980292) (lf 1008892084881113116) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557187619) (lf 8265096213702441074752) (lf 3557187619) (lf 3557187619)) (node (lf 13893214409) (lf 91266444738568) (lf 13893214409) (lf 13893214409)) (node (lf 136905708208312) (lf 972868785957175334) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 18143888187405) (lf 9150539918246993887276) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622837) (lf 8855392030659290234956) (lf 16711622837) (lf 16711622837)) (node (lf 53332287332425) (lf 8781325796003048243212) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309887) (lf 8781623061066245931070) (lf 3309887) (lf 3309887))) (node (node (lf 12013887651) (lf 9150539922645040398388) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 1053967664244621398) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 7305631310497920057364) (lf 15369789603) (lf 15369789603)) (lf 864791193073483830)))) (node (node (node (node (lf 1204357) (lf 1116998268757737483) (lf 1204357) (lf 1204357)) (node (lf 125906229436549) (lf 126455917625396) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115943860034904068) (lf 9150666044325327929434) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892455) (lf 882786897804951572) (lf 1892455) (lf 1892455))) (node (node (lf 1187975) (lf 9150359765465805717532) (lf 1187975) (lf 1187975)) (node (lf 11611185293) (lf 9150666024534118629430) (lf 11611185293) (lf 11611185293)) (node (lf 99740291233317385855918090) (lf 765694402843820040) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1080995317645164718) (lf 891813892027105312) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 84023517546408279781031942) (lf 8634112140179386712092) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973740197) (lf 9150666030031676768320) (lf 101716973740197) (lf 101716973740197)) (node (lf 1080987069697294480) (lf 122058139484168) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 3211535) (lf 972878686393663536) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 8855491092258906521644) (lf 4228112407) (lf 4228112407)) (node (lf 1532085) (lf 9150621000632472748108) (lf 1532085) (lf 1532085)) (node (lf 122610245066907) (lf 7010510422517748121612) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309929) (lf 1071965570348154950) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2483134469) (lf 1008922873824018516) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 8412616117599299239990) (lf 127005875364007) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 8855473108646722584676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108012517094375590) (lf 891813891356016662) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3288473609) (lf 8855256896282189807644) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 9150539925943575281722) (lf 16040468655) (lf 16040468655)) (node (lf 1679437) (lf 84669374873608) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 7231979450987862016036) (lf 2023651) (lf 2023651))) (node (node (lf 118757994446996) (lf 7822239236948668891180) (lf 118757994446996) (lf 118757994446996)) (node (lf 105015777091751) (lf 1053952271081717832) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972254741) (lf 999907975236206600) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244315) (lf 909834889216999492) (lf 3244315) (lf 3244315))) (node (node (lf 53328528777233) (lf 7379562419573154644020) (lf 53328528777233) (lf 53328528777233)) (node (lf 11732417495893935505438) (lf 9150593983432754987092) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025195727) (lf 999900281742016524) (lf 123710025195727) (lf 123710025195727)) (lf 900805696441352220))) (node (node (node (lf 1630343) (lf 1117012563415990362) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 8486457137089800208438) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113812943986883) (lf 666609712007053320) (lf 113812943986883) (lf 113812943986883)) (node (lf 1925227) (lf 7231844337501482516506) (lf 1925227) (lf 1925227))) (node (node (lf 10403111059) (lf 7822338307344378200092) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 7822320312737077985344) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449731143) (lf 855774093314916360) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 855775195645329446) (lf 16577781943) (lf 16577781943))) (node (node (lf 120407194820755) (lf 900814489246040108) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653868811560468630) (lf 8634112164368642523208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65427317907527) (lf 6493920523659648335884) (lf 65427317907527) (lf 65427317907527)) (node (lf 3195179) (lf 130854232637544) (lf 3195179) (lf 3195179))) (node (node (lf 8265006124671624773776) (lf 918833285802065972) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738289045536) (lf 1026940568519524438) (lf 35738289045536) (lf 35738289045536)) (node (lf 123710025179297) (lf 999876090070286348) (lf 123710025179297) (lf 123710025179297)) (lf 819754091852234763))) (node (node (node (lf 112709673787525) (lf 15436144742) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131685) (lf 8634085132875273601078) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745221) (lf 675621309442588680) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856929895) (lf 8191210137324945391642) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14295408787) (lf 1080949679992782876) (lf 14295408787) (lf 14295408787)) (node (lf 12282405043) (lf 116561118134336) (lf 12282405043) (lf 12282405043)) (node (lf 16174932169) (lf 891806189405683720) (lf 16174932169) (lf 16174932169)) (node (lf 3195139) (lf 909828291207708714) (lf 3195139) (lf 3195139))) (node (node (lf 17594132365324) (lf 1080958476085805100) (lf 17594132365324) (lf 17594132365324)) (node (lf 2039993) (lf 1026932871938097228) (lf 2039993) (lf 2039993)) (node (lf 123709622493385) (lf 828747003226963980) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211591) (lf 7969885260326791331908) (lf 3211591) (lf 3211591))) (node (node (lf 29140078338083) (lf 1080962874132316212) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624713411) (lf 1080990361923141718) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 7305658332095684329492) (lf 15772442819) (lf 15772442819)) (lf 954863182198259723))))) (node (node (node (node (node (lf 155653) (lf 1080963975187660854) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 8412724202890844700724) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235342531) (lf 1117024657037197398) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 7969786154746709934100) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 918828892453707908) (lf 16643981319) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26391299309580) (lf 8634103147273783115830) (lf 26391299309580) (lf 26391299309580)) (node (lf 119310502125765) (lf 882786895388639240) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507192090855) (lf 8781541976481743814682) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14295474325) (lf 8412724189696705167388) (lf 14295474325) (lf 14295474325)) (node (lf 12282388643) (lf 12885606464) (lf 12282388643) (lf 12282388643)) (node (lf 16175079629) (lf 855780690384781320) (lf 16175079629) (lf 16175079629)) (node (lf 3318163) (lf 7969849217236121141290) (lf 3318163) (lf 3318163))) (node (node (lf 88521223348365) (lf 8412724198492798189612) (lf 88521223348365) (lf 88521223348365)) (node (lf 34088820293658) (lf 8412724216084984234060) (lf 34088820293658) (lf 34088820293658)) (node (lf 136904298930377) (lf 8781343810401557757964) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162443) (lf 999906876395864132) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597575) (lf 109960223178824) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 136351522422836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377182403) (lf 8855464099248444571744) (lf 125908377182403) (lf 125908377182403)) (node (lf 4353927054535982596166) (lf 909808495569223700) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 1433735) (lf 8486313007608072929308) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 7822320309438543102010) (lf 4228259887) (lf 4228259887)) (node (lf 129206375243971) (lf 909809593067159560) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129789796400) (lf 8191210140623480274976) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 819742003734659206) (lf 128653330300956) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416622741) (lf 954873077937373256) (lf 12416622741) (lf 12416622741)) (node (lf 6107619411) (lf 999903577189629960) (lf 6107619411) (lf 6107619411)) (node (lf 3178773) (lf 882802290967740464) (lf 3178773) (lf 3178773))) (node (node (lf 12819112095) (lf 136350985551916) (lf 12819112095) (lf 12819112095)) (node (lf 1581213) (lf 1026937269984608340) (lf 1581213) (lf 1581213)) (node (lf 122060489179290) (lf 747674510937079820) (lf 122060489179290) (lf 122060489179290)) (node (lf 3285391) (lf 1071978764487688286) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 1117009263874179083) (lf 11074183301) (lf 11074183301)) (node (lf 12416589989) (lf 7822338321638029361206) (lf 12416589989) (lf 12416589989)) (node (lf 1630279) (lf 128658162139236) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 8191210135125922136086) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879587985) (lf 9150449837458353291292) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 12482953274) (lf 16040452263) (lf 16040452263)) (node (lf 5167939596) (lf 855771894291628040) (lf 5167939596) (lf 5167939596)) (node (lf 1728691) (lf 972867686445547556) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 8855256905078282829868) (lf 1269787) (lf 1269787)) (node (lf 105015642841239) (lf 119860189937736) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307530437) (lf 999917870841004040) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211553) (lf 909835988728627270) (lf 3211553) (lf 3211553))) (node (node (lf 10625756967207516225552) (lf 105565196386356) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 105015911309471) (lf 125358553464916) (lf 105015911309471) (lf 105015911309471)) (node (lf 1008928926708908190) (lf 855760901994168332) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 1080949681536499740))) (node (node (node (lf 1188989885118226438) (lf 1035951068658057312) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 129205167038635) (lf 1008906378532274230) (lf 129205167038635) (lf 129205167038635)) (node (lf 8486430125394151096454) (lf 747674506507681800) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 58830449360938) (lf 7305658335394219212826) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 7748434236364146507923) (lf 954848888681562140) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 9150485886046581620800) (lf 12953460881) (lf 12953460881)) (node (lf 1958095) (lf 90166933094408) (lf 1958095) (lf 1958095)) (node (lf 8121139304) (lf 7453376409769309945894) (lf 8121139304) (lf 8121139304))) (node (node (lf 981886983952629915) (lf 109962706092076) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 136902151184567) (lf 9150639012831959007304) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777753) (lf 7453151215494289850380) (lf 1777753) (lf 1777753)) (node (lf 3211569) (lf 8781532989073698357310) (lf 3211569) (lf 3211569))) (node (node (lf 11208532131) (lf 9150503893848021368884) (lf 11208532131) (lf 11208532131)) (node (lf 106115691389089) (lf 1026943867054456918) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913040483) (lf 828747003763834900) (lf 6913040483) (lf 6913040483)) (lf 1026919680147488820)))) (node (node (node (node (lf 286731) (lf 900822189115768890) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 9150593965840568942644) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336097181763) (lf 123159932829786) (lf 42336097181763) (lf 42336097181763)) (node (lf 57181383196708) (lf 1071957876316946452) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 253963) (lf 7379472334386467536924) (lf 253963) (lf 253963)) (node (lf 11879686315) (lf 8634112154473037873206) (lf 11879686315) (lf 11879686315)) (node (lf 1663051) (lf 999880487445102600) (lf 1663051) (lf 1663051)) (node (lf 132507192058031) (lf 738678306798600224) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670533) (lf 9150593952646429409308) (lf 117108525670533) (lf 117108525670533)) (node (lf 6863008549520194945170) (lf 8634103152771341254720) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101141137) (lf 972874282441244680) (lf 15101141137) (lf 15101141137)) (node (lf 3260681) (lf 882798992432857130) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 123156845821996) (lf 2214846491) (lf 2214846491)) (node (lf 12819325083) (lf 9150593979034708475980) (lf 12819325083) (lf 12819325083)) (node (lf 1117015867454554312) (lf 7305631306099873546252) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293515) (lf 909835983359918150) (lf 3293515) (lf 3293515)))) (node (node (node (lf 873787397950718084) (lf 1080973870792310856) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745419427) (lf 7379562420672666271798) (lf 11745419427) (lf 11745419427)) (node (lf 117111478853765) (lf 126458870415456) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805726941383) (lf 7010456384819777716246) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695919) (lf 98966515908636) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 9150485882748046737466) (lf 7449468971) (lf 7449468971)) (node (lf 129207314800843) (lf 1071939182068416520) (lf 129207314800843) (lf 129207314800843)) (node (lf 974947) (lf 7969885240535582031904) (lf 974947) (lf 974947))) (node (node (lf 14563942551) (lf 7084360466799689891884) (lf 14563942551) (lf 14563942551)) (node (lf 34638307581975) (lf 8634031099575349706824) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916691) (lf 909834881834975240) (lf 14295916691) (lf 14295916691)) (node (lf 3211543) (lf 882809992917844030) (lf 3211543) (lf 3211543))) (node (node (lf 14966579355) (lf 8264961099116549947444) (lf 14966579355) (lf 14966579355)) (node (lf 864793395117523100) (lf 1117009263874195540) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 53332690034775) (lf 7453250294686092181516) (lf 53332690034775) (lf 53332690034775)) (lf 3187075))) (node (node (node (lf 1105927) (lf 125353386082390) (lf 1105927) (lf 1105927)) (node (lf 12349391012) (lf 8486421108292781178934) (lf 12349391012) (lf 12349391012)) (node (lf 56630687899719) (lf 9150639029324633423974) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642341) (lf 7969885235038023893014) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1543675923) (lf 8265042150715703230492) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622125) (lf 125356808634426) (lf 35737416622125) (lf 35737416622125)) (node (lf 13758931085) (lf 972865486348091400) (lf 13758931085) (lf 13758931085)) (node (lf 8121147479) (lf 909828290939273254) (lf 8121147479) (lf 8121147479))) (node (node (lf 85232590831888008332066826) (lf 9150422824656682041388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322647) (lf 9150593976835685220424) (lf 135802505322647) (lf 135802505322647)) (node (lf 118761551708308) (lf 130849266532360) (lf 118761551708308) (lf 118761551708308)) (node (lf 3162407) (lf 1071965575314260038) (lf 3162407) (lf 3162407))) (node (node (lf 10805813393) (lf 8265042163909842763828) (lf 10805813393) (lf 10805813393)) (node (lf 864796144299262110) (lf 126458065109076) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690018337) (lf 7453376395475658784780) (lf 53332690018337) (lf 53332690018337)) (lf 819749699241558060))) (node (node (node (lf 614411) (lf 15033171979) (lf 614411) (lf 614411)) (node (lf 129205167022243) (lf 1080963973643943990) (lf 129205167022243) (lf 129205167022243)) (node (lf 1646665) (lf 882782497342062600) (lf 1646665) (lf 1646665)) (node (lf 129207851638955) (lf 8191120065332397817882) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 29139004465157) (lf 8855392004271011168284) (lf 29139004465157) (lf 29139004465157)) (node (lf 1466419) (lf 9150503900445091135552) (lf 1466419) (lf 1466419)) (node (lf 14966972615) (lf 891803990382395400) (lf 14966972615) (lf 14966972615)) (node (lf 16712122584) (lf 8781541983078813581350) (lf 16712122584) (lf 16712122584))) (node (node (lf 18143888236565) (lf 954857684774584364) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526453) (lf 136352864600136) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348809) (lf 8781316788803793485836) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162431) (lf 8781541996272953114686) (lf 3162431) (lf 3162431))) (node (node (lf 11476983971) (lf 8412670159695316156468) (lf 11476983971) (lf 11476983971)) (node (lf 12953460897) (lf 1117015860944044118) (lf 12953460897) (lf 12953460897)) (node (lf 15504023779) (lf 693635713455046676) (lf 15504023779) (lf 15504023779)) (lf 1116991671687872523)))) (node (node (node (node (lf 548899) (lf 12482723851) (lf 548899) (lf 548899)) (node (lf 12148056197) (lf 9150611980239078457396) (lf 12148056197) (lf 12148056197)) (node (lf 55531042054213) (lf 126458467762266) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909249589412) (lf 855765300040679444) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 647199) (lf 8486276978811053899804) (lf 647199) (lf 647199)) (node (lf 11611234445) (lf 8855491097756464660534) (lf 11611234445) (lf 11611234445)) (node (lf 58829979607107) (lf 720658405899026440) (lf 58829979607107) (lf 58829979607107)) (node (lf 1080995317913796782) (lf 765699904562872352) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10256632915856606773254) (lf 8855464061865049227292) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557179412) (lf 126456722931776) (lf 3557179412) (lf 3557179412)) (node (lf 1008919579920498832) (lf 108863999754248) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3195149) (lf 8781650071668893925418) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 8855473077860397006892) (lf 2080595991) (lf 2080595991)) (node (lf 105015911211163) (lf 9150611993433217990732) (lf 105015911211163) (lf 105015911211163)) (node (lf 51683154083866) (lf 7969732107153134878732) (lf 51683154083866) (lf 51683154083866)) (node (lf 3342687) (lf 8781623065464292442182) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483101701) (lf 1035940073541779532) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 7822320307239519846454) (lf 15503581351) (lf 15503581351)) (node (lf 125907840311429) (lf 131956428636256) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846534) (lf 720658410730946582) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 2214731789) (lf 8412535038512355262492) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 8265096210403906191418) (lf 11879702699) (lf 11879702699)) (node (lf 1053962173398221003) (lf 891797393312530440) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 811059) (lf 7969759141945038684196) (lf 811059) (lf 811059))) (node (node (lf 14564139157) (lf 8855247897879028072492) (lf 14564139157) (lf 14564139157)) (node (lf 531454995955236886) (lf 1008916274136924232) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 1744981) (lf 1071964470836232200) (lf 1744981) (lf 1744981)) (node (lf 3326231) (lf 104465953521726) (lf 3326231) (lf 3326231))) (node (node (lf 8191210140627843104918) (lf 9150404814656219037748) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356244511) (lf 8486511196778003169364) (lf 35738356244511) (lf 35738356244511)) (node (lf 105784551419033653416149022) (lf 891813890684928012) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 136348502523915))) (node (node (node (lf 581639) (lf 1106006) (lf 581639) (lf 581639)) (node (lf 58826892337187) (lf 954863182332723254) (lf 58826892337187) (lf 58826892337187)) (node (lf 98531217785703672605851654) (lf 9150666053121420951658) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282160193960349040712) (lf 999881587628425238) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10403094675) (lf 8855337961075482624028) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446929) (lf 9150666026733141884986) (lf 62126769446929) (lf 62126769446929)) (node (lf 6375989323) (lf 765702099425329160) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 1071957877524906022) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407060603027) (lf 9150449846254446313516) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651925142) (lf 8855464086054305038408) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775721031) (lf 6051198665889813790732) (lf 52232775721031) (lf 52232775721031)) (node (lf 3309863) (lf 118759604682840) (lf 3309863) (lf 3309863))) (node (node (lf 15100813457) (lf 9150485879449511854132) (lf 15100813457) (lf 15100813457)) (node (lf 35738356162593) (lf 9150666041026793046100) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332622901280) (lf 8781541968785162420236) (lf 53332622901280) (lf 53332622901280)) (lf 1116987274648551468))) (node (node (node (lf 81000833945388945089052676) (lf 15301640203) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053944578930204834) (lf 119858981978166) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57730333745223) (lf 999876089398525960) (lf 57730333745223) (lf 57730333745223)) (node (lf 129207784521898) (lf 909828290133966874) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10182981046450943836164) (lf 1026906483659030556) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3557187603) (lf 8486457142587358347328) (lf 3557187603) (lf 3557187603)) (node (lf 15101190349) (lf 1071947978161569800) (lf 15101190349) (lf 15101190349)) (node (lf 16711876792) (lf 999890383721447462) (lf 16711876792) (lf 16711876792))) (node (node (lf 17594132414484) (lf 116559775957036) (lf 17594132414484) (lf 17594132414484)) (node (lf 1581241) (lf 9150539935839179931724) (lf 1581241) (lf 1581241)) (node (lf 66526963769429) (lf 6125012663782550487052) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 999903577860980798) (lf 3350935) (lf 3350935))) (node (node (lf 15235113123) (lf 116560312827956) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 1080989262411497558) (lf 5033730115) (lf 5033730115)) (node (lf 15772475619) (lf 7969714097152671875092) (lf 15772475619) (lf 15772475619)) (lf 900819990092513334)))) (node (node (node (node (lf 1335429) (lf 12886007872) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 9150639001836842729524) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853827) (lf 131956025983066) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616135) (lf 7453376399873705295892) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1302673) (lf 94568469331996) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 131953610063926) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99740291233317385788735498) (lf 792716001010696200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1076488969238724782) (lf 972878685319921696) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10671546515) (lf 8855473069064303984668) (lf 10671546515) (lf 10671546515)) (node (lf 12148170917) (lf 131954281152576) (lf 12148170917) (lf 12148170917)) (node (lf 1080987069563076752) (lf 12348882952) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 3244303) (lf 101166881767472) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 9150638997438796218412) (lf 6375596055) (lf 6375596055)) (node (lf 1532077) (lf 9150639015030982262860) (lf 1532077) (lf 1532077)) (node (lf 122610245001371) (lf 7231871351402665394188) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342697) (lf 972888577166475338) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4630683653) (lf 1026937272333533268) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 8486403093894271664182) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 9150621013826612281444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720617126) (lf 909828289865531414) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3288604689) (lf 9150404801462079504412) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 116560715481146) (lf 11745452199) (lf 11745452199)) (node (lf 42336231399437) (lf 747685501624123400) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 7305766427282834440228) (lf 2023635) (lf 2023635))) (node (node (lf 972878685320429716) (lf 819749695953223724) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015777091735) (lf 1080973869248593992) (lf 105015777091735) (lf 105015777091735)) (node (lf 48384216547396) (lf 108858631045128) (lf 48384216547396) (lf 48384216547396)) (node (lf 3277083) (lf 972885284000301124) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293661) (lf 7527136372163099492404) (lf 53330676293661) (lf 53330676293661)) (node (lf 11732412989545260630046) (lf 123159530176596) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195679) (lf 101164465848332) (lf 123710025195679) (lf 123710025195679)) (lf 918820094950866972))) (node (node (node (lf 1188959098322862084) (lf 1117012562409111563) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884532267569981440010) (lf 8634031089679745056822) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 127007083520195) (lf 675616911396012040) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076604459) (lf 7305631313796454940698) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013723795) (lf 8633995046589074866204) (lf 12013723795) (lf 12013723795)) (node (lf 12953460911) (lf 900825484362317888) (lf 12953460911) (lf 12953460911)) (node (lf 7449862223) (lf 882795691481792520) (lf 7449862223) (lf 7449862223)) (node (lf 136356019617974) (lf 8781505954281794551846) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 120409073901723) (lf 8265042159511796252716) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416639157) (lf 8855473093253559795784) (lf 12416639157) (lf 12416639157)) (node (lf 52232641372183) (lf 828743704692031500) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244331) (lf 7305793463174249873470) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 8265060178308352278580) (lf 1335331) (lf 1335331)) (node (lf 4362469408) (lf 1035947767908483158) (lf 4362469408) (lf 4362469408)) (node (lf 15101321377) (lf 8781650055176219508748) (lf 15101321377) (lf 15101321377)) (lf 837768490630152203))) (node (node (node (lf 774704907479523460) (lf 15435874315) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055131661) (lf 8855446061760190873654) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166948361) (lf 693635708220506120) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503521126143666995246) (lf 8781505947684724785178) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 117108525670547) (lf 1116978477548617756) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550840499) (lf 1008911876090413120) (lf 12550840499) (lf 12550840499)) (node (lf 16175079631) (lf 909820588183601160) (lf 16175079631) (lf 16175079631)) (node (lf 3227907) (lf 972878685991010346) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397517) (lf 1116987273641639980) (lf 88521223397517) (lf 88521223397517)) (node (lf 1531963) (lf 1035940071327055948) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 7231817308207136849932) (lf 15101272277) (lf 15101272277)) (node (lf 3227975) (lf 891820485338775620) (lf 3227975) (lf 3227975))) (node (node (lf 55528894275619) (lf 1116991671688151092) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161584323) (lf 1117019159478976598) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 747678908983590932) (lf 15772442787) (lf 15772442787)) (lf 100064618528822))))) (node (node (node (node (node (lf 286725) (lf 1116992772206690358) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 8486511179185817124916) (lf 11611185315) (lf 11611185315)) (node (lf 14161633475) (lf 16107044950) (lf 14161633475) (lf 14161633475)) (node (lf 57181383442500) (lf 792714905257377812) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 253969) (lf 16644104312) (lf 253969) (lf 253969)) (node (lf 24741830492172) (lf 8855464076158700388406) (lf 24741830492172) (lf 24741830492172)) (node (lf 14564270279) (lf 891794094777597960) (lf 14564270279) (lf 14564270279)) (node (lf 132507192090831) (lf 972862188887408666) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12147925125) (lf 8486511165991677591580) (lf 12147925125) (lf 12147925125)) (node (lf 12282388627) (lf 119859653066816) (lf 12282388627) (lf 12282388627)) (node (lf 15101173905) (lf 882802288551657480) (lf 15101173905) (lf 15101173905)) (node (lf 3178761) (lf 855777394668585002) (lf 3178761) (lf 3178761))) (node (node (lf 10805813389) (lf 8486511174787770613804) (lf 10805813389) (lf 10805813389)) (node (lf 34088820228122) (lf 8486511192379956658252) (lf 34088820228122) (lf 34088820228122)) (node (lf 15101272265) (lf 6493974566855176880140) (lf 15101272265) (lf 15101272265)) (node (lf 3195211) (lf 1071964470836527172) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335443) (lf 1008916276754251848) (lf 1335443) (lf 1335443)) (node (lf 10847144912192639614982) (lf 8855274924974350483510) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747322053) (lf 9150612004428334268512) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143526599) (lf 972858890352525332) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695879) (lf 8633886960198017777692) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 8265042167208377647162) (lf 7449485359) (lf 7449485359)) (node (lf 129207314784459) (lf 972859988789870600) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584153648) (lf 855771897110446112) (lf 7584153648) (lf 7584153648))) (node (node (lf 10805764245) (lf 9150666010240467468316) (lf 10805764245) (lf 10805764245)) (node (lf 12148056213) (lf 8265096218100487585864) (lf 12148056213) (lf 12148056213)) (node (lf 5839151171) (lf 104460584468488) (lf 5839151171) (lf 5839151171)) (node (lf 3195157) (lf 7969885249331675054128) (lf 3195157) (lf 3195157))) (node (node (lf 14966595743) (lf 7379517383576880857140) (lf 14966595743) (lf 14966595743)) (node (lf 1482925) (lf 1035944469373567060) (lf 1482925) (lf 1482925)) (node (lf 120410617757850) (lf 8781397853597086302220) (lf 120410617757850) (lf 120410617757850)) (lf 3309935))) (node (node (node (lf 13221666949) (lf 14228185172) (lf 13221666949) (lf 13221666949)) (node (lf 101166882275492) (lf 918834385313693750) (lf 101166882275492) (lf 101166882275492)) (node (lf 47833655337027) (lf 9150666049822886068324) (lf 47833655337027) (lf 47833655337027)) (node (lf 66528037642343) (lf 7305793441184017317910) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1319057) (lf 105563585773596) (lf 1319057) (lf 1319057)) (node (lf 16040583343) (lf 9150593969139103825978) (lf 16040583343) (lf 16040583343)) (node (lf 13758980293) (lf 882793492458504200) (lf 13758980293) (lf 13758980293)) (node (lf 135255098540210) (lf 7305676356389798494246) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 50031738724379) (lf 9150404810258172526636) (lf 50031738724379) (lf 50031738724379)) (node (lf 100617327796375) (lf 8486511190180933402696) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 118754235842568) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244321) (lf 972886383511928902) (lf 3244321) (lf 3244321))) (node (node (lf 10805829789) (lf 7527172400960118521908) (lf 10805829789) (lf 10805829789)) (node (lf 7084410014100092207262) (lf 8634112170965712289876) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123160269275294) (lf 8781505939988143390732) (lf 123160269275294) (lf 123160269275294)) (lf 1116978478555529244))) (node (node (node (lf 106507) (lf 1117015861950873696) (lf 106507) (lf 106507)) (node (lf 102816082649251) (lf 1026920777310191670) (lf 102816082649251) (lf 102816082649251)) (node (lf 1035937878814244998) (lf 765688905285599240) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407411962059) (lf 747682207518474266) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1220629) (lf 8265096193911231774748) (lf 1220629) (lf 1220629)) (node (lf 16174817457) (lf 109964048269376) (lf 16174817457) (lf 16174817457)) (node (lf 13893198023) (lf 792724797103849480) (lf 13893198023) (lf 13893198023)) (node (lf 8121139288) (lf 7969885243834116915238) (lf 8121139288) (lf 8121139288))) (node (node (lf 981886983818403986) (lf 8855355984270085161004) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515703) (lf 128656283091016) (lf 1515703) (lf 1515703)) (node (lf 53332287348821) (lf 7969660049559096819724) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244337) (lf 7969885257028256448574) (lf 3244337) (lf 3244337))) (node (node (lf 11476967587) (lf 112162266251316) (lf 11476967587) (lf 11476967587)) (node (lf 106115691323553) (lf 1035951066443415638) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181475939) (lf 7231817312605183361044) (lf 7181475939) (lf 7181475939)) (lf 1035926879402246196)))) (node (node (node (node (lf 548875) (lf 102263641784378) (lf 548875) (lf 548875)) (node (lf 125906229436579) (lf 123157382692916) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505150531) (lf 8486529214475047567450) (lf 55530505150531) (lf 55530505150531)) (node (lf 125909316706469) (lf 7231979442191768993812) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 385035) (lf 7527046286976412385308) (lf 385035) (lf 385035)) (node (lf 97318390292621) (lf 8855473083357955145782) (lf 97318390292621) (lf 97318390292621)) (node (lf 50033081294923) (lf 81370839941128) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407411994831) (lf 7305658338692754096160) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 117110136283269) (lf 123155772080156) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 9150611986836148224064) (lf 1482805) (lf 1482805)) (node (lf 16174882961) (lf 96764002959368) (lf 16174882961) (lf 16174882961)) (node (lf 3293449) (lf 7969885246033140170794) (lf 3293449) (lf 3293449))) (node (node (lf 2214846487) (lf 8855464070661142249516) (lf 2214846487) (lf 2214846487)) (node (lf 12550824107) (lf 123158993305676) (lf 12550824107) (lf 12550824107)) (node (lf 1794139) (lf 7969714092754625363980) (lf 1794139) (lf 1794139)) (node (lf 3342667) (lf 8781560015069509140550) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1089541) (lf 13422878792) (lf 1089541) (lf 1089541)) (node (lf 12282290339) (lf 7822284278442500816950) (lf 12282290339) (lf 12282290339)) (node (lf 125907571875973) (lf 9150639026026098540640) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941351) (lf 7305604289999667413014) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 927837191354318982) (lf 7379517370382741323804) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243495) (lf 109963645616186) (lf 4228243495) (lf 4228243495)) (node (lf 129207314768067) (lf 720660604922314760) (lf 129207314768067) (lf 129207314768067)) (node (lf 974931) (lf 891800694129475616) (lf 974931) (lf 974931))) (node (node (lf 14564139159) (lf 8264952087519248678956) (lf 14564139159) (lf 14564139159)) (node (lf 65424633159703) (lf 8855392028460266979400) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698569923) (lf 972885277557686280) (lf 14698569923) (lf 14698569923)) (node (lf 3227927) (lf 891817192172601406) (lf 3227927) (lf 3227927))) (node (node (lf 12819095703) (lf 8412535051706494795828) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 14227783764) (lf 1564735) (lf 1564735)) (node (lf 53332690001999) (lf 7969759128750899150860) (lf 53332690001999) (lf 53332690001999)) (lf 3219847))) (node (node (node (lf 73735) (lf 126452897726550) (lf 73735) (lf 73735)) (node (lf 12349472934) (lf 8855355989767643299894) (lf 12349472934) (lf 12349472934)) (node (lf 56630687883331) (lf 9150666050922397696102) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454227529) (lf 8191246163922941165590) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812111379) (lf 8412616103305648078876) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446959) (lf 8855473085556978401338) (lf 62126769446959) (lf 62126769446959)) (node (lf 112713499443340) (lf 999887084514967560) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147447) (lf 972878685722574886) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590957989897410068490) (lf 8265006130714777223212) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135801968320663) (lf 123158724870216) (lf 135801968320663) (lf 135801968320663)) (node (lf 972894631594852500) (lf 5534689831825006821388) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3211559) (lf 972888582535184458) (lf 3211559) (lf 3211559))) (node (node (lf 12953329821) (lf 8412616116499787612212) (lf 12953329821) (lf 12953329821)) (node (lf 864796144030826654) (lf 8855491114249139077204) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510329944) (lf 7969885229540465754124) (lf 6510329944) (lf 6510329944)) (lf 94567060389932))) (node (node (node (lf 1155085) (lf 1035953267681312868) (lf 1155085) (lf 1155085)) (node (lf 837765199746654370) (lf 1116992771199778870) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 48933166964805) (lf 891789696731021320) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857656139978) (lf 855785094605422618) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 46732801187861) (lf 9150539909450900865052) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 112163071557696) (lf 3691421747) (lf 3691421747)) (node (lf 16040714439) (lf 909818389160312840) (lf 16040714439) (lf 16040714439)) (node (lf 16712122552) (lf 909818391173873702) (lf 16712122552) (lf 16712122552))) (node (node (lf 18143888236557) (lf 8486457131592242069548) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515701) (lf 954875276960628812) (lf 1515701) (lf 1515701)) (node (lf 66526963769431) (lf 7305586270103599759372) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244351) (lf 8191327250706466537534) (lf 3244351) (lf 3244351))) (node (node (lf 12013854883) (lf 8486457135990288580660) (lf 12013854883) (lf 12013854883)) (node (lf 106115288670369) (lf 15033172054) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772459235) (lf 828750302298767380) (lf 15772459235) (lf 15772459235)) (lf 12080701492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562176667712) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 125356405981236) (lf 15369412773) (lf 15369412773)) (node (lf 55531042086981) (lf 9150639022727563657306) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909249589412) (lf 8781505944386189901844) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 647215) (lf 8633850931400998748188) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 9150639002936354357302) (lf 97318390243469) (lf 97318390243469)) (node (lf 99739700883462732043010058) (lf 738672804676943880) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8855513644349823500462) (lf 7305703374689027883040) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10256777031044682629126) (lf 9150611967044938924060) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 29140413874196) (lf 9150639008433912496192) (lf 29140413874196) (lf 29140413874196)) (node (lf 1080977173958426768) (lf 111063023042568) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 3244301) (lf 1071950177185366058) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 9150620983040286703660) (lf 4228112411) (lf 4228112411)) (node (lf 855786745484361882) (lf 125358016593996) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 50033282596890) (lf 738667311682322444) (lf 50033282596890) (lf 50033282596890)) (node (lf 3178857) (lf 999907975907491910) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630585349) (lf 116557292945492) (lf 4630585349) (lf 4630585349)) (node (lf 15503646887) (lf 900819986804178998) (lf 15503646887) (lf 15503646887)) (node (lf 125908377182341) (lf 136354475212896) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846502) (lf 7305658333195195957270) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3288473613) (lf 8486322014807327686684) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 8486457139288823463994) (lf 11879702695) (lf 11879702695)) (node (lf 1053962173263995074) (lf 909811792090447880) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 679987) (lf 7969786163542802956324) (lf 679987) (lf 679987))) (node (node (lf 14564139169) (lf 9150395803058917769260) (lf 14564139169) (lf 14564139169)) (node (lf 105015777091763) (lf 1026930672914841672) (lf 105015777091763) (lf 105015777091763)) (node (lf 48933972369429) (lf 909835981346619400) (lf 48933972369429) (lf 48933972369429)) (node (lf 3162395) (lf 1071961177267748926) (lf 3162395) (lf 3162395))) (node (node (lf 1318945) (lf 100067638165556) (lf 1318945) (lf 1318945)) (node (lf 35738356211759) (lf 8634085149367948017748) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913153249393756454942) (lf 909828289194442764) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 810733698323546123))) (node (node (node (lf 1237127) (lf 704523) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 8265096208204882935862) (lf 58827831877675) (lf 58827831877675)) (node (lf 98531217821735768226848774) (lf 136355146301546) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282196222757368004680) (lf 6272613645666841002010) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 12013707411) (lf 9150485866255372320796) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 131953878499386) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731147) (lf 792723697592205320) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 7231979452087373643814) (lf 16712130791) (lf 16712130791))) (node (node (lf 120409073885339) (lf 105564659515436) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076626847213796245654) (lf 9150611991234194735176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232775720983) (lf 6124985642184786214924) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326247) (lf 1071975470918910040) (lf 3326247) (lf 3326247))) (node (node (lf 15101075617) (lf 109963242962996) (lf 15101075617) (lf 15101075617)) (node (lf 4362584112) (lf 131955623329876) (lf 4362584112) (lf 4362584112)) (node (lf 6510280736) (lf 909804097522712588) (lf 6510280736) (lf 6510280736)) (lf 11543085067))) (node (node (node (lf 81000834017446539126980612) (lf 1080990363466727526) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053944579064422562) (lf 8412724203990356328502) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 48933166964745) (lf 76972793364488) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071985919098699946) (lf 972878684917268506) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10537312403) (lf 1035913683047989276) (lf 10537312403) (lf 10537312403)) (node (lf 3959873587) (lf 8855392024062220468288) (lf 3959873587) (lf 3959873587)) (node (lf 16174932173) (lf 792726996127137800) (lf 16174932173) (lf 16174932173)) (node (lf 3162371) (lf 8781650069469870669862) (lf 3162371) (lf 3162371))) (node (node (lf 17594132414476) (lf 1008900880974135340) (lf 17594132414476) (lf 17594132414476)) (node (lf 16711688377) (lf 116561923440716) (lf 16711688377) (lf 16711688377)) (node (lf 66526426865737) (lf 6272586616372495335436) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195205) (lf 1071961172301643838) (lf 3195205) (lf 3195205))) (node (node (lf 8338730055520019054755) (lf 1008905279020646452) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 1117018059967332438) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 720657311219318804) (lf 15504007363) (lf 15504007363)) (lf 954863182198259719)))) (node (node (node (node (lf 1597573) (lf 12885426187) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 128654940913716) (lf 1368103) (lf 1368103)) (node (lf 125907571876035) (lf 136354072559706) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616103) (lf 7969885233938512265236) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433745) (lf 7379508363183486566428) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 136351656640566) (lf 1433647) (lf 1433647)) (node (lf 120410416455883) (lf 101165136265224) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 999900283084193824) (lf 1974385) (lf 1974385))) (node (node (lf 12282159251) (lf 9150620974244193681436) (lf 12282159251) (lf 12282159251)) (node (lf 12148170901) (lf 136352327729216) (lf 12148170901) (lf 12148170901)) (node (lf 1728595) (lf 882809985133166600) (lf 1728595) (lf 1728595)) (node (lf 3260687) (lf 7305766433879904206896) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 128654404042796) (lf 6375858207) (lf 6375858207)) (node (lf 1532061) (lf 9150666036628746534988) (lf 1532061) (lf 1532061)) (node (lf 120410684874907) (lf 7305658327697637818380) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162479) (lf 1071967769371410506) (lf 3162479) (lf 3162479)))) (node (node (node (lf 10000375941) (lf 1035944471588290644) (lf 10000375941) (lf 10000375941)) (node (lf 11879637157) (lf 8855337975369133785142) (lf 11879637157) (lf 11879637157)) (node (lf 8412670170696942895236) (lf 126459138850916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870067985174806694) (lf 972878684648833046) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715085) (lf 100066027552796) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 1026922976333447226) (lf 12819226795) (lf 12819226795)) (node (lf 5167988804) (lf 765699900402040840) (lf 5167988804) (lf 5167988804)) (node (lf 2023603) (lf 8781505953182282924068) (lf 2023603) (lf 2023603))) (node (node (lf 118759605059732) (lf 8412535047308448284716) (lf 118759605059732) (lf 118759605059732)) (node (lf 135802505339063) (lf 1117002666804428872) (lf 135802505339063) (lf 135802505339063)) (node (lf 48384216547348) (lf 1071965570347876360) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293467) (lf 999906881764573252) (lf 3293467) (lf 3293467))) (node (node (lf 10625612834976808796176) (lf 864790090273521716) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691372719) (lf 8486529211176512684116) (lf 106115691372719) (lf 106115691372719)) (node (lf 123160269373646) (lf 7231979437793722482700) (lf 123160269373646) (lf 123160269373646)) (lf 954848891969896476))) (node (node (node (lf 9740205138888510980100) (lf 14630838362) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 8855392018564662329398) (lf 129204361732267) (lf 129204361732267)) (node (lf 127007486189767) (lf 693631310173929480) (lf 127007486189767) (lf 127007486189767)) (node (lf 60480320979018) (lf 7969714100451206758426) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 14161207443) (lf 8855355975473992138780) (lf 14161207443) (lf 14161207443)) (node (lf 16174686383) (lf 8265042170506912530496) (lf 16174686383) (lf 16174686383)) (node (lf 1695947) (lf 891802890870751240) (lf 1695947) (lf 1695947)) (node (lf 2039929) (lf 7305793449980110340134) (lf 2039929) (lf 2039929))) (node (node (lf 120409073868947) (lf 8486403088396713525292) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639157) (lf 9150620998433449492552) (lf 12416639157) (lf 12416639157)) (node (lf 4353854988144777773126) (lf 7010429357724455305228) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3260715) (lf 7453367415764194721854) (lf 3260715) (lf 3260715))) (node (node (lf 2617548835) (lf 8412634130898297126964) (lf 2617548835) (lf 2617548835)) (node (lf 12953575609) (lf 1080983764853276758) (lf 12953575609) (lf 12953575609)) (node (lf 15101272225) (lf 1071933684510949388) (lf 15101272225) (lf 15101272225)) (lf 900818890580885556))) (node (node (node (lf 918820095555379332) (lf 15704342539) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 24741897609229) (lf 9150593966940080570422) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 720657306387382280) (lf 57729259970569) (lf 57729259970569)) (node (lf 110620845065368920025317422) (lf 7305793443383040573466) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136283283) (lf 10469687324) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 1026926274868330560) (lf 12148170915) (lf 12148170915)) (node (lf 15101173961) (lf 972870983906312200) (lf 15101173961) (lf 15101173961)) (node (lf 3252619) (lf 101166479114282) (lf 3252619) (lf 3252619))) (node (node (lf 10805813403) (lf 11543429164) (lf 10805813403) (lf 10805813403)) (node (lf 34638576115739) (lf 1080976068271849548) (lf 34638576115739) (lf 34638576115739)) (node (lf 136903762026697) (lf 7305604284502109274124) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260743) (lf 8781541999571487998020) (lf 3260743) (lf 3260743))) (node (node (lf 55528894341157) (lf 12080300084) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235326147) (lf 15435874390) (lf 15235326147) (lf 15235326147)) (node (lf 8634112179769926238370) (lf 7969759133148945661972) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1008906378532012043))))) (node (node (node (node (node (lf 548869) (lf 12214255623) (lf 548869) (lf 548869)) (node (lf 12148056227) (lf 8634085131775761973300) (lf 12148056227) (lf 12148056227)) (node (lf 15235375299) (lf 16643981398) (lf 15235375299) (lf 15235375299)) (node (lf 57181383442468) (lf 891813891221798932) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 385041) (lf 16643981323) (lf 385041) (lf 385041)) (node (lf 26391299260428) (lf 9150611981338590085174) (lf 26391299260428) (lf 26391299260428)) (node (lf 14564270277) (lf 909808493555515400) (lf 14564270277) (lf 14564270277)) (node (lf 132507192090799) (lf 7010501426313609642016) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14295408773) (lf 8634085118581622439964) (lf 14295408773) (lf 14295408773)) (node (lf 12550824099) (lf 9150593972437638709312) (lf 12550824099) (lf 12550824099)) (node (lf 16174915729) (lf 891809487940616200) (lf 16174915729) (lf 16174915729)) (node (lf 3211529) (lf 8781505956480817807402) (lf 3211529) (lf 3211529))) (node (node (lf 720662262378037388) (lf 8634085127377715462188) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 32438948806682) (lf 8634085144969901506636) (lf 32438948806682) (lf 32438948806682)) (node (lf 16711950553) (lf 828750301761896460) (lf 16711950553) (lf 16711950553)) (node (lf 3244363) (lf 7969903275824812474438) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597587) (lf 1026930675263766600) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109417990) (lf 9150422830154240180278) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840344261) (lf 125359358771296) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526567) (lf 999880488116797460) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433759) (lf 8855247889082935050268) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 8486403096093294919738) (lf 3154468903) (lf 3154468903)) (node (lf 120410416439491) (lf 999881586956746760) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175194289) (lf 7305793446681575456800) (lf 16175194289) (lf 16175194289))) (node (node (lf 14563860629) (lf 131951865233436) (lf 14563860629) (lf 14563860629)) (node (lf 828761849185206420) (lf 8412670170690432434248) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14698586323) (lf 1071961172301299720) (lf 14698586323) (lf 14698586323)) (node (lf 3227925) (lf 891809490222497840) (lf 3227925) (lf 3227925))) (node (node (lf 10671579287) (lf 7527091336166825705524) (lf 10671579287) (lf 10671579287)) (node (lf 1482909) (lf 1053958868151484500) (lf 1482909) (lf 1482909)) (node (lf 999919527894007962) (lf 828755799320117260) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342703))) (node (node (node (lf 13221798021) (lf 119855827861590) (lf 13221798021) (lf 13221798021)) (node (lf 101166882275492) (lf 8265060179407863906358) (lf 101166882275492) (lf 101166882275492)) (node (lf 56629748359235) (lf 131956697071716) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129454243913) (lf 882787997316579350) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1450129) (lf 7822320292945868685340) (lf 1450129) (lf 1450129)) (node (lf 8781505959783715651750) (lf 123157785346106) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980237) (lf 891800691847462920) (lf 13758980237) (lf 13758980237)) (node (lf 2023543) (lf 7453250308979743342630) (lf 2023543) (lf 2023543))) (node (node (lf 50031738740763) (lf 100067101294636) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642742935) (lf 8634085142770878251080) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307415701) (lf 1071975465952673800) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277089) (lf 999907981276201030) (lf 3277089) (lf 3277089))) (node (node (lf 12953329823) (lf 7822320306140008218676) (lf 12953329823) (lf 12953329823)) (node (lf 864796144299327662) (lf 8855473099850629562452) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 122610177917086) (lf 7305793435686459179020) (lf 122610177917086) (lf 122610177917086)) (lf 1116978477548142603))) (node (node (node (lf 221195) (lf 1117015860944044043) (lf 221195) (lf 221195)) (node (lf 129204361715875) (lf 1035927976699150390) (lf 129204361715875) (lf 129204361715875)) (node (lf 1035941177416278150) (lf 792710503452475400) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407411962027) (lf 7305676349792728727578) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 29139004465171) (lf 8412670146501176623132) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174686353) (lf 7822338327135587500096) (lf 16174686353) (lf 16174686353)) (node (lf 14966972619) (lf 101166210138120) (lf 14966972619) (lf 14966972619)) (node (lf 8121024600) (lf 8191246172719034187814) (lf 8121024600) (lf 8121024600))) (node (node (lf 981886983952621714) (lf 9150503889449974857772) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622839) (lf 9150666034429723279432) (lf 16711622839) (lf 16711622839)) (node (lf 48934106603593) (lf 8191020978444014092300) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260721) (lf 8191246185913173721150) (lf 3260721) (lf 3260721))) (node (node (lf 12013838499) (lf 954862082821095476) (lf 12013838499) (lf 12013838499)) (node (lf 12953526449) (lf 1053965465221333078) (lf 12953526449) (lf 12953526449)) (node (lf 7181492323) (lf 7305604288900155785236) (lf 7181492323) (lf 7181492323)) (lf 1080962875676033076)))) (node (node (node (node (lf 286739) (lf 1035930177937129530) (lf 286739) (lf 286739)) (node (lf 11611185285) (lf 8486529193584326639668) (lf 11611185285) (lf 11611185285)) (node (lf 46734412161093) (lf 8855464095949909688410) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369781444) (lf 7305766418486741418004) (lf 15369781444) (lf 15369781444))) (node (node (lf 647179) (lf 7822194192156302082076) (lf 647179) (lf 647179)) (node (lf 11611234469) (lf 9150620988537844842550) (lf 11611234469) (lf 11611234469)) (node (lf 50032947060803) (lf 1071938082556772360) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411994799) (lf 747685506053357600) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7822230220957683957892) (lf 8486529180390187106332) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 29140480991253) (lf 125357211287616) (lf 29140480991253) (lf 29140480991253)) (node (lf 16175079569) (lf 104465953177608) (lf 16175079569) (lf 16175079569)) (node (lf 3326217) (lf 891806191687614506) (lf 3326217) (lf 3326217))) (node (node (lf 4228128799) (lf 9150611975841031946284) (lf 4228128799) (lf 4228128799)) (node (lf 12550824091) (lf 8486529206778466173004) (lf 12550824091) (lf 12550824091)) (node (lf 52232909840411) (lf 8191075021639542636556) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277151) (lf 8191327255104513048646) (lf 3277151) (lf 3277151)))) (node (node (node (lf 872488965) (lf 954875280248963148) (lf 872488965) (lf 872488965)) (node (lf 15503515811) (lf 105565330604086) (lf 15503515811) (lf 15503515811)) (node (lf 125908377247941) (lf 128657893703776) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 8191048005539336503318) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187857) (lf 7527091322972686172188) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 7822338323837052616762) (lf 7449468967) (lf 7449468967)) (node (lf 981897982156300482) (lf 792718200033984520) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 974899) (lf 972865487422292000) (lf 974899) (lf 974899))) (node (node (lf 12416458901) (lf 8412526040109193527340) (lf 12416458901) (lf 12416458901)) (node (lf 531458844581576742) (lf 9150539933640156676168) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14698569875) (lf 999906875724562440) (lf 14698569875) (lf 14698569875)) (node (lf 3277079) (lf 909831590682116158) (lf 3277079) (lf 3277079))) (node (node (lf 14966579351) (lf 8486322028001467220020) (lf 14966579351) (lf 14966579351)) (node (lf 35738356244535) (lf 9150566961834990714964) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690001951) (lf 765688909446594572) (lf 53332690001951) (lf 53332690001951)) (lf 9060401163))) (node (node (node (lf 188423) (lf 136348502523990) (lf 188423) (lf 188423)) (node (lf 12349472932) (lf 9150503894947532996662) (lf 12349472932) (lf 12349472932)) (node (lf 56630687948871) (lf 131956831289446) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738633) (lf 891795196571336726) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812127763) (lf 8486403079600620503068) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605713) (lf 126456320278586) (lf 35737416605713) (lf 35737416605713)) (node (lf 1695823) (lf 87967909806088) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 999900283486847014) (lf 7986798679) (lf 7986798679))) (node (node (lf 87421711769747) (lf 8412580083304722071596) (lf 87421711769747) (lf 87421711769747)) (node (lf 7010591510958326464662) (lf 8486529204579442917448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 117112082825364) (lf 5682263784414951669772) (lf 117112082825364) (lf 117112082825364)) (node (lf 3227943) (lf 111063023288394) (lf 3227943) (lf 3227943))) (node (node (lf 15100813469) (lf 8486403092794760036404) (lf 15100813469) (lf 15100813469)) (node (lf 860289795624386718) (lf 9150639019429028773972) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332622901280) (lf 8191246158425383026700) (lf 53332622901280) (lf 53332622901280)) (lf 1008900880973791243))) (node (node (node (lf 42334217805837) (lf 1080989263955099748) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053937981860438178) (lf 12214517814) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 57729259987013) (lf 909804095508938760) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857656139946) (lf 882806692369694746) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 46732801122309) (lf 116558702215196) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959857203) (lf 954868679890862144) (lf 3959857203) (lf 3959857203)) (node (lf 16040845519) (lf 972868784883023880) (lf 16040845519) (lf 16040845519)) (node (lf 136905708208312) (lf 8781559997477323096102) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 15944730714125) (lf 8855392013067104190508) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 8486457149184428113996) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882121) (lf 675616916899020812) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277119) (lf 972881980096708670) (lf 3277119) (lf 3277119))) (node (node (lf 15235080355) (lf 8855392017465150701620) (lf 15235080355) (lf 15235080355)) (node (lf 869299194036617376) (lf 1035953265466703958) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369789635) (lf 7231844334202947633172) (lf 15369789635) (lf 15369789635)) (lf 12080021515)))) (node (node (node (node (lf 1106053) (lf 1035933476472012864) (lf 1106053) (lf 1106053)) (node (lf 15369281669) (lf 8855473082258443518004) (lf 15369281669) (lf 15369281669)) (node (lf 55530505150469) (lf 128657491050586) (lf 55530505150469) (lf 55530505150469)) (node (lf 15369535652) (lf 7305793440084505690132) (lf 15369535652) (lf 15369535652))) (node (node (lf 81605370723245044590002182) (lf 8855211860285916020764) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686285) (lf 128655075131446) (lf 11879686285) (lf 11879686285)) (node (lf 99740291179273090748661770) (lf 747680004065902600) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317913600174) (lf 792721502327144480) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10256777044239291965446) (lf 125354795368476) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3557064724) (lf 128655746220096) (lf 3557064724) (lf 3557064724)) (node (lf 1080987069697327248) (lf 118759604551688) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3162383) (lf 891813893100847152) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 126455380754476) (lf 6375596059) (lf 6375596059)) (node (lf 1581243) (lf 8855473095452583051340) (lf 1581243) (lf 1581243)) (node (lf 122610245066955) (lf 6272640659568023879692) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211625) (lf 8781650087062056714310) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1409392645) (lf 981901276059746388) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298467) (lf 8265042165009354391606) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172896167502018) (lf 8634112179761805312100) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1071983720075411622) (lf 7453250300183650320406) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 2214731785) (lf 8633895967397272535068) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 8855392020763685584954) (lf 12819243183) (lf 12819243183)) (node (lf 1053962173398212802) (lf 972862187813158920) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 64877763379250) (lf 972878685588357156) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 101165808402580) (lf 7379517379178834346028) (lf 101165808402580) (lf 101165808402580)) (node (lf 101717107957927) (lf 1035937872303800392) (lf 101717107957927) (lf 101717107957927)) (node (lf 46734814781461) (lf 972886377069330440) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195163) (lf 891820490707484740) (lf 3195163) (lf 3195163))) (node (node (lf 35736342732817) (lf 9150422829054728552500) (lf 35736342732817) (lf 35736342732817)) (node (lf 96111964126363120197550110) (lf 8855446078252865290324) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913148743045081579550) (lf 972878683977744396) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 819740903148535836))) (node (node (node (lf 1368199) (lf 1026940570868416602) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 8412670160794827784246) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98531217821735768159698950) (lf 136355548954736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860028488) (lf 828750302701420570) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 14161191059) (lf 109961632350236) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 136351925076026) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6375989319) (lf 101166075904008) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 7305766428382346068006) (lf 16712130743) (lf 16712130743))) (node (node (lf 102815008776339) (lf 7822320301741961707564) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653869361651826838) (lf 125357748158536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 6272559594774731063308) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162411) (lf 122058139566174) (lf 3162411) (lf 3162411))) (node (node (lf 123708011454609) (lf 7822338320538517733428) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362584096) (lf 136353669906516) (lf 4362584096) (lf 4362584096)) (node (lf 15101321433) (lf 972854492306014220) (lf 15101321433) (lf 15101321433)) (lf 819754097288069172))) (node (node (node (lf 81000834017453136196747268) (lf 1117019160485757030) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 8486511180285328752694) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 1071933684510195720) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 999900282681540634) (lf 1957999) (lf 1957999))) (node (node (lf 12147925139) (lf 1053928081825906716) (lf 12147925139) (lf 12147925139)) (node (lf 3691405347) (lf 9150539929242110165056) (lf 3691405347) (lf 3691405347)) (node (lf 15101190345) (lf 101166478606344) (lf 15101190345) (lf 15101190345)) (node (lf 3187075) (lf 7969786166841337839658) (lf 3187075) (lf 3187075))) (node (node (lf 15944663597068) (lf 1026915279752052780) (lf 15944663597068) (lf 15944663597068)) (node (lf 16711688377) (lf 1008918473160179788) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769417) (lf 6493947545257412608012) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162439) (lf 7453376426261984362564) (lf 3162439) (lf 3162439))) (node (node (lf 1351717) (lf 1026919677798563892) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 15301640278) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 7305649324896429572116) (lf 15504007331) (lf 15504007331)) (lf 954863185621057590)))) (node (node (node (node (lf 1204359) (lf 918844284206678088) (lf 1204359) (lf 1204359)) (node (lf 30239724199971) (lf 9150666023434607001652) (lf 30239724199971) (lf 30239724199971)) (node (lf 117111747289283) (lf 8486529217773582450784) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273252903) (lf 8191246162823429537812) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695889) (lf 7527082315773431414812) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 7379562422871689527354) (lf 3288719403) (lf 3288719403)) (node (lf 129206509478091) (lf 882787994900283400) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856913457) (lf 101165808025632) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12282224791) (lf 126454307012636) (lf 12282224791) (lf 12282224791)) (node (lf 99517816152213) (lf 8486421118188385828936) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 891817184522125320) (lf 5839167571) (lf 5839167571)) (node (lf 3293455) (lf 8781505959779352690736) (lf 3293455) (lf 3293455))) (node (node (lf 10805829787) (lf 9150666019036560490540) (lf 10805829787) (lf 10805829787)) (node (lf 1581237) (lf 136353133035596) (lf 1581237) (lf 1581237)) (node (lf 122060489244874) (lf 7453232280287582666764) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244399) (lf 999917871512141912) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074117765) (lf 1080980467862077524) (lf 11074117765) (lf 11074117765)) (node (lf 12416508069) (lf 9150485880549023481910) (lf 12416508069) (lf 12416508069)) (node (lf 8412670172895966150788) (lf 8855491123045232099428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454243941) (lf 999900282413105174) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879456909) (lf 9150422815860589019164) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 1080966172667199546) (lf 16040452267) (lf 16040452267)) (node (lf 5167988748) (lf 792721498568917000) (lf 5167988748) (lf 5167988748)) (node (lf 1859795) (lf 7969885242734605287460) (lf 1859795) (lf 1859795))) (node (node (lf 118759605141654) (lf 8486322023603420708908) (lf 118759605141654) (lf 118759605141654)) (node (lf 101717107859607) (lf 13422477384) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734747664404) (lf 972888576092618760) (lf 46734747664404) (lf 46734747664404)) (node (lf 3326235) (lf 107764488405060) (lf 3326235) (lf 3326235))) (node (node (lf 10625756950164884652048) (lf 8633941016587685855284) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691372703) (lf 8855464092651374805076) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708908190) (lf 7305766414088694906892) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 85770967367708))) (node (node (node (lf 9740205138888510980100) (lf 1026943869403299936) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102815948431523) (lf 9150539923744552026166) (lf 102815948431523) (lf 102815948431523)) (node (lf 127007486173379) (lf 720652908340805640) (lf 127007486173379) (lf 127007486173379)) (node (lf 60480320978986) (lf 720660609754202138) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 12013756563) (lf 9150503880653881835548) (lf 12013756563) (lf 12013756563)) (node (lf 12953460909) (lf 8486403099391829803072) (lf 12953460909) (lf 12953460909)) (node (lf 1695943) (lf 909817289648668680) (lf 1695943) (lf 1695943)) (node (lf 66528440295513) (lf 8191237165519779430438) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 837756402579759250) (lf 8855337969871575646252) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526455) (lf 126457259802696) (lf 12953526455) (lf 12953526455)) (node (lf 4353854988144777773078) (lf 7231790286609372577804) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3326251) (lf 7969876249829001691198) (lf 3326251) (lf 3326251))) (node (node (lf 2885984291) (lf 8633995059783214399540) (lf 2885984291) (lf 2885984291)) (node (lf 12953575601) (lf 1117012562409111638) (lf 12953575601) (lf 12953575601)) (node (lf 123709958062240) (lf 7305586274501646270484) (lf 123709958062240) (lf 123709958062240)) (lf 954862086109429812))) (node (node (node (lf 918828891648401540) (lf 1117024658043895920) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055082509) (lf 123157516910646) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745161) (lf 747678904554258440) (lf 57730333745161) (lf 57730333745161)) (node (lf 13503521126143398363182) (lf 7453376403172240179226) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10537312389) (lf 9150566931048665137180) (lf 10537312389) (lf 10537312389)) (node (lf 12148170899) (lf 1080969471202082880) (lf 12148170899) (lf 12148170899)) (node (lf 16174915785) (lf 93465468026888) (lf 16174915785) (lf 16174915785)) (node (lf 3260675) (lf 7231979454286396899370) (lf 3260675) (lf 3260675))) (node (node (lf 10537361557) (lf 8855419034664868462636) (lf 10537361557) (lf 10537361557)) (node (lf 34638576050203) (lf 13690912844) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564368585) (lf 7969687071156861091852) (lf 14564368585) (lf 14564368585)) (node (lf 3293511) (lf 909834883848290372) (lf 3293511) (lf 3293511))) (node (node (lf 55528894275589) (lf 9150566944242804670516) (lf 55528894275589) (lf 55528894275589)) (node (lf 13624729795) (lf 1117021358502264918) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 765693307493105684) (lf 1876069) (lf 1876069)) (lf 1026920779659116598))))))
set_option maxRecDepth 524288 in
private def p34139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1be23a4c7ad0ee91bfe3d68748802b1bfc00a46fb8df6005237cc6f900291bd637a801480b702dc026805aa037014480d5039819e013c81c50fb831643ea7ddc0571f7508ee02b823a88c70164231412380aa048a232c05908c9119e02c8466a1fb1b543754fe387fe3f8a7d4c0571f51423e16290708eaf1d5c12c405ba11e016a87dc067019a05ac0a450f98bf200aa82fc0b920bd43de15180bb07a60b52844c19500a20cac844509ba136046439887710775426e2d8909b077511a602c8468a1eb1cb43b650918bb206942e24ecb818a14523b8c7910ee11d4e84887529c773b2c1958e3a8f1b1dcc3c647358f561cd2380c0150e021d4a879c0cb022543c6013843ea1df06ac87050ed81a600aa875c1a1015943a608e80e28eb31d6412d471d857e1a6a111c0510445025e38e8096a133014484c50e7818e439626f80aca1c7148c7e250e1818e437e27080aca1bb0b6c05650db85ba02b286cc06920c9435e1959042a1ab1ddc38250d38e6e1de2868c4e30d2d433e0608080a19b000c865c04d00b543263828062a15b0fd485650c7818e02b2822d045012d406e153901aa163031c38b50478ef21e163d687848e2f0acc056405f809a025c38b87ab0e0a017c002901e8ef7025c82381148e37025c38b871b0f561ea4382877b21621142862c057056a02b2861c4e10b8d4306195902ca17f0cac83250bd8da61ada85dc4dd096d42e601780748eb71c243ad50b78172134485550b58172135c30f90aaa167141c05650b1800e0172390c721012d42be0268114a15b196c24d50ab88ee1bf602686fca1531c5c04b501fa03e088a84ec32b2139426e84d8096a14b013485250a78e121d92031c04d00c54296019805aa14702dc150902ca143013481e5077809a41da84fc3d305b14276156902d809a41343c887530442003c002902ca09b01343868731209941168228226a1371c743b7c7a30edd4266067819300d20dfc19581492112425e3968738a06b005404b90350df142560d68350a12702ac28c47818ee61e02848c7910e791c6638c80968e4b00c402680b702d6017439280f0a11f419c0de508d809a02c4038805d21171c2438a5089819e044a843c5230b56164a842c5ab184d420e15b83ca981b30342488b8e84af01a412b50818ac604e283fc04d016e06340de81130e5a1d1282dc0bf052a416a83ec1eb057609d2380c7910e01405604b901500b91c7e38f80969fd30bbc18947578eae3fa416a507b846241e61b28350a0ef11f401a805ea0eb190437147258e4a1eb4383507385de0e0a838c4e3015941be1778310a0db09643acc097206a1d62835c7ab0ead41a60f0862104511d3e3d4874ea0cf1d14384c7a90e11417e028905ea0cb013c04b90470231418e05484b6a0c302a41e747638eb21d8c16b505f8062016a389c7ad0e25405e80b82d6a0bb030482dc03f00f54146034805103c2414412c874d20b31eb43ac5045a08a1d3a82bc05120a141060c5816d012e01cc38b87ab0e21224e06084cb0e97010403f47039126228c0fe890e8def1d2c3a986f70e061c143bf9040a0ab1c6c04b46fd812e1c5c38d86f70dfa1c143bd9041a082017a829c7a90ef541460f08222a09f0fd42ad8456a09b016c00181128ec71eb43b1504b89ba02b2824d047012d410e82180968e5b1ea439650478e5a41163d4871aa0871c747f281128ed31c0c3b45041800e114a394c7ab0e5140fe0278033016e40f602d8097202b4054382473b8f461cea81dc481087540a6814874aa073064c08950378f561d2a39bc7ad0e6d1dde3d58776a06b1eb438c503387ca0f2a818c73b0f461e22817c741037d1cbe39787a30ea140b6089805b20571ca4814c7ab0e09409e3d68724a04b0d941aa50238e061d4a810c5e50cb9407e3a980970e061c7a80ec2bd04e1406e0f08220a0330b5480bc0970ec240563d58716a02700f403d501181360f2604e83ce878f0f2405383c6a01f138c34d500d8ca21b820f7c4250a9107b60f681ef0d89402e36486490dc140260728138a00f0b241ea50058ada1b92801c0c503b1400628f853c8abb1b3c225855c9fff0da43784ffd83ce00aa7fdc1bb07ad3fe615e826c8a370aec13745118a22027c28d4ff78ace3fd628f853a9fe7006401384389fe30794147826c9f9f0ffc7e74fef89ca0ffc25b4fed9fda3fbc31f864b17313fbe5ce8641172d3fb65c98b910c8a2e3a7f5c2d70e963fa63d587608ed71eac3b5446180b211827f3c77d1fcb1e8c39741e9814a00aa0f3c1e703d21b127f1c05909ca11827f0c4e7096d3f7e27780ac9fbb035c2984fdb834a16fa7ecc6d50de10c7e01383fb07fa043c18f86c49faf026405081d88b07160c3794fd589c214627e9c0a703b13f461f580c305d13f3e27284ae9f9b085430b4fc987f23f222e0c4df00b212041fb84628b7b170405485bc9f9706942ed84e10b853f262628fc789ba12ba7e2c4910b213f0e15f82709f8307ac1364661892219827dfc6c30d760d9411a83549f7b12442ca4fbb8c5e3ea27dcc4f70a1602b27dbc0e102c12ede7db8bb70ad22fa27dbc56d0ae62ea27dac6cd0dc93ece294852b00553ec63728faf8d5e0c427d6c2d10d493eae17a83af07013ea60f582bb04753e9e2d585230b21298e7d38a350aee298a7d3c56d0ade28da7d2c2d10501) (ReplayFast.packedGroup 6 0x9542488f011c6e0cac763525381ca0c4a8c7c4d1231d0e0e17a8145070549461d783d6a49f15cc7da524d8a4214f26c6c16f1b19492e8158112a49309541c0524783e207cc362524580d20a7c38f5243a3c60ea403e52418b8a026c28b504789a20fd422b9047093548fe2ec85c4a47b031c28b46f580a2077437a523b89aa0fd43108456a473033c3bd523780d6134c3ce5235855a067482a5233816a02ec62f523183ba0802917c1a90726057a916c0c32457068c056522981860694056522789da119a912c2b3051248760f2826c9e3b3aac7b28f251e3a068c90e4f1d87da0f8c78e4b5b8c9e192c5ad4b538c8a19243208b529063192c30548278bca182240fc827103e104c4184827882a103c413522385a20f528bdd17b08a11d7e3b9875ea44318bc11d521f8326033c0a4521d856e0f128aac0b1005e45342ed851302d2455290dc2bd015948663378feea42f032c0678d4ea42b1be4383477b809e1dea84bc0cb02de064c0a490970229484e13d81e104ad4846023802aa41f077c13e8256a41b17d4905c6d90d89096614f81df04f20962904c4d90c36114a903c1a723d30364091504989ca47a208bc18d2092045a902c1a907260af41e2520387263fe2900c06f098547fe05f807ea3fb161c37951fb8a3e159429e51f98bc6181a8fbc3750de547d6069815ea3e71afc30751f18a4e07ba8f7c5270a9147b615f8ff0a3d7030428b51e987fe118a8f3c51f0ace14f28f2c1fd050911063598608886f10dc00e8440a3c7030403f51e187f210e2375c6eb23bf1ae430851dd8a4e152a8edc5270a9d46be0328069235d476610a8326a3af0b9435451d58ae61b928e9c4290aa1474635f86110c1e011c1fd8438a39f0be419351cd885e18528e5c5690a7947262f6866ca38f12942cf51c5881215228e1c5f10055470629e86ad0dc946fe3558604a37b17c42f7802aa377149c2cf51b986e60fba8dbc5691f6946d636586e4a367158c37251b18206152a8d7c2d1050546b60768176a35715a437251a9875a0f5a8d3c2630cdd46962f68610a3470bbc1c351a18d8e1b928cfc06700ca46760dd8174a337138428780aca333179433151978a4216528cac0510efe414c8119193a0aa002c111519180d613543ce4e4387ee120c2304e2f808201f2715ce2b0326390a715ce2f1c56066c73c4e2f833206540ce8e2ea29b03148a64e43832e0654721518f87ea11dc8be518d834a031486f4fe7809e156c8278fe70231462e3948710a31305c4038518785460f4c1db5185806a02e423e805ca30717cc336518185460f4c38f8771076d45fe01a847122fb114c8bdd0d500b945e615c86a709c61a528bbc1a701b2057a89fc071227e06fa8bac6c503ce00ac2f7821aa2e70f4c0c7805aa2e30d94091516f83320cac089516d82be058c070859e8ec709e40ef8762a2d700cc02e50f98bf643e28b4c58d0b7d18ae27085c48c4b189431586c48807100c20086c48eb301a4154837f0eb1459e8148222a2cb0cac844872f04413cbe19580cb20361cbc0894e3b9c763cba8b1d0b70871458635c86eca2bf01540d680aca2bb132c21c515b87c20f12817c729205d45662f6860ea1d7015487551578d4e0ba28aac4b900e5454e2f18608a25f02c489751518156144a8a7c58d029945362ed81d8a2970adc0d890e09fbf06c47ef514987e211428a3c685015945163b98754a2870344091508f835a01548475141837e01cc89fc7130e8544f685b843ca23713bc88d513b86960d0c36251398542187434f867c9fbf0b147ef513789d6119a89ac5ed0ce544ce3938714a0cf419c0df513187ee13ac230512789be449a6eacdcb0c3e3752897c02f219544b626f8460a257137c2895129813a026c1e5512787ee1182892c3f70871448e014843aa2430bd41c14feb8542187434f8feb0445447e08a87290e4544762ad8118a2370b1434c511986f60f1288bc61908d144560f3821aa227137c234511189c211a2887c2c5221b13b40564763853e1d8c12c510b858a0f2a884c18500f5441e3949038a20b0dec1e883c4a20701c4880d0f30e2943fe3848062a1e71c2486550e7818201ea3adc75b21951d5e034827903be1d5a85cd02b219542de1fe83fb0d8942d6865902b207142be16283cca15b0bb41884357818a144a1a7c34f0d7a0d5a84dc19d21351d5e14f8756a03f014480f504580a24112820c0b320810c7e022831ea15301ac85b50a3854242d237bc0530ded40fe0c6903ea13f0a8c84f508d80d642b22dbc4db0b6d41a60299068a09f134c8274725819a1c92828c06521191eb60c690f28f57016487347a9831a42ba3d3c18d21451e9603290b88f470a9c8284061809a018202ec04d00b90526033814884430144110407580ca01d203bc06500ed096603482588297019c0a5414d80ce0532229c05308a501c60328070892f01ac24b445180a6114222bc05308ad11560298454844b0144112422980a208a2113c051044d04660278118822b013c08a4117809e045a089c04f022512560358494893301ac24c407380ca01ca12dc06904b5126e035849a8df71ea437d47278f521c9a3cec7ab21511bd63d586f48f371eac3ce47838f561e0a3b9c7730f4d1e663b9879a8f271dcc3c947918f221e923c7c7910f311dd63d1878e8e8f1e8c3a346f98f5a)) (q (ReplayFast.packedGroup 6 0x5c21d8d450646176c66580b300aa32940c680a1105e09dc1cd9297196e05b489f803904223382417c05719de016469b861f0bb6332c059806500aa32940c6882f1a061a9c31b8d4704861f443f282af09b233840fc901e905f015c67780591a6e187c059806500aa32940c680a300420b2415086a9105e09ec67e826d04de0e441ce8683196e05b43e0482f8d3a012c4179016995f026400b9242851f217c02c828f195e4b1e69b8e9d9a5a11bc6a24caf851e01646578d2908f234ea657c46d08e634c2147c63b1916217c6dc85db0142007c00b8021098a132c1918373195e090c68192c7021e10bc10d828f07364a5c74e52c7814600841d4817f073a09b474ed2330146028402b805506ca0f1496c8e77194a33bc6658c71196e33f49648d20995f322c31d885f1b7212e426284cb06e6140c2ed80a30142026491c8caf252e340c174828b0146028402b804b06ca0f1496c92c719de332c69f8c7119c232dc74e8d20a5b3016402b8055194233ac6638c6d196633e468f92c982da4262963c057009611cc6788ccf1a8231d46718cb91a4a3a761568e9c9a0701646814caf814602641cd82e9195d48e602b92c69d3b01ac26892fe9cef015c02a8473195233c46678d411972155c150818d00d6134491c4d039a1a341c2398d0a995f016402b80550096341c6728d0b197e326c6848c67031a155c03584d10166045c681838b071232bc67a82a7247136e602c8d431a7211cc6a4485f8c76322c42f85d702663462417c4490f99207e40f882f082220ea42fc63b10be11c423e80590bae3e5242fc63b1916175c42f813302623a7242fc05910be04cc7a3485f88d611dc42f85471f05217e7c180b70046005c21c84b9099604cc9738e7725c636e231dcc8b0c76217c9648ecf25b204cc688cd1b08de344296cc46b25c94b26767846b00b204cc976485f8c76217c23b92f690bf4b7c05280a110921714964463ba5be3b3c43280590c76217c41c857525b234dc7bc92dd88fa3e4242fd2dd1916217c31d805902664baa96ecc8b10be01640998d1290bf18ec05280a100b24c1c7c792dd0a9118ee96f8ecf10ca11ac42f88390aea162c31d485fa5be322c7678865261201642a3842f10be193c9838f90a6171abc1895307a5be3b3c9838864a61311ac70fc0a50132144a645cc8b1c3d4c1e2b788489c3f01646428e1f014a0284710847f1c3a389e2eb85c49917322c23b84751c4a389c2eb8fa2a5c705b49714c8b9916015463c8c8125be4c1c63e81351912155c2ed8848a60f322c02a81b50272175c7d18c8aa60b1df48298fe520aa002408a53038c3e4bf443b52df8b923b3c96f85cc9a67352c2378d32a60317ac30852ff8072410297ec6490c9e21b297dc7850e994be6035903ea5ef11d47d18f9e8c77029405080590b8a3e3a31bc63b0d7218da97ac02f20794bce70384771c114bc602c92efa5de11fc23a8f48a5df3d1423b8f52a5db162c2a392eba5d611f42388f48a5d73cdc23b8f3ea5d3003422b52e78142007c00b817f252e0e6408752e58a8e162a971c02f220201ca899c1712265396e9718e5b02de362a971c17102d635f2970c4a50cd9045e19582ad022d4b7e2bb856b109d170e2cd85c2a5bb149c2df52db83ba4ae296cc46b25af3b3c2c552d5832648e2969c5210a7521c605180a107ba0f323e9c7d30fd207f443852d1995a31f462c816d18f532b69688c5f02de32b2968c17102d63172967c1fd0c1544ce039913301e54b3690a805ca2fb004c002917c86c71b5c1b186eca2ff0fc48bf4825904a15942b88822904b20942b38848a59701646a386211a6d4b2602c80551a86329c2ab8d389d9f0de49648fa300aa016402b8f511e8e38fc76785570de21b54426861f1ead3e8e05280a10b893e5e114872f02313bd6353824c9dcf3e5c7798ee70c363bd27cbcfa31f2a18747cb4fa38c3e18847d152c986f249a405080a50b8a16242b192c910f220b422585cd10914b2602c8f46a58f0b2412447f187a60cac3f852c580ae015417c8354a587016402b92c18bd618e295fc51f0ab94af6334866b0c65461e0c79186a5770a848ca52b98542407a37bc6f704454ade35f86c303e9240e479856d12054ad60ee92b3855e088a958c01d004600a47d9854ca55f13b423152ad8d1a17cc31952ab813e027434d52a987f212ba2ccc59902cd1e2e24b867d0f221e2a953c39d00f54a962c7814ca547067415883baa543064c0678118a53f101c362529d854e08a294dc0dd02454a6621a80430c294a5e0bf91f48b2705142c952958d921b82949d11309114a462be81eea51f104c946c5e50c094a2e356853ca51310443278604a50f192c942c6070d561b8a941c1a3243514de35885370c1147b62f6913523da19b2940c5eb0c1d49fe321927d8bc618128f0c6110c1e011c8f0527b883a10b4015527986da04f2878c01921e149de2bd91dca4eb010404152738a3a1ada938c5810ddd49be2148488a2cf459c02e526d8b0e47da935c6d10bce1ada934c6d50dd9499e1b986eca4cb161c377526383aa04ea77cc4911df1498620a853aa4bf12447d3525d8d061aa26f6c2150c21378e6f68de302da356a92dc5790a91496636686e2a4af0bb418952558cfe1e4438f448f83fa41ba246c48d091e40d2780c5e50c0d3b1e2b991c09c6f) (ReplayFast.packedGroup 6 0x321c62c8c7d209e0fd4059877920a61e1482a8497055e196434b8c8e98f3015463c4c7b90ae00e402a8c7b0ab631e663c84771bc131ee01c885708d631ec23b8c7b0972135c052809900ae01540258dfb1bc2131426585190336388c6b4806b07ea377c91d8e290d4e342c7024ddf816201ac02b8dfb0146012c010877920a61e143899055092e1e94153865904ee09bc6ff4c7b8972135c02b8055009631e463f84c5190e0fd4646861f209e1de43c284950b1a163c6708c7a9baf01940358c590992321a6a3c1330659216612a8faa90af20dc196803908d6215c09980590bba008c00b8df110b215ec21c4ce18142007c0b3839d02c1216602c8c8500aa377c05b819b0b9216a405084b9098a132c2818e1b1ac201ac269802f0f5e379c42c916d02d2450242cc059190a02dc02a8ddf00ae37e4051809900960dec1cb839b07160ba47078e010656460242bc869065a11ac01c85a9106e029404c8513098a33842a1859f0b0210bc2b18d0310ae2164696c64f0dcd340e2d5885299c30de42c5483788d61024196856300720164011801719c210e42628d031c0e4b9c02c8f430b5239c42d1858f0a8220da681c46b19c200e46818c810046005c21c84c51a2a12e468d83f500aa327402b8ce709ae012c30f904f0ef21e1424a858f25ce32c2681c03909ae11ac011801719c210e426584c5065a029404c805700aa012c23b8f4f1c823b446dd806b0336156c0588d030a3234b46858f1a9a5b015c76880551c82008c00b8439098a3d3c02586a71eb20abc982923a9a07158c2c386e7109d338619680590a8e4bcc6404c89837617523d7c0b725c50cb602a8c89065a11dc23a8e5100723384644832d08ee11d468187af1e51340e02b8ef0865b322402c8057065a3b9423f8ee8865b322402c8055065a33be725847f1c9d0cb66708c8900b20cb4645cf2508fe3c9a196c2a1191202e401c819b19c2322c67785a9205a0cb4681847f0aaa0de4371884e9a0701646818e1c8f5f135c025819b0ab61ebc685c0b905421e743bd8705219933be677846b014a0264289805700aa012c69684770c763ca47788e51098a132c05c82a103363e6c6858dd69a5b33bc23580a50132144c02c805700aa012c7928e4b1dca217c05c819b054213142658f871b9a342e91b802f19fb1c148654cef80b211fc23a8cef1092172c710812f1d5933be2b5856f06f22192645d2f1191301646458c8919c200e47128cef025e33f402c80551a8d33be23580a50132144c02c805700aa012c6858d37194a33bc26b819b1a8a11bc30f8d2d098a132c69f8c71209e02d495d4e25807216a46818c889b7311cc23c8d289a0704bc2ef4c8980b23222670c05919c2340c644cc85191211cc6464d0399c2340c23b84751c49340e02c8e1d08fe3882670c03900b2338497785a908d6029404c805900ae0154121812f0bbe146428986a70c6e340c23b84751de239447d0855b0c422132681c05900ae015442f84c51b7211fc75f8eab1c963b947c98d031f0d36e602c805700aa3e647608ee91c9e3ab47c58d0389b60abc97c4ce18b5211ac052809900b20154670812f0bbe14643538d031a6e351e6508cc70aaa172c4244d0380ae016431b805519fa329467792cb0ab6213267ec55308e621242e58cce99c30164645cd131a2e11cc68d485f90be3de423f8f7a90bf11ec96e463b88e211dc23a8f808647156c4244039a5be322c31d885f00720c8c67e847508ee016467092ef0146028404c805700aa0f9c1218ec31d5e3bc47288033016e063486587050e1640dc3a381bf1a060ba43538fa10c424ad2681c39b052e4a5c6eb816d1d0933fe0f0901e99fb322c31d885f00720c8c23a8ce108ee016402b805525de3abc7788e511e5202dc0c687a70542430419488711edd33862ed812f1ea11f2e0fe8316864718ec42f80390646028402c805700aa176c3e58f451c963b9475580b7031a3e446708f2505421e9c86083291eca0f7485786a90c6e3e4c30e869f10e9338602c83e704863afc019805900ae3b94051809921961c1438390370dfe338417486a71f26187495a4ce183ba09dc14582031e1a190c419c2a720ad1f2e42f803900b24bbc01c847f0c76217c19185db00b23ab41b287cb10e23da23e5c05500b2393c0c680b700ae4274774432380b23e3c23f8f94851f066486040398c76217c6dc80550bb604fc31d8c8b10be36e42ed92df08d60294050809900b2015c011801f002e0a3c28a8039064611cc23c8ceb198e34a46578439087631b43e586a70c6e34f430e883302061f04037816d0fa2332e6598cb98736057a3e5c0590bb6331c02b8ceb00aa3284050801f1a061f341b98211197232cc0bf815f07220e2c67c83651a3e09ec19587ca997302cc02c80551942063402b8ceb014602840b681bf0e8a1d0c39687372112487c68f837b07951f3602b824886470c8c6578c748647015c678803900b234ec2358099014a145403285db00aa012c6548ccf0aae063405987cd0d4e352c15784d90c420c8a3e6c5db199e02cc02a8ca90aae1aa46868cb9199633fc13d87cc9997028c010826d04de0e443348e769973176c66780551952155c050839b07524a5c65c816d0f7d20be69d846d1a610c8e3bd93050022115a01cc0591a6e3a7404c846b014a14546578c710046))) (q (q (ReplayFast.packedGroup 6 0x5c21c84b9099601cc6c5480d814602841c583c48e8700e40728055026d12ee0508099003e005c0c08cb900f501c6038818d00aa01640c88e4d002a00e407284bb0abb175c09c44bb80aa016405b803108d6029404c85130972393c23e8e452196132c3838d6d0e2601da14cc03121e501c6038846b014a026425d85130972005401c80b70062016414c847d0a4a374214cc07108d6029404c84bb0a2612e400a8039016e00c402c805705323674292d10100ed0a66038846b014a026425d85130972005401c80b70062016486587050e0e1cd438980770a4a371c26282988a4b0164292837b072243ec6be45258146015c010826d1fe20a2c1244299816e00c402c80550096432c38287070e5240dc38980771ada37446e58da901961ea423f82a70e4e415c91b85250ab901c6052809908d612ec28c8513002a00e405b803100b2028c02b80550096005c01084cb098e01c486587050e0e1ca481b90270e860a64953826d25d6217c1218563101a391476e8f211eee3c2406587a9054248dc82b92bf01e52036018805900ae0154025847d1dd2393c7c58f0f019620923a1c0b700b2028c04c804b002e00843e682e10d4e4a9c1368743101a211c8c88f7708fa3e2a423cf7d08fa3e62406c2af054e3c423a1c05900ae015471a8ee31d8a3ac4775806b0556135481f44bb802a00e405b8031097643cc3a244bb8b92005401c80b70142016402b8055003e06fc0b481710976367472d8d6d02be0e2c1c88dbf1e5e36a225dc1690132005c03e84cb098e01c604c8169002e01ec0b580b70062028402c805700aa012c00f829305320e6c0af8e7f1cc2399c73e8e631c5a0fcc85280cb0e4e1c1a00ac0590072028c04c80171a2612ec0388cc7002a1d0c05980bb18da341c1f382972486140c17447438b921d0a00ac05900aa328401c8d13097601c4663818d0196045439887691fca1cac2358059198e029404c85130a321a7400a880d006e00ec63684cb1a51203625c871300b2015465080cb00ae33ac025807718da132c69484c7101a34d467c882587e61c9a406c099002e01ec13b805700b233ac1468d07054202ec16b407782e201da00ac4b9204e1c4c02c80551942331c065805719d6028c0258017004205a41d4872318da132c2638d291a6a00ec1f980f10e4e01ac00a830d19f207741378cdd22b2086a393c06903c21be2391c03700ef02cc039407180b201c409a8d3680e3016423580710a6614e469487230e4e016402a8ca10196015c67580a1003e0fa442b81150e621dc403b8cb302be1eb41bd8d1f055a0cac1dd407780b2015465080cb022a1cac81387130046005c21c84b900ee132c6364077819600dc84b816f00ee03c41bd8277061a0eaa391c46b00e214cc02c85391a5215c4391880d00b231b466380b30e8520360e788248e4711ac011801722b901c602c80550ac60394050801f190e01c46368723196605840bd81388e4701640728c8700e231b404c80170e4601ec3df8847028a0e6c406472780aa158c804472380b201540388c6d0ac603940c2813880e3016402a8ca1019601c46598193223e21c2038c03700b2015465080cb00ae33ac050801f02c2059c0b480f30e461c9c394871522de045468f8085072601c46418cf8990f158c8ee883490e300dc0b780f28f5b028400f87ac90af016402a8ca10142007c0cc81931a3e32cc3d6c17d0716057a3a1c05900aa32840c680cb00ae33ac05180a10096215c0df87450e861cb439b87ad22de0ca468f83dd078a0dec1c590fb1965215e02c817118da028404c8059003e005c0b4816b199601ea3f8c171228112ee3f885c900b201546508d130072039423580a50046005c42b8cc7031a321c2bd858710e2140c21c8caf1a5231b401d881f02e202cc30781bf0bda1d0c25887131a6a12ec039487180b234ec02b8ceb00aa3284647865106ca21c44014c8f80b2015c675805519420d944028871865621c468f4c8790ae015409c4877816644ca42bc05900aa32842ed85dd1a72155469b47f188d6029404c85190a26016401c8d1300aa328442b8d37026a331c02b8ceb01ca34ec1bc858b06ca0dcc64387f11a7a187443b8c8525f9323635f854e8fe3016468980551942215c69b8135198e029404c846b0a320d941b9805719d602843538d07215e1fc468f4c878146028402c80570c6e1a9c1e68d071a3e0f4c40d4c85885e31f68f9854e90af15542b5856f1d9e2192196c61f054202ec8ca8457001a004c95c403990ae00e402c832d1a22344a196c857065a016463e81331909320e13d827d1a0e090c66e481f88d6207a63ec03910ae31f41964c7f88de32a263ecc7d08de04cc6414c7d8266323263dc32b0f4d31e683390ca90af31ec23e885718f2351c02c8e2098f300e463c4c7b80b200e442b8f37065a04cc70b4c7980b24baa42bc03900b24bac196803908e211dc0998e18906f01547234039865a00e423587af8046005c21c80a5013215ec2894039906e0cb40998038822f01540c8819b192500e625c803910ae135c41b832d0b52028c050809900ae012c63d8c790336156c63e84771bf6131426585030bba388c6b48df500d602c43d78d0b022e37ac7028e1307160f9c17483a922d931f60cd84b909ae02940518057009631fc6eb8c8d098a132c28185dd0c3e) (ReplayFast.packedGroup 6 0x1d423b813500963644058840b04863a2a03ac1bf016a0a2409a80150072111c03a80b10172361203ac46b0f5e12e409a80cb014a02643a1905f0e0a1ca407980750ba6363c34e85d70a3101d682f87070e2600c42d980748e8711dc74b45d388ee417c150870d0ed20b5c6c885b384ee032c82f87050e5245bc383871308ee00c4010807304f605bc72f8ea524063a4a223c1bf002a11dc23880b5051204d475441bf802a11dc2388039016a11ac05280a30132012c01085b3088e06fc289851909721a742e9828f098e1d0c3538f7f1f0a13441fa8621055e1e2c14b86590cb609bc7854743851e3c8a2e9c0b7006242e423580a50132144c25c804b08ee032c05080f30f521114224821f0b8a37620dfc18d016e00c40658023002e17242eb857b0eb606fc21c84b90fe21d0c0798dd8837f063406585d30e5a1d140df81711b911d6e05b828f2172174e0798f828b6702dc00a847708e200e401880b5019611ac02b85b30bae15ec2e9874301e60a3c76f4743816e42e22e9c0b50bae17240c680390196005402b85d31b363b7c0b8902f01e5174e05a85d70072005423580570046005c21c84b90196368c7798077231603ca2d9c0b70062158c06580a50132015c28984b90b66174c2628da31dda1cce03b913309a20fd4388878325a6125237ac4d909a23bba2e9c0571dc116ce05280990a26015c2658ee0888f063405b80cb20be0a8438287090e5240dc3d4844b0892464a205c06503ba102c85284452429102e0ee8065016242943828729206e1bd408a84470122088a05ac03901ca015405a8138864705c40b58d7e816b0c8c2ed8015016a11d423b82890b661b9c20545b3802a11dc23a8f9e8647005414485b30646102e2ad840a864700542d98323016a11d401c80e500aa04e40da85d2864721941918ece8b67005405a847508ee1b9a05ac0b5002a155c429440b86f2213a145c4c718d502d601c80e500aa04e414483e9002a028404c80390516076423580a50a26102c6388169097206d405a85c51a8502d601c8037019600542ad80f3102a1cac3898073016a0f6a205c28f1d390a2e06580a10132007c00b85c90bb6350c0cd84d70ab603cc39981cf0f261efc2d9858d02c232dc0b7858f18e234fc263807c85130a2c00a8d11007201541458c9d0196015c673801500960a3c6348037081612e42628d1509a20fd410f8cc105121cac8b787431a1e064c3d68cb08513019402b8ce70146012c01087850e261be4393849703ba33dc32c8cd704de09dc1448075016a34023a1c28b009600e402b8ce700aa32741478c69081612e400a84c51a2a13441fa821f1982032c05280a1022a155c2ad8d17247e346210fc03700ca032c0c6807701661c54388872d0df61e7410f8112881700e4072846b014a026402a85130e86177409e428f8132005c26592428517005423580a50132016423b828b016202dc97592ef1b763a7c26585dd0a250a2e01c80312196005423b8039006211ac05280a30132016402b80550096008438287070f061c4c97592ef1da239043a185dd0196144c25c84c509963d3c6dd84d107ea125c03a87270cb209dc1378efc81e7066c038c55b0229005602c801501e64bac1458015007201640798071006211ac05280a10132007c2ee85130972132c6d980b121961c1c389807302d205bc7eb8e71072e057a145c01500b24bbc079c071002a00e402c828b0eb6322c3ad840b00e200e400a828f00b2026400b80f324850a3e41280cb0172039423580a50142026402c80570096215c438828f08fe3ba47c582a120be1c1438387290e2645bc7b483e322aa211c7ca428f81720294050809900b2015c0258ee5051e3e1c150905f07c61c14383871322aa211c7c748718046005c2628fc923ba10e242bcdd108fe3732423c19b246d209602c805519dd1d6e09a8070881701c400a8059026a217a1f6c2d107b50a3e05c805900ae01547258ee51eca0a84147428b80b203942358023002e0a2c09a885f087210ec2a586bf0533090c308428b87da0a6416481b500b2028c050809900ae015400f81350eb607648a685031fa20a2c1cd836502be0f142058e2b08fe3ba47278f0f1e5e3da23adc3a902d201641f68299059206d405180a100ae0154010817d073a0d9413683c5081611fc7748e4f1e1e3a0484c8f688817016402b80551c96373478e8ee50162215a14cc059195e04d4079c4cb10bd01c600a803900b201c474c88251d2a03cc14b80590132005c03f88471d5903ce02c80551c62032c02b8e8d006211ac0258023002e362c03280b10eb60a6438a80730972090c74490a503ba1c1c37c9027081603cc753853308710a6602c8d8b01620a623adc0591b1602c402a8e3100ae3a3401881691cb61d6c7508857833242723adc01f0142057c1bd8059245e3a443ad827d04863a223adc05700b23a340f082a701621d6c12b48258072016402a80711c62032c02b8e8d002a028400f905f05421c14835872922de3a84412816910ae362c72d922f02be3a441bd921290af00e400a807100b220940b480551c62032c02b8e8d20be1c14394916f0e1a1da415080b90132005c03d827707ae0b52423c47d09963a9a412c05900aa38c406580571d1a417c38390270e2602e4018846b01e614cc4128ea708fa3ab2412c0590046)) (q (ReplayFast.packedGroup 6 0x15b441a403b8ae615a4424403985da1ada01bc6212565005602a8015007600dc01c847508ee394201cc055194a11cc65440378076005402a803708e231fa01bc289016a04d402a803b002a00e423580a50146026402b804b0042032c64b8c9300ea327c289828f0972131462d8ca3006e05c426883f500ee1c4439a8783092a125c2c6865919c23244066818b20820524153837b04ea3262065c47700aa04d441b8e3308d6015414780a50132144c25c8477006202dc2928d6e816b00ec00a8039016a11dc2eb85dd00aa032c08b81911ca5045e02a8e32819711dc2ee80551c6611dc23880550196391c02a828f1add032e05b80310b9205c463c40b58bae177402a803b002a00e46498ca7022e032c3a180b518b5032e26b80550132005c14792430976327c25c84c719220fc465180cd02d6163c24a9031029502d602a803b0bba175c65381171926172401c8037016605c465480b504ee44fa05ac03b00aa015c64b80150c3e135c14480a3013202d464a81dd25b6407c64d82af07ce0ba43538caa816b00ec02a8057192e005430f84d70512012c1218c9b065a0a8495c8559012e411417b874703820f4c198407581460154010806900ca019c64c8c5b19220a4c1c8826c80db1d34111403b802a00e414480b500ea00ec0df846b026a0a5c0118017087a15ec2c0806d043e10ec25c80cb014a0284025828f18de317c03584d107ea0a440c68c6701760a843d885b30ab61e1463991690929087e02b828f18c501b600b846b004610ec25c843d0a66032c02b803700da21dc65d406d80da005c2358023087612e405280a10132012c10f8cc90a3213441fa82f1067a32fc91983c503361714666433d80b2015c3538ccf0c6e4c0a178c2a1055e32fc3538cd0852f0cf42358409026a158c02c805700961ebc25c842f07ba0a5c35385030c6e0bc410f8ccf0c3e175443142f180ae016431b84b9006e0194065804b197633b467886f519e606340b880b300ee0fd430d87c10e2a1c441d483a7073a1bec3c1879d0fa21f9440782f1092e0ac492443dd806e158c065805707ba32ec67680b30e650f76036846b0096087c65f8cc924660a8426883f5078a066c66685d725ad0f16025821f006e01b403280cb003e410c2d9832b0e261c9c6618073197a05a49178cac843f00dc03280cb031a02cc10f8076867b04d4065846b014a028402b804b051e1ebc6378c5f18c612e403584d107ea06341488c6701760a843d885b30ab61e146398495066b175c8b4429187ea134423587af0972015c1478c63026a317c051805900420a5c1f38c750d3a1a9c281861f18ee18dc43182af0f16205c0dd86590cb61f04632839d04e906fe01d80b508d606fa145c6830c6d087e38a87130e5a16cc08a8095088a087a0dfc4c50f5d00ee03a80b5051204d401c80cb002a11ac052809900ae012c2238743052206fc0c6828b0a2612e4263803b19d2341463582a1017605c439187130b6500ee23580a50132144c26384b9031a032c02583f1007611bc19a8095011216cc389807718e90cd605280990a26131c63a80a50132144c25c80570096087c678428b826a1d0c0df828b019617242eb857b067a0fc401d8335031a12e426383c50112135c3f88c72878b015c02583c519ca087c63343c5831a032c02b80bb0fe2318c3ad8c72866b026400b924306690cf60c6805719d2341469782a10176156c26b877a866b029401184b1095e0f7440f87930bda20342ce833d066a1b12145c0cb08d6012c145846f078a025404980890892174c08a87310ee234946868ccf00ae33c405280a10132007c1e9832b230e070c0de837b0b9205a40b8816b02be144c2638c5c8517032c23580a50132015c0258ce9198a341468e82a1031a02ec1e985d3038606f42e481710516144a148c015016a01d43a18447051204d401c80cb00ae012c148874509a20f146748cc51a0a3474150818d0176435a1e2c46f199e11bc686846f00ae33c405d818d0196012c150904306563492148c015016a01d43a18447051204d401c80cb0146015c0258021078a33246768d2b1a1206341f8803b01760a842d987370e261be439381dd19f6337c148920304da32d41bd816b243d0a4613b8291231231ba1c4c3891fe10f161448015016a01d422380390146028426883dd0f5a0f1404c801707364a9a3d6c743026a032c23580a50132015c26685130bae15ec3d68ce91a0a34bc150855b198a1ec60c680bb0ef51eb626683dd0f260d94406479381ca32b40c387bd081e1eea3adc19b0ab602ec150877a8e8b34ac2378d408e87019c03280690146028400f80210e863174632839104da0ea40af474380ce01ac04c80170976490c2638cb48b671cac2d987188e030ca490243c586ca0f122e9c7450e821cb43ce85b388920452223c075016a0a2400a8039052e1a9c699805700b218dc1bc80cb00ae012c170824306da185c2238cf11a62338c31083f1007607743d887012569111e23792fd0fa6336a14bc46b026a029404c85190bae161c14b440b814602641b982e8852f028c0508099003e0f9c17483a9052e0e6c0af8cad0f8a1efc3e1855b0ca235220dfccc508de333a03ac0b5051204d400a847108ee06fc03a828f1d5101d60df801508ee02d4144813500ae3a3c0df8015007200c405a82890196) (q (ReplayFast.packedGroup 6 0x328c8e085690a062f9a70ec39b05ee26e40768e1d1c8a39343e58e4f81da495c4a34e4d9c8a03b492b8a889c8b03b42458e45072e39343e58df512a5393618080ed1c8e392e6fa84ff12c2104c2a085710a062622722ce45072e37d45864e458602122c7228e4781da0c5c18986b30cc6094413e8279235a0f540a183ad072939166fa898e9c3b0bdc4dc80ed1c3a38ce18b83130d6a1abc29f86030dc5387617b89b9137b140c70e49b9943a122c7198a1509fe0e5c4dc84131fee26f271ac397138526be7da89ae9c67285481085031c5538b636183949c5719dc35482c907b606ec5064e298aea3ed2712c2e721b53886327928e9beb1b5c6fa4e058a0628326fac3670dd9372e3689074923307f48a948db8ad2299217bc39d05ee23bc17b839b11b5238601f808291b7122c5ba8e0512e50bde1ce839b1b9622ac17b88db112a238470c891091c307f420a88e1124223de30486b10bc614ec48c856321f9238630486b111ee14ea17bce1905ed223648f8df512190bde1cd839d1b960bdc24588e11c42245a17bc48b111a0bdc25e4e2383fa42b2710c4152332130413e851a9c1f101494f4dcb9c32383c1cd8dca9c3714740a185a09b97122c6e5848b01da381470d4e1d9946309a70dc7cb1729372e4c88dcb12d1383e7078e1999821e2a707c39b0916383c6e589e49c2f1bb4709c2410d51383e24589dd125e381603784be9c0307f428d4c6f98de09ba6ffc1fd1bf701bc14249df80de1302498c93113be01bc0ba4df9807e01f26e3c2ed1b8d37d62b98deb8d921b926f0c6412529377e11a86389bb307dc30b4dd781da316a6e6c1432359372e20a84bc9b931b9435686e71f6214ec30189168bfb101c2fe4dc783ee0c426ddc52f02ba1682541d2571505316e62d853e9b6746d44794d9b81da47026c8c51f24c1363e1ff84e5096136365828fa71605362e2b488f0995f122c6578a0c9b0b131426e85490a52149c25b4d7f89ba14626b7c373048d35b61b282469a9314a469f4d479f6615242a583f901f600aa6a1c6e11a831b2c3668a6e998706ec6614d3f89ea12da69cc0a9079934de2a4854b07f243b269ac4c50a9134ce6138bf71f4e3042698d06302c134be325864d16c534ae1fc8d049a5316042a54d118af61522687c57b0bbd34362bb856f17cd34262b68fb49a0f15dc7da4d058b021522680c57f03dd33ee5b48c4f0c86311a67cc025004e09d405584b699af029c0548cd699ef0af465cc1a90795305e60b848b197133be0728fe899db15d44ea4ce38ae61b9a50dcce3143533a62b4857317c5339e28080ac99cb0b241ed4ce3a332284a670c1c50159337e11a863697bb147c5ee4cdd828a468a66dc0ed1fd133062038cc098df0acc6374ca183e6328266bc275005212da668c5730aea2d1a667c56917cd33362b485751675332e2139280999314ec663c4090c1d33160d380d902c1330e2d585ce99830fe430748f78ad223da65fd30b0dc532f62138c7e82f306ec0bc4cbb8bc618fc3024cb9985e3e9c6004cb78476092a591c56d0aee2c8a65acfa7175932ce60e8c5116d6301c22585ab1f1d32be5008fa713f9326e28f8c9a995b147c8e545c38b8604fa655c6cb200932a636589fc994f104c7fb4ca58ac61bba651c0ed1d8d32860f28610993f15a48da4c9b81da472a64cc0ed24ad325e076853c992b1ac429d4c93924a03b45e94c91833e02b2647c0ed0625322e3248c1e990f03b418b4c8386c20d3a3eec0150fb931fe108861698f315c42b98b6298ef104c4134c7584221842639c3730499208600a882098e306ec0b94c6f857e1aa259ec5710ae6159459e4c6d81da1502635c5630a81317e0cf81d898bb14f462dc6b506252d6e15f869696a71b344da48919f6a26d243bc573144521c62b8857313a51d660ca875890c7190403a485f882249fa42bc051246921262709240908f066c7f34839855a459224bc6cb092d1c9e02887268c7718ec42f4837832e4a92412c0332461207e3208b5a902f0adc91648158176427a407c4d1211916de0ce85b6901b0aac83447f180a6413a3f2c02f20a107b60d581ec86ef0ddc93847d38c7e47e23e8c2c324411f0e0d890ae8f83030492147bd834a45323d2c0b10f490cb60d5832c87130af41c447bb85763f023d7c4b30962149c1fc854e8f5b18842b04793803a1e2e26e84b08f07019c03491a28eb713bc15f80ac8e8b179c331474389d6390a399c1030a9d1c8e0ea85de8e371b2c370415582aa0bc238ac3790de51c4e36a86fb86f21bb237bc6d524cd1bd638d8001001a45ea05ec0bd22111a4e36086388d2302e42b045d38d860d522e1d143028116ce13c90f68b3313a415f86690d2915868be86f68ab3078494e45258086043a28dc415104d12ee20a9200892f15a428f856088933ec445543238646363472e44478d9e1b2c62844458c9a191c3288c3a87cf2d7c33c8b6487bb2f2420a8b98878b18fc326864b16b90cf65aa8b53169d0a260178288865b03842cc42f7911a224420a888e85e3149c2d042978d8a42dc149c5f700550a461e7839707990a3e0f5851a851302c4881421f83520cec8f441ed89ce170a0e0c3710dd906fe2fc84a30cd9045e02a834d068a07b436284070055032e0d683cc816b078c11d40778d2202ac34940758d921b8a01dc03b1072) (ReplayFast.packedGroup 6 0x36ec0aa8175113a240c4ed87b9125230d43af8b1c8f732e7c61a89a3163a1ee4494490381d222740ba8155163a24a421785270a9e140c07285a1028631c461a48ab8be20824308489d82ea03a4481889d085e4a0429388ab0a9122760748527085e153c07285490ac62274451d30b0dc92276074842f2502149c2a780e50a92158c0aa85a11a02050c28189bb18e2227480588a29377281480589ca920738640ba48ab96261b248d9475f98e203942a787af086a0fe40f487038be2082c308417581d205541cd85270b421c0c0ba848b1156240c680875f113223540fe8e4b2042190c33b891d215a22ec11a89839fc618da3afcb1d0a4e168428181431d0226240fe85270ebd240e45580e902aa0e6c29385a10e0605d448188df113207f44138409082215242bf88d4920703a429388ab07361c0c245890315d6254c03784c1081210442a4857f15c5240e07485270b42276c455839b0e06122c4818989171601bc2608409082215242bf8b4a9207149c2d081431d0122ae3818c4882eb050c24589351156140c4548a131382282c50d81bb02e605d4072827d0a9e102441348ab915227040a189db13c6282c3dcc06f23391d7e41389dd062d1c0e1cd80e90ebe22ac48180e902aa149c2d0848b0f72260c495919910c6158c1288549081210c44138d3703ee1c0c183822f0bee07d24c1cdb3129f158c6c249038a4e34044818b0f12aa399c3278ae49207149c2458903129e158c69a494f9f621b9c0fe864f12c5240e28185270b42050c4a780e50a96158c481494f82ee31c418b831313061acc13e866292071b944c88c270d5606ec8ce866304f60f6a455c0e902aa0e6c3af85270b42276c45589031256158c4e1492b9f6207f444d4903920636ca455c39b0ebe122c07485270b42050c4ed88ab125617944dd857f15da4a24572492b95d23a144a748ab81d2149c2d08143115624ac4e185631259270e29389bb8a9224be1fc878a925b3ec40fe898a925731c407284dd0f5d22ae29385a10286122c4558b831d0a260a455c5270b42050c0dd919d18e20f6c072854b0ac63ec413f89908ebf03a40aa88ab073603a429385a106f61d7c4e18e050a4e16840a18dbb18e203942a5854f0ac6102421884251f6a24ac946864f13a924ae3f189cd135a402c1808e7d141d1d7e0a1869d0916276c496892b233a31c449780e5204246642a5854f0f5e0aac2b18409099e3784413867f0ebe483a495c9bb1d0a24aa4edc4dd096200a4011801d0af634da496c92d13b63a1603784c102ee277620480e50a9d24be4ee806f125d1ee600a8d010f713a0663880e50a96158c6444e7f8afe152a73bd2571cee3ed273ec6d9052d39de0728e618ac6152a727c5271c57011c5efc0430a9d2e9e2b68ba685ef330425a40e99c5603a417b8bde996b0c041ca4bdf9762122c65a8bba9507148c5d549bd8a42267628f8bde81d303a44ce839d12451106220831081d303a44ce82f7073626f436e8a830965392e44c8e67122903a60748e2b85ee26e628184b28e7b011c21e40e985ee26f40744149881e15c496940e98736267417b848b1c56392c074839d125103a6290869d06f626e481091991c660aac0748591232e136c0cb81490e7a1e44431867e9c97302c60e8c11130215cc71ac1fd1f6138ae1ce88aa9bef15a45f64d3f8b562fda4cec2f7133a26f66608d3f096926764de839b143a03b462187cb133926f617b8e4d137a38d41cd8e2b05ee37dc2818e609bef03b40b48fef0916408427a84b70052009c00e8405021e086c73b84ff1c9607f441383151bee104c17582ed0c3629049068b5e9c9703b47258e4e9cef3c0494781fd09fe258a733c1fd1e0139862458d32937b0bdc71580ed1c6a38cc4de8cc11a7d38d617b84b29c570bdc2598e2b07a238d2715c48b1c9a285481085031c56270a72fc5731419397635e86c10c6512ce26e84b29c9b330485d4e478ab6359a722c6b5062925062c491f6904315bc37244498ae6281217bc44905ee0e7447742f788920bdc4a0839b1b7613fc25088211c42131430786bf0d821ae410b91749c370f6c70d82869c43185c30884332385250617b850308920bdc1cd89409c3705c418b49e78ada279a4a0c9f317a225cc5e18bbb03fa3c0441384ff072e2cc457c8479191122860dd83da88930bdc2818e1b05ee22841ce84ff1282112446b88fd1bea3fdc45e84091c3b3764856444985ee22841ce84ff12821122446c5731195112648688d7125215c4446930103ee112270dc39d1156250617b85031281377e118834e9b931b641aa4b3383ee18424a0c397128203b45998b0923f62c0a599c94107360bdc27f848b01da2ccc617898b24ae29fc1808e4696672ccc5f3c5710aca2cfa599c1bb01da05cc70d853c92830e5c4e182f709fe28344ea81bb0ae2175247bc5690aea2cca468c6d91bbd2286450894105ee0e6c5f38dc9073a229444a892103fa23dc20984ff11a137261ce891097cf22844a082f707362a0e4dc839d1156226c0fe90ad104e104c27f88d51bea22b2450c8a112820bdc281839d1b9215a42b988f093730e7448b48a1943a250417b88a11c420e7427f889c91430e74450494185ee0e6c4dc8e1d17ce39140768a831ca6495c4a04e459c8a3934729c1fd190d39366fa899a9c8b37d46204be781da))))) (q (q (q (ReplayFast.packedGroup 6 0x2b5c1d78a9ca21b17b48e4867303ca42e2884c52f02a62a0c881ce8f0b492a0e2cf85a10962054c0f4499d950626745d7510182a21682659c5bd196543ee5198a370ae628fa846d08d0d5143ce08f81b29c6f2a7456b8c55173e38dc60e50ed8db242243624e3b953a31545cf8c1d092238ea86dcfb51481435e2a08bd6a19b09cc85c91c8954715dc55150bd86aa037436250bb98aa095456b50b98ce61a1c13650af92b615cc4ab509f85fa0bfc01550999a6a1b92844c303211140fe02b80a3207d425e0d7813ea11b138c2895089860a00aa83ac4e10a2541a62de85a502a218aa685c0511a15419e1aa906706a1418e1a8906306a9419e15e9063835a0f2a681c11d069d21764348d0310b9417e422856510a5053e0a780f5038a061a82bcfb3005603ec2a54cb3996630d2828cb6b081e2f5a805cabb20de27ca78ccad72346288a592cd17051236da56ec6c306a129f653e8a5e8ae32b745718af70ae22c1a56ecb250aea15cc56e4e9b963a2c4c8058ae499c33cc478c83d31d351bd602986f481af1b6c36240d581aa035c36241cb83963382827c167030d41062f68c748eb307843ac503f80aa02841e5834ea06314bc2d0502f91461b8a80bc6c917f9402601f807e9fef22545d649599fee15d42b489589fef25ac2b7895695b32b642b78aee9fcf1b947e0c6cd15353e9e35d85489f4316942e34f9f813a026c1e64f9b8d7646c27c9c3f708c931363218c4c97bb14845ee4f919f6a29ca7c7c2b707993b7676e86e09f071b9437386cb0d9a192c5354b21882a2c8250fc99f03fa287a7c0cbff1b222e6a7bfc09f0b8d2c862098b20950714845414f7d83ee3c027bdc50509e602b27bcc5e70cbd3cde7da8a649e5f32ac5fb4f2781ca152a792c5631f690a4e2fa82929e4707f43034e898bee3a22790c41f0a9d3c762b6857312d53c460fe8317062203943598eb10a9d3c3e20485509e1b081c109802a9e171b6411a85f508b618e2784ca9b1dfb388c4d04eeb89161642774c2c5058218da772c56d17593b8636586cd14c93b7e8da8a649dbb1aac3034ec585da42f2761c1fd0fa53b062b28d909d7f0dbc3784eb188121822756c58916853aae0818d289d53179432f4ea7884a2e1a673c4f119cd3a9602c910c9d43050c8434e9d85da148c85e4d319a62169274bc0a90a253a560548516905700544154613842a184a749d0ad14dd3a4693d860e8d470b443514e8f89ce12c2746c40f1fed3a2e2d485cc9d1308bc31c4e8586e605020a4cc1d173e05245b54e819f6a298273ec01b005210e2733c65117a9393637286ad0a75392e2f5920a9c37085c30b4db3802a20b26a4c57717652e8636686c914b129f653e8571147d2c965928af0967b1b2450c487190e2274c505857113e121c659e88710aee271a59ec9cb0aea27a2592c57715b1295652a8575146d2c8e31092b891ef23dc59e8b231a9123de59288f71b652c965d08bb90ade2c92702c4610c6d37868da8fb50ff536ce5a5856717d535265d5856b165d34d636686c9152134ce2b689c89a63139c2e24d2b8c7218cc11986969a0b28042d589fc9a0319444e74caf860e0c240154c7da1761332638c4cd0182146261fc2170c25305e11f86ec971715f48fb4b87820615fc2a84b658db208d42f58634952f158c2a846b58a3a1ad454b4b39892212f258bc6cb10412c2e31c863515d313b42304a97a4a6153a50dc42f250105562c0815494270b4470d4a078a721b9a4ffc0e52395276e16888a0937f17ac309498784fe0c5a4a8c1fd0c1124c61fc84b4925b24b4325865116a124b661f864f16c124463668a96920f07f494348a58ac61b9a44ac6cb0dc505d6217860e81d303a44dc817501d2305a0aac1030aa103a607481550a4e168428189da82ab03a449681550cc716048fb415581d224b41cd85270cc616840a1815502ea122c70c8895137e229450381bb1261225629385a10286241c4a88911112a07f48568df5116d25464ff85271616261c4a881fd062a1acc3048581238927fe638898781ca16048ee492d872e05d407486631c32149c2d08155124630bc58b814318e203948ee857f1259241e5c389071d0a261a4eec56d0aee2ce2496cc5518862d9432785770dcd198e07485270b4205d41cb8155098a153c0728143185e2c5c638892289670b74122417582ea03a425984dd096e101469544b381d2149c0ba84b31a561e2a259c0e902ea149c2628d0482eb05d44dc81750cc612ca481c1fd1205198e331892d141605d44ff848b1f4e27ea496c92d01d205d44ee492d81d2198c0ba892d073635245098409104e07f44d14a13872e15242b1848b163a30d464488ff1f4e23ea502c5f10c1d277626e8fc9096e101439946638cc605d44dc8cae8cc70e5c331492b9f6a2a22331c17509662774331839d1255253e3658be092570e6c074894f1255270e0818c7c925b05d44e148a38d921b2c5fe466382ea198c25a83f9080a228c074466382ea26e407489dd02ea0e6c245892d1b1a122c2f2866304a205a47fd83ad140a13144514a058d8614a42958d310729228e2a4854f0ac60394451492d929e24b24eec1751372270e2458e4d1a6526ee2b78be282eb0e5c0ba4903862a2774304489d8a4e15248ee83f9008a10ea3dcc0e524ad1d7e327925882eb03a429385a10286) (ReplayFast.packedGroup 6 0x111e12186a9099613d4283912d029e02b434588f70b16111c6594f1981ea03640be81389d6b1aec35e80e29c7710cc70d4e3781460e742f6860f0c22131488640a38752028a70fc5eb1b631b6411a8b0a912717bc211860e9017301c5b5856717ad052630b86110bde10e2051c39d01460bdc6d88893260207dc0519281084617ac17b88ab0292415c02b80591d6e483a0a4c39d11263ad40a486892502028c2a385430ac6108c2f582f71156387c8f183570056061c06f814310161b120a4c1490d51224e44980a305ee0e746d8cf292415224e05182f702920e7445591890d5242342f690b90f82387c062860f1f92351c559854702a6061a405c6c70dca3c6217bc4351c350526051814925024c042f58423047a0bdc7cd8b0a85ef052494080a30a8e150c9808243047a08240fb82e70e9610d421185eb16161af436c920f112605f409580e3005507a665c834e82930b9c1ce82e505ba0bdc0f4874b0146482c0a441e98c2e183c11e82432419052617b839d0292465c17380a30a2610d421182dd05ca029405490890796202c211843503d20d9408e8b25869e08f43088a838d821ae41a9480b8be208243eec22d03e90bde1ce82e701461f7410b807f2416028c4e180a308461f740fb920f0412085c17b856320ad0bde051842308ca0b9c3ee821700fe090c11e839d0292465c40585270a860bdc6d8480b82920b9c05182e50fba085c10482430846183436d9075047a0e741e386c515060c2c06d82f7213238ea3eec2e701460e7430b86110e961afc081854b0ac6482c17282dd0c2217c411d86bf05ce185c3a580a3086a108c1ce83c70292465c081854b20ea2a0c17b83fb030e481c84c8e3687f704d4125414985ba0b9c051839d0bda183c3088423086a1d2c0fb82092282443425581490fba0054837880a8293415c55980ad0a8e40c40a981a5030d028e1ce91d122aa05245028e1b2502185c30786c10d7217bc82880a307f61aa427d869b1d5e41ea1fdc149250241441ce91552311028e35c86c103ee0fec35484fb1e521a6c05191752212073c07a8b25030e158c06c8138a0a3052430b8243047a0b74172860f0d721b041ce90630292386c173807f0c2e090c16e860f0bde07dc1ce9155140a47441fd81cf20a203d40bf81e9232616945928563027e177c02a81af21c10fee90a83faa0a3073c449c187240e04da1fdd20f164a4424015414982920e748aa83fb09f61aa444990690d3608c49094f19a1763c62827c575207f15a459f4ced8c5a1b12449c149112640fc2b1904f01ca011421c85ef0c2207dc18b89f319da288a827c1cf0bbe3fcc0c381ab20a140fe1ce8ff323a2413c0228439005217bc18586110d8a07dc81f50fb82660932827c14907f6224c1ce81cf09f61aa47f9915523a2061c82780a702ce36b42eb9051824604e2827c69b260217ac0fb820906161b1481fc6c70dca43ec51143fb82920e7482783fb0ac60b741728365207e48b21fdc39d02920b94173874b209e41a416e8ff306ca40fc91084391982487c1fd9050a43f073c90f5221839e011490fc137030e047c90f8166a09f3fcc1ce91d12442085c3068209047a10e418583f7209e1b12916c1cf027e177c0d7919aa4430b9c3a582dd02924c0430886c10d72458c00b8045039e061c9038139243e158c828d051088f111c372521f82a213ec0564b25a0a23ec44484149873a45540a49069164a46228c5c2310d3544961b2824e964b05241ce82e723161d2c8cb8b24a0d34c042f582351d6e085c8924b25964a085c306823d048610e48f083f70b1623dc6d84e9b83620f2a6d8cf531e8a3bec6db8d171e9a3b3426884770c3e02c41538560964b05a459241499fe647441ce8e9b243e183410491e1061636c436286c711ee41a46d68148a43f4c0430885ed23113a6e7f9839d1d36085c104823d08720c2c1fb90b7209f1b6c35386369d370e74173874b05ca474498086110d821ae48b188f705923a6c83a859f09ba144a74dce97209e06d474d4eb78db218e2592c58b06ca23dc6db8b251df609f475b521590e242b452a41498dca052274dc3db1d35484e1b2824ca41f1f7400a90ad0fe529f684c8cb294ab295453e520d8d821ae483151518d061a2c13a511fa23e2c7280bc09d22a1111e2239016a417040c0e7857b0bbe061c196854a97ff49245ff43fb808a05fc21c83fb0b492b6e343866e95b32b642b4857515b547a650c864913a9472e2258c06a38b09e41ea51c3884614a42a74ef78d0619ba75ac5ed26021a0c886866f1d671eec4c14db1a21a46926d6d1d11c32167a6c9cd931dee36c413e8eb49b27364c13c827f1b59364e6c9827b1d6540c60a99030a32f0acc1385193998212c28c8c2b3057219ba8c5c39d22ab45548d25165856609b2828d05122c93a5e04d8e96a31342348bed2ab0d5145ee955908ca2d3011c307504f803203fc827516597ae4b4c60e515d83ca09ca8a0d10d22821a1426e91c8a2ab17b48f0910c95670fe40154aa587f23f1a551caa3154a15d45594aa38ae62a8a0a4cbd7029230d28a6c0ab04d9450666084aea0a341445cf4e379c6e268a89fc405095d43ee188906f05da289a52aca550aee43ea7bfc09b1efd3ca628191e29d5f0b1434d4d459d5e35147948e510f4e3bc285dd0bb134544ce2ad92d4a23f)) (q (ReplayFast.packedGroup 6 0x379e21489be86470c8c6f34f8d83ee4c5272dc57923a5361e2bc854a9a7b16ac2e64cd585c21aa232bc5e70cad1e662f386790caf095432f402f805e195c7c687990e1d319e30f8d3c98cb396c6c34c6198ca3354630827918cd335613d827d19a94c6e6e38610a63317ac36a8639182e4c02349c6bd0d254c5e6a986031abd4c56170829aa1a71b6467ac2350c721b041a84cd38fe2434c41b4c6598ca334c13f8cf49adb08d41708d6c991b10bc64691cca627009c29692b38b4a4acc2cf53118be2082c8e642f385e6039c189508b858a19ba3d2d08b0f494c3e2cd8fda844b0774112530d8d660c42985c4c70182137428a50d5a1aa0182717c0c1099638ba984c23b04894c1e16286a8a60b242c0768bb8a60718fc5e452ff839a3a1294fc6450c964a7a97ecbbf25f319045e352f785ba08c412652f38d163c62978c68b0d514bbe7688e4106563cca976c4050b2e12da975c1fd2509448e00d9122a5cf10bc2a450a7a14e429296fc57b0aa13bde02285489caf17cc77b4d79a5be395c6bc52e58d06460a971c2bf1e314b7e0b88d78a5bb0ab41134add8d762b727cec66904dd1eb626c87ac9f1b02c402e4f8b857e09d2777c4df08cd3b8e1af8e59846a091a6f9c5a1095d37a61af83ee9b1336247768f8b0c423e726c4cd891dc6186c7774d898c3e18747c64d7b9af605bc0b58d889af735ec0b88e589b0f361c6b04de79aca37a40b68df29b0f37c40b68de69af3361c0b58d789caf05bc72b52d9858a1a5a067c0cf02294b5e34782670cdd4b567bf80aca597491c1364ff9a48e3fe2853d0a705a9457e8af813ea593120489352c78d9a1b2c51a52c3813602a428a52bb835e4a6a95ac15f254b006495252b38356057a953c347067e0fba6bac06900ce35d23abcd591aa61d5c6ab52a5804e10ea185c029004e0c2c85b428da0b60a340fa529f983e2ef42b98c3aa53b13941ff8468a52f187495a87550f32194a943d19508a600360068013203d49c61fc8e8e8e4f136c3404333809e0144199406d8e4e01b2932c4a50b49490e5e1857b184d49061af835106aa09341de82e322bd4586023821a86df0dbc10a91610c210ff61b683fc9dbb192c76e43fd842a22ac7e68611064e0ff402280f7005548fe35f85a10b4a101c7475235865e0ccc0cc8114a2ab183c85c84c522a948ce2f98634a4633ecc2a4522d8a32127c26646858d0a19ba910c1c7077e0fba6b7c2e526021aa430884e30bda1a6c1618d6e9b17362c472521f86c207341f75215808e2aca8f5c4c723d5469e310861d1e911a461508690a343067c062904aa263067c0af5033834640ca80ac04d202944761ff8fef243217cc234505f857602b27ebc48122613d4e138826d03e619b2767c19302293b360cd911c9d5719a45ad4e318bda19ba411c3b107a90dde4118376909b07dc12548458be6469a1bbc88506ee16246d9437780aa0ddc09e882d90460de4442482390a632ac434437786ee214c4118379236a2212411c86900b201542b688851d9e04bc2aa85530b9638c21bbc82d10a600ec4348055104615b4442837702063f5c09f482390a6029405085c51d9a208a416c85301ca21a48fd88449047016402a8e3f1ea2155c7a347eda4ae1fea01dc6bb00761fb4755886920be20b23f6c7ed1fae00ec416856300aa0de409f403b8fda00ec7eb8869105a22142b6856300aa1f8409c882301ca495c42686d90ff500ee41688850d76158c8d8803a905b20b48d088849d9b016402a8f450ab638f2416c05900ae1b5443c8015105a16241bc8f531e8a187c766520d83ee0922843c365069d1fb643487ed1956214a7d1c66909612e2e0a290869097040c73f4823802a208c02c85630076122400a88230852218c425485d8afe47723f6c7ed17162174427884110d20dcc8fd805501ca03b409b81cd0f8921767678fa310ba1aec90685a0971700544428b8b1059483e214860ea41b028400f83970746057a8c4c563213146061b9813ea2eb1b641ad92c4a2830bd41d7832ea13710a49404865807621042b28864a0f71b5c1b49264891b01ac2465075809e426a821c04f2085418e0c79180a0a3019c96a4f9b8a061a0c2584987930e0f6a7aac21126013d3630788ab24f53ca602284389e3303148384efb8af6152a6f6c2d107b11c8e2bd872299a317ac6f64c3f860a0c0c36c92c30bd63c2c93d8c3f21112cae6688b2b0aee2ed20bdc0a701521a5a051c3a70752028c281817a9c6f18ec96349c386a608fc1ac473f9ea2156c7a2417b814605ec223c42f138505ee6d980a31c7622ac223860f0d7e1b042f78efb088e183c2f786c10d7e22ac71b80a31c7600ac07a88f702f6038c08e860f0bde4a0439f417b81ea183c2f78c7d01b205ec659c58b0271111e0518e3b1156108422386bf0d8232cc77dc02b01ea40c40a980e30b4a046c24e85c4996723dc6594e75823a0d52659c0a3088e18342108e2101ea17ac36086bf1966038c08e873e9967028c223860d084238842f586b90d820e741d180d90e7e0d941aa8ae986a629f61188cb88e7f162c2328a7c892b0ebc1ea4447814638ec4558421005618441ce8e3704e6111c2978153098a1692223c0c9097205a4262858b11ee16f478c84471df63d447a68e7509a6065c2c7814b0e7e1e3424a849907ea196c7a28ae91ea9) (q (ReplayFast.packedGroup 6 0x134c6b183ff0cd209d425b837b229d1d5e04482791aaa06243e88d5d0eae359c0d7909d1a991f460d88d670eaf134c94e8d6285ab12147774279a31e09e4155c0b918b109e69d08189014e356c11f8c591ad2354c026939f21421c346b387690fa2357415192371ac609e46a681a11aa20f4c2d990f7216e355c13b8d6b03d63e7213ccd5b0fa235741518c59273e1c343b48d692142359c384804d216a08fc6a993a10e6a1ca415587571ad635440cf93a3242e0b5407982791ac23eec6ab47d1a7421ca485a8189035a06a40388d4d242e358415581151ad6391c3e853a3831206840cf81a3226635346a792171aba0ed41d7811500ce05342d8905480e306240d681a90362353490b80711acd4e86382939f18b142de15290b6a73f35a48c780a9017246140318d5f08fe11dc6b28e431ac142d69a990b4a6cf018423e84771abe17046b050b59aa642d48c751338342067c89950b598b200cc19480b921961c14394939d1ab60cfc6b48d4d216a1d5c9b38d4ea73b06b40d49133a26635329cdc3391ab942860d781b1034a35343ab8d50a0a31dd43be445589b213546b08d63090a3f8a158c55b08a90aae15881a305563542158c2b100ce353c0cf90511aa10ac662c8d5d056241446a8819f034a353c6b384db273600cc6a9823d214202e46ac539b834a359c26d82b1009e062481e80b9231f4e646ac50518eae35a2155c1b11ace136c0d48d4f00ce06240548c59016e0aac8284757a7321d5a899d0391a9d1d5e9cd8d6b18b202dc6ae81890152029c6ac82a307a6429c194904d0ee21da48c390f705b20dec13b869d0f761a6434b8d570c5e19641bf8d610eae353c89981ab1acd429e62c8d5d07a60a8c05b93531aa600cc853827704f2355c0f58fbb1f5209bc6b086190cd2463c6b1539b98b202dc6ae93991ab21a7c40a876526a61c248528d52a73309046ad5133816e062423b855b09ae1bd4151823d1ab142de34f82d8a143019c0c490b72141414689990511ac10aae054809b01420aac15882a51aae35746ac9283035a090409b505180ce41448508555006a35949bbce431abd4b6e02682af0c3a4ae680f8cfd8f3a001467e510f80b202b490d82c1056e355c6aa8d5900d2078488780b925b64ae2723c1eb1aae078c6a9802126ee18bc1018e471ac14dde01493951ac2156c2ab8d671aca06c49bb53978c5e4e562768468a723031c6ac445188ee0254043829d00ae0fd49c886191f5208ec05a8d57004a354c14f80331ab20174382877708a24e4c6a6855b018e3f7c6b35393835a048a9c8c087231e42de01993808a63015c1a286c5216e03747d98530a71f354c98b9296a71b11ac23e846307ee357a887c61f0c3a35848878d6a9f2f0dfc0a642298332013c1958f9720aa41943a7800f04513e5e004800b1f2d4e2e14e82b5056e35546ae81e106564a86114872f254109660c6818f1a9a0d1c6ae420398b2077c0fb862f1ac235a430c80af013e00cc23b805d231e1c143838d6320d6031c37f8d5904f209641018659262e0fe426284b0a71317240e15029a0520172882cd63253a35823e1c3e10f85095e14f8279214e441412b538788ee35a29c2c46b015e4d529c1c6691f41456e8ad8d5aa703356c11f8d52a6ff196413a40118022004c08a872f04451dfe3be877f1fca408c08a800f04454df61bd937b82d2057a9bac18f05461e72096c12d26ea4de60948d5a825b04b46ad50b185420a9c6ac90b11aad4dde2718e26a6eb047408f9322a42342dc908537380ae42948658d53005a078c01a802b216e357a9b8c61f1ad1391e7ef8e46a6df0afc27486690d354db613c82d6a6d70cfc6ad478787ea203c3c3905324124da623b8c58a5db139c9765367833e354219cc3391ab54d967f18d60a6c70144390901f0f1a004c24d4cff80d233fa9b0c62109b2414c3a78453002600da9aecd5f125f131449752db8c3a20cc3aa87730cf6196432d8d6326ba3fba33dc69f0c3a0a8433d4feb8d3e187415092db00d2019c0058d571a9e3fac1118393057a09dc3aa82710ee6196433e52db8542407c96d81e11aa60e246ab53418c3a459c9a0535d8312024c9b080c51aa2062c0c8935ca6c3139402c869f0c3a0a8490d8d5710661d5481b87730e0a19f432c8d8f098a357c8c28c58a6bf06740ca935d9ace166c6a751678002002c8b3535ba06e43229acc1a509d64d5e2ed85c4a6ab018c62c50c1a18235328a2d14504454d4e11f8d5aa6a3356c9a7c12d18b211d46b2534da69a04a46a8534d8316481c6a7534b806e35829a4c69f1ab20adc3d543f18c420fc426c84569bc70b9c1274d799af2378a567cb13159e0ebc5484acb95122c3c1d78acaa68f02d4127534595f22c242b98b1c9e3b268c78e898a837b02dc0de48c395ee230c07689c087bb0f7461d4183830600f601e810ea68701140875341855e017a99fc1a901c54cf608d80e2a6771b54919c68324654ce60e485dea6674ccc37d533794c22aec1d78af895872b0c53783af16054cce99985d70e294cd68c886870d514cce35d84e10b7a171474b81ab24c9125624a8aaca2530e2c89453319e1a0c9a997c5870b794cb68f08436a657006c014843ca6531204307532785ca093a992c6010d6d4c8e0a0917102714c8611a824ca63f0d748e7531d875e492298ac2350495) (ReplayFast.packedGroup 6 0x19c04880510e421e3482a87090cb247241f9858f0f0d0fce26780270032126c24c83f30972357c21d82d988d64d520dcc4cf0192009427684ef09d235846b38d630b1e20dc1fa86fc82971a546aa805101b2353c0338091019200940ca814b03860b6439d8681099e13b427784e90e4235846b38d630f1a163c41b83f506fe06e424d468185b21cec0a581c301b2353c0ca86951aaa019c06e80db0122009400786810c3218946b087671aae1f4438c86590cd2359c6b184d70b1e4d8a3b3c1950122032401381e106fe33fc419814d09a21d342c68d6320b212dc32c825a8e334e0c3e84681803e003c05682d90e76052c0e180d91a9e065434a8d550192009c01285b50e321d9c6b186810fa23f846ab858d1f2d1d9e013814b0e324e546b081c301b2353c0338091032a1a546aa8051003e003c05685b50e421e341fa869b001e196424d87598b1a171a38cc14b038603646a780670122065434a8d5500a2009c06e801f001e02b42da87210f1a0b6439d80c9004a359c38c8d630b1e20dc1bf8d570fa21964393c49b07ea16da38ccd4f0d02168425b468180a2196433487591aad16d62da8d6709ae16de9ca8d608b6b003c34c850f0b890b6601380db01ba052c38580d91a9e065403380910d2a355402881c3012e007c00784cf015a16dc6b387670ea2009406290e11aa235641e982d90d3a16d46b084d11ac61a6430c88331aae19a43e845b789ae35842dac625270a4aba0e1c01f001e02bc838414b81b2353c0ca86951aaa0244064801f004a003c6b581c3015e02b426f84e109ba35846b38d630c42163c2db85531aca052c3d087890e4e203c0dcc6590fa2355a0a5c4e11ace13746b1858f01121cec3ba814b0b6a06e40958d508b6f48ec82885b6838735ac34080d91a9e019c04881950d2a3554028875d0e3e1e440e18d670e3218746b4471981221c9c32c871883871d7401391111ac2356c34a8d550c42014406c8d4f00ce02440ca90550e12414c9a781c318b11d7626c84d522091a066b586951aaa014406c8027003e003c30c87190d02133c26d84d91ace35842e28fb922591a0632c86191ad6353c0ca806701221c7c3c886808e3303646a781950d2a35540288091004a1f446ab81e106fe1c6412d865b1ac633fc013801f001e133c26c84b11ac2339c896471980ce0244064875d20b21cec38c814d09b213542c68d611fde358a34ad36b0d2933b630d8d688d2b037406d802504761a546b087798c5218c4362469581ba036c012823b0c4e35ac30c80d91a9e1a543bc8c588f0f13846b3477989b2032401284dd09c2358c6b38d6907ea163c23b84530f0e1de46ab87370f0a20dc37ec49b06f64dfa34acc59003e003c05680af01ba036c012823b0c4e35ac26c861901b2353c03380910d2a4e1c37e4695803e003c056829d8316080e0628d508123009414e8e470d2a35ac7ce823b0122353406d80dd0c4d024614e82030d2a35ac0128e471f3a08ec3468ced1ac2024406490a104f3003c07981151ace155c13c50a19ad233b46b080871fca1c2c815cc5908ee018a7cece4727323564151939a99db391c67686951ad533b601393968d2b1a5472342039c8e080c6b58695854a463a101c4e31c8e0a7400f8025001e02b467682751aae0a7c6ac869504064e0234ac2e70d2933b614e801f1c8e009c00c8caf1f3a1a6c313c62719d93e76013837b1c8e0a74064800f01ba14bc0708d4d096e353c6b1869b0c3218bc6b08cd31f37171c6b34ecf87360a3c1ca4e47803e3554713c2af1ad6003c27190b09073066c0c88d4d0f534de46a84749855e156c31092a080b706340648003242e4dec02d4735857241c220cc677088618da003c755206e1e043828453000e018213cce271ac9076e8118558838701740038452801f003c62c41a788ce3582007cd6904f2355400780b71aa206840cf81a31a9a353c6ae832b226620e43988fe5000a408c38593670c324b72038c6a70a31003e00782791aaa06240d38d610c3e11dc94382ad1aba01c48158062834f10640d38d6300d609e46aa87a91ace003c0c480a925b635ac0ed8d65038641dc9bb41c380d609e46aa8051031202a404d87050e161c243948735246e1d1c42b82a7054235746ac81a3035a06a49ce86a71aa235346a78519242e163c2e4814d1f56070a0edc2791aaa1ea46b3847f03b510660d38d6300d609e46aa87a91ace003c23584851aca076e03187050e121ca442b8d5d035a06a46a68d4f0aaa485c76741a784f2355400781891fc611ac2408d5f00c600d4383870d0e921e3c32a8d6b034e0a9c1508d571ab219a420c9178834f09e46aa8051031240f40338d4f034e06a40ed4655855e4d0220cc6190902357c2428d6508d6363c25c84fd1996391c0f293170caa33a420c4e47814e1f4613a839b04dd1d5e2f986690c69003e054809b01121d5c6b587a91ace135c2698d611ac60ffc007846b08fa41246af84c51d2e3e6c28a400f8eae35ac04487a91ace135c6b0800f21911ea613c8d55031206bc0d88d4d213a35723abc089012a09e46aa818909b6359c0d781b103b743046ae400fa06e1cd4394809504f235543ab86191066088c1138d5703b6003c3e88d4d065635740d181b11aa2359c3d484d30aaa358c7f184851ac91f460c480a9014e069c0d78d4f1ace)))) (q (q (ReplayFast.packedGroup 6 0x3574048849b0c3204540ca8329001e356c02f8d5907c20f3202fcc59022a126c30c8091004e0aac0cb84ed08c211ac8b3805e832f0aac08a80511a9a06e41958d5d032e35aa0cac2b7057a35646ab82ab19fd045662c81150112133c01383f2822b009c26780c9012601446a687050e52045423081b9090a35946b485551ace11a46ac8195018a04e20cac70d0ed21c1481b8089099e126c0dc801f001e02b42d38d550c5e0b0482f8d6b1aba355c85b83af0329169e24d8619037201446a6801f001e0cac4198d5d2436355a234c0511a9a007c00784688937009c8894469a296031c6ae90c5065635521dbc0911f52355c03490148373137c013846108d606e47f2870b18b20edc6ac82ab00c50f3e2408d6920ee357a0dcc0511a9a009c00783cf1aba126c049818d032635446a780df01c231642348625018a06e46b5449b80a235340648112879f01446a680c90332044a1dbc0511a9a032411082b9056a0adc1598d6b1aaa35746ab8d690c3a1564811873122dd0cee39785588443003c3d54195832a356411082d9a7323552110c0511a9a0664034804f01220cac16c84cf09d613b404b8d671ad61dbc951419580a235340cc8069009e024401381951a9e0cec6b183cf1aaa0cac24d82210eda41541db918709a60f446a88d670f7a054c7e5449b899e13ac27692451ace126c6b543cf832a353c07080df00a235340cc804f004a1de41e780ab099e13ac276823b248a359c6b5832909371dc495143cf832a353c06f80e10ef2169a19dc1951a9e038406f802709ca0cec6aa877908d10cee27282d980a235340cc8091004e0cac110876d077508863a791170ab1065606480511a9a06640ca814d012201a42c682d90442355419590751ace009c23486190ab21d449ac876f230e354216cc4eb09ca359c2c78d62844301a404880511a9a06640278251044249143c8802705b235ac19d86190c5248646b48d630d3e196c33e433b80a235340cc804f01224154384802708c611ac6ad823f18b245ac6a94221804e133c11082d98c5e11a2110c4cf1ad6135488e8d62832b01446a6819900d2013c04887390e761c2404b84cf004e0b64230414b8e721d3c0f080db86560882028c027067635ac06d85b702960cec6b582c31aaa0afc6ab81e1012201449b8822280a3052c19d8d6b0586355402880d91a9e0b146ae82bf1aae0dfc0f082b91ab20aac0ca80ab00ce024406480270e9a1d3c82c873720aa096c0a684d10cb20f3a06dc14b067635ac1618d55057e355c0f082b91ab20aac1628d5d015603646a780dd01b6024430c86251ac21d9c3a982228677052c19d8d5905660ad46ab8d5509361d342da8619106516d624d874d02960cec6ac82b51aaa0acc6ab81e12696052c05585a7804e11a224dc0d91a9e052c19d8d59056e35741598d5706fe0ad46aa81e1032a02ac04880c9004e416439b825b029a196432d83cf8b1a12dc6b1433b879e358419d8d55029602ac013823308d10f3e19d8d5518b2013406c8d4f02960b046ae82ab032a019c04884d90e3e1da41e783d30f510f3e15590b71ad10cee15583cf1ace136c19d44198caa35a21f9c06308d611821e7c2ab0122009c00c8025079e13643ae8d610c3244b47eb846b1abe31646b4869f230a4e3c38687690f1e0b5c32982770bfe356c1b6821a879f0aac19dcc59032a014406c8d4f00ce024482a814b0156009c19d8d6126a24d8219dc46908c21864235805e832f3fac6b44195829602ac04e80d91a9e024400f80850126065c0ca8d671aba3f7c1608d6b18b2355414e8d61270e1eb214ec00f0373443c6b4414b803e003c0dc80ad04060a746b0833b1ad6007c00781b9015a009c0a584db1ace44b47dc8ce70a1a21220a5c0d91a9e062c14e8d6107e6358c0a586192539052e34a8d5500a203646a780670122007c00781b9015a02bc38f8791012e1cec14e8d6107e6358c19d8d6b029635740648027208a0ca41e7837b029a163425b86590cfa4d246b4429d867635ac00f800f037202b405786951aaa03646a780910c42136414e43f387e6358419d8d6b09aa122c00f800f037202b4057814b1aba1a546aa80d91a9e037404880c9004e11a430c84191f42359a1f9c33b1ad61a546aa862109350cee00f800f037202b4057814b1aba1a546aa805101b2353c03380dd01b6024401385a70cb21a046b186fd067616d436286670522355c19481e120361d343a790590f0a415412d814707e50cee007814b0676357237ec00f01b603740a58d5d0b4e1a046b186190c4a126c6b046818cca0cec36245a7803e003c0dc80ad0296357406e80db004e3abc34b86190c4a358424d8d630a0e12c224dc01f001e06e405680af0d2a355406c8d4f0122134414ec29d26a24a1a20cc05100ce065c822809706521cec1e7837b106d0fce32c85f30e4d0cee1a5829083730cec0dc8d57099e027c0a58d5d0d2a355406c8d4f0122137c84784e11ac235ac6b38621032e33fa19dc6951aaa03646a780dd038635ac26f84e109ba35846b385a71ac618842c78c59016e35440958d650aa610645ed41b9829635740dc8d5b06764d320dcc4dd01b2353c0338091099e1a546aa8051012e1cec390878d037235ac82a9053019200946b183f304ea0dec41b8d6709d6358431083f526a2114a1f9cd63099e) (ReplayFast.packedGroup 6 0x13c0a68d55022a359c04b8d4f00a2353404880c90b36358c035819b037235ac1628d5d033242fa0dcc19b012e353c08a8d670b36358c2c6804f029a355402f8d6100a2353404886210452411c6ae865b057a355a0cdc0ab009e04546b380511a9a032404282ab1ab211a415c82b3023235ac6ab872b0f0a06e2027c14d1aaa04546b3805f1ac201446a6800f0aae359402782ab032a356405585d708d20ae415985bf1ad6355c310855925f606e2027c05f1ac201446a685571aca04546b3801f009e06346a8918d01564242027c14d1aaa017c6b082751aba013c15b82bd058a35646ab8d6b00d20784591404f838605346aa819b065209d46ae805f1ac24dc40a68d55012e353c0288d4d009e02440128cff203e355c0ee8393240648146a9922504ee0f4480c8d588337017c6b0814d0336355213ac05f1ac201446a6814d1aaa0cac0cdc19b04ea35ac0a59371012205348228d5484eb066c0a68d5500be35840488621208a070e08a8d67012e353c00f800f00d6358c273859b25a9066e08a8d67012e353c00780ab033601ac6b1859b0b8d066e0a68d5500a23534027809120aa1d3c0cd8d6b057e406c6ab419b80be35840488621044d053608a8d6703360aec6ab82c31ad601a404882b51ab20aac0288d4d009e0b046ae81990e421e340dc879d0e8202ac007814d1aa20f4c0cc93890b7d06e604b8d4f00be35842c6859b101e358a0a6c19b0576355c0348091056a356415580511a9a013c1608d5d03321c843c682c31ad602ac08a8d67012e353c02f8d61029a155c6b285d903723f6c6b1858d101d05360cd82b51ab20aac0288d4d058235740cc82bb1aae01a40a641b989ce4c3a0cdc1151ace065404b8d4f00be35840288d4d009e024400f800f231a13846a8818d18b2066c2ab8d650bae16fc2cd8d6300d61e74382902b1ad1066e08a8d67012e353c02f8d6100a2353404880c90ef61bd403584711ac6357c2cd8fc8832b007c00780af21bd053604880c90ef504560a68d5500be358400f800f032a066c05782ab1ab21cd415a8d6b19da04520cdc05f1ac203240288d4d032a066c2ad809110aa41920cac14d1aaa01446a6819b00be35842ad809106524e646ac8d5b055608fc0ca8c591aa600cc02e870f076e40543c0861925d106569b48d68829b05346a8805f1ac206e46b5862100a235340488195016e31620cac19b0ab600320a6c1951ab2017c6b081b91ad6188413a80511a9a003c0e1814d022a0ca4195915b1ab909d602f8d6100a2353406482b3056e355c6ae832b06763b320e1c1b91ad606546ac805f1ac201446a680c906f6070c15b8d5d06564a8c87a8ecc8387017c6b081b91ad618840288d4d0336156c04b8d4f0122007c8d08d630efe1fc20dcc1951ab201446a6819b00be35842ad809101920ae40e1877b0297025c6a78027004a01a40358d570296358a0cbc62100190656155814d80a235340cd805f1ac2156c04893710019052e274866904ea057425b400da32a003422b4097812e06546b5801f001e0ae4863819509c635aa04bc0511a9a025c6aa814d065635741948d590296003c148414d9ab2052c04b8d5500a2353400f800f029a133c05680c518b21e9c6a8414d9ab20aac0dc414b855606546b580971aaa01446a6819300be358404880c9001e02ac16282bf1aba355c195837f029606e40a684d70b1a3e6a0cac0971aaa01446a6819300be3584048862109b2065c19a8d59055609e419581951ab90cd60cb80ab00be358404b8d550c4201446a681930192003c15982b71aae35740f0938b06fe0cac3a48557101a359c6b2874d0e6e0cd40a6419780be358404b8d550c4201446a680c9003e003c0cb83cd015e0aac08a80ad1ab20cac27084dd1aba356c6b38d6307c2446466943cd80be358426c80971aaa01446a6819300ce013c048871f204600dc67e8c5884f3017c6b084d900a235340c9809100ce025c6aa86212089065e02f8d6109b2025c6aa862100a235340c9806701220ca4822811580be35840288d4d0192007c00780af015a138426e8d67108e358a04bc05f1ac201446a680c9003e00940078115012e02bc1558d59056a431439a90e1047613746b58d670652358c6b4861b108d025e0a18115032e01446a6819300ce017c6b08091012e35ac6b48c590c3642aa04bc06700a235340c98091009e050c08a8197012e3f940648025058608ec1948112832f017c6b08051003e009400784cf09b2135c6b58d67058608ec056830501c614bc7bf41158286014402f81150286065c16083cd00a235340c9805f1ac203242718d6920561c143948278879b017c02881c30229065e0cb8d68837301446a68067032603240489042832f050c02f8d6100a2353400f800f022a0b0c0e18197099e02b4062902b018e35443828d590e5240e419490a6832f014402f8143022a0b0c0e1861900a235340c9806700be358404890ab18b1045675a8e5d0c661afc071405f80a2353402780910936186408a805f1aaa18bc6b58d69032e353c033819303721c7c3c893991ab21a7c33f41b98936017c6aa8233003e003c05790e4832f037c070877880bf316424d861903720ca40288d4d004e0cac02f8d5d1ab602140cd818d0326359c6a88d4f09d60f8c9028d57106640dc38283f280bf01446a681b90656)) (q (ReplayFast.packedGroup 6 0xaac006809708d6022409184190db24d7c3ab8fee812f004c9b240858026358426f805d053a316202ec0131ac2016400380111aaa0a8462c82ab001e133c01180891aba486c6ab805d010a35ac2e08d5f006a432c3828d69206e18744194085801e004c6b0805900ba35ac26a8d63099e001c0088d5505420aac62c80230112357490d8d570c3220cc7f190370e0a0f3a02ec05d1ace001c0088d5505420aac62c8023011235740098d6100b23f7a02ec0070022355415082ab18b2008c0448d5d0026358402c800f09b6134c6b58d63058a412a011c00d001e0172009c00d001e008c049801300bb04b4091402398b2001c15580111aaa0a849b8814b1ad1004e00380111aaa0a8462c82ab001e35340098619004635ac6b484e30296135c6b39357009d008e62c8007002235546a682a10556003c3d684d9032e11d42ad8d651ace175c3154013800e00446aa82a118b20aac02680131ad6188426c887b2571004e6a68007002235541508c590556003c6b4861f08ee21ec34890a92146358c6b3804f0026355c9ad883280274b8c2cc8669004620a427f8e8e8023004c15d8d57058635ac00382ab18b235a434f93531aa61d8c00886590cb61d946b18709125e46146af401380ae003c8258d6300ba004c6b0405d80ae003c872401380ae003c00990df1acd004e02b8d69000e316400780ad09c635ac30d82a5107242a2008c29f26d9001e6ac8d6905b2001c007861d0c3e35ac6b082b91d49001e62c800700aa015c02c8d4d002235546b08477010a025c400832b1aba356c1218d5303ba00cc02e87050eee40dc00982231ad602543e182b11acd025e0038c5900b2358423b80571aaa01540088329012e354c1218d5a810b316400380591ac211dc02b8d5500aa0044349808506521b641aa82431aa6025e1128033205102166ad8007010a016402b863718b2358423b80551a9a1f0c6b384d701e60ac2042cc5900ae355402a80111aba0ab40444007823235ac62c800f029a025c6aa8637010a1c5c0568d57000e0adc03488331aba1d3c81b870500c6316423e847f1abe35943a1845510ae359a04bc1191ad6316400790c50316358423b84dd1ac60fd404b87810e1e08f46a9803300c1062e15a8220829b0b6408c8d6b18b2003c15780850e2e02b46ab8007106640dc382814d1ac213640a5414d98b24e349aa4085855e316400780ab099e02140a587ab1ac1052e23b8560810b316404280108233003c02f405b82be0dec8c3403784b20ca46ac82ab001a003c19c8d5d07a600dc6ad833f06820cdc6a6937300b6492a01bc25906520aac006837b0602461c3b687710e1241349b9834d1a99004e81b8777006e004c9044115855643fa044cd4d03324302043c5ed0c29021605b87a880230aac6ac800f000e1eac6b080b71aa2353400885571aca04d46ad40119a9a0aac6ac800f000e1eac6b084770112021404381151ace438402b8d550c3e00443bf8452822b35341558d59001e001c3d58d6108ee022407981150562015c30f8d5481e711dc3be87811fca1c3c079800300c1001e62c82ab1ab2022415c82b5056635ac6aa8d570c3a20cc08c8d6108ee001a08ccc59016e35449bc8d4d0556356415a8d55056e357419582b91ad618741598d57106640dc38287511fca0214089800300c211ac23e91271abd045600780af0556356439a8d6b0f5602b46b084dd012e0fd46b140c982ce353a04bc477241102466b484811abe31640268059001e355471380911ac6025c6b5805f1ab209348c28705206e03246ae81151aa24b8c6ab901b065604a46a6411585560034007818f22e24302064c00f00b2017c6ac82ab09be0b1478c80ad19ce3ee46a8850d019221246b340c9832248da04bc0911ac601646aa8e2718b212046af846b09be003c26a8097015a1eac05780c5049a10646a8818f031a062c6ae8d4d043e353a04bcd691aaa187426a8c59006a003c04e910f1aba04546ab82b31ab20934155918508321c140cc90371a9a089c194934c812301646aa8e2718b212046af80351ad211ac0488d6b0c3a025c0648d590566355c08ac833206e1c1403040c99ad2355430e8c5905920aac8c2869f04921c1438681f7206e1da4419828505ad025e2408d5f006a35a423584df00b2003c05687ab19ce02bc6ac8d8f00ba1964382879b0cf502461ff80591ad212046af8c59001e017c6ac91850e0a40dc04b8ce71b1e19a4048409798b235a42408d5f001e016402f8d59230a1c1481b82bf0123355c41986192729017e063873480a342746aa404f899e003c2e281110ab90036007801f004e01446a6805f1ac2025c6a7800d099e136426b84d11ad6359c6b1859b095e3f2c0f68d511ef60b0c15c82c51aaa35646ae8c7b18b1003604b8d4f00a2353404880c9003e003c08a8d67009e04640068d6b029613bc05680c521de35443d88d58801b017c6b0814d1aaa188408a8d670232065402780511a9a024400f800d031a46346a84119809e05346aa805f1ac201446a68091033604640dc8d6b0c4208a46ae82bd1aae20cc3aa878124760fc46b18fc91abd0466055804f029a355408a8d6700be35840288d4d019202141558d5908d20ae415981191ad6355c398862103b506e6027814d1aaa01446a6809101920b1415f8d5d1aae066419590d88337) (q (ReplayFast.packedGroup 6 0x1cbc41944518d821af4361924720fa3e2c31a44458da62a72213c0f9020e00aa009c0c50025062e1b9818a8833128498943cd804a0f32038c0c700e1003e063800e880f17dc96b43f5856e40ca1f9c4dd23d50fc62748eaa87c70d8491043e180ca35d21e8c30521790f3e36a8634879b006488443c5a68e09320c9c0431ff9033e0c980ce838f071c1f743b98b363f821dbc6bb0ba50e4e0ce925482331ae4360811886f715a47fa435d87ee40ea1a0c6e10d564a2219fc64116b10cf62bf91d2867716047ff43398ada1c6a19ac6d5260208fc960432b8a4e212a16cc5890e290b5e11b81f4858341ec09142bba536450c2a542b188361522155c57b23610a962f591cc854708d464142a18daa17ac9808c1716150a7e8f7829d925e46ea148c1a902c502e605c903c8027138c00942858b0e1c5213cd069250109d68a087a31f55096e161824c84b3306c0a2892684af314462b867918a90136032804d01624bd2038c4e300e108a60378286844f0a6c1cd8f8a844b19cc33682bf0d31088e034906c844317741ab421f85de0c52101c2c10475078611e86a8820304040a041dda61a181a0edc0370d7e49920e8c4130a81070e0118634837b2dac5a6856d167d06e687c8672834f19343258b6a83371b0418283031d210666213861682cb057c0b281ab0b3d065e2018460832b00940148e7d1c4210f20c8c045227906361d78ae48317074409f414d86da04242a586c30a5214ac998414b8c1e45642f78c7c828f034c0b0411988061192004c009088a04643278649187104662228119188904b62dd9100823317fc2228c4c822b00a41368273057e06fa089c407096903ce8d2804722b1036e2948db081934b9472b8fcf257902be7a688ab237a49ec70d40978d06211204ac687228d024e218854e81230be41ae8105064d022e2ba86e6811316ac6024085854e33fa031c0c71fa90176212855080b73bc41958e5080a315a46c8404f8362171201bc4a50ce500b687384cc80471b0435c835080270b14915400f8572455a006c4c70f26478a004c33d103e0f145b3400780ee1a642748672800b127c8c1400389921d2a000c001001235540018d5d0546463a001c0091aaa4e6400283290012355462c8001012a001c0578d59054a0a7c0018d6b1aae35846b48fa908a218643168d6322fe4af49ae4005801235540118d4d18b2000400380af001a004c6ac829f0546000c6ab8d5d1ac235a40f5847700c6001438291071a9d002600080070132389a001c0010546357414f8d57054a35ac1508d5506723eea000c007018a00040048d631aa200b46b0800301223f8a004c0231a9a134c0044003a70231640098d59006e001c057809d001e4294382870d20d61da40278d570b66000c6ae404f8e1a1da40098d59006e00040168d61000e02bc7dd8d6b1ad21a7c85b881507a23e7c6ae40378002024c0118d4d000e02bc62c8329006e40b46aa4037800e316406280c7006e3542016c0231a9a001c26b80c50013013c6b3400180ba0002001c1df04ad000600480011aaa01440098d590046353400380af18b2013481e802d000600d401990431abe354c194808880a3003403480671aae353c0f58005a45e0ea490140018012008c6a68007015e3164026805107a20004382870b00b61d1c6a8818d037a1e7403381768003001c0578c5921960174000800480b70f8c6ad40518012008c6a6800700a2016c002405d800e008c6a6805b831a080a002c0131ab2008c6a68007015e027c62c804d0f3a415481e8d0b0e0a1d3c0028063044611ac2258619034d01460118d4d000e02bc62c806900ce022c6ab8d4f0e0240b2004c0231a9a001c0578c591aba0664028918f000e02bc62c80231a9a35740cc80510012008c6a68d5d033231640268007015e016c3ce870500ba357c042802d0066354c044c1e3000e027404c8c59001a08ec30c802b15660fdc6b18d61215235a2042c0231a9a35740cc8c59009a001c057805b2079017662c803500b9016e6ae80231a9a0004005805b1aa60174382903701b64d4c6aa405d800e02bc8658c5880b7001c6ae820318b2019c6a78001004635340cc8007015e003400783d322e642940b4870502be1dac1bd83b880133574003939100ba019c6a780090652008c6a68199000e3164006800f018a35441e9811320fe1cc40b4877100b5017619480231a9a066400380af18b201343ce90550e821cb40118d4d0332001c0578c59009a003400780c5018e35446ac903907a6418c6a7937d0379004e0638006802315b42b98aee800f01740098d6100b2001c0088d5505423164155804d001e137c0428d69015a0afc6ab80690112415467f87090c3246142e08d5e811302140098d6100b2137c00780ad058a025a042c0890026358408a80851ac635ac0098d6109be003c02c808901e6025c90d8d570cb600446aa81e100ba001c150800d10661d343aa90590f0a1dcc12d867d06f61a7428a84b9093216340a380c881e702146b1806b01e6004c6b08089022b186477740f380ba001c0088d5505423164155804d2571025e6ae84df001e06740c78d6726ae3542044cd6b00ba001c0088d550542316423581151ad21e7c34f861d0cfd02160098d61253a004400780131ac201648258007059235ac04282c71aba01746aa82a118b2) (ReplayFast.packedGroup 6 0x548cd4545802a463224dc0151fbd0fae00a914a815b005405643e5802a3ee2015c01500550ed600a8fb286ef03b4800436b95462aaa198c1fd03b902f602080bc84d346fc37140cf85ea0ebc3669141193e033c198421f993e2cda0e6c5691669028620a8cba80b300542f684a50ce609ac02c87190866456202cc01524ca056c25285070e6a0254134867080af10d494c854e80ab129401b86710be6446a025cb2f16422d5201dc01521f1008600a82071e1a17e438d401f83b2170a00bc41f0a910056025801506ea1d4400ac01500960dcc02b824b002e08543f481f7003e039410f83971021007e025837300ae092c00b82150a8a0dda00bc55300960b7c1b980570496005c010839f043500562a9804b00aa155c00a836b027e0fac0254015802a154c0258057002e008416f83730436092a00ac5570aa60284025805900ae015400f801705ca0dcc8c0873b09360f940e6810f00760d3c1da92c1002a20ac3f988290c8a4bba050c04b00ae0dac05045578aa6155c025836b0ac6015c12585ad22ea1d1c8d945ad8b5a4a5443c45ad842a012c172873f0b5e16b439fc6410c9621d22d7c04b05ca085443745579b6616141bb45538096015c6394545809601540ea81368937012c02a81d5027d102e2c684ae86e31b0c2a74183842a469205ccf751db6187c7b540a5875e47147d540998f82061a025c04b06ca36cc04c81f7030602e4025836d06e2029405c81830132102c025837906da07dc02c857f0912102424d90ad0fd1126e85687e710621f8a205c04b06da07dc1b883b580b2126a1b8d0ad0fbd02660c180b90096015c02a801f002e02640528553076a0db4124840b18fe10a41b8810f21023ed224dc57f24dd0ed62a980a5030602e40258379076a20fc41d88410c96126a1dac04b06da0de402a857f027203942a29259076915160728059091215142ab87e71cee21fa2abd2570aad16b6322886c8aaf1fa432587e286e3015400f8017108216241b8810f0271154e0da881b00ae3394124449ba4b2210204cc099014b142424d4099813248e40c1804b014a0de442040a580aa15fc0818139036a0f6c40d4099830602e4052809900aa155c2a986cd107e1b8c325864510763d5441e45578096102c3e645538afe040c7538139039e145a24dc82d0095060e025836d10a602e40c1837700960de402a8585039e04e40728c9f076b495c3f441838172060c3df804b06da32643f04183830646dc05c418381720ed43e2804b06da32643f440b983061614025805901721edc3fd83b5100a14244018489112a192c3ff836d08521f5c64d87f6876b0de402540b98ff6012c05c81830b0a01540e7813902061fdc28f89fe83071fec434804b06f232ac40240b986f22012050c2150495012e02580b9030621a40508cab106902866d980a1013201542bf873b027e040c0ec4183903636cc02b80550b0a04fc0da875503060ed424d8db30b0a1cec07287ec893736cc2c2873b02121f821dac183009620d20c1c0551b66161409f81cf00b21ef41da81830e7d0ed602c80551c7238f42a98e3e830701642ab85550f7a3d1a05cc7511109012e3a88885009621a46d985850e760394656885280971d5c2b9804b01724b1436391d4817346d43f0404b9b660154186818301ca1d4c01d813d0ac6012c6f0805700aa0d5417580b88097206c0c1805501ca04dc0da80570eaa206c3a88db303061d4c02a80e510d204dc09e8563036a173c427849b0b5e16b4077804b100902e6426831080971ecc02583d707b60ed405c47578e8e47523a9c0e50b0a1cea24dc05900aa32742ad8d1283070c342998db30ea21d5c0c18ec710d201543a9418390361d446d98757061a14cc2358055003e213c09f813d093606d40c18169039e219468b8db7130e1f923a9c753027d1d5e2b191c1109e16148fd88688eab46a41a74753839e126a3a8cdb30e9f1624379474d885245623a4c5271f6d1d1e36586cd0ff51d0e5a5864d18611d0612b8f748e77015409e473992ea15bc4ad47378cda19cc15f92ca8e6b13d4859433b8dae0cea398cad30c9a2aaa397c92d188234bc62945319a0a28321a2c3450e3614c2396c59709ce44fa395c06900ca01ac6d547278af21542390cfb30a9d1536213854c8e3f058c071471b8d8a1c66297852d00551c3e0d181d88e1b17b425a82248e1730cc62b8a2119462f52384c09f01361712382c5fb04c219ba380cfa90cdd1bf62eb85108deb1eec80e83508d5713a47d1469f8a5e038a34ac09b01521462348c5ab167d1a062fc85fb084d19fe07491ba8cfb03d40c3467b8ade15d44b5465b9eb2469c768427b800237f413d8e028cab27f42b489f28c5b314462b863f189118a60d08122806b11c401a45d9818e146201ad149006a43522e9c06900ca36a22e0c6bd0d8218d22dfc57f053d16de13085fb0fb916d62bd8cef0a9516ce18290e88b4f15fc02e4599875224a22b0c2610bf607d22aec57f23e1135e1708211234a1aa41d4821118fe1c0c26b43418c9e0d022acc90d0ae623ba275c21105c2185c3548703234a135e71782268993009c00e810e8937005c00f849a896f253c37144b58d1e460a24dc10f02791266102820f005511a67f9934288af0ebc89044558d820c147484453a54a4aca1c0cc791859033e8908381019e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17542a08bba96472c84422431f81fe00543b38365015e0474590861115060c7c422c56310dd1d9e8eb88450ecd2c8600a80ff0db217ac11a932925812bee2148b8695e310a42bf897495df3ec44f94aed86c20efc08f834e84731b6434582390c692ace7728bba954715cc2b48d8b190e27d2008c01115f615a45784a9f81aa04f219bc8ab06b60be410a8fcd0c220c9c2f780fd1e51005607f88ab06ca0cdc44982f7084e00ac08e813d0ac6005443743378dba0cda515cb45119e2ca465189ce941315d46a449ff85f20ff24eece972005086610c809092eb224c30786bf0be215324b5c4350ee5256e21791f325cd255601587730e8f1084307470f8c2e10843a34337802a23dc437431f849e04fc173870e846f224c2178c850c1e17c421341938a0e13d405640158dba03fc05192812602064c02385eb0db200544498b0b046e20ea00ac0470bd61b6473e843923a2162c1fb92c11c960c7c00a83370279064e0c980fe90f3027c05481d883274a042f584211b6103fe4aa887901fe064c284886c918f231c5a7432d873a0cb24aac19301fe21e432786410a122d7a10fc21f1651253e3648deb0d6e0c4c496c5630a3a3c9a464c64f1915231e58b8bee911b303461b487f8ada15cc5d2487990fe309c43f88790d9240145fb488588361d8a43fc64110f303fc5fe8cab185521d65fe856d10df228c372476785ca0f8c1b092f70ece0fba436cb570c9230f2434c6410c9e2d7a432c2f109ce2132092c125069d215e7a98670900b144c1ab880490a727745a3484fa3b64ad4178484d8a4e211e95980d30b4921161df83bd1071210629386c48beb15fc31a86370d7e17dc2fa84810a9920fe0a28fbc907b15fc215848890770ed43ba40b7816e45fa24bc443092d20e627c850d01590f061e083c301591cfe296852f096244c42d1410d905a1cfa07ec10d01f920de41a854b0a92107c21348358a520ed421384310aa120c62fb8830906717140d585a490631afc2fa84270a9520b677b854a9057011c12443f5a09e0fd207fc19301fe0d7c17293208b8327543278a1487eb2cc43278bc281ff0fd407f8ae50c9e2c3a07fc1930b820d9411a8f0b25ee4c8412582c905c207dc07f882a8fd3149c3f4482b918a255411484ff15d90fd61fa8192905315dc32789ba87eb0fd42e0419789be065a40fc9fd195628322e0c365046a1b6483c8cf5069e1704276811f0efe4c821fac365075a401c99040ff8db20e741fa83cb023e0d5409b80ff0ea9069e0d880ac8327064c32581a71037190462747e78c82070e3258c4e834f064c32781c30dba069a0e1c6d9046a3c2c1b288012642092c0e184990fce205e06382e88fcf1b641b2823526421f9c360802324820efc22e805f19bd20465048cab13f1203e0e7813e901b0d94400824b0ef600ac201848881fb03f40154193988e19140c98c3c83af075c1af880585c60fba401c5df0b760f920c9c8030ca21fec36e81a70db208d41af880103aa3c2c3f385850d7e092c0c981409007194436e81a70ff63c2c11a86d906ca2004990824b0932070c15bc50b05d1070e36c82b70572070a400c3051ce91ffe1de83e48ff73cbc61347f7846e3ada3f9c1530d3d1fc6081857f25fd1fa672791148fcf0d8499082db046a1f9c3f447ed8ada2fca3f4c6d90c6a3adc22e86968fcf1b6411a93210c6a0b6c171868d0fce0efc05647e7849a0d3c171811f01591f96116820704951f8e10980908fc332ac5f747df92262efc6518a108fbb102490047d7829a2daa3e6c68323ad0536520814d16ae0e7c4ea83a10f87388c4b141bd83aa46e20a6c1bd031a1f0c5208aad15ca235c7da856307ae44840a6816b24ae27523e2c88d118d07360e68b268f871edc86d41bd874606f23dfc4ad0cd906f652087bf065a06f47da47bf94822ab45ab8b3115ca372c067479d834e1e723dbd03f1661069e5ab81a716d11e163c288c68d1f1a3434780ac8f670024799418d8f5a063451547b19a821b920c6c7ad031a2a7a272c68d255a13948c147ad955a0ebc52047aba48e09ca1acc301035e06ac76783588f5306a417847a7939e388c4ae47a3939632ac4e4471f823a1c7a3d0c57b02991e7e20480e5152d1e7696386e28f37042498f479399562d223c8c0e3012600aa18cc3190ef51e3e04e8fd28f1b006c13647898b5617423c3c22f256d07160a0813d038a048a12dc2b904b5036e35f80da865b482c15581030af6073c2a885df0082132c19680988ee30b8c3b8478591aa15a44644345817e020200ac01506891c8600a87208eb700543ad4781802a324238dc0150e351c6600a87188a9b00542a64681802a1a020c9c0150325126600a8498884f00542134455802a1152009c01500251dfe00a8e24837300540dc414d802a05320cdc0150335065600a8194852700541494095802a02523bec01520951dee00a92108eef005490a405f802a017a3bac01521d91dce00a91bc8ee3005486e476f802a48c23b6c01525e51da600a92e28ecf005478c43fd802a0ff2057c015015d072e00a81ca8ecb00545594763802a415a3aec015213d1d5e00a8f7a8eab00548444753802a3c323a8c015195d1d1e00a8e208e7f005469b473b802a351a14bc015052d1cd600a927a8e2f005494145af802a1c5a2d6c0152451155e00a88168aa7) (ReplayFast.packedGroup 6 0x193c2758a0e87eb13ac2ba86490c9e366c487436b86d60e741fa453594761e9c5a743f58f260fd445683f50f261b7c00a8b310a6a257c4458c9911991e4e1fa82ab0f2637ac4e7479386d60e741fa82ab002a37ac51d8b291932233a1fac36b0556194432483f50aea11e42bb8793178e2ecc281839d16de480447443f58c920aac00a89af0c920dac155801507ea3ed452c43f59f6a0e741fa436b86d621c43e288ad938e15a44e447c5855622b42b8865f05da2d1464788d3074623d4322887f16c21f1457048f596b225743e28ade91a7233c32288d2915b1b7c00a86dd029a028c5988535915a07dc30b86110812178462d8535061e1ada438c36b166d197e47a8645154d15c600a8a3b0c8a28f21b5c36b055600543288649146a15d423c89ed0f262ad452c8bc7178a140c5b7920111d21f141d18af286d70aac00a86dd14122d1c857887114aa0dac595865f0f8a0e8c2b847c585da4c7232fc2550dba21c400a8a5505da1f145159249191e19142f383af165a197c5318570968f282459bcfb5166d2d16594864516592cde15580151bd628ea531c67723ad28261558649141228d632482ab002a28d44d78649055600547da8a591f62393451bc1f70812185a51ac6490c9e00547da8a8094672f1c5a38c2887eb366c45a42ab87ea3d541554689946e32ac51a42ab802a0aac1fa85c18dba0e6c0a643f58b824c0410a82ab07ea170498081f714662cdc3444a33802a29024bcc84d23b91ce685689d48d1342b43d145c18d120fd43d082ab16ae005415585c114811a2615580150dba0534344873916ae0e6415585c192c6388c2e04739802a298a344ca330557193c328868905562e8c2b78f5517e50aae39c86890ca2193c1fa8ba30ade2fcc155868907ea193c3288ba30ade2fcc50d847916fa25e490088f885570aac449852b16892f961b985c28e731a24328873917471944344882896ef32ac5354829802a3f9a39cc56f0aee2fa2344c7391eaa0fd439c8829073600541d08d410d12081410783b5002a193c56583c70af60cdc2a483f70dca11fc2398d1e8d130fd4170850f0d521a24281857b065a2ddc014801d00fa089a5bbc46116ee3a248918fa696ef089c2138e2f0aa120a639c8f5510512cee0608df891e734fc608473987ea1ce44798b37a50210d4577c89311562c8a39cc8f307ea17ac0ba87b10aee15bc36e92810812028c39c88f124022dda0abc157267920a64148aee91e70fd457788f3065a20a2479c64f15de15bc23c882912ee140c3278b79240223ca577cfb50c9e005476f43f5966e2cc41fa8b371ccd19ee7d881f70cf52b3620489be915b321c85688ac9467005486d48e381da391464b467b959a26fa1fac3f51eaa0fd4980821515de1b741fa8b37260207dc94084090146005447b8503146615bc33d88e324022db2577c3f5260208541fa9301166e07dc5774b37a09e0fd49408acd88123932554c6a9047a2aa2519ca33215a271a554d2c90c6d285e38c81590b490fd61fa87b093ff15bc2ba8ba28f6300543d849d18c9e194462349a5881e2e424abcfb51509222e4af8e2312ae3264445496d852618d24afc9a5115a28e45198e53126d23d65668649155121fe324864512bd1fce04f82e88f27255c324896c88ab17ac96083f7161509e6214887e81ff03fc3228d0081ff27443248a16802b115400a80ff04f210a48ac8c17101d09e613c86510c8a115407f87930846387c5af479381fe09e4322865125022d7a13cc01501fe1fcc8ac8455112622ac8d28217076a10a413c864916760cdc3c94279802a03fc3f9915908aa224c4558279189d1fce618845501fe203c3f9487fa4b6185c294852b1669203e214857f252620362f7860e8fe700543f9864916d11fce00a8c31189d11563f9880d181a191407f87f3234a085422a8a188fe7115400a80ff186230dc3f9864513fe27b23f9c9ff13dd13961bd89f888ab1154606864501fe1fcc2728bca8fe7115460686451796194400a80ff182e2cc222acc0d186e203445180ff22b210248d281f71156191459b80af08aa1fcc2b1887f0ad2321c5f28365023a203c47a47f3a3560474969854117b6039407687f311e92cde3288645166d30de60686451862228c8d58bfc966f46ac59b4c31802a03fc36c85eb046a4b0460b8b491b61305e5b286d9046a4b0427692d9187e41e2406c0ff09cb45648d28217115617b436c823509ca4b0472183f70eaa20346d84c0d802a2f5400a8c9f18092d9e38c859e96930fdc3074b479946246a5a2d301166b22ac10b802a96470ed419b486f877a0d3a3c2c09d0156145a13cc5eb086a20ea00ac0150a1209e219bc4271df509e607f827911260bdc45583b51c3e228c21391b30a9509e607f80150dba028c13c8503164607dc19b886f0f0a47a46438b310c922f2a3c2c6dd0f0a19242ba88e890df03fc13c886e964703fc00a8279234a2c8c354824909f6462a591c0ff05ba0b9c30b80150dba028c281833708d213ec05683651643047c55142798db24a042f5823504f210845854aa3839204da18fc0fb0a9d005618f801501fe21160578027213610a44229292863f0c7c07f8015164202bc1b2811d01ea211409e431f802a03fc0578b2113fe0c7c1b281f7023a009c5919293027a04fc20480e5036a2cd45518ab2966b)) (q (ReplayFast.packedGroup 6 0xe7400880150dba143405783a3003203d403f90990ac6194c9a2839307ae06d409c80d9030d0cce17b86bf063e1dca165c0110ab20b3c16583a70a6a0ccc4cb42cb802203fc16585090cb9173e6c7892f09110cce61e8e2314310b3e2e780ff06662bc407f83330a1a0b3c2f480110ab20ccc32f85358c82310c29a8a148cbf00442ac8333187a11e450c4559802a2a243208a908667005419982cb0ab2194c1cc8ab30ae63264506465d88921904324cce9178511265e5857318550d7622489ec867f29dc2b98a588667005436e82cf059615643298f1d268a0e4c7fd8c2f10b22b1a167c011002a0dcc0e242cb802a004484c41c585ca01b6127824d016a0b0c354401181fe004427f806d21362e1c425842b0d760ed41ae8e888203040c2bf884b0a560712008c5cf00da0ccc008930103ee085436f8015073a192480590ad1cbd00460368333059604040da833f073a005400882cf07ad04062b1836d0201194e53f857314c1192653f91d514c10cce00a8333250210247268e808667087c00a86e51f6a1ab41998a88859f0e4c167433f874601b2199ca5124c22982165c06d073a005416586dd1f6a3c7432a8ab31c4633a2165c9b514520cfc837406d80da334419982cb00da0054462889b117a248c42c83991181173e28480fe89b74cdc64f8ac2859703fc284806d07320b2c199806d0c9203fa165c6530666186434e801505963ed430c83931ff62eec0678ac687270ebc99b8573158d0b2e00a865d05960b3c7fd8a7e859f4cdc2b98a7e85971b94357891110122a244038947145229fc16582cf04aa49240dd85cf1d52136c1c9465d802a228453f4653866601b407f8015002219261b686488bd30db42f44011945e1b3400886e48c9314342f4c1090afe050409e81a103b11706084885c8ae31a2c31b4333873e01b600a80ff00da426c19984eb936a1b34206c6550dc90cce036930103ee005419990ad11790cce07f806d260207dc84d90ad03ee00546438a6080db01b407f8509103d07e64d58cab135101b6036840d122e388c44d406d881a01b410f82ed0c321a7407f846b08f2194c3cb87951f6a0c4c394856301ca039c075831123ba142419981f913210cce17683110d9a0ccc07f846b184e310c4398b95182232ac37c8491246a17a494b865c88f30bb436684179f6a0c4c2b180e50622180427586b6881b00545448015128e005407f806d03fa0c5c18880e50d661824204872707fb29fc6558a6e855729d46558a6484a715fc8f7406d87fa27cc1fe801500da22c44738e23111d01b61fe8bc307fa087c30c80ff002a0aac0368e2312e501b6179846b1272290c5168a5b0ff21fd40fe806f23ca0a1c16582cf104e094412982c9082e103486792cd00da318c634823f18c10aae1fe82e508f242b4155447983ee111e1b9824e87fb0ff410f8015088e11e47da856913ed11e623c821f07fa287428d89e488f30ff432a8478897f0dcc9934479942a180c7264447934e26b402889a887fb0ff410f8015088e42b41fe889b03fa245a223c8af116622dc700888887fb326407680151b3615a47198a64867f251c0fe8a8885570054530421f89fe03fe07f83a501fe0e9c19f821f0c8a21fc19f83fd055603fc5b08571088e2b8442c83990cbd111e1cf80fe843f0aac1fe833f11a61b7400480ff12ba087c2238b1e843f0ff419f82ab01fe1b7400482150c2e10bc10f43fd81fe0e9407f83a70ca20cfc32482ab13261b7400480ff1236194432483fd172e111e90084091f990ff632880150c922a3410a8617085e38a45e3433f81fe0dac19f84be87eb1b9436586cd14cd0cfe1fa833f0f4203fa1fac33f01fe11e444982f70eba0ff219fc0ff067e0dae10a86110d820ff219fc33f0c92193c1558bbd171e15d4207853b0a3e2fba19fc50308f203fc71d88ab12aa0bfc1fe40ff86d60fd419f82ab01fe15c400a86dd0b821e7219fc33f07ea0dac15589cf0c82273417b88ab076a224c19b833f07ea1e8a19fc3f506d60aac36e844701460cfc34482ed16be179c4a74689802a28e43208a3a8a6b0bb429a4447888e135c1fa84bf85562d7c3208b56867f0aac19f8b50888f111c1b584bf0b8339dc35f931a8a6b3ed4189892d24d513ae28e854a897f0dac223889305ee22ac1da8337002a0fd43444447888e1904155886c888f0fd41b582ab002a28ec5ac895d119e0bb429a8447163e12fc2b1831301ca47745a08975092210244ef44bf87ea0aac00a8fb51475111e00a82ab07ea170429a43f58c921944155801507ea2a3436686e50ade2fe21fac36b07ea0cb41b583f5055611e444982f7088e12fc2b188ab0ec512fe17b88930c920054455802b01f60f3439084091f6a2a2c5258b3914e111e6324864f055612fa1fac47909d60fd225fc0151502341c464447986d60fd423c82f715dd11e61fa86490556170425f84790aee24144c29201170912fe1b583f505563ed425f45c1846e0daa25fc8930c92005445a8a8b127e0bdc455802b01f208dc525806f240212fc204849123b629c21fac2ab0c9e1924463436b87ea0dac2e0864516d117061558b5e86d70dac1d483f506d613ac00a85c087eb0dac155864f0ca219241fa8c39178e08442ba861708122f1c29d851f17f10fd61b582ab07521924327879307ea13ac5de47938c92) (q (ReplayFast.packedGroup 6 0x3ed410f80110ad2192c5fb427986da050210fc21f01fe426c13c421f843e13da13cc0ff04f210a4792897484f30044322821f08923ed210fc0ff0d5a070c10f8ccb04f2005422d80e506b90f565e88abb15f221644b9435d8d9a495c206421f802a1ab4008864501fe070c27e845b01ca495c50c40118022005410f85bf0bd20f541ae86cd043e004407f85cf1096147440882ed1f6a1e5c35b8601062117a61d3835c87ab03fc1ae8afb0b9d0d7610f80ff03860f54187c57f02120e7c1b685e9018a050210fc011002a1ad410f8a5d193e29aa10fc0150022087c07f81c30d6a1b7c1ae89b102061c9c77d84090856106c187854c8dbf087c0e1801500221ad407f8a6b002a1b7c64f8a5c8dbf040c72d46b581fe161400a821f0386073c2e78b871d4e040c04cc42b0272481c04c45cf80222f540088fb50ad2301222dc1cf0b0a04e490380af0032026210fc3a70d5a03fc3d084fd019e004422d8015043e327c97c85ce8d5b03fc24bc215092e0db419380f7015d17d640d8c468b7f2ddc53d44978d820bf417f87350c250a5614a91fe88b72fcc3208bf8819f070c66881c308b616fc07f85850c960e7c30c8bc30c9603fc1b68015092e1b7c2b48afd019e0e6455e4497892e3cda2dfc45b01fe16140e1839f06da00442df85f50d5e2f3457a83a512de21641cc8ab68beb186400880150ad229ac57f80cf07322afa2dfc01101fe00542fa85bf092f32b47fa80e5081204f42448111092d17d67da8a6a88b7070c668845a87ab00445db83d4861f15e44188fc115262a142f2882703ee07f44a1830f06261e5417585f5066e1de412fc25f03e917d63c383b4861f039418792731b0d16fe7da86ae89d70b4411444bb8976397c4f444bb8ae6279a1aec015150a190454641c3838603fc1ae8ccb002a12ec8c4895a8977070c07f835d033207dc00884fd1996005425d8645143242b445a8a59067e238a25dc1f7144212ec4758909249e22e225dd0ad14f629742b988e286bb00440e180ff06ba12ec07f842909d6387450e85bf04f214c22dfc9e513fa438c50044eb81fe09e400a84eb14f232ac53444eb802a29bc53f8a5124be29ca25dc4290a4e16fc92d884886bb0d7400a84ea86bb12ec322835d038617d435688fd193e23ba356c2ed191e42b40fb897316ea2f2c56692008beb005445e801514de326c53044f787263ed225dc015002213dc5108fb5097623ac2b488f889ef26c452e88b901da32b453544bb99322f520e1c0ff002a12ec32586ad03862a2450a8fb50ac61f7a0e1c4bb0c96285435686b501fe13dc25d864b002200545448e7724ae149c0728727081212042fa81c28d6b12ec325801515123ed43d38c268cbb075474244bb8cba12ec00880ff09fa109400a8fc11536288400a87b105da42b435a93248f631e5c4ab465d80222884008835d0976005407f8a9b1f6a495c856856301ca477432e84090c061c9c3cb465d8cba388c4cc8965167225fa32ecb910fc2244a25dc01106ba03fc25d84fd0cb912ee25d87b11266278450887c513dd1ec617690ad0f6207f430188971bae25ba25dc015150a00544a186af117212ec52647e1a40226323efc7b900b91f1625d88a68f632efc647891286bb0e841ae47a78ada2fda3d1ca7b0ada29aa32ec0110cba0f523cbc7ed18451b7e46d8a568b9f2efc2b48bf288b7004400a865d07aa192c49543d5802220a21aec45b07aa03fc27e835d084a173c0f785292525173e2bf80fe86bb03fc65e80151a6a1b7400886e506ba4a7c51986410dbd0f561ea80ff0b9e1be62148c7e8b9f116c1ea80ff0f2e15e42e786f908121e8c0e1c0110dba3fb40e184bc8f4715e429391dd0736211a37cc579252614a492d41c380221be40e1888c8f2f1ec400886f90f2e192c3f08c1e8f2f2fe42b68c288df319043228c4687ab116c00a86ad042231fc2048e2f07361e5c16480110df20f523cbc29b1f52092237cc015159e1914602837b266d0f5600883d51626191457a8c9f15fd1b7e3ef8c2289e30504068813e88b71b7c00880ff09e2116a2fac6bb0d7e34aa278c4f10afe169c0f780f90a5217d22a6c6bb1d120ed222dc0ff0a9a13dc00886df0df2116c964925b0e4e14ac2fac4990be91e561898fe90f270bb451245f58d76109c11792b716b617d23c3c25f0f0d1be62a687b10ac61b7c00880ff091210ac20d86f90c6e05ec02f8249040a12641da80f91df51be636f80ff0f62158c244842b0e511536008878521a21ec42b186df01fe00543c9845d08b64b2491e85170136031406085c30df217d412486bb040a15323c9c637107a1ca611782b08df308bc11f854d084e01241da46df9eaa1ab600887b10d5a2f543258bc28d5f005452e864b14ad1ab600a85690caa29bc64c88fc8cbb2edc325864880fb10a430b401181fe13fc00882e100fa197400a86ad0d1209247d482c3053608ec00d87c08d5b3354008450d8856010c2a8407d81fe13fc00883a9002203fc286865d00fa1a26107862f840a0ac61da82279cfe15fc158842680fb0b841248cd5045e18bc113883d00f9197e3208ace86bb0d743208a030ae627aa32ec7b101fe14241c945358ae62e9a1c9cab30ae637da167c15b0b490b2e07485a2843f1b9435686cd0d922e8452592611501004607f850901fe0b3c1658afb043e) (ReplayFast.packedGroup 6 0x3cc251ec0ab1a7128e68008bf6946b2bac527896710b22e6a519cf751ed611dc6934a2f91ee162c7af8f03145b104c40d4a2ba4fa4a3462548cd988e233479a46238bc6188a40dcbcf10362ae2514c413179d289630e861b1dad283e7b186031d791e1626e923d0f0a0f12504c215010d14de2a085370a75233e2fc8115822a233a501cac716120ebc53f49ed844a02ac4714699813a027c34c49eb8bf224fa3f9c65f0fe50ae615c82e88fe7182c565425b84b61a643f983c487ab0f5453049bd8cd209ca45bc8b7185526a631b800f0499026e04d8e94803f162c00f49a78b123afa412cacb266e0634567895d082649f23a0c413137911661ff845904491bfe004825700ee3e12100c0090e81077e2c588f70b7a22bc7b641d195964cdc4e881d0806700cc03087070dfe080441281df1db63ea47834995934e26a45e0491d8c9e190c4d38dbd17322654037891c92eb097c88f897493d314244a748a7a492229a4f3d2fd17a5274688f8575266d27263eb825f134e2724946864d0e62229c58c885915310ad612782b5049526f64de853e939f496453048cd919a310a4e6c2fd0e6b093c39a824a93933e045e749c7986a301c5cf8ec117ad25d65648a8718820bd44ba49b5804e12b44d7c7192565201e4038c4918ee2f5a438c67310e219b24d6cedd1f821b824d5d0bb1e0d26a620784131725269e208841316e526965608bff12f525d65649249131d231e4ba897086830d04463900d25162f0a1a0c64f06821fd45ba4999915e16f473c8e111b8205bc494499393ba04da4c6ce97024518b66a089d10dc117d62fa862c930b2b2c88f8863159d197e565865f223d0ad615a82e892ff0f9c79a4975979e492455c496f80ee097c4b2d11f04ae3cd24afd225049923e6565895d0c150bee17d875d022a23e24aecacf0c862b2a4abc463255e41240558856929f395c97286831d6524fe85c866c9273009c499c4ad256524b6053809b05d1248e69084711ec9246e053826d1cae32da488c2e92611116e053845a921f1eec122467588ce453433a4909937a14f247cc6c1119e1d7247ac60b189123ce20c802a91d3315c62a8c4911823c02322d0bb1e2517d62fa86450c9630f2473cbf7210a3042471c26d11110e0e54c892518320e0c56948db95aa249c60d83831535234e62a8b9f17ae146c6244125824a0fba467c4a30ce5233633c8c3c919334c42d048c7977e493460748b1973a22c462288c5882a2f4a460c63f0c96314245ac8b5116e18fc47948b7982616ac5fe48b5985618fc61348b197a64b4c60c48af986a30742d58c06915b26945df48a7931e19344cf48a18e622b22403c807152920be27085148c771aa428384f5058a423c99f80ac82db38dc31d8db9105d000663292d108e235ec00088a102da3792450cdef08e237c244bc0270879223e13881f480b73dbc02d8d448ceb3f8c33a488d9fc6489c8e446858d0a12ba1a4c349049921fe2de887e9117222c30e861f1e95222e764861b1da50abe1578ceb0c3633ca33ad2270ce92226003866e87eb0fd4524487f8d223d42438c2bf04d921b601d866e90cb011421e42af8c3a319a156c2a7055e0ab4783480792422b441c18c148793201c34a83c90a31217636c9078909f137c2ec469196861a445a643e787ce2da2417c63b105d213627085de907b10bc2884089811230ca3fcc7f91e7520a60048f58903709544b840898112306a403c0ab20c1145e06285168ff3345c2388f448feb104c3f6cc950c091f9636a81c08fc3323421791c318fa00fc390931121cd1d1e293874707f216923efd28b0dc11f160fb92848f6f34d437147b18af6256a3d3c50901451e761b691d888672f0c2b48bf688430bfc17e8615084210cc0154797975215bc59641cd93fe07323cad311106a4b9a3c3c42f23b51d1e293910305e103d636580f48e6b0ad411d43c388ca10042a443099a6a1b820abc30902ad0d661e183588dbf1b743ce46b586b61f920a6c6dd029911163658444879b009c1e646ad8bde1d1a33dc5291e4119861bc813a832b006c0ca40bb81764dd22f4c22f0495173e7b48d2508e23d822bcc84d096202a48fa88648a573e2c31b44f78152213a22dc2e9049d0cae1cf832b04bd1126361852b0a521d4c19343f58826290a1aec41308222aba195c2f90db20d6c11a835106aa06b4195833f8732420c122432b8fc60d6c36c823510020be41a8829306aa06b43a984030732442c31e40fd8f6e15bc2ba8bac81271b0c79082fd01fa024c3ae425f802203fa10fc0110dcd03fe6a086e281eb004437140cf84220b7c1274099845e097a008c0150022191404c835d019e296464f8a66819f03fc195821f06ba033c00a8ccb08b603d4057432b86ba00443228099002a0cac19f83f4865700541ae8099043e1124329832a889303fc24b821e86bb087c57880fe8657005437291b516a619ec529421f8132004400a864b1511070e2b68a6481331b34372835d01fe11240e18b870856212c1da86bf0d76102410f8ea70656026400886450c9615e460f822f0c6a19dc27b45798ada2fc45bc8b3917b113de5018c2117063024856866103ee094495b444986ba03fc084839f0afe026493c8279074e10360d0900281330d7407f80150af21e840e18ea702062e1c0e7809886bb087c008864b1786)))) (q (q (ReplayFast.packedGroup 6 0x136c0da89990baa236c6a086e10c96309a100c5f314b907460e6839f074a0e9c19382ff08b6296412741cd873e0e94192824f049608cc40b4079a3220ba200fc39f07320f1c00f8079039a06340e8820112ba0dbc1d2839906e2161c37786bb0d7a152c193821308f508060e88399039a01e41d287d7042a080412f8b6307ce2d744b08657155507460e886f3003e161c0e8438187ea0c9a0e8c399039a3f343eb41cd873e0e6403c81d1042a073423a86f3073e0e6403c81d1042a007c0e6858708e9073623681d10636084c10a820700f20e7c1cc83a5070211ec0e684b50de50d76203835d124512d61cf839903a20e94103807907020854109831b08da11ec00f8587039b07dc1e381cd0012173a23dd13d0fea10da23ac07704be0f1c521446d803e07441928207042610861da8efa83a3007c8fe81d086e30dbc1d2839902120dc421b44079eb6347423a8f5e87e3425c2e1422b8cca001c48841d180f20e7c1cc83c703a225bc100d1a50401001e1f88007045607d2100c20100f20e941cc8437080e0c9c1b8c8cf10c9080603c840702120c9a0e8c079073e0e641e383a503a2097c03b8257223e08045028273135507461b88079074a0e641cf8a090012101c19381d112ae00a41c04407874a0e641cf83f58d820bf444443838e02091a0e8c3c701ca07442e7407987321f9403c8cd10fad01e61cf807904be1f941d28399070607dc10a83f5081218b462a43f5873e0e641d383a50fca01e41c181f7042a12d4203821307ea00b2203c25f132a23e21fac383073e0e641d287e500f207dc10a84b50916097c62a8c4911f228b48cc4383873e1f941cc807904be447c1d2930107ea101c2048383064e0bac62a8c49251a229c4504383886e10241d3839910ca106462a8c49251a19341c14407a6021f941fa839f073201e412f911f074a101c19382eb18aa31244638421251d101e20387e507ea0e7c1cc807904be447c1e393010fca0e941d3810521ce133452a440780f2101c19386bd0d824c2c26e80490eba0ffc695440789160fd4980839f0fca0e6403c825f074a0e9c072831d01ee04141498fe3080e11b420c802b045e07d48cb824488db315462491990e82206a203c25f223e0f1c4ca8f5b1a3a25d423a89c887eb007c08483270d863bea1b8c10906e20c9a17dc4490a9d01e600f8399074a0e9c2f98079064a0f5417d8115093e1d4c28283f5046602b408d8aa287eb0e7c1cc8079074a0f547f189a886bb11ec2368d1e85f74b0c26e8ecb026e05048bb81232536175c0138df2839b2b2c88f89d10c9e26b203cc39f073217cc1d281cd064e1b0c35e873706ba0bec2528fc900f10d761cc83a5039a0c9c1ae85f30f7619bc961805f049d0d761cc83a50be61b0c35e87371fc618e20e6c39f073217cc1d281cd022a03dc082802b080e08bc1a0c817048907361cf83990fca060c3eb84b501ca07441e384371e560e9c1cc839f0fca060c3eb80e5020a03dc18e85f3132a0d0411781f504a20d744568651039a350a1aec41106ba104c1fa8fab15cd0d0601589b50cea07341a046758822104c5ba44b58f42007a210c64f0c9a315a1eac5f3096a4874339401f873e0e641d2801f03ee0c9410382150426108439787e512fe19d446687f307aa14dc2b186f2919b0f1c03b88cc8fe70f5420987f292ff0ed4694495d80ee25fa397c3a5003e08542108399073e097c0fb87d712ba315c624864d0e5e3c04514495d874a007c10a84210732081c1cf8213064a07dc390840911f1243e08d9177119123e612f8c490e5f182c316872e8f672b2412a898e8c5b209c4ba44218a22007c18d8213042a0e941d38399084218b43d9913d0feb10f435c81148fe72da43e98b5e8f67439c916809d018e0f1233ac18d15964cdc20988f88c5b0e6400f82070a2210841098215064a07dc1cf83b50e42152c204862d0b021eca316c5810fe5108610a8207073e0e641e383a50fca17cc3eb8871094a108447b85210c5a077a210c213040e0c9426287208703255c2fc8674818710ec95287650bf227b200fc51101860c9c3608421003e030c19382eb0a22024c1c080770d7a0e641cf825f078e1fd437682008feb063488f895d194a296a1c0c399073e097c1d287e526021f5c62b8c49223e1934463928f07021fd200fc0c3064e0bf436083a507320e7c00f88899222238c3379191121d007e1d383a50a22030c1938093073e1f9400f445b8f1e3f441274079893e012403c845b015a46441274521a23e2b2c4e88d2c81870e7c1cc83c701860424444825f00ee14841b788f70b16095c88f8f708a43030c444839902120394288839f074a0e9c531840910ca10641ea853f0a42147c5ee8bdb19762f62534cd7f0999298e1d383a5020a144487384cd09ba1764127488981860e7c1d2810501ee222401d824514bb464440b4a5b831a2b2c3fa933691133ea44444a43a23e0802444c03b10da0b0c44440c3873e0e643f28109078e23dc2c593010fae0394521401f8b16296c00f85c30186093a52dc92d049d1ebe9598165133113de498927109ee1eba52cc92d024604da52bc0ab013e222417481eb04891ece1e387b2946b28d45584a55932a3caa4b2c25f078e2592529ceff1d7209f46de49118d320ae448882c30489292e8108c5489b7136c88f4a4383a2) (ReplayFast.packedGroup 6 0x24c8fe83a7074a077c4a7825f0c321f5c05e831b006245740308fe3225a02dc281840108be09344ca80790c4a1dfc6de8d1d1dfe3d7476a8f63031202c426a8084817b0e7c1cc83c7000e020404991fd0fae0e9c1d281df017a253c19384510a06093c164825f0fae0f1c4ca843700f236f468e8a531c1a0a244a9817107b502f618e8325049602dc00fc01f00c102de318819681270e7c1d380930de6158c05b8b4d11ae322457240b78732001c04986ed0d7a02dc19383a5017a4574109839f074e1f941b78081104a1bcc1e3806d05ba0b9c11e905b01e206547c9843d08324cbc3538193146606240e88201144a22da100cf6708ee348a0e8cf691e0a34946e18ed909b20a9c026419580c2412426640f1886e44ac030c0610b9d02f600380930dda1af405b832707321f9435c93351fe219bc353806c816f0e7c1cc83a7074a024c3f2836f0102209400386f30ac60f1c0728325020a04c46f1873500da092c03d8029032a3ea48968f3300c2258c5298071016e28e459340b78c06283c75d8e8719b2186c26c80b681270e7c1cc83a503a202041d3825f01e202f41e381df18921f5c049820103ee084c8ae8807083210f45174201874a0e6419382eb118e329c4d241d1873e0e641d28007010203c405e81df0fae024c1e3894f03a2096c109831b0401096e19386c30d7a1b0417e8737093e246c3bf82451f522b6c11d41df8a421f5a078c32503be03c4455873481e3077c1cf8399074a001c04080e5064a03c4082831d078e1f5c12d825f18922f5c628841324fd096e0e8820188f6162c1ae41df873e0e641d383a5000e0204072832501e2041407b8093078e253c125825f045e23cc0ef40f1a23e097c4a791a505fd024e1d38093073e03c44ee81408127020419281050292024c1d383a5020a020c0728081073e001c1cc83c7086e1f5c17f80f106ba074412f8975132a247451541d1a092255c0d0c02913d503c6040858a81270c940728081073e001c1cc83c7074a253c668824b04be2dac21b87bb223e265468e8f611dfe11fc2a0881a8103001c0408503012503862c086f281270e7c0038109010219ec1d380e10892024c2a583270ea603c409580e30a0e317a078c137023601b416e819281c3042404082fb0cf6001c1cf83a5225a112404983271552189c4d440cd82b2038a040c007021202f41d283a707320e7c0669123254a11243d0854b0b0203844a786db01021b0418d8737034203c409b41a190f2424489882f1255103c648d812281c34a9493a83c704be13dc88f87ae819b042417d40bd842a184436083268113273419340818ef60c9a03cc8e11bc60202030c0611a3a11dc7ad406188fa11bc68f40338d06395c8b286a88063085400fc503086d001e1cf8399078e0e941d3830d003e11ac07081d10112160c2c28007028204f48bb803304be01dc12b911f1a4e385473d8031019a0184383902701e205bc05e8dc480670e6400f8089000e06840e8849701c20e941c08207042608ac27e90f0800f007c044850b0b0607441cf80e108d60e641e383a5074e0c3418e8325008a03dc03d800704be01dc12b911f1a4e3af46e2803304fa09fc78391971e3d001e1b8803b14ae089403c8007070502260e8839f074a0e9c100832501120c240a04089873e0e641d383a5003e125c3a781d10402261418d8213040e0c940e6846b078e0222100c39f07320e940e8801f0e9e07340708381008a03dc01d8200834304242bf8141027a068415d41d1803e0e7c07083a503a2161428582b5064a05040e483e50466093415c84810c6d07461cf87e5003e125c0708409074a0e9c1cc81d103ee096c12f8c57223e18b46168b151242266c0dd8dec84b7074410983a7003e0c3c24b80e1074a0e641ea83f9098a10fa115c777007627b2070c01f0e9e0382100c25b0cde1eec4af824a81c308040708077073e0e644b240e187320e9400f820104560c9418d820701c2161409e86db07ea17e4949422b84020e0418e820101c2007c1d28399073e1b6c2c280f7020a13f41b880290bf6295c11286c5045612bc2cb866f2672099c1f24201856e0c6c0fb801f1f9a0e7c1cc83a504020f9c17d825f223e03842c28279027a12240da81a109fa4a6c3bc824d18aa312416483d9146a146c57b42b7873e0e9400f82b701c10f9e1cf83a5003e0f9c0704201803e038420283a5073e0adc18d858504f204f410084890342093494d8778880b0e941cf83e7864a0ade125824f04660ada070c39f07320f1c070896f080a0f9c1cf83a704f2103409e4405803e3f3407083e7073e11ac1cc83c7074a0e9c1c0820704260c6c4c28089811204dc184c78f1fa20f12044c6db0ac60c348bb812b07ea1afc01d890f0b7a10144578089116a0c22202ce111d4639e43928d2287eb238c36280a725350e061d28399073e0e021f3c0e10db60424192831d074a0e641cf83e685ff4cdc88f82ff0ae6280a1f3c0f7020a0dc401485fb14ae1b141128fdd094a1e121b8c03b11110bfe99b865f0fbe447a070c39f074a0e6407081cd84be268c12f8c5515ae2c7442c8a9c81c30e7c00f81cd01c20e9c24484df04f204f43c780c521d503862f981cd073e3f341cc83c7074a0e9c2b181d1040e084c18d83d50e42080412687bb0cde189c202871921ce1d4c06e80e1026e)) (q (ReplayFast.packedGroup 6 0x1c8e78213040e0be41cf835506a608c4144409386da001c8e78089003e0e941098207073e0be435c80b70126047434f8159069e08c441c827e81270a241c4908a810745dc09088c88097084c38c80930e35007e1b680071bea00c4044836d000e0e943f18083003e030c025826d01ee06e40ef81f7040e45740c189ae83bf06e413680f70062007c1b680070112030c3f182f9073e077c1168231051207d41a98201a2ee48fc38d41f5846208b407286bb069a211c01584a70d36012c21b86ff17ae1aa46f1877f0a260724635813e83bf0db400380310112007c061804b086e06e437f826d073e073435d884703be0d3c8bb811f0b420914273877e83bf09e410041b984da03dc018836d000e0e94044801f01861f8c0fa81f7040e0e040ef8687243a06e20fac26d01ee0db400380890fc60e7c1d282f903ea00ec13f824a84db00c41b68007074a022400f80c300961f8c041839f239e07dc103838104da457414881830e321694959917703d20d3c13cc2dd260d060e94e830f030509b600391cf040e1f8c17c839f016e1c64874811d04da1ae45418a7d100109b600391cf0fc602dc17c82070e3243a40ac811d074a0e7c49f84ab04da08c4056850f132509b6003827d069e1a1c1c4866e81871f8c17c82150f3a03dc1b8836f22c5007e044836d000e0be408480c30f3a007a115cbab1792112c5974183972624544c78bf518760c745aa806f089636a2050cc4118760c743a2408986da001c6fa80a1006209b404481f7042a234a044c03104da0224624822b030614244e3418380620db4050826d0112312403b825703063d041ae83510d41060e62484090bea28aa044c49704da060c0448fcc84db04240c1422b98922e7c5b5885f18a1060e1b680071bea02841b68007074a473c10a81f70062060c136822b0a12271c195422b83ee08ac025c995009509b61b680070142473c01882150426081c0fb8721081208ae1878c48830702841b68007239e08540fb80310306067e1938c48830700c41b68007239e0854109820703ee1c8422482270812002447a40a181420c940c14195867e31220c1c39f06da001c1d280a10fc603dc89286b500764594007866e82c71a1449f40bd817a0d02050c2fb06da001c1d2818305f200c48e78207042637d4050819504561afc01d811d21d204dc0cf8162845709e449f8fcf0a12122445785630443173461a4195873e0db400382f9239e084c0ca86bf0d7200ec08e880115d243a20cac0a106da001c8e7820705f20e9449f81951c1e3f1a0cac36d000e0e948e78207014224fc17c86bb032a009c87484af0152058a0cac36d000e0e948e78207014224fc1098753095206541a6813d044204da0cad33504da3bd443640a185f60db400383a50306473c1098df5040e07dc018838118920c6c2b180a1032a08ac01d845909110e0600488f507ba47e462442fb82120bec1b68007239e081c10983b51cfd0bee08480c284ff08b411888e281870db400383a50306473c103821305f609fc06143718ee618521b7c6bb0d7218544238e7d0ec90cfe19f83dd0bc60d44303435d918a2e721a8c3dd1fda18fc462433f8c121ac42f1853f17910cae5c98915131e0c746fd4327861e0f743e98c53173a146c5e9431d8f66310200fc5c10a4e007c8ed431b91620c6c3e983dc8637182c29b930313cd01e603c8b18861f182441385e318950c261d7894a80f32c3403c8af6819b19bc33885f9095d015607e8054811301140a4403186da0224066803106550bfe36c823524650bf635a802a856f12cc44742b58212473c103867b0fc60e9c17c839f076a1d4c08e90e90a0e317c09b42a789fe23da148c231201e0782144c7190401038e1db80e305220d3a0f4c11d100207a475a41a984b604744008eb5069e1ae489481a92406025433742838a0613fc2c58193023e04f213fc43b254a1d944f5427d874e084c103839f0e32080468180b684f343c421f877713d5099e451801501fa1b820e6c2f906aa42540e6425b807604540154247801e093a0fac03b01621aec42384ad095600ac11681f504ce08041a7811f0efe0912100ccb91d3616820dcc02b095a06e20efc03b0f7e00aa0e8c56f17c106b600a86e281130db40d680890ac60424224854a835b0224040836d019a0cac11a86d90be60f4417c83511b9206b400a81cd0ea63c2c20181890c7a19dc35041cd85f20d441cf833e832f30042b48bd0832b081c3f1802b064a047493c4189999a1e5a011c22d048e24b48cb9083004607d2078c0ad0392200a066c081002a40ba05ec2312322091a05bc2070e3224cc3a940b18e3608b483381f48143047409e40938bfa211a044c08100ab00543734021894a081c43887e305f2008438c811d1506471c7fc8054810b22744bc408186da001a03ccb1101422baa036d07d0a5501860378282806708bc124401f89ee114a003c01f000e13fc00f839f074a1d3c1cc81cd000e007c019806d073e0e941cc8079064a084c18d9225001e0b9c337867110da13e403086bf0bf2046c06684ae80f30e7c044824b01ee04147d4800f10d900ce1cc839f074a001c00f874f039a00c61d283990066081c2f4401f86d6001c04991fd00620e7c1cc808103be1f5c1e38eef003d018616e85af0d4e1df43384031873e0e641e380070102) (q (ReplayFast.packedGroup 6 0x102420886df04c61c9c0728cbf01ed098e1348415139d045e1768416822b07d408b8115048f193c320825f000e0a9c2848e57029a28c44e28263048d0a9e2848b1e848f388c4b441158c9e097c00381f5022a142472b92e524ba05344ea825104c6122c1648246822b190413382a70736045454842a78c9e07d436e85090fad099e0038a18848f12f430190ad050224da08bc007022e0e6c133824713c9099e1cd8007219e099c07b41b9a4b2294208bc25f022e0b8492e87b6822f097c4f487b681e31afc2d040758bc63c8a02ac05503ea1fec03a80110c82192c07881b9002a07d408b87cd1e11045e3208559022b388c4cb4075822a015408b807503730b7c223407580ea12fc0038373088e092c1648345046a06e4133d259128e0ad445e41b98d4a288208bcb8d0ada2dfa03ac115022e15b403a8bfc833f001c4fe411780aa01d461541158dce005432584bf1fcd03c60038a210f9a2862042c33913f9015608a839f03aa0e5c0fa835f00aa03c4391857b0cba04fc2788107023e060c39681170495015608a83a103aa0e5c1af839f00aa161432e813f09e2047c0428723020e060c285872d0efa045c16d81c0810b005416b86550dcd015608a808500aa15ec0cf81b8810b04540fa82e5052a0e5c1f1850904ce1c8c2bd84fb010a171a133c50904cd0a561728ee2822b001c14a811506e60a9c39184e1020a145208ac29503ea045408286df0c9e194417d8a10820b07541b9858502090bee5df891319322a1208ac11505f30dcc0ea857b07e21c8a08ac1f507420adc16b8bc3022a245a16bd2eb197e25cc076889a856f001c07b42b583fa01bc6ca42a785c6093a14ac0ff0022475c341909905ca004427d91d70d0e143c0568563037a126c99c42918a4e24e204cc5f701310a2600c8a16831b17dc0c6428386f2038200bc529002d09f633d879084f3001c88a4099860e0262136c0ab0e19071e1b981c684b7158c7874247a5d625a2078c917142a00545e1843301e106a66f381a883eb4c040fa42218eca2d9a10ac13323b5084e5bd856d1709081e68688528403135c1d541f5814240ba0f4c42723b5077e2348138839b25e48ee91ef07f215e20e0c361048906e61af81d50bbe138428a818b254e09120d4c6d9046a11544df419f8e46031c41741958b4a49c42d0418d86060b5a0c1c57b0e4625e4861414183aa37a208ac0ed197d04161f885de81ef2d4c37140f181da1f7a061c0c30aee34ca071c7a5225d0346561818d08962b3a061c9f50ade272a05ec1ab015902de0e481d3012902c60a08629027902868d2801081271dcc38d4091815212c2044c97b200225c2041cac5157215945604081807e0a5203cc48b2269012e0258a6d0d9e2a3a025c6d10da62fea01dc7870fc100c66678bb48043031c289401fa2b20042003c399000e0e7c1b6808105f21b6411a8dc910ba1f8c400811f07960a4c1628634800f001c04086d70381001e1cc83a701060c9404180e5011200ec0108081074a0be41ad8031000e0244153801f00f203dc082804b11e608b40e686b9056d012e484804a8123140c0034083811200ec0038021073e020417c835b0062473c10382130522140c153809111e61c6404181e9069e0b7431d4091915e0882044c089000e02041d280f7020a096c01482fc811300ec003802101020d6c1d2839f239e081c10981a904620a0a01dc021000e140c040800700420d6c15a4023a3962daa010c031004200ec044802101020be41ad83a5000e0e7c048841901ee0414011802a81230dac04080310042095c03b83a5073e0be41ad8007004609cc04884fd0b7a22bc322409184ae01dc00490bb1e290226010808106b600c48e7803b83ee08544744021800e0e7c04083a506b6008407b8105007609fc08a875301790086040835b074a001c8e782070112129443886b900410226040835b239e084c17c80910d7e1ae401d80890e3d0246040835b239e001c17c83a504fe04543a9811d01c50226090933f138501e647688fb23f6242a025cbab175e2e2c5dc401f95722b048fd8ac4800f0e9c1cc836d003e012c00386d7134d012e03c808906da001c17c809101260284103821500950286044809106da001c17c80790126007c1cf81cd045a028405b86bf0fc602c205bc8470bfa1b12050cfcd0c22107435f80c2812700c41d2809100f2039400f80890d761ae4423848b01860fe405b861303ee024c0508509032902de04480790d76211c04880c3094e009c245801f074a00c404991df0142034405380b68143271c05040d18b0a142c07840c3908e12c474780a923ea1682049c0890b82007a048c079064a01e41b6800705f20e9404480c3073e07340c1835301221afc049409181a2211c0488116830708c4116839f01220a22061c079064a0db41d286b9073e092c049c7bb048e19ba03cc01f01120db400382f90062473c0fb8207042a084c2e08093033e0a4403c820106a901e61b68007239e024c01881f7042a022400f85c1033e0a4428486bb00f20d3c8bb85a1035e232203cc6bb01260db400391cf042a022400f85c100620e941098207073e0a2405380ab016e009c258859f009e142403c89a304ae17d43518c56816f1aec959815f09162324284825714960282049c36d0112024c0618007239e084c08e80b68187) (ReplayFast.packedGroup 6 0x8e6363818d07a21b920f7c26904b61b9a0c6c26306360f540f7825f0a52063441d810b05f906360f7825f07aa08e40c643d9997e2872138c39d04e1063612f83a9073a09c40c6836f83ee0dba1eac6bf04c60c6e452854883df0bfc6a185630d064b9472b81ef06350f462b18011002a395c972868301fe0c6e18d873b03d6260c91986bb10950c6e085882d23ba1aec06441ef8636006c01281eb12da260c35d81ee874f345468c858f19610dbe00a9284825704ac2a888f706dd0e96232816c87070e748ae438183ca001c10d437b83fa001c4d940fd81fa202a1b8c019112d0dbe3fc887e86db2b8c57b8aeb1d1a2c021b5cb2f000223b2105c5f10416185214dc49905350d762bd8b23076a108c2a441478e92051c77d435b8ffe05021aac07b003200fc3874349a27605021a2c34511c2093a19fc409010f07dc043430384fe21bc471416398aa42ec7bc8c5080af0d4c02b414b915638ec4aa405791560e5c8eb84e300ae0d5497b869a80af028c6b7821721ce0e5c02b889323ae22ac1a4814b060617b40b14057867e015a1a9c6d906a64a021aac5ed22a90d4e11a845486933f0c33389bd2199015e293889305ee1d5472582e5072e475c18184e300ae0d24402433f8a4e10bc50291db0e6607a4083833e86a317b40ba414b885e052a1a6c6cb13ed0d0613f83b6867f128401643338db217ac5b282351d6e13b419982db0d2e11548ac4333846a17ac36c83d11d6e39645a48b34852325ac19940578a4e17b4420829100ae1d5219cc21b22c22f7a195c97101da2262193ca690a210c9624f84e310ad0c0e172917b23ad0b7e18182de863b042c215854e8637005c3b1843102161542135c23526422bb417282e305b61dc4135845d21a2337a187ca0b10ee27c217dc11f039204fa135c5f304d50b7e10285b68593008c62842b58b023f62153c2351b9109ae36c82350d1e18d2123c0a701521a6a0c4cf011439045e442876e81ff062407f85ff0736140c27f814d0c9e045a0c4c0ff09fe00dc2ff81890c9e0e740a64189800e091a07fc037075203fc01b832d0bfe03fc27e86df0c9e3e0c12c8ad903123eb44ac426787aa093a018c535006109661d1803681ff00dc07f864f0c9617fc36f8ea7176e3e0a0dfc1bf0cde09ac0154037800e00da113cda30c4237420fccf690c423b6207bc57f106a089a01bc0ff01ee00dc0fc82590736192c77e425981fe192c07b8a2083f303fc32785ff01ee1b7c325803703f222e412c839b1285096632585ff0c9e1b7c0fe8e53063a0b2435740f7806e097c08a80f7012e13fc07f864f14821f0c4ea40f7822a13fc43480fe806f099c15380ff01ee192c12f8115056a2c6c01b82df04b2115a16fc64b15a900de2f9803704a23eac56a42b584ce1f9c07f4267822a099c07f42a781fe192c54d811504cf193c2ff82a683f326c428481f8848f1b8c366824716a503de07b864f0c9604542ff8267056a30cc602856d1fcd0ad61cb82a789fe0532133c11501ee193c2ff826709fa1b7a133c503022903de00380f706360e8407b92eb12e6251c64c889a84c710241344247a5d6251a08ac5ff0229084e0ae802a822b001c1318247022a192c16f8fb504260a9c5c4421380aa098c1338247022a190416f82b504263ed2153c56d16f9091e133826300aa07dc08a864b048e42b4526426793ca098e1318267054e01540fb92850c963ec418782b583ee097c9728fb10ac642b418883170d66039430484090ca647749588fc6854f01540fb8863215a0ad2133c05503ee098c942864f10c6099c0fb92850c9e1b7c16482a684cf097c02a82fb00aa07dc28490ad1475098e13181150c96218c510825f00aa0bec133431d9f620c3e85687a285f7497428492e50d0608f44c142b985de1e4a08ac7c500ab001c02a831d03ea04546558c2680ab07d408a8055002a22545fb4055822a01540fa82fb061e0c7464d8325064e0cac12f85c90dba490c6238bc30bea19442f98b570a16495c73b80e50d761b0c2a8842b084208bc12486350ac20ae2195d259064f04540fa8a88864b07d408a831d1dc214244108b56863b07d408a8bf6861f07d408a8a1485f704540fa891685af005465f4115800e0b5c17d8115002a0c3c18dc6e704d21e7c65f430f802a22544ec42fb800e0b5c08a801504d20bec1878cbf01da1b8c3658b6c861f275c64f89d885f7227c46c8a07197d0b5e00382d705f60452183c5f30ee90bee00a8269197e102407282fb05fb2a5c37342fb802a09a420a8ff685af045400a81b999521b8a08ac11505ae001c0dc82fb05fa11e432583070d9a1b7438591d511d50c1e3258c3285fb192c2df42fb8c96204216bc11505ae29445c68d0916fd0b7e5238cab14890b5e0dc864100aa097c08a81f504c60b5c16f864104be388c856860305f64b9424584bc85f71b74615891f132e3fec1cd865e85bf015436686e524ae158c0728b1325ca122c1c98b0923ba363216bc11507f90ad653b8cab14cd098e003881e8373045408bd25907f9045608a800704c606e432589e10c96293446e82b516e23f0408b42b599362df20dcc1b904c7001c131864b1f820a9c15a81170c962a6a164c317062203943598eb10e4d0ad63258a20854f192c1538bd5082a249c64c837b14d50a9e4f7841509c9098e00381f504d2))))) (q (q (q (ReplayFast.packedGroup 6 0x10c02740598086140c284808901e60164284810f250208fc22a410f81d2010c1b2804f84be013a079c12f0392073c1f4805906421424281805b0d761af435c859f0a96183c14c8ff30d5205843b4839504220eaa074c5dd0e29016602c85870dd501660038058812b14ec5eb40938d9e301a02cc0430a06176c2ee850900b2022614f8dac80b3073c02c81c90a0614240a381610032052202cc04303ea4c040e7804f0bb613ec28182cb0e7e1682027c5db0bba142428189b9183a31545cf84911dde301c1648f891e863e1c2aa81291c91010e28180f30085012647d8e8d11bd010e02186a90bda4694284925d009219cc8f68ca107120e341c8804f0d8a0164142850f012a1b6c05b90f280b317b40248673234a47b41c680430a124974650804f0d8a1aa4287809507320e7430785db0bae4ccc0d786db06ba11a41b2813a809f0ed48e8404980861aa428780950bda4cd4307850900b64cb4552811d0f51010e02191a500b60e243538e3080871a9c8e4403f9116196a01ec39d007a0e641cd803f094a013c02c8381042a393c049403f81d2043c976803d07360e6402482150772056c1cb80890fd209e4021803f008e1bec0c64191878232d20c6c50309fe1ef42d48fe30b1623dc0b683230321056e0f28c6e821f03a41cd8049007a0e6410a850309ea024c29381a681d300f41cd839900920854074867f012713fc39e905d099901260248dbb029501261cd803d041231bc10b87190d5a00f410b8751029605742d28395093a06c43bf9307032500f601e80590c22185c71d86bf0d821ae42f8809302ba24bc2d2403d807a0124027c4a503b619c40ad868703250126024803d0a06043c16e819309ea056c0c6804f0b45043e01e80490d52043c0c68193058609220c6c15b1c5a0b3a087c50709360b142d1815b032501ee1bd8a86809300f41cc84a101d2166c0448049003601ec041408981d21af41ca807b836209fa024c03d073203a42cd84a1093a0e6c03d810f0b7606c41ac8395010601242dd8088824b248450e8c8f179d022627f912d00e23972024c25f094213fc26384c50df607a4024858b11ee03946c98088821f064c3bf92f080f717f41cc80e925da1b1418086fb098a13fc281825f0b5212840f488f700f617345a5403d872200f203dc8f70b9a2eec5f58ca7184900f6281839b073a00f425284a104ce4bb46378265051e127427f84c7098a064c2a28399248e01ec36a86d91c0a097c353810f0a9243ec8ed410f804a006c08788f70b160c8c494407b98de09940f981f1004a006c147871d0d5216a497685ad07d606bc1cc86c500f6043c2a48283031a092a03dd1db00f61c542b186e91af206442e688e511e2049448241918b9a232a03dd0870db500f61cd839d072e0e341c885a30b4a1aec293852d007a133428184ff09ea141c3de8191087a006c137403d87360e741c885a30b4a14bc2938399072e00f4283807b0036140c27f84f50f7a09be15182bf0eb609bc0d7933319650a8e2d286bf0b464b843e880a70b8909fe281862a8177014c05d426d963a30d40dd892884cf001c0744263872e404208ac05506de045212dc8fb0896235211cc6bf0c1a153a10ac029003a086a0f3c2110141075e05a82c303c106260ee8188838313bc75740bb902a02ec3b041a7906616f20c5c6691f85057e25d830e82830d7c199412b842207d2092c567257d047e57d80a280f3094403c8594823b13840d340af8b1a16f202bd0410bda0d7c1cb8057234a02bc3b38209060a0474153830280af22ac1af805f06c6015c199888d0bda0e5c181827f11c6047408f83bd04da464490f81c115ba0fbc092815f0eee2324095405f8742017c1df83bd06be0e5c0a0818b10ae138c056850f04ce1a620c5c3df00bd05060a0805f06960d0c1a384dd2481050602f83bf02820d6c0ea835f07460e841de8007072e13743ab877d0316143c09b857b0dfa47d426484af0b421afc7df83408283017c1df83bd03cd017e1cb81d70742050417282db042a047c02f877d10ad08561af839719062a0c151827e83d70cac49a41e785c61df20f1c6e30d962cfa0cdc05502b307dc09fcfaf0dc5037e8e485ed22b24ccc35484dd098a3f243bf91e102b60bc206cc379056903562b18ff481071d441ca405b89ba38642f69159234a016c95483f901061424287932d266a0bc43be81591669020e70c915900b6137495480d50bda469402382090e32020c2d040d581aa38642f69159234a016c10486bb09ba4aa43bb85a102b24cd441c40d59c3245648d284dd2552016c2f6932d06ae0bc406a81e30eee034c06c823f026d035626e8513018e484c70c915907f213742f691a525524cb4293805b05e2020c230828b0a26031c80b86db04120f14374810c81071b140f380df0eed016e2f6805b0c564cd42a9405b89ba4564954859b234a011c1fc84090bda1cb40d281af0b763a5c24381eb0d521a0c35587c100b61c5436d81e70eee035409c405ba41e066c36286d718ea1d9c65a805b047e04fa02dc1f7069e0c841d5818701ca020c02d801521ad020e1c9808320de0c3a0f5c5ed05322c941f8418d8b1608542de40c98bfe1b740c68011002a193c2f98e5725ca1a0c11c92330c6607ac1ff825b01fe032212dc25b073a1f5a12dc527063a045c0158483063d) (ReplayFast.packedGroup 6 0xc400386dd02be0044780928d01ea1b8c65f81f70d9214e408c8ba48077097c0038011007603941ec803b01ca001c008805d1e0207dc3718cbf02322cf202ec05d0076039400380110dc632fc1a6405d80760394003801103ea07dc02e813f13f901762b68317141900ee2b1801100ba052406181f70076081c0968f0f2519030e003805d018628320a4c00700ba283409dc011027501762bb856d167e0cf42b68577167e001c008803b03ee017201dc5a700760e7402a40c3802204fa01dc0070022030c01d85770ada2cfc2d3805503ee0cf402ec13f143a3c044fb403b8186001c0088a0d0336158c008805d0aa200ec1038409251a04b2061c365000e00440a481f515f607dc09f80c28293158c1d4855123ba00440a480f503de2fc20a4c56323621aec36186f50812004494681490aee15b45ab8977157a2f64212825512623be45bc414981ea2f8a0a3cb570aee04b209dc15903e904ce0038a20825f07dc08c412d93762d5a094c0071419049e3a6825e824b0d84135411da0e605ac7f4407b8d0601ea08cc3652629044e2fb87f681271b240494099840a0262079c02505110016346800481d30e8c0c140898d9a42b40fb808881772904051cdf5012b2dac00a81e281130284371407b8daa385c99d405983fa284a027c4631f262032025c64f04d101261bc8f3280871b5437690fd25020cd424183f7054101064a2830912a500e61138ddc804f261c0bc401f80f62512009c429003d000628480010a06012402085a50b3e16e42dd804b0026016490380390052009c00e85ef11264acc0a4860f07320e3c292877b0efe1aa42eb85530d16198436d40398002140c02480410b3e16e42dd85a50096010c23088ab0efe1aa42eb85530586022401c804f1fe605b2027c8ab009e20ac015408985ee084c0e640398002140c02480410b3e175c01c871516d50106660804080b3140c000804900b20004281801300860b948eb835f0a1e38641f7849b0b3d016600085030092012c01c80130086001c45584d71bea04a463790cf0a1e13ec70c81910782167c167815d0bae02b43bf8231009e1024415802b1126132402c808911860d944058ce08113202c13d4059926a25c40f58c5a809f185c30785ef1669012e00080430a060f34009850909f6028c8c980490b3e04b42d285d7058205fc09c40498a4e474201cc0390dba1e9a020c50300861e2a01cc041250200e4021850303ea000430785ef247e31fc0038b3502ba0eac28482e523ae36b40e081bc8083140c0fa860d008e00e402180110002004c34e85091fe610e48e891e107ee06542cf81650b7616e41cd83910716097c470872b06ca1dfc74f8f4f1e923ccc78d84d1017500e600085271a220004021850303ea1d1c21180390002010428180430bae0732020c00100860a7201cc15d166900d66fa81d68003142407980010af6140c35c860f006a10242c3856300860d9412f80a3000e24a40748c6d17ad00d600086b90c1e140c079857b0a123fcc3088587006a028c00392f70a1e149459084fb015900d602180f30af6000435c860f04be161c4ce84090ac60252000c5030a1203cc2bd91d10b0e004c00086110c1e3fcc01a839f0f4e14941b9813705ca06f41a49392806b00d4000860f0a0603cc2bd85091fe639f430891d10b0e010c362831901460bac1b2823f04be11544ce8c5100961adc2f38124806b03cc28185090af6474400080130c1e3fcc00386110b0e1e9c2928137198a08441a286c5006a0c0409440358026010c12f811c800303cc2c38509014603cc2bd85030a1217ac2f085870ac6004c02180350002331409b800706ca097c4ce804b011203a401c8c9714bd00d60798133024e140c360857b0a1201048b185eb0232010c089804f0092004468d8f4f1eae3d2479f8e4109a6156c01a404981e604cc072857b0a0614242c385630086267429e8baf179e2dcc11584911e850006079857b0a06142402081490d82458c2f581190086044c2f885ef23a2161c009802b0b66097c628804900b22cec000836b124223fc46f825b0922103c7bb4059800e274a024c049165e235464c8a3e80932cec000804906d5010670d80f30b0e142405180471ade03cc2c38503008e07d402085ef0a1215ec794801300b204dc662811d9af224a202cc0f30b0e140c02385090af6102400c804306ca07d408991d1023a05941cd805909862e7a08ec1f50bd617c4360811d0253001c100411d873631bc1b68395075a080c8038248821f45a430840f3809e004c2ef40e993a6278c4f88e8d13f5022647d88a911fe3a7445d40599252268c0378b9e809f14242eb80432186016405186f30dd643f4121804e80b3010c86181b1035601642eb88ab000e135c637808901e6091c07486a905320eac360839481d322ac021850309ae31bc0038013035606c40d783ab072a1b04074860e81e722ac02184d718de016400382f71126430c0d581b101e5022628188ab0bae004c9809281218606bc04440f381060eaa074c4690275022610b800706ba077a02cc2e5218606c40e3404f848e1aa2009c5dd0bb6013c009804f09f6155c354404f8a06143c021850909f6022402c81cf03aa013c00388ab09ae31bc1d58cb50f0233146ef404f839213ec027877f0d51013e0e4876d0086140c284808901d2)) (q (ReplayFast.packedGroup 6 0x37d422186ed0d72043c30780e1009e0b643b286bb05ba010c11d82e709ae1b742ff869d00fe029c2cf802f805e003c519808d116e0272017c691005d029e01a86ed0d72000400382e51bea183c070804f05b2010c068839d08d2263409b409d9a4611dc7b9404f8de6162437686b90c1e3fcc01a82dd0326046c0d980d3026d00d638a8035090a1aa427192c92502013a01ad31906f2093401a824e805f3704691802f1ee5025e1e3805b2219023e6dd8220811b28940fc40858d724c6a040c081017e1d2c30b4015835a1b2c0cf8015035a1b2c3648bfd010a2fdc0979284811315dc5dd408580ca07d203dcc27010a262a032c1f700c901e6175839480d708f4353803e8007000c81a40698bd6183c2f588d10db24c0420e842d0eaa392c2f58483166a037454f40518bee2c2a025c14500f2468a009c013183a1c540098c1d00963ab2009c06b00962d0c0348c11096e00540098a73176201447da406980f6260404292eb00962d0c325806880f7012c5a184b7002a079c608864b022a01a62848c1a80a315a45f0404b80d201ec60e804b01123042025c07b183a012c06c80511761012e047804b011a2c12025c07b183a29cc83d8c0b000e2804034805100962ec42048155012d023e609807b183a0de40038a0100d20bb40288bb10b02023c5f0409799122402047c46b08963d1492980c2811b01ec60e91f70b022f846538bb081132f841bc82830dda2ec435c851f199101ee034807b002a3e4203dc6e700d3158c0e887151839019e104835c809729cc0338c1d17c215bc0254067a0f6302c5f0856b009701445d8806714e60cec0258c1c80cf0ca40338c1d1c6a01ec01b406780a20a0c5d8405180ce01440348b430826001c50081fd13021c542b183a918da2402034c2d900a1019e0348051983a019c5c0805117c101a60038df5140242b4539406780ce302c07f801519c5019e281800700d2307460d864b0a66280403392eb00f70ea44c0406985b201a4035c007140101a660d8b430826193430581fd13020ea46eb890080cf2ec44808a0101da307416b8036806333c469d86211a95004615e871722bd003627080bc80170cfc62d40038006019c006800b002241043ea400d801a000c40486cd0dc6192c439400b801646bc006c809000600c443d886310e6003404480028063220400880030062025c3ea800d1c4602244394067835a1b2c42a4031800e019c03480310fb21f6c17a838680631e0c40940118006004401886e680cb005409f40038006002e0ac881c800701ac032800300f6467c3e7400380f6001c001800b02762832005c00b06f201ec035808f011a0a0c38a86ed1c462eec2b186b918da331c430408fa33e01aa046cdf50ff901ee142800a80cb01941cd881280d7000c3e440658f06003600387ee8017057c0ac881900061f1c033806502ee467c072886724ee210c8d681288007221c0ac8285073a002c1b3800300ce01ac0328db5030239ca005c813103a019c22b88088007000c0f68df5102620741e38809075e019c1bc8e6c8007000c0338069070a204a001c00b000606040bf807a8017000c1d480650f76062c67b800b04e2059c05381530b3a1eac36b86d502464a7443d818102d6003403d8d990c4236fa03dc81d10260ebc404400d9b8a374c6b8855b1585002e1d4800b0cd6062c3dd83cf0f764a740ad400b875201ea001c3a9019a062c1d480cd0f76019c032800b04e20e0c139809d03e60f3c43d929d00060234310800d1ae5000e13981f300ce01946c180030c2a05e2046c27303e6019c035806500d235f4001861502d901ee33583f3011a4cd43c6400b819a0ea43dd806700ca002c8b282b3018e006c174807b10f60584046c4c723c5002e32c800b0d520fca005c00b011e023403380651ae6360c6c08d77227218748a240cd87c2060c0c684c709ba0334078866e831b0f841d4800c8307019c0348e6b09d20f840338069030a395443585cb1cd2131c06085890a2505fe032806906d2369a0bcc06b00d205b6439919910f905ae6d08ddb0c42373a0b3ccd719f2059a0b0cd731b0618746c0415f90b6019c03585950a4621420acc39702b1056e43d806500d2056c0af8d971b3a4dbc30d8da482b721ec0ad806500d236bc9b7803882bf019430e861f1ba619a42e9415b80d601946ea8d9e82b3001c40987830fdd04a600387ea822b09640948037010a04541d4894c825300dc1ce8128822b32ac08a808512f904a601b8085025205641d4894882b304a401b808502b20ea449d415984be196404286cd1b9609d2094c0851956262c08ac3a9006d032632581328117193c0454085819203fc00a92eb000e021450640c9822a218c0948875025205640038cab01924bac0dc40c98192192c602412990c6056461580c91866192c975812882b3001c1c98e35103d052680883ee8277467c3da412d9e2e3cb41e98e988233111460340f58a4e430a074c09d2125030e2328f932561017631f864316d100ee1d18723218603a46c281cc8063097c01d8031002203d402e81f503ee04fc4fe810904320834210405d8076158c0088c0117ee4a34780840903ee15443cd80e5197e27f201dc0f5000e00ec00881970caa10cc5d6928d0a7232fa01dc00702761952018c03b0062192400386dd0276057a018c25f0076) (q (ReplayFast.packedGroup 6 0x545cf4115802a2b5a087c015180d042600a8c34820f005454e4103802a2f5a080c015156103fe00a894a81f3005456940f7802a289a079c015157103c600a894481c3005454c40d1802a22fa061c0151251025e00a897a810b005449a407f802a22a203dc01511f501d600a88ec80d700545e94065802a315202ac64300b5013e042805a806f00544d1402d9446005603d801500aa01940088096802b00dc00a802d00ca1424027403783ee01ec01b807f00ea005453a81c300d500b6016807f802a0194093804e805b0194068801500f601540fb802d018600dc03a807f11662a1449e84eb149100b6016807b01c20154107820505620192070c06501a3005406840dfa062004a06ec527002500b6016806480f7019401683a901ba037c01b8f2f00f5037e196806481bb2114032406b806e3ec403540c3802a030a064c2fb0075030e032804f020a01940278845018601ec03280d1006e001c1d18055055607dc65580c881870054032804f01a20dcc080868900a9019606e806503ea07dc7d880c280cb037406f81f503ee15a406180651d25037e06180dd002a07d46e38a6081bb005401b8a890d9a10cc37240c3802a030c003889081af0e9402d40d18022013a064d0ad13ed01768ed8012806f005401b83a900b9022e17091248107167c009405d802a017404580c9120e07f404182b90621033617880128193022c06482b680bb005402e40cb859a208a02ec08b0bfe017437186cd128d022e2ff80150116142408a4083873a020a061c0070ca902fe207805a8173159c02d40a5a3ce041402d409d814a41ba04bc015012d019e79e8f390b1e39ba016c015009d0046008857d25221aec37883790021007e00f81fd0c023b144bd4011802213f42128ea70b4e041c033802d091615fc2a4851d0aba004c04e80b90b2102ee50688a9136e2e2c4fd4067884a03dc105857f0a9214742d3810900ce004405d825f0232315462485e50d6e02f651182ef15ad02ee27e80110aba109410580b90afe152435f851d002609847758672817322bc08a88e680cf3a9c27e855d00ce22bc212855d002615fc2d381070a920e6c28e8eeb00590276665880e80cf1094008811504be456403a82aa802310945c38067084a0d942bf85a70d02041c41b85490a0208b416f8add076e00b424f908f002219ba033c42506ca15fc5c382530b4e041c07c88370a92005c2808c7d0eaa08b435f9013051a1264122404f811608dc02785110116025c0338097042e022a04bc1f50115013e0458001012e016c027821f0116469404e805b0116000404b804f2131025e045812b011602e412f85ed234a05d404b808b04be1b748d2809d0bda22ac44982f7076a1d4406b40b9811608dc04580a786e600048eb82e509c642341318804813b4b9434181e11305022e053809d00b61d7c0458a60814f02740538103006d029e02d809d0c9e07ba04ec05b0172027403a832d014d02e658b8a64814f016c4ff892a814702ac19240a18e4606bc2bd837324c502760a38fb4812b191c02d408f83fa1102046c4110a12016a044c41300b502162b585d48107005401b408183761742034c35f00d2050203fc037161d00962fd802500361c140df83aa80eb0ca401b9259122e01d403f8c470ca2001c02d8a1517ee326c5e187b90b4d01fe28187fa80eb0ca401b805503ee001c8568a1480d7001c50a405d9322192c4d0405b80b61c4c5af80a3148201ac572805d000e27541d4839b11ae2ab43d6811d24a101ae1d0805d80b601ac0178b6900ba258c16880a3148201fc46b839d092901ae5ab805b00ea258c6fa806a80eb001c4ea405d95ca01741cf89d480bb2b944b1808100b601745ab80bb010a499a02ec05d00e9020602d83750c3237d40e2407f80b6276c1428b4c80d7388c520405b80d62dac04a805a80d72dac00a8b6b000e290492c80a103ee1ce202dcb57029a0e7401b404f8aea0222021cac903fa26da01ec4e31d9500be003802f000218ac021802f05b24ccc01e824723ad00f601781a5036206ac05480431156135c000933318de00f43568e3b0296020c2de80f30756131c33e403d805e4ccc0008513004245f2018c2af006100d604680b8805f0b6401a82e5000e135c017804f007a052c81883aa809f00d402782430dda1ae4307802f042e22ac0478035009e090c37686bb005e37d417283c700b6167a027c03511560b746fa804304760de4125402f80863bbc01783791e8e37d402188ab06f21cd401a8001008622dc777806a805f22ac01a82dd1bea010c11d807f009e0fec16c803505ca01fc02782430dda1aec1738001005e16840be8c5e805f00d41728df500fe013c12180a70dda1aec45582dd008608ec17384d70dba00042ff869d01020274017813101a20e740ec81570295029e0d18f8e813b06141aa4081806a22ac16e8df5008608ec17284d70dba00042ff869d010202741e380d1005d027601a807f009e0b94000839d13b901fe37582430de5013e2c0803505ca37d402782d9078e0b74065800709ae0de437d86b90c22183c0fb813700fe00f404e800f01bd027601a82e5000e00046fa8a3d088622ac16e804304763abc04e90ad14822a442258a6e813b14c47738a1880ff0e74234404f86f2013a017c443005d013e070804f02960004455803505ca) (ReplayFast.packedGroup 6 0x49b400c83a3000e007a010c0891fe9007e01680ed01850066081872301ca3bec05080f4801f1794304928d03ae065a006c155001a007c007801b003200742158431008a4b2496183370af620c435d9323007a18ca007c00f02aa108c00f8021018e2c8c104803280430034007842f08520554211801f0a2a137c2718637045e2c8a007c047034a00840eb848102aa007c0088409000e01b41588113045e18dc082800f241a055a036c32d003d011e0aa81a50042075c2408007005a0ac4089854d013239fc020c0f124a500860068126803f0084006801f0a32144421884c503de06940c681d702aa4b240ba854d03b601043848082808334f40ba401f890210ac0aa854d021e00340108011247a07bc20d842b090e06940aa84090082152c008884901060334069810d09160044003822f04921264425801e8083004428b804100ca0c1c084801101362f9442581a30f1101060088b39023500860aa84df09c618dc11a802102aa137c2718637001a01142a3872900810086270800d03de06940108111240e03340238563090e075c0c680e102ea1b4c2d585230abd011e05482bb0043055426f84e30c6e02a404f800d004204e409e8041085608bc1b9811703b10106288822f106d00860aa84df09c6397431b84e109ba00340f781a5090e150c0eb818d0a22020c0ba822f1d4209f2006c15503e20104090800d003210c402380452592042c01080a909f6138c091806d0162384c09b40b193ba04d4993406d827202c41b989dc8043055400692c9021608cc02281210042143c0568efb0af6072403692bb027101b60e48d0e8043003421a81a5086200740208e2f03e2055474b80210c5601b400e801900360a6c66a839b22a101b60038409040a0374041848b003f055c25e81b2801b007c0208e2f03e2001c0aa84092592153405d850f0002069495291230eca4b94032806d073608040e78083001a08cc2b8406da5ca01940b2806d0232073a05dc1552592153400f80411c5e07c42048e97202e18ac05d81a5254a448c3b292e501061f4403281198bca001c1008f8d0c1102ee02081f8803f0484020800702aa102421784c509ea140c0d292e500ca1794964854d034e020c30480bb0736043c291801f005902ee08c80bb01e21adc291810e824305540f880db027e053c20f8755046a1b649648db10c6e0a4c3458193024240920a7c2350db24b2422a8693254a0a5a09fc2352592042a020c1f102aa0ea409f8041046a07ca09fc92f073a253a020c13f02aa4b24085839d0081042e31b86a7105501060f8813f086205541d192c902324b9403283a902160064003821d0466010435d86bf0a8618cc271832d03963a5c991413f83e2001c0aa81f3043a08cc11a822f076a081c363814f07f24b9403283a907460e74020c11f034a179409f80f112060102103c15503e608bc11a823303e2001c0a7839d0615053e08f843b0056132c0a7819283e74b2408f8155051618dc35381a500ca1024906882683e310a400881f302aa10ac240854d000e069427c841b0a12102410281f1125e1ca4145420588164b9403282018bca182459c81b283e710ac0aa82e103e61ca412441f3885618ba0abc44102ae01fe042920100fd055614181f302aa07bc2fa41f38506067c0aa8201040a07ac21791d7202e07ca102c007005a0e8401b8409085224640d24201800e0a0c016819f0812080408f81a50bc60ea44a8803684030a0c094800702aa00b40cf84090346030c0fc81eb034a0804083891924a200dc101c39b02290806008811b0bc64804304803703ee022a0fcc0c3081210bc26b811b240200da0fac0f1062107ce271869b00af015c05341f1834e020a0f7c429107907161ba81c483db03742a5415582aa142421482850be90556142819f03d60254000842f02aa000404a843508120d74381813b065a48040a541eb833e01540d241e9821216ac0874159800e05640f3c1410c0905660ab833102b1016e238805a83cb11dc02d41e388e6016a0f0c46f00b5077e225805a83b715ac02d41d78c9a016a009c5a1002507462d18012839f169400941cd894a004a0e3c4ab002505460a88012838712b400941c18b76004a0aec15d0025047e017811e837f15fc2a441bd8af620da0dcc007005900260c1807700123e620a0c41100b503de7798eed0b1e3992078c2ef05da03da020c0ff05de03c4020832e827f04fc0a0808510b2051a06bd29301ad06ce0ab81fd02b106c6188802c835f04240948ffb01850646248811a82d716a433f8190810305ac040807a835b1734084415382a6004a0d5c3310349009e0dd8026802b005498241a5802a312205dc015017502f600a80bc803f005400f4043802a010a08cc0150231010600a804083470054136419f802a31420cdc0150591058e00a8162832f005450f4195802a324a011c0150045064600a88ae831b00543a1418b802a1cc20c2c0150b31060e00a82568303005488f417f802a230a0bcc015217505de00a888282eb0054601416d802a2b020b5c01517d5059e00a89fa82c30054550415f802a2c1a0adc015149d056600a896682af00544f14155802a2e720a6c0151215052e00a8924828f00544e04141802a26da09fc015136504ee00a899e825f00544c4412b802a254a094c0151639049e00a8c568237)))) (q (q (ReplayFast.packedGroup 6 0x6041b290d28047110c00f819f0016008c13b80110972349402d80e31b8638bc7b0402380120e6c0d283c71dd208d446883cb0c6e17cc0bd80651efa35b200fc00b0022008a00ec0e5022100261cb800b003a002400f800b0052002200fc57b0e46070401d401d801600241b9857b03aa0be417d80468013043c00e800903d200cc084401d821e002c0048397022a04245c587f1018500260058009072e00ac003802d0afe01040f64009872e00ac00e8009000e002c1d0801f000a019401680f100861024217800f0349010e005805d01ca0c540fb82a50271007e1d183a100850016002801e808700ac00e800b023600dc06183730fba144404d857f0912170c26f851680570e5c015403383b61732015c01d0056002409285108057002400e80690742069401b8009003a002c008802b0be6233c6d8402b8016001c01681fd00220624837818a803b0024003800b074200ac50d8011003a1b6414a823501b608540288338803b00ac004800b072e286c0d2801d000e00b40fe81f480570b94004802b001615fc1b98447049a1434394402b80121f341d18007074200ac0d2801d0236050405d81fd00fd00ae005800921360d4c053401d874200da004c3a1006e010c00e803300120b94005802b23ae4aac578908c80870e8c00381a5003a00cc1d0802d0236030c6ff839702f100ce004800b0742007411b84ff03d6001c0d28065005a04bc7804009872e0dcc00e800b00ee060c004857f006620a401ec237001500ce00580090afe00ac28840098056007400580090066203c2884033803a00ac0c1800b00ca069428887f10242064481040098016004400b895b08ca066c004402b803a002c1b9857b05f20e5c064401d801600743a681a5000e0e84016803703fa41bc1cb8114804f0cc401b401d804e00ac281800b004e0e841cb80a3003e043c0cf81df015e07a400e846506e63d1a00fc0dd039a069c00f402b804e00ac005801d08ca0d4401987091fa900ce0f5800b003e07a40cd8f94803f073400f402b80161ec401940278016009c014c05f05f1009e2888057034a07ac0cf85e30742056200ec5f9003a19b4271822507420e5c0d0401d801614a41fc8d110742070c251848b033e001c013800719820074014821b097d009e00581e90a221d340d285910a46059c04b8ec302e9007e06e8082803300ac0ae80f4802b0374048400b8372009c061810f0206002c07691fb0211002e00583a100160e5c186800b003201ac18b81f7002a007c34e80ff008646940348065030600f2035c06b061a002c081810501dd01ae013800b003201d4052807a802b0bbc0358313004e002c00c801480d7009c18680f280c3060c0b1401f80c2007c01381b903ee048a030c3970015009e1d1800a803f049c25f800b803e0184099800b004e007c03081951fd20e6c07c400b803e009c030806b029604cc0058195061a375c92b8c5d022e321c20480e10ac606940fb8365137e060c03b8e0b0992035a005c00b034a045e00f8061004e04ec0a58e5300d5002e0138061003e052c0358c87004e018400f8195001601aa039d06f215a01ca07ecbe70112045a030c129004e040c03081b90186336c08a40b385a606dc1ed4061804e030c030811b000e0e6c05981a500b300b402c80368167001c08180ef033207dc05940ef821e00b407e83768167321c01640618206009c0618061022a336c0dc406182520e6c01b82d100de018412880b3020e32641cc802c81670c0491183ad07320e546e6802c804f001c0168027019e17b40598b3320dd033e1d481a5025e41bc05940278752019400380b3004e00dc12a802d01de04a40678fa481df01943cc819e81670e7408a4073831e0c5c140828701de0aa4059807307761dac38840a9812a3d22013c127003f009c00f8103021e3fd42b28108804f040c003802d0002069400f80271bae41bc06181fd075200da013c01f022a375c1ce80c2803f001c00f8147004e04ac1cd8161015205fc7f440a9803e009c1d4812a804f007c00381470812009c1ce8161015241ba013c007003e2be40bf8b0323f604dc0af401f8372007c1d48007004e007a09cc1a5025f07f401b4027806e0e742048027015307dc0fe86170349009e05e8310803f007c081812f081200dc00380a9005a009c061412f826e040a054c007141a05340978e53190e37640d2401f82060e6c003802d0272007c05491fb02d9007e003802d1fd2001c00f41398736001c0168139003e3fa209ccac7026f00040d28509011104d612e82c6804f03b40134123a0de02a418b412181ba15fc0f685490836024604880f481a7034c7f441198286122c0e7411783ae1fb2086c3b306fe0432089c0e50afe07b2088c40925bd034e07280d2821b12342ca404583ee07f402240d381a6039406e81ed0a9e158c20484c3097a05c4245814d1d16020a069c5d50f12034a085cf471ce2163c7a140f5839e3a3c00940f3821e040c00f91fa81a7037473040d1861a056c0d990ac819f07dc0fe93010349007e00f81028123034c0b2809123e902ee41380648163123c0d240a981a203b407940a183fa06e204fc127244604a204ccf111441011e02385de80db0b440eb86a4808f21343ac4045a34a069201ec35f019e19641cb81628067001c0168019034a0e843e580368033) (ReplayFast.packedGroup 6 0x148fb85630baa2eea005c001000603148fb85dd0016146426f81311902381c0f28e088007002c00a80010746144434a80030812132c262800d07920e841f78063109e1764038916d0156133c7a986f703a21bb435c80170c2202d400880311dce36242c7801903ca398c30e8e8280333b9c01a819d01ee00e4156804c802300048fb856317fa3fd400840178746001c002837126564d0c11d803f1af2247a001c0010006002436b8327018e0522004c6ed0001000e34a83a307e603040048fd509be45b400181d0802300145e5400f800e00144f980110812003c0038a150002499c35c860e802b49b40004011800247dc2b180071fea27f2007c00b000225040008007000a49b4506800f01fa27ca007c007000a27bc0448001000a001c4f789f901aa47da005c0011bea002a006c3630001002e00086f70389002663885108007000c03340058cc60002001c3a700b6042a000c0050212001c00180090002002c1cd80c3022a00b42bd87950236000c00580270a3a037441f804b00c900261d48000800b00041d480010006002c37c80090b92005c0874001800e0024094800d00060014000800f023600dc061812705a20042002c005001a003c00a810f0212030c0ed8c88802b002c06e8003241e1d3403e85f10bde08e471580190029003e001800f234a0014007800b0006006c0a982910c21006e002800d0016037406681cf24e21cca007c00b000a0374001800f08461cca007c00b000a0374006801b03da003c0a980df039e139c848818720123bec384401b801603ec007cb3500050016001800b001a0014000811f03d2003c0058003023e00040404005801a00dc09382d1000a000c08d839d018600461148a372401003e291800b000600040f4811b0212030c7e28cc300ca1d340ed400d807a000a002c0370006002c08a80050002043c0f4811f0a46164c0614005822a000c005802d013a41bc08381f7035201140304003801e0024005810f0236001400881090346000c0068789006e0e6c003811501a600b2001c01102120014061800b021e000c00d8037073604545c580dd037e002c004801b006e0e6c08a800501860044084810f1716068c001801d022605ca00ec033001e046c00280c300220424004801b006e0e6c08a800b021e2e2c06e8409003a068c1eb816f06fa0c4c0dc401da33a0464260401b84ee001400480110346030c007811b00660f5c01492008023000c284800501860694007811b02ee00cc0058127001a00dc1cd8007022a00b405e831320de009c01d80eb01ce07ec28e80dd076202cc0868cdc801b001413b801c8007003c0d280090006043c08d810903b60504003802d0baa008c0d14003801606e4006801100060374013400d8016002400d801f030207ac06d800d1a21000e0878523004a003c001818500ca00440a28fbd023500460078003034a01942f2801f03ce0402001c011004a007c00d800903020eb4019800305c20bfc27d846706ca04b40e981c905c202dc05682310269009600f8009000e002c19683aa8037002c196801a804711041d4802a8037007c003801b0059007e003802d034a007c1cd800f004603440a0808e8047069400f800b035607ac06d8f10803f0e6c01b401180220e6c1ce801d803e00ca008c0070022008c00e802b20dd008e01981a5010a01b4510401d801e069407f8101031605049674011805a0ea40078033034a002c06182f302ee046c08a8127028241bc01d8027019602cc0fd81ff0766037424684bc801f0024002800f001600440878109002f068c027400f8372005c2818005001e002c00881a5024e075c1cd803304ee007406180b3021e148c01185930229008e0ce81a503ba07ec29185b102ee04540a28cdd0762008c2ca8493044500761cd801b8066030c01d8114802f003c0058007005a0e6c06e80270229003e003802d002e01942818037034a07f40058011001e007418b4017801606f40028009004a002c008857b002e13cc2308037034a06f400d86770a06010419881d70a9a0262020c003034a067c0f580930c45001606781b88007000c1d48003073a045401b80b10371000e00380090252030c002802d00060104004839b20de00ec0fb808b030101061018004800700141cd8033000e00b40618115034a0024221810f024e032c01d83ad03020ecc1b290d3000500ee08e83d68067002409440278b6a002a002c009000a04a400fc0070186069402c81268007014c0cf88c1089e11340014005804e00140d2811b018600dc015801f0053030c01b811b00de00ac0048129075a069404681091bf609448ce814306fe001c08a80790361009e0028009034a00a4094811b018600dc0158027011a3fec084402b806e02840d24027834a007e05d801f22a6067a00fd2e50916277a002c01f000a009c014c0370012027a013c0050012140c0d74005800a007c0d280270371001600f800b0022110c0d281d703c607940f08005000e04cc0cb8440800b140c005801103d6001c01480330056002c1458005048202bc0f48d188067001c005801103d64974015c00b02d606b2014c0090051007e0058011003e078c0d2800b0022075c00481270a06068c2ea810880470ec41d981a5024e000e0ee81fb03fe02cc1798002803f110c004839b003e067c0118029875a)) (q (ReplayFast.packedGroup 4 0x147c176801103be009400486bb005a245c00c802924d6310c011801301060e740be8151038e005c3bf812c803302bc0138eef1e8d001e015801b0ac6001c50a800f13e600844fe40118036007c012801b0ac630f40078bcb00422ff2001c0030036158c008801f001e008400c402d8036158c0104015818e0052015c01f0035007600e801a80533f8c89b8082804f16ac0024001805e0002012d2690001008e9998000803f1624000401d8b0e000200dc6f30001000e0018b028033000c57c401780060f1a00ac00305d100460018b0e801f1604000400b86f20002002c001000a00bc613800b00aa1c4c615400b8002002c002802f184e001c5068df514fe388c1cd898a8017000c0008df514060f1c0244005800e30cc007800502d228346198bbb0016004420480bf0752262c9408c2b012a000c6198b0905a2488c351867907da30bc043807280232eec5f680b91fe9002e5dd8005141a30cc613808903ae182c0fe83a913150016506890d001600140768c5d01722fb2007c0010b022fb406c83791856003c0ef80a8801f3e4c1e1400b85060002002c003175a00145dd800b05b20002006cdf50001002e0ed8c8915f100161428000800700041ba800112820e5c0058001000647dc2ee83a3036a003c2b1800501da175448640058002) (q (ReplayFast.packedGroup 2 0x541e24003800e00ac00d800317ee003c5d68a6f0112006c2b18e2312fa0ea463688fc8007006c007802b0036158c0018a8900422982001c01d0056000c003800500222f0c7118973009e06ec1d488ee802300ac00881df004a006c009801705aa3d2200bc09519f5004e0038003003a00ac00291fb01da) (ReplayFast.packedGroup 1 0x16003401580250006001c1088001003a03a400240078006184435c8008800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34139 : (runProg 6 (evenMask 217) (s34139,get4 s34139 0) p34139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h68 h69 h76 h84 h94 h104 h107 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s34139 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4350,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z885 u20 20),(R (R Z5396 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1700 65),(R (R (R Z5813 u63 63) u107 107) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2564,Z7121,Z2564,Z2564⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4727 u63 63) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5494,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1845 104),(R (R Z6738 u28 28) u68 68),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2851 u63 63),(R Z7381 u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z5035 u63 63) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1274 121),(R Z5623 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u104 Z2069 104),(R (R Z6829 u28 28) u68 68),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3325,Z7654,Z3325,Z3325⟩⟩,⟨⟨(R u94 Z686 94),(R (R Z5291 u63 63) u127 127),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5731 u63 63) u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u76 Z2284 76),(R Z6930 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3651,(R Z7813 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4474,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z938 u20 20),(R (R Z5416 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1744,Z5839,Z1744,Z1744⟩,⟨Z2632,(R Z7156 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z327 71),Z4946,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),Z5519,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1902,(R Z6757 u68 68),Z1902,Z1902⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z7454,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z531,Z5052,Z531,Z531⟩,⟨(R u94 Z1325 94),Z5661,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u57 Z2089 57),(R Z6852 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3390,Z7705,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5311 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z5754 u107 107),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6968,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3822,(R Z7851 u116 116),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4582,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1001 84),(R (R Z5453 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1764,Z5858,Z1764,Z1764⟩,⟨Z2668,(R (R Z7255 u28 28) u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4978 u63 63) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1172 71),(R Z5557 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z6783 u28 28) u68 68),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2962 121),(R Z7550 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z5218,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1376,Z5682,Z1376,Z1376⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z6872 u68 68) u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3469,(R Z7747 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z782,Z5350,Z782,Z782⟩,⟨Z1590,Z5777,Z1590,Z1590⟩,⟨(R (R Z2450 u107 107) u127 127),Z7006,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z4102⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4651,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1056,(R (R Z5472 u63 63) u127 127),Z1056,Z1056⟩,⟨(R Z1813 u107 107),(R Z6717 u68 68),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7313,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5011 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1221 84),Z5595,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6802 u68 68),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7610 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z647 u69 69),Z5256,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u76 Z1426 76),Z5702,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2213 u171 171),Z6894,(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨Z3545,(R Z7774 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z823 1),Z5370,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1637,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1637,Z1637⟩,⟨Z2507,(R Z7051 u116 116),Z2507,Z2507⟩,(R Z4278 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4367 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z894 84),Z5400,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1712,Z5817,Z1712,Z1712⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7135 u28 28) u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z306 7),Z4922,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,(R (R Z5498 u63 63) u127 127),Z1103,Z1103⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6744 u68 68),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2857,Z7404,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z482 76),Z5039,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1280 121),(R (R Z5637 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u104 Z2073 104),(R Z6833 u68 68),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3353,Z7660,Z3353,Z3353⟩⟩,⟨⟨Z705,Z5296,Z705,Z705⟩,⟨(R u94 Z1475 94),Z5735,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u76 Z2288 76),Z6938,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3666,Z7820,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4494,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,(R (R Z5430 u63 63) u127 127),Z943,Z943⟩,⟨Z1752,Z5844,Z1752,Z1752⟩,⟨Z2655,(R Z7172 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z331 71),Z4950,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),Z5529,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1909,(R (R Z6762 u68 68) u116 116),Z1909,Z1909⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7466 u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5056 u63 63) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1341,Z5667,Z1341,Z1341⟩,⟨(R u121 Z2117 121),(R Z6856 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3422,(R Z7728 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z745 71),(R Z5318 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5758 u107 107),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2401,Z6975,Z2401,Z2401⟩,Z3854⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4594 u107 107),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5458,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1770,(R (R Z5862 u63 63) u127 127),Z1770,Z1770⟩,⟨Z2674,Z7272,Z2674,Z2674⟩⟩,⟨⟨Z387,(R Z4993 u107 107),Z387,Z387⟩,⟨Z1182,Z5575,Z1182,Z1182⟩,⟨Z1957,(R Z6787 u68 68),Z1957,Z1957⟩,⟨(R u57 Z3020 57),(R Z7590 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z620,(R Z5226 u107 107),Z620,Z620⟩,⟨Z1385,Z5690,Z1385,Z1385⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z6881 u68 68) u116 116),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3489,(R (R Z7752 u28 28) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z791 76),(R Z5354 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1602 u127 127),Z5781,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2454,(R Z7014 u116 116),Z2454,Z2454⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4670 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1064,(R Z5477 u107 107),Z1064,Z1064⟩,⟨(R Z1817 u107 107),(R (R Z6721 u28 28) u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2761,Z7339,Z2761,Z2761⟩⟩,⟨⟨Z450,Z5016,Z450,Z450⟩,⟨Z1232,Z5602,Z1232,Z1232⟩,⟨(R u71 Z2019 71),(R Z6810 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3107,(R Z7616 u116 116),Z3107,Z3107⟩⟩,⟨⟨Z652,(R (R Z5267 u63 63) u127 127),Z652,Z652⟩,⟨(R u76 Z1430 76),(R (R Z5706 u63 63) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2245,(R Z6899 u116 116),Z2245,Z2245⟩,⟨Z3550,(R Z7780 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z847 65),Z5375,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u94 Z1644 94),(R Z5799 u107 107),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u57 Z2524 57),Z7064,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4414,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z903 84),Z5405,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1724,(R (R Z5827 u63 63) u127 127),Z1724,Z1724⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7142,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z314 7),Z4931,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,(R (R Z5502 u63 63) u127 127),Z1108,Z1108⟩,⟨Z1879,(R Z6748 u68 68),Z1879,Z1879⟩,⟨(R Z2872 u127 127),Z7427,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z493,Z5043,Z493,Z493⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5645,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u104 Z2077 104),(R (R Z6840 u28 28) u68 68),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3372,Z7672,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5302 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u94 Z1481 94),Z5740,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6944 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3756,(R Z7828 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4530,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z948 84),Z5443,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1756,Z5850,Z1756,Z1756⟩,⟨Z2659,Z7195,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z335 7),Z4956,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5540,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1920 u69 69),(R (R Z6769 u28 28) u68 68),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u57 Z2945 57),Z7494,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z585 76),Z5204,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5671 u63 63) u127 127),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R Z2131 u107 107),(R (R Z6861 u68 68) u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3428,(R Z7737 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z751 71),Z5324,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1555,(R (R Z5767 u63 63) u127 127),Z1555,Z1555⟩,⟨Z2412,Z6988,Z2412,Z2412⟩,Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4615 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R Z5463 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1787,(R (R Z5868 u63 63) u127 127),Z1787,Z1787⟩,⟨Z2683,(R Z7288 u116 116),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z415 65),Z4998,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1197,Z5582,Z1197,Z1197⟩,⟨(R u7 Z1990 7),(R Z6792 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),(R (R Z7595 u28 28) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z629,Z5243,Z629,Z629⟩,⟨Z1389,Z5694,Z1389,Z1389⟩,⟨(R (R Z2188 u110 110) u122 122),Z6886,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3503,(R Z7763 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z801 76),Z5360,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1606,(R (R Z5785 u63 63) u127 127),Z1606,Z1606⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z7020 u116 116),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z4234⟩⟩,⟨⟨⟨Z268,Z4686,Z268,Z268⟩,⟨(R Z1073 u69 69),Z5483,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1822,(R Z6727 u68 68),Z1822,Z1822⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7355 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z461 u12 12),(R Z5022 u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1244 57),Z5610,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u104 Z2057 104),(R (R Z6816 u68 68) u116 116),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7628 u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z663,Z5275,Z663,Z663⟩,⟨(R u76 Z1436 76),Z5714,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2253,Z6916,Z2253,Z2253⟩,⟨Z3611,Z7793,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z854 65),Z5380,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),(R Z5803 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z7075,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4463,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z910,(R (R Z5411 u63 63) u127 127),Z910,Z910⟩,⟨Z1738,Z5835,Z1738,Z1738⟩,⟨Z2613,(R Z7150 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z319 71),Z4935,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u94 Z1119 94),Z5506,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1895,(R Z6752 u68 68),Z1895,Z1895⟩,⟨(R Z2876 u127 127),(R Z7446 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z519,Z5047,Z519,Z519⟩,⟨Z1316,Z5650,Z1316,Z1316⟩,⟨(R u104 Z2081 104),(R (R Z6845 u28 28) u68 68),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3384,(R Z7693 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),Z5307,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5745,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2334,Z6962,Z2334,Z2334⟩,⟨Z3799,(R Z7832 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4562,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z961,Z5448,Z961,Z961⟩,⟨Z1760,Z5854,Z1760,Z1760⟩,⟨(R Z2663 u116 116),(R Z7250 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4963,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),Z5549,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1924,(R (R Z6777 u68 68) u116 116),Z1924,Z1924⟩,⟨(R u121 Z2955 121),Z7531,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z5212,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1372,(R Z5676 u107 107),Z1372,Z1372⟩,⟨Z2151,(R Z6866 u68 68),Z2151,Z2151⟩,⟨Z3445,(R Z7742 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z773,Z5340,Z773,Z773⟩,⟨(R Z1577 u63 63),Z5772,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2429,(R Z6998 u28 28),Z2429,Z2429⟩,Z4074⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4642,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,Z5468,Z1046,Z1046⟩,⟨Z1792,(R Z6713 u68 68),Z1792,Z1792⟩,⟨Z2719,Z7299,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z424 65),Z5002,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),Z5588,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1996 7),(R Z6797 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),(R Z7603 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z638,(R Z5249 u107 107),Z638,Z638⟩,⟨Z1393,Z5698,Z1393,Z1393⟩,⟨Z2206,Z6890,Z2206,Z2206⟩,⟨Z3519,(R (R Z7768 u28 28) u116 116),Z3519,Z3519⟩⟩,⟨⟨Z808,(R Z5364 u107 107),Z808,Z808⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5790 u107 107),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2487,(R Z7034 u116 116),Z2487,Z2487⟩,Z4255⟩⟩,⟨⟨⟨Z286,(R (R Z4706 u63 63) u127 127),Z286,Z286⟩,⟨Z1077,Z5490,Z1077,Z1077⟩,⟨Z1832,(R Z6731 u68 68),Z1832,Z1832⟩,⟨Z2826,Z7367,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z470 76),(R Z5026 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1265 121),(R (R Z5616 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 Z2062 104),(R Z6822 u68 68),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3319,(R Z7646 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5282 u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5719 u107 107),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2279,(R Z6922 u28 28),Z2279,Z2279⟩,⟨Z3644,Z7799,Z3644,Z3644⟩⟩,⟨⟨Z869,(R Z5387 u107 107),Z869,Z869⟩,⟨(R u65 Z1692 65),(R Z5808 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z7100,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4358,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),Z5397,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1701 65),(R Z5814 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,Z7124,Z2576,Z2576⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4729 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5495,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1846,(R Z6740 u68 68),Z1846,Z1846⟩,⟨Z2852,Z7382,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z479 76),Z5036,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1276 121),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u104 Z2070 104),(R Z6830 u68 68),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3326,Z7656,Z3326,Z3326⟩⟩,⟨⟨Z689,Z5292,Z689,Z689⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5732,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2285,Z6931,Z2285,Z2285⟩,⟨Z3661,(R Z7815 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4478 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),(R (R Z5417 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1746,Z5840,Z1746,Z1746⟩,⟨(R Z2634 u179 179),(R Z7161 u116 116),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u71 Z328 71),Z4947,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),Z5522,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1903,(R Z6758 u68 68),Z1903,Z1903⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7458,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5053 u63 63) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u94 Z1326 94),(R Z5663 u107 107),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u57 Z2095 57),(R Z6853 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3412,(R Z7710 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5312 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z5755 u107 107),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6969 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3823,(R Z7852 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4583,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1007 84),Z5454,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1765,(R (R Z5859 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2669,Z7262,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z368 71),Z4989,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6784 u68 68),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2963 121),(R Z7562 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z599,Z5219,Z599,Z599⟩,⟨Z1379,(R (R Z5686 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2164,(R Z6878 u68 68),Z2164,Z2164⟩,⟨Z3470,(R Z7748 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5351 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1591,(R (R Z5778 u63 63) u127 127),Z1591,Z1591⟩,⟨(R Z2451 u127 127),(R Z7007 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z4110⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4654,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1058,(R Z5474 u107 107),Z1058,Z1058⟩,⟨Z1814,(R Z6718 u68 68),Z1814,Z1814⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7325,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z436,(R Z5012 u107 107),Z436,Z436⟩,⟨(R u84 Z1225 84),Z5596,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z6804 u68 68) u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7612,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z5257 u63 63) u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1427,Z5703,Z1427,Z1427⟩,⟨Z2242,Z6895,Z2242,Z2242⟩,⟨Z3546,Z7775,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z840 65),Z5371,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1638,(R Z5796 u107 107),Z1638,Z1638⟩,⟨(R u57 Z2509 57),(R Z7058 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4374,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,Z5401,Z897,Z897⟩,⟨Z1713,(R (R Z5822 u63 63) u127 127),Z1713,Z1713⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7136 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z308 7),Z4925,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u94 Z1104 94),Z5499,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1871,(R Z6745 u68 68),Z1871,Z1871⟩,⟨Z2858,(R Z7409 u116 116),Z2858,Z2858⟩⟩,⟨⟨Z484,Z5040,Z484,Z484⟩,⟨Z1282,Z5639,Z1282,Z1282⟩,⟨(R u104 Z2074 104),(R Z6835 u68 68),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3355,(R Z7665 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5297 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u94 Z1476 94),Z5736,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2289 u107 107),Z6939,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3668,(R Z7821 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4502,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z944 84),Z5431,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1753,(R (R Z5846 u63 63) u127 127),Z1753,Z1753⟩,⟨Z2656,Z7179,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4951 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),Z5530,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1911,(R Z6763 u68 68),Z1911,Z1911⟩,⟨(R u57 Z2939 57),Z7470,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z579 76),Z5195,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1358,Z5668,Z1358,Z1358⟩,⟨(R u121 Z2119 121),(R Z6857 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3424,(R Z7733 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z746 71),Z5320,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u94 Z1547 94),(R Z5759 u107 107),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2402,Z6976,Z2402,Z2402⟩,Z3866⟩⟩,⟨⟨⟨Z88,(R Z4598 u107 107),Z88,Z88⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5459,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1773,Z5864,Z1773,Z1773⟩,⟨Z2677,Z7274,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z389 1),Z4995,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1184,(R (R Z5576 u63 63) u127 127),Z1184,Z1184⟩,⟨(R u104 Z1963 104),(R Z6789 u68 68),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3021 57),(R Z7591 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z621,Z5233,Z621,Z621⟩,⟨Z1386,Z5691,Z1386,Z1386⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z6883 u68 68) u116 116),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3498,(R Z7753 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z795 76),Z5356,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1603 u127 127),(R (R Z5782 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2461,Z7016,Z2461,Z2461⟩,Z4194⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4671 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1067,(R Z5478 u107 107),Z1067,Z1067⟩,⟨Z1818,(R Z6723 u68 68),Z1818,Z1818⟩,⟨Z2764,Z7340,Z2764,Z2764⟩⟩,⟨⟨Z457,Z5018,Z457,Z457⟩,⟨Z1235,Z5606,Z1235,Z1235⟩,⟨(R u71 Z2021 71),(R Z6811 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7617,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z653,(R Z5268 u107 107),Z653,Z653⟩,⟨(R u76 Z1432 76),(R (R Z5707 u63 63) u127 127),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2247,Z6900,Z2247,Z2247⟩,⟨Z3606,Z7781,Z3606,Z3606⟩⟩,⟨⟨(R u65 Z849 65),Z5376,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u94 Z1646 94),(R Z5800 u107 107),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u121 Z2535 121),(R Z7066 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4419 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z904 84),Z5406,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1726,(R (R Z5831 u63 63) u127 127),Z1726,Z1726⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7143 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z315 7),Z4932,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 Z1110 94),Z5503,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1888,(R Z6749 u68 68),Z1888,Z1888⟩,⟨(R Z2873 u127 127),(R Z7432 u116 116),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R Z514 u12 12),Z5044,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5646 u63 63) u127 127),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u104 Z2078 104),(R (R Z6841 u28 28) u68 68),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3373,Z7686,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),Z5304,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1487,Z5741,Z1487,Z1487⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6955,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3757,Z7829,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4534,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z950 84),Z5444,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1757,(R (R Z5851 u63 63) u127 127),Z1757,Z1757⟩,⟨(R Z2660 u116 116),(R Z7200 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4960,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),Z5544,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1921 u69 69),(R Z6772 u68 68),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u57 Z2946 57),Z7508,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z588 76),Z5205,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5673 u107 107),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2136,(R Z6862 u68 68),Z2136,Z2136⟩,⟨Z3430,(R (R Z7739 u28 28) u116 116),Z3430,Z3430⟩⟩,⟨⟨Z754,Z5325,Z754,Z754⟩,⟨Z1556,Z5769,Z1556,Z1556⟩,⟨Z2423,(R Z6994 u28 28),Z2423,Z2423⟩,Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1030,(R Z5464 u107 107),Z1030,Z1030⟩,⟨Z1788,Z5869,Z1788,Z1788⟩,⟨(R Z2689 u20 20),(R Z7290 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u65 Z418 65),Z4999,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1202,Z5584,Z1202,Z1202⟩,⟨(R u7 Z1992 7),(R Z6794 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),(R Z7596 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z632,Z5245,Z632,Z632⟩,⟨Z1390,Z5695,Z1390,Z1390⟩,⟨Z2194,Z6887,Z2194,Z2194⟩,⟨Z3505,(R (R Z7764 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z802 76),Z5361,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1614,Z5786,Z1614,Z1614⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),Z7021,(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩,Z4246⟩⟩,⟨⟨⟨Z269,(R (R Z4691 u63 63) u127 127),Z269,Z269⟩,⟨(R Z1074 u69 69),(R (R Z5487 u63 63) u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1826,(R Z6728 u68 68),Z1826,Z1826⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7356 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z462 u12 12),(R Z5023 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1245 57),Z5612,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u104 Z2058 104),(R Z6817 u68 68),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7630 u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5276 u63 63) u127 127),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5715,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2254,Z6919,Z2254,Z2254⟩,⟨Z3613,(R Z7794 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5381 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),(R Z5804 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2544 121),Z7078,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4466 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z915,Z5413,Z915,Z915⟩,⟨Z1740,(R (R Z5836 u63 63) u127 127),Z1740,Z1740⟩,⟨Z2619,Z7152,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4936 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1125 u118 118),(R (R Z5507 u63 63) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1897,(R Z6753 u68 68),Z1897,Z1897⟩,⟨(R Z2877 u127 127),(R Z7449 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u76 Z520 76),Z5048,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u94 Z1319 94),(R (R Z5651 u63 63) u127 127),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u104 Z2082 104),(R (R (R Z6846 u28 28) u68 68) u116 116),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z3385,(R (R Z7695 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),Z5308,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5748,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2336,Z6963,Z2336,Z2336⟩,⟨Z3800,(R Z7838 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4566,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,Z5449,Z969,Z969⟩,⟨Z1761,Z5855,Z1761,Z1761⟩,⟨(R Z2664 u116 116),(R Z7251 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4964,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R (R Z5550 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1931,(R Z6780 u68 68),Z1931,Z1931⟩,⟨(R u121 Z2956 121),Z7532,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z595 76),(R Z5213 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1373,(R Z5677 u107 107),Z1373,Z1373⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z6867 u68 68) u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3446,(R Z7744 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z774,Z5341,Z774,Z774⟩,⟨(R Z1579 u63 63),(R (R Z5773 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2431,(R (R Z6999 u28 28) u116 116),Z2431,Z2431⟩,Z4078⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4643,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1049,Z5469,Z1049,Z1049⟩,⟨Z1794,(R Z6714 u68 68),Z1794,Z1794⟩,⟨Z2735,Z7300,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z427 65),Z5008,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1213 84),(R Z5589 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1997 7),(R Z6798 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7604,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z641,Z5251,Z641,Z641⟩,⟨(R u84 Z1422 84),Z5699,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2207,(R Z6891 u28 28),Z2207,Z2207⟩,⟨Z3521,Z7769,Z3521,Z3521⟩⟩,⟨⟨Z811,Z5366,Z811,Z811⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5791 u107 107),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u104 Z2489 104),Z7035,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z4259⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4707 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1079,Z5491,Z1079,Z1079⟩,⟨Z1833,(R Z6732 u68 68),Z1833,Z1833⟩,⟨(R Z2847 u63 63),Z7369,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z473,(R Z5027 u107 107),Z473,Z473⟩,⟨(R u121 Z1268 121),(R Z5618 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u104 Z2064 104),(R Z6823 u68 68),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3321,(R Z7648 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z680,(R Z5283 u107 107),Z680,Z680⟩,⟨Z1447,(R Z5720 u107 107),Z1447,Z1447⟩,⟨(R u76 Z2281 76),Z6924,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3645,(R Z7801 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z873,(R Z5388 u107 107),Z873,Z873⟩,⟨(R u65 Z1694 65),(R Z5809 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),(R Z7105 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4334 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4362,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z891 84),Z5398,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1703 65),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7126 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4730 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5496,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1849 104),(R Z6741 u68 68),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2854,(R Z7393 u116 116),Z2854,Z2854⟩⟩,⟨⟨(R u76 Z480 76),Z5037,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1277 121),(R (R Z5631 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 Z2071 104),(R Z6831 u68 68),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3351,(R Z7658 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u94 Z692 94),Z5293,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5733,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u76 Z2286 76),Z6935,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3663,(R Z7817 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4486,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z941 u20 20),Z5428,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1749,Z5841,Z1749,Z1749⟩,⟨Z2651,(R Z7168 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z329 71),Z4948,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),Z5525,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1905,(R Z6760 u68 68),Z1905,Z1905⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z7459 u116 116),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z573 76),Z5054,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u94 Z1331 94),Z5665,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u57 Z2097 57),(R (R Z6854 u68 68) u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3413,Z7714,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z740 71),Z5315,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5756 u107 107),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6970,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4586 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z5455 u107 107),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1767,Z5860,Z1767,Z1767⟩,⟨Z2671,Z7265,Z2671,Z2671⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4990 u63 63) u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1175 71),Z5570,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z1951 104),(R Z6785 u68 68),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7571,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z609,Z5220,Z609,Z609⟩,⟨Z1381,Z5688,Z1381,Z1381⟩,⟨Z2171,(R (R Z6879 u68 68) u116 116),Z2171,Z2171⟩,⟨Z3471,(R Z7750 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z785 76),Z5352,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1600,Z5779,Z1600,Z1600⟩,⟨(R (R Z2452 u107 107) u127 127),Z7008,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4666,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1060,(R Z5475 u107 107),Z1060,Z1060⟩,⟨(R Z1815 u107 107),(R Z6719 u68 68),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2757,(R Z7330 u116 116),Z2757,Z2757⟩⟩,⟨⟨Z440,Z5014,Z440,Z440⟩,⟨(R u84 Z1226 84),(R (R Z5597 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2016 71),(R Z6807 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7614,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z650 u69 69),Z5265,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5704 u63 63) u127 127),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2243,Z6897,Z2243,Z2243⟩,⟨Z3547,Z7778,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5372 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1640,(R Z5797 u107 107),Z1640,Z1640⟩,⟨(R u57 Z2512 57),Z7060,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4386 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z899,(R (R Z5402 u63 63) u127 127),Z899,Z899⟩,⟨Z1718,Z5823,Z1718,Z1718⟩,⟨Z2596,Z7137,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z309 7),Z4926,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1105,Z5500,Z1105,Z1105⟩,⟨Z1873,(R (R Z6746 u68 68) u116 116),Z1873,Z1873⟩,⟨Z2863,Z7416,Z2863,Z2863⟩⟩,⟨⟨Z486,(R (R Z5041 u63 63) u127 127),Z486,Z486⟩,⟨Z1288,Z5641,Z1288,Z1288⟩,⟨(R u104 Z2075 104),(R (R Z6837 u68 68) u116 116),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3357,Z7669,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z710 7),Z5300,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u94 Z1478 94),(R (R Z5737 u63 63) u127 127),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2295,Z6942,Z2295,Z2295⟩,⟨Z3670,Z7822,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4510 u63 63) u127 127),Z35,Z35⟩,⟨(R u84 Z945 84),Z5433,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1754,Z5848,Z1754,Z1754⟩,⟨Z2657,Z7181,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4954,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5531 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1914,(R Z6764 u68 68),Z1914,Z1914⟩,⟨(R u57 Z2940 57),(R Z7472 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z582 76),Z5201,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1361,Z5669,Z1361,Z1361⟩,⟨(R u121 Z2126 121),(R Z6859 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3425,(R Z7734 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z748 71),Z5321,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1553,Z1553⟩,⟨Z2406,Z6978,Z2406,Z2406⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4602 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),Z5461,(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z1779,Z5866,Z1779,Z1779⟩,⟨Z2678,Z7275,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z392 1),Z4996,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1191,Z5578,Z1191,Z1191⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6790 u68 68),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z3022 57),(R Z7593 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z625,Z5240,Z625,Z625⟩,⟨Z1387,(R (R Z5692 u63 63) u127 127),Z1387,Z1387⟩,⟨(R Z2186 u122 122),Z6884,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3500,(R Z7755 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z796 76),Z5357,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1604 u127 127),Z5783,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z7018,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨Z247,Z4674,Z247,Z247⟩,⟨(R Z1070 u69 69),(R Z5479 u107 107),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1820,(R Z6724 u68 68),Z1820,Z1820⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7353 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z459,Z5019,Z459,Z459⟩,⟨(R u57 Z1239 57),(R (R Z5607 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2022 71),(R Z6812 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7621 u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z654,Z5272,Z654,Z654⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5708 u107 107),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2248,Z6910,Z2248,Z2248⟩,⟨Z3609,Z7791,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z851 65),Z5377,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1649,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1649,Z1649⟩,⟨(R u121 Z2538 121),(R Z7072 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R (R Z4310 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4434 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z905 84),(R (R Z5407 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1729,Z5833,Z1729,Z1729⟩,⟨(R (R Z2611 u118 118) u122 122),Z7144,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z316 7),Z4933,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,Z5504,Z1114,Z1114⟩,⟨Z1893,(R Z6750 u68 68),Z1893,Z1893⟩,⟨Z2874,Z7437,Z2874,Z2874⟩⟩,⟨⟨(R Z515 u12 12),Z5045,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5648,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u104 Z2079 104),(R (R Z6842 u28 28) u68 68),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3375,(R Z7687 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),Z5305,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1499 u125 125),(R (R Z5742 u63 63) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6957 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3793,(R Z7830 u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4554 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z952 84),(R Z5445 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1758,(R (R Z5852 u63 63) u127 127),Z1758,Z1758⟩,⟨(R Z2661 u116 116),Z7220,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4961,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),Z5546,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1922 u69 69),(R Z6773 u68 68),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2947 57),Z7518,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z591 76),Z5206,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1368,(R Z5674 u107 107),Z1368,Z1368⟩,⟨Z2140,(R Z6863 u68 68),Z2140,Z2140⟩,⟨Z3441,(R Z7740 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z758,(R (R Z5326 u63 63) u127 127),Z758,Z758⟩,⟨Z1558,Z5770,Z1558,Z1558⟩,⟨(R Z2425 u63 63),(R Z6995 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z4059⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,Z5466,Z1032,Z1032⟩,⟨Z1790,(R (R Z5871 u63 63) u127 127),Z1790,Z1790⟩,⟨(R Z2690 u20 20),Z7295,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u65 Z421 65),Z5000,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u20 20),(R (R Z5585 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1993 7),(R Z6795 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),Z7597,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z635,(R (R Z5246 u63 63) u127 127),Z635,Z635⟩,⟨Z1391,Z5696,Z1391,Z1391⟩,⟨Z2196,Z6888,Z2196,Z2196⟩,⟨Z3506,(R Z7765 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5362 u63 63) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5787 u63 63) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z7025 u116 116),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,Z4698,Z270,Z270⟩,⟨(R Z1075 u69 69),Z5488,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1827,(R (R Z6729 u68 68) u116 116),Z1827,Z1827⟩,⟨(R Z2771 u125 125),(R Z7358 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 Z467 76),(R Z5024 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1248 57),Z5614,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2059 104),(R Z6818 u68 68),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3317,Z7631,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5278 u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1438 84),(R (R Z5716 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2256,Z6920,Z2256,Z2256⟩,⟨Z3633,(R Z7796 u116 116),Z3633,Z3633⟩⟩,⟨⟨Z859,(R Z5383 u107 107),Z859,Z859⟩,⟨(R u1 Z1672 1),(R Z5805 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),(R Z7080 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4329⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4467 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R (R Z5414 u63 63) u127 127),Z917,Z917⟩,⟨Z1741,(R (R Z5837 u63 63) u127 127),Z1741,Z1741⟩,⟨Z2620,Z7154,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z321 71),Z4940,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R (R Z5508 u63 63) u127 127),Z1129,Z1129⟩,⟨Z1899,(R (R Z6754 u28 28) u68 68),Z1899,Z1899⟩,⟨Z2878,(R Z7450 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z522 76),Z5049,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u94 Z1320 94),(R (R Z5652 u63 63) u127 127),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2083,(R Z6848 u68 68),Z2083,Z2083⟩,⟨Z3386,Z7698,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5309 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5750,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2339,Z6964,Z2339,Z2339⟩,⟨Z3818,(R Z7842 u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4570,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z997 84),Z5451,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1762,(R (R Z5856 u63 63) u127 127),Z1762,Z1762⟩,⟨Z2665,(R Z7253 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4965 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),(R Z5553 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6781 u68 68),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2957 121),Z7538,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z5216,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1374,(R Z5678 u107 107),Z1374,Z1374⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6868 u68 68),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3447,(R Z7745 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z779 u12 12),(R Z5343 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1584,Z5774,Z1584,Z1584⟩,⟨(R (R Z2448 u107 107) u127 127),Z7001,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z4082⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4646 u63 63) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1053,Z5470,Z1053,Z1053⟩,⟨Z1797,(R Z6715 u68 68),Z1797,Z1797⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7303,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z428 65),Z5009,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1215 84),Z5591,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6799 u68 68),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3071,Z7605,Z3071,Z3071⟩⟩,⟨⟨Z644,Z5253,Z644,Z644⟩,⟨(R u76 Z1423 76),Z5700,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2210 u171 171),Z6892,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3522,Z7770,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z814 1),Z5367,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u94 Z1633 94),(R Z5793 u107 107),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R u104 Z2498 104),(R Z7036 u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z4266⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4719 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1082,Z5492,Z1082,Z1082⟩,⟨Z1834,(R Z6733 u68 68),Z1834,Z1834⟩,⟨Z2848,Z7370,Z2848,Z2848⟩⟩,⟨⟨Z476,(R (R (R Z5028 u63 63) u107 107) u127 127),Z476,Z476⟩,⟨(R u121 Z1270 121),(R Z5619 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2067 104),(R Z6825 u68 68),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3322,(R (R Z7650 u28 28) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u94 Z681 94),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1459,(R Z5722 u107 107),Z1459,Z1459⟩,⟨Z2282,Z6925,Z2282,Z2282⟩,⟨Z3647,Z7802,Z3647,Z3647⟩⟩,⟨⟨Z882,(R (R (R Z5389 u63 63) u107 107) u127 127),Z882,Z882⟩,⟨(R u65 Z1695 65),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2556,Z7114,Z2556,Z2556⟩,Z4343⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4365 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z892 84),Z5399,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1704 65),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7130 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4731 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5497,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1855 104),(R Z6742 u68 68),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2855,Z7402,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z481 76),Z5038,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1279 121),Z5636,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u104 Z2072 104),(R Z6832 u68 68),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3352,Z7659,Z3352,Z3352⟩⟩,⟨⟨(R Z700 u110 110),Z5294,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5734,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u76 Z2287 76),(R Z6936 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3665,Z7819,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4490,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),Z5429,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1750,(R (R Z5842 u63 63) u127 127),Z1750,Z1750⟩,⟨Z2652,(R Z7170 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z330 71),Z4949,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),Z5527,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1908,(R Z6761 u68 68),Z1908,Z1908⟩,⟨(R u104 Z2914 104),Z7461,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5055 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1338 u122 122),Z5666,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2115 121),(R Z6855 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3415,(R Z7716 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z742 71),Z5316,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5757 u107 107),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R Z2347 u125 125),(R Z6972 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4590 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5457,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1768,(R (R Z5861 u63 63) u127 127),Z1768,Z1768⟩,⟨Z2672,(R Z7270 u116 116),Z2672,Z2672⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4992,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1177,(R (R Z5571 u63 63) u127 127),Z1177,Z1177⟩,⟨(R u104 Z1954 104),(R Z6786 u68 68),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3018,Z7572,Z3018,Z3018⟩⟩,⟨⟨Z615,(R (R Z5221 u63 63) u127 127),Z615,Z615⟩,⟨Z1384,Z5689,Z1384,Z1384⟩,⟨Z2177,(R Z6880 u68 68),Z2177,Z2177⟩,⟨Z3472,(R Z7751 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z790 76),Z5353,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1601 u127 127),Z5780,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7009,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z4115⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4667,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1062,(R Z5476 u107 107),Z1062,Z1062⟩,⟨(R Z1816 u107 107),(R Z6720 u68 68),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2758,Z7336,Z2758,Z2758⟩⟩,⟨⟨Z446,Z5015,Z446,Z446⟩,⟨(R u84 Z1227 84),Z5598,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2018 71),(R (R Z6808 u28 28) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7615,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z651 u69 69),Z5266,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u84 Z1429 84),Z5705,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2244,Z6898,Z2244,Z2244⟩,⟨Z3548,Z7779,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z845 65),(R Z5373 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u94 Z1643 94),(R Z5798 u107 107),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u57 Z2518 57),Z7061,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4402,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z902 84),Z5403,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1723,Z5825,Z1723,Z1723⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7138,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z310 7),Z4927,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u94 Z1107 94),Z5501,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1876,(R Z6747 u68 68),Z1876,Z1876⟩,⟨Z2864,(R Z7421 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z491,Z5042,Z491,Z491⟩,⟨Z1296,(R (R Z5642 u63 63) u127 127),Z1296,Z1296⟩,⟨(R u104 Z2076 104),(R (R Z6839 u28 28) u68 68),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3359,(R Z7671 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z713 7),Z5301,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u94 Z1479 94),Z5738,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2310,Z6943,Z2310,Z2310⟩,⟨Z3754,Z7827,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4514,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z947 84),(R (R Z5442 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1755,(R (R Z5849 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2658,Z7185,Z2658,Z2658⟩⟩,⟨⟨Z334,Z4955,Z334,Z334⟩,⟨(R u7 Z1148 7),Z5532,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1919 u69 69),(R Z6768 u68 68),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2941 57),(R Z7484 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z584 76),Z5202,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5670,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u121 Z2128 121),(R Z6860 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3427,(R Z7735 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z749 71),Z5322,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1554,Z5766,Z1554,Z1554⟩,⟨Z2408,(R Z6980 u116 116),Z2408,Z2408⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),Z5462,(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨Z1782,(R (R Z5867 u63 63) u127 127),Z1782,Z1782⟩,⟨Z2680,(R Z7276 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z398 1),Z4997,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1196,(R (R Z5580 u63 63) u127 127),Z1196,Z1196⟩,⟨Z1977,(R (R Z6791 u68 68) u116 116),Z1977,Z1977⟩,⟨(R u57 Z3032 57),(R Z7594 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z626,Z5241,Z626,Z626⟩,⟨Z1388,Z5693,Z1388,Z1388⟩,⟨(R (R Z2187 u110 110) u122 122),Z6885,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3501,(R (R Z7757 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z797 76),Z5358,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1605 u127 127),Z5784,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7019,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4227⟩⟩,⟨⟨⟨Z267,Z4682,Z267,Z267⟩,⟨(R Z1072 u69 69),(R (R (R Z5480 u63 63) u107 107) u127 127),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1821,(R Z6725 u68 68),Z1821,Z1821⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7354 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z460,(R (R Z5020 u63 63) u127 127),Z460,Z460⟩,⟨(R u57 Z1242 57),(R Z5608 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2023 71),(R Z6814 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7622,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z657,Z5274,Z657,Z657⟩,⟨(R u84 Z1435 84),Z5712,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2250,(R Z6915 u116 116),Z2250,Z2250⟩,⟨Z3610,(R Z7792 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z853 65),Z5379,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1657 u128 128),(R Z5802 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2541 121),Z7074,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4450,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z906 84),Z5409,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1731,(R (R Z5834 u63 63) u127 127),Z1731,Z1731⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7145,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z4934,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 Z1116 94),(R (R Z5505 u63 63) u127 127),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1894,(R Z6751 u68 68),Z1894,Z1894⟩,⟨(R Z2875 u127 127),(R Z7442 u116 116),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5046 u63 63) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5649 u63 63) u127 127),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u104 Z2080 104),(R (R Z6844 u28 28) u68 68),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3382,(R Z7690 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5306 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5744,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2332,Z6959,Z2332,Z2332⟩,⟨Z3794,Z7831,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4558,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z958,Z5447,Z958,Z958⟩,⟨Z1759,Z5853,Z1759,Z1759⟩,⟨(R Z2662 u116 116),Z7232,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4962,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),Z5548,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1923 u69 69),(R Z6775 u68 68),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7527 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z5210,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1369,(R Z5675 u107 107),Z1369,Z1369⟩,⟨Z2145,(R Z6865 u68 68),Z2145,Z2145⟩,⟨Z3443,(R Z7741 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z772,Z5338,Z772,Z772⟩,⟨Z1574,Z5771,Z1574,Z1574⟩,⟨(R Z2427 u63 63),(R Z6997 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z4062⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4626,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,Z5467,Z1044,Z1044⟩,⟨Z1791,(R (R Z5872 u63 63) u127 127),Z1791,Z1791⟩,⟨(R Z2692 u20 20),(R Z7297 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5001 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u20 20),(R (R Z5586 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1995 7),(R (R Z6796 u28 28) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),Z7598,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z637,Z5248,Z637,Z637⟩,⟨Z1392,(R (R Z5697 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2198,Z6889,Z2198,Z2198⟩,⟨Z3517,(R (R Z7766 u28 28) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z804,Z5363,Z804,Z804⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5788 u63 63) u127 127),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u104 Z2485 104),(R Z7032 u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z4254⟩⟩,⟨⟨⟨Z272,Z4702,Z272,Z272⟩,⟨Z1076,Z5489,Z1076,Z1076⟩,⟨Z1828,(R Z6730 u68 68),Z1828,Z1828⟩,⟨Z2825,(R Z7359 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z469 76),(R Z5025 u107 107),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1250 57),Z5615,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u104 Z2061 104),(R (R Z6819 u28 28) u68 68),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3318,Z7639,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5279 u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1439 76),(R Z5718 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2259,Z6921,Z2259,Z2259⟩,⟨Z3642,Z7797,Z3642,Z3642⟩⟩,⟨⟨Z864,(R Z5384 u107 107),Z864,Z864⟩,⟨(R u65 Z1689 65),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z7088,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4470,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,Z5415,Z928,Z928⟩,⟨Z1743,Z5838,Z1743,Z1743⟩,⟨Z2623,Z7155,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z322 71),Z4941,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),Z5509,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1900,(R Z6756 u68 68),Z1900,Z1900⟩,⟨Z2885,(R (R Z7451 u28 28) u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5050 u63 63) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1322,Z5658,Z1322,Z1322⟩,⟨(R u57 Z2086 57),(R Z6849 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3388,Z7704,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z733 71),Z5310,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R (R Z5752 u63 63) u127 127),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6965,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3821,(R Z7849 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4578,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z998 84),Z5452,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1763,Z5857,Z1763,Z1763⟩,⟨Z2667,(R Z7254 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z363 71),Z4977,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R Z5556 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6782 u68 68),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2961 121),Z7548,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z5217,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1375,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1375,Z1375⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6870 u68 68),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3449,(R (R Z7746 u28 28) u116 116),Z3449,Z3449⟩⟩,⟨⟨(R Z780 u12 12),Z5348,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1585,Z5776,Z1585,Z1585⟩,⟨(R Z2449 u107 107),Z7002,(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4650,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1054,Z5471,Z1054,Z1054⟩,⟨Z1803,(R Z6716 u68 68),Z1803,Z1803⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7305 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z430 65),Z5010,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1219 84),Z5593,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6800 u68 68),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3079,Z7609,Z3079,Z3079⟩⟩,⟨⟨(R Z646 u69 69),Z5255,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u84 Z1425 84),(R (R Z5701 u63 63) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2212 u171 171),Z6893,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3525,Z7772,Z3525,Z3525⟩⟩,⟨⟨(R u1 Z817 1),Z5369,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u94 Z1634 94),(R Z5794 u107 107),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7046,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z4274⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4722,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1088,(R (R Z5493 u63 63) u127 127),Z1088,Z1088⟩,⟨Z1838,(R Z6735 u68 68),Z1838,Z1838⟩,⟨(R Z2850 u63 63),Z7377,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u76 Z477 76),Z5034,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1271 121),(R Z5622 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2068 104),(R (R Z6827 u68 68) u116 116),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3323,Z7652,Z3323,Z3323⟩⟩,⟨⟨(R u94 Z684 94),Z5289,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1461,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1461,Z1461⟩,⟨(R u76 Z2283 76),Z6928,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3649,(R Z7806 u116 116),Z3649,Z3649⟩⟩,⟨⟨Z884,Z5395,Z884,Z884⟩,⟨(R u65 Z1698 65),(R Z5812 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R Z7116 u116 116),Z2560,Z2560⟩,Z4346⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34139 ok34139)
