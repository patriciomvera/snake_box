import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s17051 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 936849887629803542) (lf 155653) (lf 155653)) (lf 1515685) (lf 5704925204) (lf 6863008534118911098904)) (node (node (lf 774698310208405636) (lf 8781541985277836836906) (lf 774698310208405636) (lf 774698310208405636)) (lf 11216124826914795126800) (lf 15772442787) (lf 11543642156)) (node (lf 117108257235091) (lf 69823350956087) (lf 69826907979838) (lf 13691125836)) (node (lf 10805829787) (lf 129206375243971) (lf 3318163) (lf 6125012663782550487052))) (node (node (node (lf 1597603) (lf 107762474844186) (lf 1597603) (lf 1597603)) (lf 129205167055019) (lf 51683154083914) (lf 918817894384107544)) (node (node (lf 1695879) (lf 12752191550) (lf 1695879) (lf 1695879)) (lf 12550824099) (lf 130857656139978) (lf 7822257256844736544822)) (node (lf 711652314142883974) (lf 35738356162593) (lf 3318163) (lf 139653010145376)) (node (lf 53330676293661) (lf 112713566560397) (lf 10201686040) (lf 96766418878476))) (node (node (node (lf 11074183301) (lf 107762877497376) (lf 11074183301) (lf 11074183301)) (lf 97318390292621) (lf 140202833862875) (lf 11543085084)) (node (node (lf 9731940489) (lf 130854635290686) (lf 9731940489) (lf 9731940489)) (lf 135802102669463) (lf 1144045712696787118) (lf 12482773050)) (node (lf 828750302635278484) (lf 1613893) (lf 3162391) (lf 82472499068936)) (node (lf 11476983971) (lf 14966989007) (lf 12483387450) (lf 6272586620770541846548))) (node (node (node (lf 684626317392527492) (lf 96768163708966) (lf 684626317392527492) (lf 684626317392527492)) (lf 7449600047) (lf 53332622835744) (lf 15033171996)) (node (lf 14161191059) (lf 34088820228122) (lf 1859763) (lf 15704342592)) (node (lf 18143888236565) (lf 113263053914246) (lf 3326247) (lf 8781505937789120135176)) (node (lf 1482917) (lf 123709085556881) (lf 1138790) (lf 107762072190996)))) (node (node (node (node (lf 548899) (lf 114359276273686) (lf 548899) (lf 548899)) (lf 1515657) (lf 117112149942421) (lf 100065759117336)) (node (node (lf 918828891447050372) (lf 891813893100847152) (lf 918828891447050372) (lf 918828891447050372)) (lf 97318457409680) (lf 61029808136231) (lf 12080119860)) (node (lf 117110136316053) (lf 69823216705591) (lf 140203773386943) (lf 14227914836)) (node (lf 10671579287) (lf 8043708269824413548682) (lf 3187075) (lf 7453178237092054122508))) (node (node (node (lf 2483101701) (lf 114359544709146) (lf 2483101701) (lf 2483101701)) (lf 8633913990596238000266) (lf 122610245066907) (lf 9371900836136794882072)) (node (node (lf 7600842271574581133446) (lf 13289062470) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 3557179412) (lf 1957999) (lf 981884780365283382)) (node (lf 1253401) (lf 4765294659) (lf 3260681) (lf 15704391786)) (node (lf 123705863954585) (lf 112713499443340) (lf 1105948) (lf 7305766414088694906892))) (node (node (node (lf 73735) (lf 130852622024736) (lf 73735) (lf 73735)) (lf 11879686309) (lf 140202699612367) (lf 954863182198259740)) (node (node (lf 10805715081) (lf 122058944790596) (lf 10805715081) (lf 10805715081)) (lf 9076653869361651925142) (lf 7584202800) (lf 119859250413626)) (node (lf 1269787) (lf 13758931139) (lf 3178785) (lf 87970057289736)) (node (lf 1351717) (lf 16040714443) (lf 1105992) (lf 6272613642368306118676))) (node (node (node (lf 614411) (lf 1071957877524906022) (lf 614411) (lf 614411)) (lf 11745452199) (lf 15101313184) (lf 17046683676)) (node (lf 14161240211) (lf 105015911276699) (lf 8523800679) (lf 14227767368)) (node (lf 17594132414484) (lf 40136939708425) (lf 3309867) (lf 114358336749576)) (node (lf 1368103) (lf 123159329734800) (lf 1106032) (lf 130851816718356)))) (node (node (node (node (lf 1335429) (lf 6272613645666841002010) (lf 1335429) (lf 1335429)) (lf 90067113590792198824411146) (lf 117112082825364) (lf 102264782405656)) (node (node (lf 1302673) (lf 8781505959779352690736) (lf 1302673) (lf 1302673)) (lf 3557187603) (lf 1925227) (lf 116560312827956)) (node (lf 954862087250813074) (lf 140200551866543) (lf 140203706269886) (lf 123159932829786)) (node (lf 14966579351) (lf 8634058124478159274122) (lf 83571943637016) (lf 7010483400919983849484))) (node (node (node (lf 2483200005) (lf 93469226123296) (lf 2483200005) (lf 2483200005)) (lf 26941055131661) (lf 122060489179290) (lf 1008889886260592664)) (node (node (lf 3288473613) (lf 13960151120) (lf 3288473613) (lf 3288473613)) (lf 12148170901) (lf 62129856897071) (lf 8043735279319965663286)) (node (lf 18143619751945) (lf 13624713411) (lf 3244301) (lf 6272523563778688778248)) (node (lf 123156108132504) (lf 6376005711) (lf 11543863340) (lf 114358605185036))) (node (node (node (lf 1122439) (lf 12349374500) (lf 1122439) (lf 1122439)) (lf 792728653582860428) (lf 1144037465621479582) (lf 524316)) (node (node (lf 14027202705) (lf 122059079008326) (lf 14027202705) (lf 14027202705)) (lf 101717107974297) (lf 974899) (lf 12483166266)) (node (lf 85232590957989897410068490) (lf 13758931077) (lf 3227941) (lf 91268592222216)) (node (lf 1315075282931302404) (lf 1712209) (lf 14227767307) (lf 87970862596116))) (node (node (node (lf 1663115) (lf 114360350015526) (lf 1663115) (lf 1663115)) (lf 16040583343) (lf 1859683) (lf 11543248940)) (node (lf 29139004497941) (lf 1532077) (lf 7986798647) (lf 15704342600)) (node (lf 2214846491) (lf 1663051) (lf 3244351) (lf 828743704692031500)) (node (lf 10847144912193109417990) (lf 745555) (lf 83569729044504) (lf 87970996813846)))) (node (node (node (node (lf 1204363) (lf 891813891624452122) (lf 1204363) (lf 1204363)) (lf 102815948431523) (lf 64877494943766) (lf 1143997876692058136)) (node (node (lf 1433739) (lf 122057602613296) (lf 1433739) (lf 1433739)) (lf 12148170899) (lf 60480320978986) (lf 12080431156)) (node (lf 3691192343) (lf 1144019321196298414) (lf 3195139) (lf 139652607492186)) (node (lf 53330676293663) (lf 42336164282380) (lf 954846692946640920) (lf 7453250294686092181516))) (node (node (node (lf 13221568645) (lf 891813892027105312) (lf 13221568645) (lf 13221568645)) (lf 26391299309580) (lf 8523620447) (lf 10201382936)) (node (node (lf 5435957257) (lf 108864402407486) (lf 5435957257) (lf 5435957257)) (lf 34638307581975) (lf 140203773485231) (lf 12214648886)) (node (lf 88520954912905) (lf 14161600707) (lf 3260687) (lf 6493920521460625080328)) (node (lf 2617548835) (lf 7449731143) (lf 12214255623) (lf 6493929535256949604372))) (node (node (node (lf 9739988966106397196292) (lf 108862657576996) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3154468903) (lf 53332689952801) (lf 14227767324)) (node (node (lf 1812127763) (lf 130855843250256) (lf 1812127763) (lf 1812127763)) (lf 1531963) (lf 2023651) (lf 14227767360)) (node (lf 981871590588432522) (lf 5302198343) (lf 3211559) (lf 891813890416492552)) (node (lf 11611185315) (lf 62128917192781) (lf 15033171975) (lf 96766955749396))) (node (node (node (lf 81000833945388945089052676) (lf 891813892698193962) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 35737416605713) (lf 1925347) (lf 119858310889516)) (node (lf 46732801187861) (lf 35738356244535) (lf 2089087) (lf 119860458373196)) (node (lf 2080595991) (lf 113813212455107) (lf 3162439) (lf 6051207673089068548108)) (node (lf 819750800901554310) (lf 14698569923) (lf 6715425574329711493144) (lf 91269531746326))))) (node (node (node (node (node (lf 286725) (lf 12349259798) (lf 286725) (lf 286725)) (lf 1351817) (lf 46734747664404) (lf 819738699360550936)) (node (node (lf 918813498284261508) (lf 114360618450986) (lf 918813498284261508) (lf 918813498284261508)) (lf 11216124835161333678096) (lf 1859781) (lf 139649520484396)) (node (lf 117110136283283) (lf 69823350956079) (lf 69826371108926) (lf 139651667968076)) (node (lf 10805829783) (lf 129207314784459) (lf 3285391) (lf 6272586616372495335436))) (node (node (node (lf 7158066364012550996100) (lf 7453376403172240179226) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 129205167022243) (lf 51683154083866) (lf 112160387203096)) (node (node (lf 1433759) (lf 1071961177267748926) (lf 1433759) (lf 1433759)) (lf 12550824083) (lf 130857656139946) (lf 102266795671606)) (node (lf 819738705199775878) (lf 4362584112) (lf 3178761) (lf 15704342630)) (node (lf 53330676293657) (lf 114912724033677) (lf 98965106622492) (lf 891813890684928012))) (node (node (node (lf 13221666949) (lf 108862389141536) (lf 13221666949) (lf 13221666949)) (lf 11611234469) (lf 123710025195679) (lf 981883680853491740)) (node (node (lf 10805715085) (lf 108864805060676) (lf 10805715085) (lf 10805715085)) (lf 135802505322647) (lf 139654017433774) (lf 12482838586)) (node (lf 828746454143238280) (lf 46734412161093) (lf 3277079) (lf 7453178234893030866952)) (node (lf 12013887651) (lf 16040730831) (lf 524295) (lf 828747003763834900))) (node (node (node (lf 106507) (lf 891813892429758502) (lf 106507) (lf 106507)) (lf 11879702699) (lf 6510215200) (lf 835612)) (node (lf 10403111059) (lf 32438948806682) (lf 1728691) (lf 917568)) (node (lf 18143888236557) (lf 13356253318) (lf 3162411) (lf 107761266884616)) (node (lf 1351813) (lf 123159329751244) (lf 15704342535) (lf 108861583835156)))) (node (node (node (node (lf 77978150488493595035746308) (lf 122055857782806) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 828759099600830600) (lf 14295908548) (lf 9371765728147973521432)) (node (node (lf 81605370723245044590002182) (lf 936849889374634032) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 3691421747) (lf 531485236082262086) (lf 12080185396)) (node (lf 117110136283269) (lf 96114251527134608856891422) (lf 140204243271902) (lf 128657088397396)) (node (lf 12819095707) (lf 8634004080183119200394) (lf 3219847) (lf 84671790792716))) (node (node (node (lf 4630585349) (lf 90170691190816) (lf 4630585349) (lf 4630585349)) (lf 8633913991695749628042) (lf 122610245001371) (lf 8265123213309972791320)) (node (node (lf 1187857) (lf 999907981276201030) (lf 1187857) (lf 1187857)) (lf 3557064724) (lf 62129856929895) (lf 1008906378532159542)) (node (lf 18143619768341) (lf 5033730115) (lf 3293449) (lf 139653681234026)) (node (lf 123705863905425) (lf 114362968211596) (lf 229387) (lf 104463000387596))) (node (node (node (lf 188423) (lf 93469494558756) (lf 188423) (lf 188423)) (lf 97318390243469) (lf 140202699612319) (lf 12214255644)) (node (node (lf 14026940553) (lf 130855037943876) (lf 14026940553) (lf 14026940553)) (lf 9076626847213796245654) (lf 62129789599792) (lf 123157785346106)) (node (lf 50029859676187) (lf 14295802051) (lf 3277089) (lf 6272631650169745866760)) (node (lf 29140078338083) (lf 14966972615) (lf 1138760) (lf 6493974571253223391252))) (node (node (node (lf 1155211) (lf 8781505954281794551846) (lf 1155211) (lf 1155211)) (lf 12819226795) (lf 123709957996704) (lf 98967589650476)) (node (lf 7748434236364146507923) (lf 105015911211163) (lf 1040503) (lf 14630469704)) (node (lf 17594132414476) (lf 44535120453641) (lf 3178801) (lf 122054918258696)) (node (lf 30239724199971) (lf 1728595) (lf 1138800) (lf 5903651740395191353366)))) (node (node (node (node (lf 1597573) (lf 828750302701420570) (lf 1597573) (lf 1597573)) (lf 90068884478223274941366282) (lf 14295793812) (lf 9371783742546483036184)) (node (node (lf 1433745) (lf 107763951239216) (lf 1433745) (lf 1433745)) (lf 3959873587) (lf 61030076801099) (lf 9371900851529957670964)) (node (lf 954862087049461892) (lf 140200551833775) (lf 1148553160883421374) (lf 14630568026)) (node (lf 14966841503) (lf 1679437) (lf 810731504870522904) (lf 87970325725196))) (node (node (node (lf 4630814725) (lf 7453277327278972731424) (lf 4630814725) (lf 4630814725)) (lf 24741897609229) (lf 120410617757850) (lf 1008889886931681304)) (node (node (lf 5435957261) (lf 14899675230) (lf 5435957261) (lf 5435957261)) (lf 12416622741) (lf 69826438324327) (lf 116560447045686)) (node (lf 84122774184073) (lf 14161584323) (lf 3293453) (lf 6493884492663606050824)) (node (lf 123156108132496) (lf 7449747535) (lf 954862086109429812) (lf 122055186694156))) (node (node (node (lf 1237127) (lf 1071957877390688292) (lf 1237127) (lf 1237127)) (lf 3288719403) (lf 1144037465621381278) (lf 589852)) (node (node (lf 7674638256168252833928) (lf 130855172161606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12416639129) (lf 811059) (lf 139650460008506)) (node (lf 120407194820755) (lf 14295801989) (lf 3309861) (lf 6494019600652427411464)) (node (lf 11611185315) (lf 62127843434569) (lf 14228217940) (lf 90169885884436))) (node (node (node (lf 1155085) (lf 122056931524646) (lf 1155085) (lf 1155085)) (lf 1450033) (lf 7181492323) (lf 11543314476)) (node (lf 46731190542357) (lf 1482925) (lf 974903) (lf 917576)) (node (lf 2214846487) (lf 50033081294923) (lf 3277119) (lf 7010429357724455305228)) (node (lf 11745419427) (lf 14698586323) (lf 10200776728) (lf 6272631657866327261206)))) (node (node (node (node (lf 1597579) (lf 12349292570) (lf 1597579) (lf 1597579)) (lf 129204227498147) (lf 531476438579724310) (lf 981868287690866712)) (node (node (lf 1695883) (lf 130853695766576) (lf 1695883) (lf 1695883)) (lf 12550856883) (lf 131407411962059) (lf 128654940913716)) (node (lf 3691241495) (lf 1144019321196298398) (lf 3227907) (lf 15033221216)) (node (lf 35736342732825) (lf 43985633050636) (lf 1008889888475185176) (lf 93467883945996))) (node (node (node (lf 10000375941) (lf 936849888300892192) (lf 10000375941) (lf 10000375941)) (lf 24741830492172) (lf 8523604059) (lf 128653061865496)) (node (node (lf 3288604689) (lf 114361960628286) (lf 3288604689) (lf 3288604689)) (lf 531458844581576742) (lf 139654017663182) (lf 128655075131446)) (node (lf 101715631349909) (lf 15235342531) (lf 3293455) (lf 81372987424776)) (node (lf 2885984291) (lf 7449862223) (lf 12214951990) (lf 828744804740546580))) (node (node (node (lf 9740205138888510980100) (lf 8781541981979301953572) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4228243499) (lf 6510329936) (lf 1144030862041055260)) (node (lf 10134659219) (lf 34638576050203) (lf 2023635) (lf 14630469696)) (node (lf 981886983952621706) (lf 56630151028807) (lf 3227943) (lf 12349145096)) (node (lf 12148056227) (lf 62128917192777) (lf 15033491552) (lf 12349243412))) (node (node (node (lf 81000834017446539126980612) (lf 1071957877793341482) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 62126769446957) (lf 1859779) (lf 123156845821996)) (node (lf 83417800140907063963435012) (lf 69823350956091) (lf 69826438225983) (lf 123158993305676)) (node (lf 4228112411) (lf 120410416455883) (lf 3293511) (lf 6272568601973985820684)) (node (lf 1450151) (lf 14698569875) (lf 8043591147639215128600) (lf 6494019608349008805910))))) (node (node (node (node (node (lf 548869) (lf 107762206408726) (lf 548869) (lf 548869)) (lf 1515697) (lf 46734747664404) (lf 819738699897421848)) (node (node (lf 7527046280383705464964) (lf 855785096081817648) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 11879702701) (lf 1613989) (lf 100067638165556)) (node (lf 99516071190661) (lf 69823350956063) (lf 140204310388959) (lf 119860995244116)) (node (lf 12819112095) (lf 129207314800843) (lf 3309935) (lf 828747003226963980))) (node (node (node (lf 872488965) (lf 108861986488346) (lf 872488965) (lf 872488965)) (lf 6862972516324592599178) (lf 50033282596890) (lf 8043735262827291246616)) (node (node (lf 1695903) (lf 13154844740) (lf 1695903) (lf 1695903)) (lf 1482805) (lf 130857655943338) (lf 100060390490166)) (node (lf 819742003801809030) (lf 4362584096) (lf 3211529) (lf 917606)) (node (lf 87046200935750735069642768) (lf 114362968260804) (lf 116557292929052) (lf 936849886958714892))) (node (node (node (lf 7231862348606289805445) (lf 114359947362336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 95119232770189) (lf 140202833862863) (lf 12080021532)) (node (node (lf 11879456909) (lf 8781541999571487998020) (lf 11879456909) (lf 11879456909)) (lf 7010591510958326464662) (lf 62129856716849) (lf 112162668904506)) (node (lf 828750302635278472) (lf 11953832472922519257092) (lf 3293463) (lf 84671522357256)) (node (lf 15235113123) (lf 13893198023) (lf 524299) (lf 7010456383720266088468))) (node (node (node (lf 221195) (lf 936849888703545382) (lf 221195) (lf 221195)) (lf 12819243183) (lf 123710025113761) (lf 15704342556)) (node (lf 14161207443) (lf 12819325099) (lf 135255098540210) (lf 17046683712)) (node (lf 15944730714125) (lf 13826056326) (lf 3195179) (lf 108860778528776)) (node (lf 11611185285) (lf 114912791199888) (lf 15704612970) (lf 114359142055956)))) (node (node (node (node (lf 1106053) (lf 130851950936086) (lf 1106053) (lf 1106053)) (lf 1400875) (lf 14295908500) (lf 837753097870065688)) (node (node (lf 1187979) (lf 12349472816) (lf 1187979) (lf 1187979)) (lf 3959857203) (lf 531485236082262054) (lf 112162266251316)) (node (lf 810731505810817156) (lf 96114251522628260181950494) (lf 140204243271870) (lf 14227996756)) (node (lf 14966579355) (lf 8634058124478226456714) (lf 83571943604235) (lf 6272613637970259607564))) (node (node (node (lf 1409392645) (lf 91270202834976) (lf 1409392645) (lf 1409392645)) (lf 1417261) (lf 122060489244874) (lf 119856968712216)) (node (node (lf 1140957193) (lf 1071965575314260038) (lf 1140957193) (lf 1140957193)) (lf 12416622771) (lf 69826572574827) (lf 12214403126)) (node (lf 13745439023113) (lf 5033746499) (lf 3178765) (lf 17046683760)) (node (lf 88521290481808) (lf 5436465227) (lf 1138716) (lf 8781505939988143390732))) (node (node (node (lf 319495) (lf 96768029491236) (lf 319495) (lf 319495)) (lf 11879686285) (lf 1144037465621479630) (lf 12482723868)) (node (node (lf 11879587985) (lf 111063962566726) (lf 11879587985) (lf 11879587985)) (lf 9076653869361651826838) (lf 7583957040) (lf 12483084346)) (node (lf 50029725442067) (lf 14295867589) (lf 3178789) (lf 6493992579054663139336)) (node (lf 29140078338053) (lf 16040714439) (lf 13691347020) (lf 828750302298767380))) (node (node (node (lf 1269899) (lf 107763280150566) (lf 1269899) (lf 1269899)) (lf 16040452267) (lf 123709957996704) (lf 100067101294636)) (node (lf 1220629) (lf 855786745484361882) (lf 8523800631) (lf 15033172040)) (node (lf 15944663597068) (lf 44535120437257) (lf 3211569) (lf 130851011411976)) (node (lf 10846928735012479320070) (lf 696403) (lf 819738698689249304) (lf 6493974572352735019030)))) (node (node (node (node (lf 1204359) (lf 7010483408616565243930) (lf 1204359) (lf 1204359)) (lf 96218878664867) (lf 6375923735) (lf 83567716073496)) (node (node (lf 1695889) (lf 108863462883376) (lf 1695889) (lf 1695889)) (lf 12282405043) (lf 61030076604459) (lf 119858847760436)) (node (lf 954862087250813060) (lf 140200551833759) (lf 3162371) (lf 128657491050586)) (node (lf 1318945) (lf 43985633099844) (lf 837753102634795032) (lf 90169349013516))) (node (node (node (lf 9463472261) (lf 96767761055776) (lf 9463472261) (lf 9463472261)) (lf 26941055082509) (lf 1826911) (lf 123155503644696)) (node (node (lf 2214731785) (lf 15973417070) (lf 2214731785) (lf 2214731785)) (lf 828761849185206420) (lf 110621361578709332299202606) (lf 119858981978166)) (node (lf 88520954929289) (lf 15235326147) (lf 3162383) (lf 7305541231908302716936)) (node (lf 123156108083344) (lf 5302214727) (lf 12080021515) (lf 130851279847436))) (node (node (node (lf 1368199) (lf 104464611000356) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 1144036915530023070) (lf 13690830876)) (node (node (lf 1543675923) (lf 122059347443786) (lf 1543675923) (lf 1543675923)) (lf 12416622745) (lf 679987) (lf 589888)) (node (lf 120409073868947) (lf 954875284410613892) (lf 3326245) (lf 93467615510536)) (node (lf 12148056227) (lf 53331750395977) (lf 14630469643) (lf 91269397528596))) (node (node (node (lf 42334217805837) (lf 130853024677926) (lf 42334217805837) (lf 42334217805837)) (lf 35737416622125) (lf 6913024067) (lf 112161729380396)) (node (lf 46732801155093) (lf 12483723436) (lf 17114783927) (lf 17046683720)) (node (lf 4228128799) (lf 50032947060803) (lf 3350935) (lf 81373255860236)) (node (lf 12282290339) (lf 14295916739) (lf 1143997876691763224) (lf 6493992586751244533782)))) (node (node (node (node (lf 1335443) (lf 104463939911706) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 1794139) (lf 10201137176)) (node (node (lf 1302663) (lf 891817192172601406) (lf 1302663) (lf 1302663)) (lf 12282388643) (lf 131407411962027) (lf 12080513076)) (node (lf 84022336846697872777953286) (lf 1144019321196232862) (lf 3260675) (lf 128657893703776)) (node (lf 53328528777241) (lf 114912724082885) (lf 83571944243224) (lf 828759097855049740))) (node (node (node (lf 11074117765) (lf 12349341728) (lf 11074117765) (lf 11074117765)) (lf 26391299260428) (lf 8523604047) (lf 10201464856)) (node (node (lf 5436088337) (lf 8781587032269226901566) (lf 5436088337) (lf 5436088337)) (lf 531458844581576726) (lf 139654017663150) (lf 12214730806)) (node (lf 6789122479188201341064) (lf 14161633475) (lf 3178773) (lf 6493929528659879837704)) (node (lf 2886000675) (lf 14027448523) (lf 1053944576715079738) (lf 82473304375316))) (node (node (node (lf 10268778629) (lf 114360215797796) (lf 10268778629) (lf 10268778629)) (lf 4228243495) (lf 6510329888) (lf 14630469660)) (node (lf 10403094675) (lf 34088820293674) (lf 2023603) (lf 15033172032)) (node (lf 981886983751221386) (lf 6912811079) (lf 3260711) (lf 1071957875511640072)) (node (lf 1417381) (lf 101553901350691461298487312) (lf 15033171979) (lf 104463537258516))) (node (node (node (lf 112711552868493) (lf 107763548586026) (lf 112711552868493) (lf 112711552868493)) (lf 62126769446929) (lf 1859747) (lf 11543560236)) (node (lf 83418980732527781374738436) (lf 35738356211759) (lf 69826908110942) (lf 13691043916)) (node (lf 6375596059) (lf 129206509478091) (lf 3342663) (lf 6493929530858903093260)) (node (lf 1515687) (lf 981901281160872082) (lf 98966247473176) (lf 96767089967126))))) (node (node (node (node (node (lf 286739) (lf 108861718052886) (lf 286739) (lf 286739)) (lf 1450121) (lf 5704810516) (lf 8043600154838469885976)) (node (node (lf 918828891648401546) (lf 882806693846089776) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879686289) (lf 15168209060) (lf 102266661453876)) (node (lf 117108257235077) (lf 34638576148511) (lf 140204310257855) (lf 123159530176596)) (node (lf 14966595743) (lf 129207314768067) (lf 3252619) (lf 7010456379322219577356))) (node (node (node (lf 1409359877) (lf 7674755346455666966554) (lf 1409359877) (lf 1409359877)) (lf 8633913991695816810634) (lf 122610245066955) (lf 116558433779736)) (node (node (lf 1695919) (lf 1071964475802632260) (lf 1695919) (lf 1695919)) (lf 3557179428) (lf 129207784521898) (lf 12214337590)) (node (lf 819742003734659206) (lf 4362469408) (lf 3227913) (lf 17046683750)) (node (lf 87046201075363972919787536) (lf 114362968260748) (lf 229383) (lf 12349177868))) (node (node (node (lf 1105927) (lf 122056528871456) (lf 1105927) (lf 1105927)) (lf 11611234445) (lf 140202833862815) (lf 1144013269854748700)) (node (node (lf 14026940557) (lf 114362363281476) (lf 14026940557) (lf 14026940557)) (lf 9076653869361651925158) (lf 7584202832) (lf 116560715481146)) (node (lf 828750302635262088) (lf 117111747289283) (lf 3277083) (lf 6493974564656153624584)) (node (lf 8338730055520019054755) (lf 14966972619) (lf 1138752) (lf 84672327663636))) (node (node (node (lf 352267) (lf 12349390886) (lf 352267) (lf 352267)) (lf 16040468655) (lf 15101313232) (lf 917532)) (node (lf 12013756563) (lf 12819325083) (lf 2023543) (lf 13690830920)) (node (lf 18143888187405) (lf 44535120453701) (lf 3244331) (lf 111059801817096)) (node (lf 12148056197) (lf 123159329751184) (lf 917511) (lf 122055723565076)))) (node (node (node (node (lf 1204357) (lf 6125039693076896153626) (lf 1204357) (lf 1204357)) (lf 58827831877675) (lf 117112082825364) (lf 837753098406936600)) (node (node (lf 1187975) (lf 104465416306736) (lf 1187975) (lf 1187975)) (lf 3557187619) (lf 495452590436827174) (lf 8043735278220454035508)) (node (lf 954846693886673028) (lf 140200551866551) (lf 140204243140798) (lf 139652204838996)) (node (lf 12819095703) (lf 8634058123378647646346) (lf 123154362793995) (lf 828750301761896460))) (node (node (node (lf 2483134469) (lf 6494019613846566944800) (lf 2483134469) (lf 2483134469)) (lf 26941055131685) (lf 122060489244826) (lf 9371927857734559154200)) (node (node (lf 2214731789) (lf 13557497930) (lf 2214731789) (lf 2214731789)) (lf 12148170917) (lf 69826572574823) (lf 112162400469046)) (node (lf 18143619768329) (lf 13356277955) (lf 3195149) (lf 6051162634893771505672)) (node (lf 1008894837821472912) (lf 5436465223) (lf 11543085063) (lf 108861046964236))) (node (node (node (lf 581639) (lf 891813892295540772) (lf 581639) (lf 581639)) (lf 11611185293) (lf 1008928926708908190) (lf 6845628444)) (node (node (lf 14027071633) (lf 114362497499206) (lf 14027071633) (lf 14027071633)) (lf 12416639157) (lf 974947) (lf 128655343566906)) (node (lf 50031738724379) (lf 117111747289221) (lf 3195173) (lf 90169080578056)) (node (lf 10773132750418740527108) (lf 16040845519) (lf 14227767303) (lf 7010483405318030360596))) (node (node (node (lf 1400971) (lf 108862791794726) (lf 1400971) (lf 1400971)) (lf 16040452263) (lf 15101198496) (lf 102266124582956)) (node (lf 29139004465171) (lf 1532085) (lf 974951) (lf 835656)) (node (lf 17594132365324) (lf 43985364631620) (lf 3244337) (lf 6272559594774731063308)) (node (lf 10847144907794593103878) (lf 6107603027) (lf 83567715778584) (lf 828750302432985110)))) (node (node (node (node (lf 1597575) (lf 87971265249306) (lf 1597575) (lf 1597575)) (lf 129204361732267) (lf 64877494943814) (lf 10201071640)) (node (node (lf 1302667) (lf 114361021104176) (lf 1302667) (lf 1302667)) (lf 12148170915) (lf 60480320979018) (lf 123157382692916)) (node (lf 1237015) (lf 860289795624386718) (lf 3187075) (lf 14630649946)) (node (lf 35736342749213) (lf 43985633099788) (lf 83571943997464) (lf 91268860657676))) (node (node (node (lf 10000343173) (lf 8781442900588476366880) (lf 10000343173) (lf 10000343173)) (lf 26391299309604) (lf 6510338139) (lf 9371954879332323426328)) (node (node (lf 3288473609) (lf 107764890763326) (lf 3288473609) (lf 3288473609)) (lf 1499191) (lf 140203773485263) (lf 123157516910646)) (node (lf 101715631349911) (lf 13624729795) (lf 3211535) (lf 76974940848136)) (node (lf 1335331) (lf 7449731147) (lf 12080734260) (lf 5682272796012252938260))) (node (node (node (lf 1630343) (lf 8781505953182282924068) (lf 1630343) (lf 1630343)) (lf 7449485359) (lf 1843297) (lf 981901273039798300)) (node (node (lf 1812111379) (lf 122059750096976) (lf 1812111379) (lf 1812111379)) (lf 101717040857240) (lf 64877763379250) (lf 13690830912)) (node (lf 837756402512576650) (lf 4899528771) (lf 3162407) (lf 96766150443016)) (node (lf 1351843) (lf 62127843418185) (lf 14630871130) (lf 93468420816916))) (node (node (node (lf 80999653353768227677749252) (lf 96768432144426) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 62126769446959) (lf 6913024035) (lf 116559775957036)) (node (lf 29139004465157) (lf 1564735) (lf 17047675062) (lf 116561923440716)) (node (lf 6375612447) (lf 58829979623499) (lf 3342661) (lf 5682272791614206427148)) (node (lf 12282355879) (lf 14295916691) (lf 94568200896536) (lf 90170020102166)))) (node (node (node (node (lf 1597587) (lf 8781505947684724785178) (lf 1597587) (lf 1597587)) (lf 129204361715875) (lf 52232909840411) (lf 8265060162915189489688)) (node (node (lf 1433735) (lf 936853188446388286) (lf 1433735) (lf 1433735)) (lf 12282388627) (lf 131407411765419) (lf 139650057355316)) (node (lf 100615582834835) (lf 1144019320927797406) (lf 3293443) (lf 15033303136)) (node (lf 35736342732817) (lf 114912724082829) (lf 10201653272) (lf 7674638245168773726220))) (node (node (node (lf 13221601413) (lf 104464342564896) (lf 13221601413) (lf 13221601413)) (lf 11879686315) (lf 123710025195727) (lf 139648178307096)) (node (node (lf 5436219409) (lf 122058542137406) (lf 5436219409) (lf 5436219409)) (lf 105015777091735) (lf 131407344681134) (lf 139650191573046)) (node (lf 720660063086346376) (lf 15235375299) (lf 3227925) (lf 828744803935240200)) (node (lf 11476967587) (lf 14027448519) (lf 12482723847) (lf 6125012668180596998164))) (node (node (node (lf 10268844169) (lf 122056797306916) (lf 10268844169) (lf 10268844169)) (lf 7449468967) (lf 53332622835744) (lf 123152148201500)) (node (lf 12013707411) (lf 34088820293658) (lf 1859795) (lf 835648)) (node (lf 8043618172539877081226) (lf 98531217785703672605851654) (lf 3309863) (lf 104462731952136)) (node (lf 12148056197) (lf 123709085573325) (lf 835595) (lf 8781505944386189901844))) (node (node (node (lf 112711552835717) (lf 108863060230186) (lf 112711552835717) (lf 112711552835717)) (lf 11215908654132681342992) (lf 15772442819) (lf 128654404042796)) (node (lf 99516071190675) (lf 35738356211743) (lf 69826908110910) (lf 128656551526476)) (node (lf 4228112407) (lf 120410282221763) (lf 3342673) (lf 82472767504396)) (node (lf 1368201) (lf 5704925252) (lf 9371756720948718764056) (lf 891813891356016662))))))
set_option maxRecDepth 524288 in
private def p17051 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x90a4d4c3ed0809269e1ed84cc934b00fc1d0833106a9268e14582a693431384243499f87e610324cec3f30821266e0f082b493330a5415a4997869a121a4cac4790941264e1c1842c93230d04205498f80ca01a44be498d88fa11ec011498b87e610b24c4c19508d1261e13d8238930b03e40b642e3851a0b8a4c1c06500c626060d0816a92ff0f2425f497d87de10921dbc069076e14d24bdc06b018602a24bcc03f010525861c6839106620eaa3cfc0cf12c1157605c80ad016e1e7a1afc35f0aba016a296c02d009602bc4bc811d0a8214b24bcc16700ed224e1b4889292ef099c1e184be92eb01b422284410152056600a8158885306240718156878b10a41e2497385a6049a4b8c0dd12df06040ab40e982ae056c074842c92db029c1f2496b831e04824adc48112b5150e27a850a86770cec19c84e482f70ae40bd854303d925a619a835492cf0efc1b0492587de10822a2c1b90a8a24940f6496580a6063c0544963815a009402c496188ca06ca2b3c1bb0426159c0e8495f81b6049a495c3cf1255251e1e583648a7f11e425340fb80ee03ec29f853092571424495493185260b7a496c32f06c114f62a0853c8a9314d42a4492b84e2130a494c31704e2142a493c32906bd247e2848271063d0cd619a833309c9162e02c892701b115b609d856c8acf15442b3458784aa02c401782350b0d0b3606d8120858b0b1426e82cc8b1308b41c980848b0f018c498455780c6155a2afc04d0abd01e605780788a2f013c28b458582e624b2108c067042104760b9811c800f05cc0034583875e24a22c0c063128d016e024805a80b3012402c41ed809a07b203dc06300f5084e033821282a301940a8435f809e0d7a03bc06300ed07c602681f08aff0f641ca451b8b0e146a2a8c5870aa114fe2c3853e8a6b162429a45158b1214522bac5750afd15de2ba85768aa716042c2454f8b02154a2a5c5830a9514662c585188a3f162c2a7400b8a3e002a28ec51d0015146e28d800a8a33146400545158a2a002a487c04d123d036606c804b125523b6037890e848701bc121438980e20e22044c06b011102160358084871701c41c5438f80e20e3a0fcc05503f108ae037822a844b01bc112422780de089a474c06f11d908a60378228824f014c093406180a20182041c06b010502060358080810f01ac043412180a604821e2c06d11d10566036815882af01b40ab415d80da05721b1c05706c50d9602b8364866f0cdc1e248e180aa23824aec4f109ad256e23f8022927f036c091c053024524be05b892e8adb030c0d6412580a604922b2c56d0ac905ee0bd804d057224fa47ec46511f9256606783e492af0f0c1d3495580c602c411a802f00ed047606a812b0239254e14684d691df01bc47748f3807223ca29cc4eb09fd07be02681ee811714e4045495187e223c24a7c0d1078202a22abc55700f515762ae8522929b0b4c163491f84b2247a4a5c06f04c602a21c6c07107190e46038839080030ae4000494989e6135a4a3c02500f5248e1d68049065a248a494c04912470dac1af45358a6a022a2afc92303dd1516024802900b1001e09780b504aa000602480010b02157c0f68007000624a2000c0490a56151400045738b0615ca29bc00b011614dc28c45698b0215a24a2c18f058d250e0298191024115f62ba857c8aaf155c04549418a4e14c249fc0d90239084616d8210927b0fc421b84229277099418e457b80ce0842299c5690b0214ca125c06b018a092c2bd453b8a76022a49cc28d055124de21c8500926b0a3416f452181821482499c28d054d158e2c485628ab7161c2ad45278b0e149a497c04d125d04e601b8138925f009c02c452f8b1614ba2bdc03d010105c62ac858b0ac901e60b88163011601e42abc5350b1214b2290c06b006a020228bc5570abe145c29085230af624bc02d42bf831e014c15f812480030164000811c926301dc13f852f0adb162c2b64907811614e4483811c925f00141af45418b121502496c04b005202d40978059123b022c48e85228a8f160c2a34925924a155a495c179023915e62c485568abb16242bc45378b1614da2a4c5490349056e036815a8a87150c2c1855c9253047402c89278a8224962c48522924301bc490490380e2240a491c55f0116148429d492184d6089a48fc1bd03d915ae13f808b0ad624762c48534923713a427f415f80da057a18dc3cb08cd0c6618d80a3063105a60a7816892330fb4200441789de0d7420b491789da140248ac3f10845244e0d08324857b046415e491189e6046420c490f84d608921f4c34d07490f8e1f1809507d10aee2768301057524361f683fe9217003c00f8354848706fc12182249213024404a844e86c3015c1b0413980a2032409c8060920f160c2a149058136028401143c580ae0f141b04903878e0e42480c0c9030604d40d648ff81c20ff247ec3c111f7061c22741b5811e02740d941b1836a02440d848f987820f9a47bc0a3036523d6066828888a3099c26141e780e20cc40f3444d88a2029422648f380a2032c03041e7873a0ef41c441db83ce076c01148f186ee1082477c26d044d23b60e0822491d70ddc21248e981d20562473c3f507ee008a472c27b0999238e14982f905b923860e0826903f1237e21b88dd87e2108211bc27b046d236e1eb83db0df5) (q (ReplayFast.packedGroup 6 0x27d40138057011e00342c2812d0b16280c49785250a3e080442c81b901fa074200bc017001a0e740f3899f06a9162e2c2812d004e015c501892f0a4a147c10088590f5e06e411a81d08b0b015c02988068ad7023c0068a008a5308d40dc82550a5214c42a8855b137a07b415282b705ad14a611a80768a1309ec1934459925e095448e43b784be096444040fd845a0202016c02d02ca03f21d8c09d002a0b9c0ab439f89be1042003c2b9000d01ee11a807a835f083c471417b895e0c0448d40018002014c028817b076e0e7c0d7850913e906be1ad852900ae280c21a8053119e225440383b104aa080442c8467035e210c22c858f0b0914a6029836b082a20221dbc001086a014c1db89ef0a5228343de45298002105400083b713de10d402b8a0d0fc50ede02b800100a60edc4544509882a1d020bdc17b040a1f6a1cfc05713fa09263f387e282f700040bd820506b505ee13984350142027c04e808f00ae0154029839f040a0f9c234819511ea06b411f82f10492093409489710a121ffc431884f10f21e8c40c802903720964056858b02f60adc41c450980a60ede20a8802873f081402b805300a21d6420a873e86b7015c50288a900570dac45840018b2e27fc1ad802b06d600041cf820511610e7e04f808f00a601441cf8205028a0a2400a800d05e604320d3c205114900061ad802b06d6165c4ff8001141222c2000c59713fe0d6c0158369013e027402a8053073e11a40d38841100a21b444980b5025e05cc003825500020adc45b89f3062e142417382e51196208443e83b9091201940de855e834f165c4ff81a7073f119450388b2834f15ac2cb805300a20054006834d0f9a051415981128057165c4ff802b00ae2824454402b86b6014c02b880713fe165c4558465108604bc05a88a913f2283c461802b00b2014c02b880708ca210c0b9812f016a015443780a1013e02740478047002e148c294854b034a069c102889504aa001c19082b711720c7c48f844112ea234c41283b702c623343d7839f0711283e1e8834106dd22ae02b88ab141b281c2344a0b9166081444c435b93fe165c1ad8a05141311bc503c13b002a0034159810c940b01443ad435b80a21d6c1ad856b811e02841f24557811e0034041435b93fe165c3f78465013e027402b805500a601440238015001a0e4c50282010eca1d043a887490e9e1d8c0b98033040a1d5c12a80bb05660d6c39b839f0aae1d9c086822d05e201a41da82d30ad60c5c190875e86b709540dc823506b5155e047800d01010d6e2ab807b06b614c42ad81ee940b165c1598015001a0d3408941af813a023c09d81ae9407015c02a886e8b2f015c2cb87e294030e8c04149ff93f2176a2cbc9fd0b2e27bc3f3c36b0fc9165e4fe836b0fce1f94029805108ca1ef43e8813f025e165a4fec0510e7501e6032807893f7081444b48d983de0adc46c49f98bd2116a4fbc383094127d602880570ec917a61ed85e893d706e44f54159813a05624f9c09f013a0c7a25ac05500a21d44023876d13e6097c25a435f8012000c1af49f380ae01443b684890ec9236604e805700a6202446782b9091222ec48f88d8922f1fdc3a7812f10551fbe028876a89d313a425784fc8f9b0054006810e8f771f3409781310f751f363e6812d0fdd168e04e808f035d167618089168b27168c2c945978b3a0d742cb49f187da105a4f7c0a1011e0f9a4f6c0f5123127ae12a855e8a2f145c0f749e98372279e12f81ee93cb00d4060806093c7004c00b801b0042103e473840e879b0f341b049e186620e224efc4f50a19054620f815093bb030c04045b386a6010424345a58792126c19f838a8b3325841d345938b22166407c85928b4716cc2d180f50b4916ce07980f10b65276e0a7842293b301d40b749d7830a15924d5c4790a7e26ac25049d587060ea24e9c075073527462558473092d273e01f80888ebb229c3ae83691159273621a845e939701c403583a6939303cc48c481589e211cc26b481185ee14323e4c3d7098d1f1612c85348f870f6422d47c180e201bc29f47718f9a1f0c0b187708f6f1324254850c8edf1dbc3e282db0f6d1e1e145853a8aa70a2c154453b81e20aa225ac4b50aa614ea29bc37306ea14da3c0c7770f020ae43c347b780d601b43db87c48f1b01c4036844108611dbe03787c10ede058c0b287c88edf1f04035806f0ede05843c6480f86ee125a3dfc07100da1efa15ec4f305791fae07c82a88f7f0fcc21947b78f7e0ae43db87eb02ce1dda3e7c43508451efe035806d101e1efc0b387808f8301ac037806d0f0620440b387c08f8b01ac03687738ee61f123c8c7dd02ca1eaa3b9c7730f9e05943c847c58f8a20524e3c3e7074d20fe40e883f02c61eaa4e2c2f90649270e00c8097024d27061f784008f8b1f140b387868ee705840b18772937f05943c941c588e2135a0e1c1c3038a139228ac04d037214524dec1b9039d26ee0c582eb02ad26e60c280a8913b03340c380a891130f341b241bf837e089241cc83911122274132c18504c926de25786f2936b09ec191426584ca0c5a4d9c94100ed1596037826b01510a0e0dd82330af509fe129827f0aca15ea0c4c4c50505038e0c480e3024d26c60c582eb04d60c5a08ac0dd02ad044608a800f022126be25684fe935b0fcc20549ab84da) (ReplayFast.packedGroup 6 0x23a61fc838a86f30e9c4b083791205236607682aa91ab0cbc1b1452589561492465c09508a90f7e1f083df015123260768552916f0d1c20848ab85162522449c3d908c5135626a82a891170cec1b0488787ae0e5243ec27b099521e61f88437122121ce1bb89d090db12ac4004865812a114a431c3c70715217e1a1890c909f00440108354908701ac038808d0136271a420c121058920ee23e81d7090d20e623984ab09310a8e1bb855085430a841518022905b11f40e3459b8b360ea2410c3310715116e21c845a83d710ec0f5481d895e131a40cc43b09f915461f885508a7312b429c44cf895a125c26784fe902f12a4264480b84f61fba402c3d900ea0e5a400c27b09911ffe1ec84cc8fdf068419347e7846a0aaa3e6c43712a11eee076899e8f6703b420647a586020c8a3d1c29b05d917fe07985fe8f3f136c28744ed89da0c0449b479d83920aaa3c8c0a303591e2e0a482ec8ed7154c357476780ea08ea3acc07507311cfe14582a783920a9a0aac3fb02aa10ba2fac3bd071517a627a850e86b30d64202445d887211722edc0731301172604a83908b470ef4233459f89d610ec280459b87220ef41d54597833a118a2cac0dd0219164e4b88468800300042e4459183160c722c7c19506491636276830109fd162e19f83908b0b03e449c456b879209b42b5458189ea0b1a2b5c22b00420e4226ac4d50801155e06783e68aa310ec210454b834205ba2a2c28b12b9150e07c80f50be915060d0845c8a6b06d40a2452586ba122a28bc0f91231145607c8400898303e42a944bd86a212ee0f28486896b199c07c870c88c312bc48d4459830202a220ac0f905550f160ee8486876b06841ed846287630704134822a871b03e40d087d086bf024c048822b003a055a1adc1a10dc50d6626a82a886af09b4260421187da20520c4c1a108c505f605f8188805b035c016407b805e01ea0a8c17d02a1031612d821080ab031402a431f818e020a172c1870f3d09760568580813f09ac04f4255831a0f12121c26911d107c61c6838b07e60cc420841a5891206920f7c3cf04da02a20f5c4eb09f906d6092895f028d069e1e4826d093e12fa0d2c35f0a2d0106020811282ff1e4440e40a1814226fc40b41798f761d6a0b9c4ef09d61c9a02cc02500b105660dc825d03d904ce01b80db0266043a08dc3f3085d02de0c6811480b302b44d98058813b0c742a18316811f11fc1c084a080af12ec05384bc80ab0904029c03f0101009e01c8060802f0a2c26b400d8912279a000c05300ae005c08d836b101227bc0298055002e015c000800d02361fe4028836b10120da440282050ffa15ac3bf80ad004e03b4047880b08ca04fc3f8820102ce14a43fb408f886a11a404e808f035a014c02a811b0ff208043fb81b9040a1ff412a8129125e02dc291411b80a601443a040fd8a6215440e840b78af20d740f740b587de0ffa04fc2e50485011e1fe84e4802f015c04f836b002e0004006841511ae27ec02a8871025a02dc49782550a4615e4100885d0a8a06e446c40178002027c096805700a203b40298017027e16341b48055008e0d6407e886d034e210444980b502e6116207ec05706b20d74000809f025a01440768053002e04fc2c6800d00aa011c2b580fd0f2620b40568205106a24bc12a85230af214d408d81f081fb01440768053027e04b407e8159133e05e42ca82ef0b2505e604e801505b2055a07ec05101da014c09f85910143059c0b0878a802f028402b809f000204b406a80ed08ca005c0508465013e015c1b484151191005e00b856b082a015c0008027001a015443987b311aa282c031832d125e148c28a820110bd028602b841500ae176c04f8001025a0dac076805300a2167c09f819508c1027e02b835903d6014400080ed00a603f409f858d0e9201543a8800d00ae05e415b82b90ebe027c028800101da014c09f87690bd211bc2cd409f82e6015402887510142023c02382050eae095405d808b0a9610543f783e7013e0274047805108ae06940b0831f12ea1d120bcc58d02e6014406a8047076a241c05d835681fb07ac00680570002014407e876906ce0ebc3b183b5036a0d6c1d8817f02f21d7a1d8c0d500a2011c483806300d21cdc3b383a10aad05e6028817907621d120dac05100ae03f43b481b5075e01543a8809f013a023c15b82b90ebe0c7c27c8467123e25d43a280650a4a05e425a87568a4b081400644b580a21db405f84c509690ed602a80510ea209541ab435b80a202fc1abc2050ead03f602b809d011e06cc02880fc83d70144000812902561d2404e808f035903f623284150ed500360008051001a03f4096875a81fb014c401400d80a21d6c07e80b7015a015c1b58369001a222c443856b0f39003607e80ad00ae0da4050808f001a0f943d383a31149003607e80ad00ae0dac047800d0f4a0934040411d8a9e074207ec001004e01641ad80fd023a014c401805100ae000407680530286168c23284151165047629185410a4a0004013805701da01540298051008e04f42c68357107a200c4338017023a05cc06a88af076a0cb40f5435780a200040768053027a163429185410a4a015c1b5802700aa011c41d880110ca04740b980d506ae0d640f5c51903d614d207ec05706d2229202bc0571152015c10288950002))) (q (q (ReplayFast.packedGroup 6 0x12244f485610afa160c258c2070eb510ae215890286db18641b688c286771364270833a857b09dc25884c885270be414982bc8b3f0bec2cf4a3585ee17a24aac3c30a9d14be01f89dc86db0db446744b3944e0f9423341cf839e1c942598728839f12b42578722809b1c9c39684ab0e5500260dc804d046a00bc0318559001214bc28f851912aa0a440e7423d80ea08f24eac4f5058e28d416547f3870602dc1fd810f008600ec4ea477b894e128413684c2845f1fcc117877a949f0b4c1678110949b066c0b449cd895213144e685128b0f24dc2c34a4b825e1cda524c383016d1fee0ab815d031a10b23f9c073045e1fcc11a87fa948f004400e810e8f23024c3c84a258186021a494c9290a1d09fe05d832105b609fa4b9c2d50212103427183f507ee25ca18fc03b063d26e606180838076020a19dc33b06c51c864f78720811f0084112822904da023a493c3d9098d0b4614a82d1020a0ad2347c19b064914a612882f10a520e9a32bc01f00260432321c6430cae03c4347464381e603d4321491f8d0219ec1ec867486db18641b68764918f034447c4837944a20f2419c4ab098d20be2548a16843b087425347f58706129a3c2c19b04f620cc41b8495105d18361d4860b818e02022ffc4e109b20b1a2a7c27113710c262ff860b06020c24306452b80ae130c1e484a6850308b414040b986d602e21d7c1b9005202e40e8854f0a550d9e1d78367124d1df623c84868ef3141427242c18a16136425040e5853e03941604771838608aa3b1c339082102e605c805a8b1302fc12f836b03490ef61ce83bc87bb02fc1d984c507ba162414046bf822a103230cc6190ec60dac463461986ce0da43b446138f0a1dc2305c5ff0c2618622ffc5ff0c1508c648f86be845f08c4119822f0ef908c63bc82310fe9191e36c865101f21a22314c5430c51180e06a804a8227010c0894601835211a22ffc6010c05150e2a185ff0c8d291607381569427032c509497383b60ad23ccc0f906b11e3e239880e8f070fc43e7474d828e25cc09f45bd841e01c4035806f00da01d43cc878306ee053c2de40a181421e3a399c34d14091cc60e482508e5f1cc43a6872f045e1cca3a6c23104661d32521c099012e0c5a3a9c06f00da0c3c3d1474b80e201bc25344538136114a398c7310e9608d43a9439f869a0e7c4cb4a41803e0fe4327c4330c9e10b225dc353097528fe23e81d9132d28f60ee899685230a4407782a8928318d41ec862284bb250412e4a3b874625e251cc13f0412050231bc66101f21c1a317c65901ea1912315c62b0c5e18da51bc2f9064528d618a81209467037c0114a31858e0b2c0c789bf024102de21980b7085920462548810945b00ec0444a0b869a102a147c3cf1415021614782a8806b00d404248138086102a3c2ca2d10261e12004c235001200142ac851f03a128be06e80e1085d28b60b38784834b0ee40d24a2b80ae12fc1e7850e945309b41154a2788ce033c234478f8eea1f1c0b187d08f0b1e3c0b087849027059440940fd805e08d407e807a944b1d6c09788028ffb1d5c09787fc929f11e44a74a2381be04324a7c9fb129d20860e182248f73062c17580e88e730f1c4f0465f812202941f243bd877a2082327c18d02ad17c60c8812482571ee4095873884ff06ec117827e8497197c2f881a30c9d09061258241038d28861988862943f0e0c2194a1d888210ba2d1c43f0b4610b219fc4df085e10cc19f886294370f1c1c44a1991ce102a355c3e706fa0ea200ac18102ae00544bd451d865600cc28e46a98d52237c355449f819211ba1abc49f06ad1ee6098812f0f71285e23c84a291430f6422f42b990ce0ae4450490786e212822b5c14f1279095e1cf848682fb095c0be4529893e15aa03dc0b100f502b605685288a6f01a429b404b8096241a3f3c7e7064d2856021890b021d284e01b806094230fc44ed4a0f80860d5229dc28d0a7528361bd842c87df0fbc07984009417099c44e4a09888211aa503c7db0eb604b4401452d90561f4c3ca852d0fed161e44688510f4e161c4334a0580d601c41d44a0380da01c42194967866e259c1d2473d89b61374075408581820212095c13102561cf2500c47d03ae07d414e81c68593138426c82c893ff11f40eb89fd83ea071a229c09708a5278e1f784048c030bec300495f83260c7243bc8e712bd057e1f983f702bd1afe35f86e4909b0de423342c185821392425c34b13c51fc603887f08f371e6c43b87a1046621323cdc84b045e08d43cd484b8f2a08c4425426384c6089a4fdc26304ce128a4fcc26304491fc619880228f7b0e3c23d8331090d1d063a087d10e7604bc3de474193f21d0409887f093f304ac096874893eb09ac115433d867a0e224b5c2cb12d60b1a4f9c4df090d27be21d84390e21232e04888ca87970f2c1b046bf8da60be435f489985f60c92423c847117e0c8444c48b3914222cc27d88b493cf218c21949c787e20fb4382495f92ea139248fc91f12bd26fe16580e509c926f614b8299004525d614e8974936706440a24975853e008a4afc6c106121a9a02cc75b00b21e9a4aec8e30d8d252636488e30d6924de450888d064220f2309c2f90c2518ae21c843b0c5518be21b862e925f13dc272491f86020bec35140df81be0384272491d87ae1332488c31d0589) (ReplayFast.packedGroup 6 0x1a428e494f8f82253a542c4ef0a492a0e1eb88e49503004c03f80430b350f1e532838b014a04541e342e989c60ba450e4a7f89ca0cd42048a0e863b026418e456f8ade143a53ec01f0715063e26f84e109b203ac0c8818f0a1d28264f78a0894f706ac054432f89b20cba0edc3f703b529e6532899e85d311041744a77919611aa174c2e90a1d0cbe26f8441065e21da53aca170a7e12dc1c44a7381be043a538c3f714d906fe13681be94df190c2164a6d83c6075c0114a6b91ce2972534c47b08fa296a318c9ef08d5092e125819b034218c2098c75b0fb604c441e4a67812a02940d949e989ea0c544f443c782360f1c532c3f3016d2196048886494c70fcc27248eb829e23aa530c3130151297e1fc83fb071625bc2184a5b8216296a1a3c34f081a102c1a38134869f0fd44738135069e104a52ec1350819204e409840c94b7040c01142d187e210ec4ed41df83be0b4252cc97509c9295e3f586e894ab04244cf4a5383422762528c14f08492916223860094831f9c0b74a2b945614322c9c3f3133e28742208592947b053c1f888ea92db024c4b64a3b850a0a1c0544a338cbe11aa514c46b0cbe24a2511c6c30daa0be435648f7812623da50cc511030a02724f7c095014a06b24f4c4470a1d20d621b845e8ffb1ff441a40cf819e142a207c0750f250006000840e83df00040f744598002116232dc0010cb5190e0008642819f0004067428f80020a3a09ac001026905f6000817c92e700044b9454f8002153a4c6c0011319253e000894e93af000450c47f180021fc24dec00113790f7e00083de92eb00044ba42a180020a824e0c00113ad252e000894a913b000444e4565800215924bdc00112f5076e00081da8153000405440238002008a473c00111cd26fe17886728b1f163c23548938342224a4d2c441132523a62208a1d11d210c2074c0e90861256e22084668b47110444284b309b6168a4aac4f5110924c61158a2904d61432491c4350841240e07c89c0918710d44ed48af81f210122d9c3530b661042452c089139e00f43be47b987061fd43dc84308937110426f84d9085a126c43b489f8002256a442c00108821e3406788778882142a417c20d105d14ce220846885d70d1c20540c585d6056a03bc02f046606ec03b8533018914962398524904312fc285481b883a0e22401c4e308211f76255869a8f1312a440042118516084215cc2b91005114622884a28ec7138c20647318942129c136882088b301b422c469380c601a43c4431d812e0bbc18e40b3816602f43c9465b89ca190e1fd83f90045189635e86e305f21b4222ac50d08a916a6237818708cd044e20488fe819f143c23480cf08cd01060208113090d09660528388842711e41e240d380be06ac06941bd837a096410945618902086c25144f38486248416341ef80de07ba174c18b05d2291207dc091014a0f9a028c051006e28ca06bc0d702ca03ea147c50d051e143a16ec0d107cd001645a8851116222a40028866809b073c0264053874e014c1d241c58e620b7432c83ed05e61914178864d051a24341a081c507890b7616e82f30c8a0bc432d864c85bb15841f882f30c8a0bc4326828d05ba11c43b142dd8c4a190c2b0841d0fba13cc325869305e61914178864d051a16a42d68651094e083410d82dd05f619a427a834b06a621da3eec73903ce119a279c56107e21074349864305e61914178864d051a194427984d711c611c410684a3094e0f244f045618cba0fcc20682f10c9a0bcc2b086448faf086c24089fc8fa313d4220850e8ee30fcc3e346938cca1a4c17982f10c9a191414687710f8f1584206477187d61d8e26b873189de198a349c4730cc5196e49c80ed0825190e178864d05e619140ee8561073d18a650584df132d105e1f88437082d1896331862905e61894322462f869a26b2314c7bb0cc219741f88437082e194a312c2f11272193230cc479147917ee1ed88328bbf037c08945db829e14622c3c18d02b5093e123824f090e2694253458380e61cc22bec5db04a115d61e483888adf061449443bf80d6094218dc3bf0635150e2a186290cb603c4349456181da24e22afc6430c4a03e42fd427f8fa21f1c3ee87d30fae09fc3ec455b944e06b423445238a4618bc07980f10d21148e31385f301f217f228cc2f9126113161a183d5080e118c0b3839a8963227c44284c511450f761c183a6867f121c3be833e877308ac128436790361e9c0b1858686bf0d7c128435b85e612ec51143578e3e0d6c33341f991c207e41378a16865f1694216432d82c2226214fc2fb12690a0626e84e30ee107a6073815c833327bc38c417d814a029c04d82a112ea0c5a09ac101020e008a067c0cf12a903561bf8a4081830f241ab40b989f205ca027c0c7147500fe14f89be806b0cbc3b1400d818625e2004c10d0222010c4d64005801200143d34009837200342bc8523005e02e43ad8009040e2232002c1b9001a15842be848906ce22942ad856f04be07240f4803f115e0e84002888d041602fc2628281006900fe0dc800d0ac215f42448367114a00fc09a855b0ade15d42ac825f0772013c19689230b061d6c44680c113ca02fc0be83dd01aa157c0cc883c826b12242ef40d5827204d43ed88030062035428c4005891227a42bc85230b06001405c84b08b07)) (q (ReplayFast.packedGroup 6 0x59c2d180470c56141439c84a0808f0cd4023416789c61374398833105d20e2439c80a5125100961f181b10e8218741ea887106ca21bc44b87e5108a1da40b380248c5712cc052855a8b23141450d84a085930e2439c8abc858f089425c8994858b0b240474243852a0b2c4a282c6843f2664081810b113e0a5417783f30c56296c0fa81c7043e0c7442082c5032210a408d408f913e023c0114133848623b44fc813305890c762c8895f085d0b2604b831d0e96048416448bd8206042c16ec023066a0b722ffc7bf133e299452d42c7852a0b1c4cc82ef127622ea131c8bf04c624ec2ff81c683ef13d418981f7058d22ee16581338266082a45ac8cb06a91ee627a889f09ca28c40fa88e68d6312bc400449b8936196e3e889e908822a54189897f01d1126e27a829513d2110454a878d093603a432d81a703aa27f22d1c7f30f72168c3f946a185d214cc44282b509b625c450e46498d621a8452886488f73110424d89a50f721e7a0d1c1a30336198244cc66f052617da0cec19d111e068c330488f8c2e067432842358c2e08d433848558de21b9c1bb86ea8fe700dc16a82ef0fe6200e31e86e30e5a1b4444c819b0ccd1ff623c81c715551fce17782310fe61b944da82f30d051fce01b82ef05aa1ff411882f3136a19f43f986408ffb08c423086de8fe705ec304866d033614220d7c70b0cee1b1c35981af0db11d8e0cd86408eab01d411c461f957e18f208cc1190c7908d65258917046a1ff229ac63b0c7a12b431f4521957217ca204c1230e810d9630f873686ab16a40d6846e863727ec14442dd8216275a133c8f5041500de0f0803683e70c6c1b241c1936614d201bc2ef06320b7401b88ba81830d4c45a403785e60bbc23c8037056a138c26e829705322b4201bc479006e0bcc17780c1132a14fc3bd8ac704ce090c1e183cf041604e423540c180860ac4204803705e60bbc1988355073a0df41c1852108f21d5406084a30382087c10588bf129623d453b40c1818214ac0f981c68eab11e40fc8acf1575102623c874b06a60d2c4de82b5081224ba16ec2ef06320e0416e460d8c1a0e92355c76305691a9608481391425148609c846e8613200c15a403783c222f44218037056a1384544403785de0c6401b82dd80ae2b2201bc855117a210c1c982ef06320bcc01b80ff020a227c3aa83090a4204cc02f81390d5623540478023040e08c416e86a4861322f417782f310aa00dc08280ff0eaa210c44f820b117e27ec09388f5028900de0d8893f148e1fcc1848837006e0184049847915750c2618c830890ab1a4c45e42dd836e215416e8521040e1eac07e888e85bb1d7c56582dd04151d564708755154e09bc55446ab8d560eaa45ec2ef063222f455682b505320a5c27084dd09c60bbc1798ad18efa07e45608abb00722b3e4fd820a959b07e4560805d04152ab61778319159a22f611883e300ae013445e8aad11b61b8c396858d0d792b3615884790efa13dc53f4acb814e025455482890382082a319c6a70c2e18cc3384a13942611ba107c70b041e1b1a564c231009a23021c0c1e10ef9023e0478380958f024c04a84c284cf099c1444ac58e1a12b43874ac391b62ab2560c77d0fe21cc255fc70d1392199a0cec19d03361b7255cc6350342185a08cc1190d7922ee02b88a38462013445148b9957219523afc8bb0ebe0dac45c4ab98d8a1be452686d68d4b0ae449b86a48c57007c55c4309861218aa45fc0a301220a22315c44d0c5622fa3bbc075029e1dda55ec4b70a2129961c38a6495770894554480f8e0a203c37b4ab9870e193a55bc4070e1e196438282d10d8d0e061c084a6956b198c31c870907de1c4a390c6670e1a1c5c1f7863c83331c8421b81989567069c0024ab18cce1b4438f856b0e2d1d56421889e8c3f187c3d840b387820f9203bc7450ebe1da439b87550e9e1d24059816300ed2abe4f0877a912f1d5c44b836b1129292e3bf8a4b0f252ab637986e707b21bb2319c119045d187e1b587ae87ab0f5431983d70c3d222619b88891329188633c866f0cf615ac32043d587aa0f6c3104aab8efa1fc429f402b915200ac3ad4aa98a56128a553c4a3094a01c444f4aa5808629ca438c74f10ba0dac42c47f98faa04b43fc486f8ea221bc1b588709547101c385410f803e004c0874aa1878211a254fc51109ed2a761f1836c953717c4287436f8c72188c1ae83d706860dba54cc6530dd2272430e43918cb2189c1c88706841f083c33b46bf87aa1c022cbc267097d0fa602686be87230f6c2cb40c7873e1ccc1a6884b0b3600f40008a3f01020254063839107d12a5e4f484f5152e110443b80e907920e2c474801f02ad2a5e18787d0952b13d443b48b787e622dc1988432865b0a7c196893895270f842374a918e660e7c4cb8101020e26324d0c1e113422a2a0f2c1e504ad076e399810903b52a3e1cf834d147e07960f28000951b01740224a8b85aa266a544c299052e121c1a4835100452a1e17484e494d31ccc51f8346869f1ccc1a68a0b10760d3a4f3c34d1339076e1a68693015a076c20848b787e6279c08d48b5869626f202cc13100b11afe02b88b48d27265c3998a69073d0ba626e82e8818b062c06241138666044a28ec13b0361097e0328692815b0fd445b4025804a02b20afc15f0d7d069612f81a480d3) (ReplayFast.packedGroup 6 0xab41c4821f13920a4a012c2f3044a00940078125012d063607681e103f61e6c48c8676824b03b408cc3fd03e1025e0f082b513321374156818d03e1009617981e1044a003c04b8295133213d44f4810309e61ef44ea81f5117a02340d68024812f08940078227127e0784352862b012e20dc08c409781da025c092422783c2003c3554225844e0ac412c822705320a5414b84e3044a0ba43278071070e008c1c08039008908961798227052e1374112838114ea0cc429f4259844e0a5c2ff82270562089c14b84e109ba138c00782f3044a0abc39884a3061212dc4f04227844e003c0f08381142a0ad2113c259001e0bcc3df828901da040c08587b90b2602241b68227043e0cec163428984b2003c15a84851339092e447835d049509661448259021e0afa12cc28905e603b423c8259070201840438a7f0b2218ac044833d044d0a26007899a831f0c940c78624813308bc3904025811a0264144802487fb2464382870b0dee21cc38442938d660a4c36343dd92321b621d2c8fb0add0e26311862d0c6a1f3431d436f844e185a1b6c8990cd90cf645c821f0677068c4ec431f8a6611044f78a5f11d210b453e896e858f1b1414986ae855b194436b86c10db628f437042578336087a092c4450f22227409242278bee188c2f98a530c69087e32582930c9907c639487010cce1c5c51e86d0831b0b040c782f706421eda0aec0230132290c515400f8566003a097c6e10dae1b743e686da825726e418f846e824b27bc51680ed12e204944748086824b1e44113879a8247247c231867a823318f42fb86170c46037e541861c81a323bc490850c801f0bcc00740458362102431a85f30c4618742628626804b026404d85ad0b42171c2d885e50bd612fc3c2400f85de003c16787f305aa0ab40688045133e08240fe820504020f8c54c8025090e0cec1b64025939e242c46a8123004901160228ab081a308240fe82050402034406f8441110a11a45128791025e286206fc20903fa037c08c862b058e111c0ca8a250f220c5c09540d181a211044ce898b069607c42fa8a0881a3095c241884b06a6034406f811907ee03aa08cc5f1024a060c51940df82b606040c68a3281a3273c091815d01a2071c0118a43023103460ae8123139e23bc11389210a221e4410f843501a2037c33840d1867a03442ae82c0867b09ec33a867f12a219e2007c2f3001d0b1e39087410c3a0dbc3134089811219c2117c22f058326d41d242bf941e0e02022c0450c2e1a9c36d88790db9011602285f70cda19e443c867a808b0114472425986960e0211ac6d10c7a1b8c14986bc844b089447680a3014e12e411a422f845e063a11ac4550a2508be0d1855c831f0c94284866f05f219b20b3c3810ffa283c4278331058d025e2d685a10b82171c52685d68113194436b888f13b1021e338866f0bee19045268678808b25040d18508801f07f416a82cf05de0acc007808d012e270c52185ad0b8216ec0d6876e801f08bc04482cf05de1fcc008800f0a1a23b450b400f845e022400782cf05de1fcc100820503fa0824159818f0026004415684b9079a089411a84df07e6129c21389290122021c0b38044846b13942d2864e845f0224100820905de004426c82cf05aa1fcc102800f031e08d425182250126021c117423589b61414097842f010e02440ab418f8026004411a818f0a16143450d88ed0949063e23c818e846b004c26c8591031e0b0425182590a21063e0098011097212dc1128389094d02261ee82b30112267c156818e81130f7417782cf0fe60224285850d03260c5c053826b0946129423f838881130b3c3f983dd05aa022415f8a9a831f25a41c04089859e1fcc25b84b905de0f740c5808905660ab410481fd040a080416a823502320c5c0c784e5067a129a0c7c18f113d046631981190255062e0ad818b031a143a1d2c5f70d1e190211ac2ef059e1fcc25c8225003a057425482b3041207f4102820105aa0e944958317030a28a45588235100218821d2c12b032a087c1d287410bed04be26d8505085e10b40a480e3025d0966476826b062e008412c43ef8bee190433c83ef0ced0f76044822f859e136426d82b305de08240fe820504020e04444840d02cd04be0d3863307fa04661ee872f045e046409789b50abb184417c860887fb0ff433785190cd90ff6117850902310f763b185f6874b200406f421f8cce18943b940df81be1b5a095c12b0ce219bc33686410bb619e2095c12b0e02142436b412b81be1424333871702321ddc36840df8ca21a9c36086db00ea168a068c12b0f961d1c09687ec8077166c01d860b01020e9404a858a816713d427283fd0cb6210c4fe8022811f0784167899909ea1a4c2418aa480ab18ac46580b306a9010e02184e501be023c0fa88bb038e0ff418d805501a20f72030c1e1059e26641c0804305de018408480ff109e04cc5554061852a07841678999070211e453f84f500861f0450a821f0696296c557809500c22b2a003c7930f421cdc3cb877f000e1eaa0d2c89b0eae225444b88610aba0692133c7b50f421cdc3d887af0b121e5a029c4b709721f0429f88e100a6024402f812704cd014e02980a9148a0f9a133c2670289168e0a7878087ab0d2c52d4335909221d43b6880d1136001c460416785aa1fcc4858123004a)))) (q (q (q (ReplayFast.packedGroup 6 0x7a210fc43713e1087653588e70696102a02ec05d00460d24107c203090d07e64a3833706c60ce421641f58dde19f43928a830df905ce291811103e9009602687270e5600940b98473091507d602680570fd107ce1a081c90ef9041627a8104807b00f44ee41f187c6233a0f4c70b0bf61c22082c29b061e04120f0c15d0c5229c450541df8e1203e433141db8cee03e432040358cae00d20eac14f126902b632b80ac835f0a740d741d3887e0dec07441c78db21c1c37483b50cb106f6561871f0d7e1bca0d7c1d30fad0096012872681a70f8403e828701a5068e1ef80a9147601f40694199848a0ea2037c06f077d063e2248a0c831b27a427a80450a16277c2228a6082e30fcc1978a8682cf032c1f2415d87ea0baa099c367107904c623c824e825f0ddc34d4127895e1f22092c7f114dd048e550846e82331f2444384a9120d043e4f9840a82170fb44a9410986d60eba082c1f71455040e1c189f7043a1dec1e780a501d103fe1c189f70fea086c01186430866264c073877881e7044409840d784ce03443a781b90ea1034612e8962818f214443388b1075e1d6a060c8510f4e03f444640b7837203f2059c37109522652057c6c506ee1b2204cc7c10089025e189850e811f02941c54087921e05c40de40618c5a0ddc311405387860f042884045897212dc0544043841a00e61b8853e806f279c063403187be0e9a007c2ef001d00961ae86f4801f00943f9800f059e0fa2007c025006200dc00787f3052a0b3c17981e1070211e43e083410692010c26d8a4901da2ada01bc00f0fe60b3c17981090206042c16281d50d2500c601287f3059e021a012c2f3004a00dc0ef8031001e011406a849b0072042407f81df09ea0a5400781e110862634243804309e602ca022c03709ea009401c80ff0212077c14a81e1008a11e44c685e50b6217842e3886d0bd501160238486807300dc14a8a8b004900de0128031001e07840ed803701da041407f8039008a1a84421898d012e121a022c4790706014c4fb4039804a003c0ed81e1006e041407f8039090e28144c6403981da0d0401c89a9035d00e61a08039024603b41ee88010952265450b8371041a25241f8840512ba192201cc90d0e1900de00781e11516268427184dd09c20a5c14c834906a22b040ae402583c20094018899901da0a540fb84f5001e1a4c01b8a2b062a0b3416580391086011430f81b100c207fc41b406180c21872022c72112320e443744039804a00c414a84f5001e00dc4cc8693021e196c47f84e5011e00ea01bc1e10d260e0423c87c106920d4453980450569009600781e10d2600c401b802501aa0d8c01c4061801e03540f08693008a0ad407689190721011627089bd06a2121a01cc1b1153220f412588a8806f003c0f0869300621a840f98721115200dc022403185e60804018402581321944360888f0db600940b44037831e0b0412b855c8063003c16a8693059e00c411a8037045e0f7201bc2cf001e1a4c16a8031046a08bc0124031801e0b5434982b3006e07cc01c87e30062011636f835d0da900e60188024806f2214220853309b6156c0c0842e806308140fe872107de09ec55a8861112a122440040258ca2185c07986d8801f0bbc0128031001e00dc01c806103be0a540f08a8b01fe02bc022896880c3295401840558e120d74374403980720094018800f006e0bcc14a81e100c20ad45168a47142a08a4243833f09b203740c6896a807300e408581030062003c012803705e6078403083c7069602ba018c1e1001e009401b805500620bcc01c8a2d01da02dc1a0848710761364099818d048502de026891903462a8a02ac1e100a9022645a846680ab003c0128039006200dc085810902060bcc09280ed052a263424383d500aa07d40e38199089a06c404482631242211a01cc00f004a021c01b4031801e009401b82f300c100961798039004a00c408480ff020a03b40f08119012e02be19f848700da263204bc341080e1c2c384820f10721c32022c4db09b2121c05b884f0fe100e61798061004a00c407f8109020a078423c8381057e213c19981f9158213740b34031804a00c414a8a8a8063009401c803103c22a2c27184dd09c20a64243864f06620e2c51083c90a1500c604b800f05e600e40128129054a078454582ad03e21374270829903d203442438341139e030409388db07c6011442e87e5108a1ec44418829006202bc11980d6824f034452281270286081c09741a38e1211cc407412f8f36048e486867681831bbc339886d0de1025e01c82f3004a04944b9403985e6018401c404594ce0e9201cc039001e0bcc01281e108f20e04545884f1216138c26e8acd063622fc10380cd0e9900e601283810f8203045454025804a089401c8a97052a13d402280ed05e628b41b781b1001e13cc0f08089034620c43c9882b0466048a022c039001e021a01cc039012e0bcc0d880ed145a0dbc044836d043e0b1c0d1840e8073009404b899f001e078415a84e309c20a5c14c84870c9e011401c87f0812f0094112831e804b025c0768225004a0ff43904025844a00941798125012e13d400782950206042c4ea81f505b904962f285ad0b8216c42e685bd0bad025e0078025010f07844cc4025812e009411280ed07120bcc097833d010d025e0128225044e) (ReplayFast.packedGroup 6 0x265c46a82f100de003c0208047020607140508429018a28e401382d70469011e178800f045600040e2801d014210a44dd8a3905ae0262020c1dd0032094407d83a7034e0244051802d05e206140c3845914320714118817e807f077400c825111c2265c243802d05e201bc1a484bd072608b401f81030436085c227815b004602a418b8041038a02840bf85570a5214441184041801e036c088812900be082c28e800701a21d5c07e874e807f23541788341038a071c0008251001e00fc00e89f50456024c47b83e7014202642148a3905ad00fe12888e100de008c0ab8215014202a418b84bf0362155c02f817f034a099c51180fd10e100b60ee848700320bc40378349132e12f4007822d014e0254052803f04a20164115801d036e055c0208109005a071402381b30141011e17880a5014e0c5c128822b003a01bc1ef81d306f214a454f804682130adc0528095001e0e4c08481b301820b4c090c1210a4614b43ba811f81fa1f62084c0a5014e0f7c0e9884c80b30df44ab8994807f029404a81dd090e006446a806f0692265c25e800f0262091c1d1803f041201641698a4f12ea27fc0d6802301ca1d0404e40c78fa61f943f1873b02121f5204ec61d0a46026e124873a80b30e8c12380a5012a029c17882d7062e01640d9805d027e038c13f807783d2014a02ec341038d016605280a7062e11bc23381950ada0f3c2228231009a01643ef403f83ba121c1d18019048e265c09880a5012a029c178806f069212f403b802703fe00fc18b8001013206cc233844500b9026623789370dc21b7437185fb0da9017629588a2807f0294053897513fe017401f811f09ea244203bc1dd090e2354007802b00d70bc40e2868b0dd216143614059864a191a029c4b50d3900b61508280803307741268285005a016404d80a5018e006403b8205040e265c0078393045a0e9c463805304b21e9c3ad812901a1016613980591476272c1e884cd0bd501660ee848706920d8414381fb040a081c03583e7045a0162035c02d00ee265410281dd040e265c007824d074e01ac1728191088e05140b9406b803201dc10281dd132e003c288860104b1006603b828703f608140ee8487069202641b08019030a064c23483e70009006604c802d00ee081414281dd132e003c51d806d003201ac02082f1074e027417286130b5902660fd820503ba121c1a484bd014a05f404c8183059613d4178893a8307029414282f1062d0266052809b00ee00b414381fb040a081c1428099018e06cc0da4099897a0774243834902fa029404d8287050a265c00782c3007e010448289ff04820864018809d0366051c4a14077850a01dc11f852a80ef07742438349079a0a1c0fd8205040e08b403b809912ee0162063c24d006101de0168285014a12fc11f853e80b300ac063402d850e07ec10281dd090e081c1428349132e12f4007822d06e201c41ce83a1066e0bc411f81f502062aa41be84a3008a0a4c03b802d09ba1ff413284290306036c309805884cb16a401582b90d5108d608882b9140e00ac3024077840e09944b28837028a00ac11a402d8316081c147850f032220dc0a2807705722a942f68235005a17e4481860685270c544ba858083eb07d41e4859683eb07742438337073a00120efc7df103e05943d641718dc21aec17c86ce800305c436682f1001e1a6433e86df0cc600040ef8a410cfa198c000800f0d32077c36f81710d9a066c31c81f50aa61ae416981050e4a013440041f58cc60004384800f0d32077c0f9c35903e61052000c1f50dfa003c34c85e1069a20ec14981c903c62364000429383ea1bf400786990cfa1b7c3318a91073e18e4076819b148107d636f839303e905c636f81710d720be433182b30cc61b7c0b886b905261c9c28c8149029e1c4c50e84db110905c633182ad0e460a4c39384f5001e1a6414682b10dfa0aa407681df057e1c6c0b8840d0e260b061f588ea857f0a4c39386630dbe0ad648982f70bd210d42a042b18cc60ab40078699051a1fac154870901da00da156c663055a0bdc1498727001e1a6436f85e112261c6c0c6853b0c7206ac29981d50e250ab6156800f0d320a3433182e30292053c38987eb05521c24076816507e626742198a1f06820dc41cc86fc855b1b7c156866305620ace489871a85630a4c39384f50fa2143c14c8712855b083416d86df05261c9c27a82b1001e1a6433182ad0e3624cc3f781c904e615f2156c2930e4e0ab428787830e250ac614987270cfa1b7c39289b505ee0be435c82af8f12277a156c2930e4e1b7c17b82f90fa21ae2149c2930cc60cb436f4299886a284214bc20d0072109214ac49909a60aa2149c00f0d310a2627584ad1031098e32580f90d65097620e844c84b3044445985430fb5095e37e870109d21c0a0edc1db0cd5093e4db86ee81b30c3c286402d81b220a41b28809005a1f9206cc36b06ca209440387e3005b00b429e80d884971bd436a82fb0d85089625684cf0a06107c14f410384260d2423c8225020509160498091062d019e03387c48487242447c42358c3617bc11a814f0c1d08d630286150a32183a119c435019d08be205834b026908a623e81d9090d089e26f84bb11cd071e0768407038e1c32112c479097a03fa0f4c341044a07a44868706844b243437441e9921a)) (q (ReplayFast.packedGroup 6 0x2bc01288cc8183053c0b480c100b603c4097868c81831d0c413836b104502c630e868b0a761b0a041c0b1036101fe03f80c3010625e4209407f8f2227bc4bd8187036201fc060804f08cd03061798006802b116400a80cd06bd00fe534803e817f06ac549403f82ba00dc1a68107135a00fa05bc00f0d3902c60648354814f24d40b08938814b003c16b4007800e104a033c3010f4a0c9413e8066814313d406c409d8e662a3a04dc73303c10266164838e812f08a40f240958daa09ec339409181021bd412786f305e219cc40086d481031bd4361865300f70a3452b893901da267c16886ea80cf0a2c2c6859d13460aec1dd817713d500f611b882f1001009e06a80fe803f14cc4aa8441003e10c4216818109b6143c1738928803f110401388770a22136c50e89b1142e007c1738a18803f003c053831112de007c033838a804f0f24013803d0882289a01ec78d088211642a7879f1439009e1e480270972136c50e803d05e225bc00f8003071500f61e48027088212e426c84dd04de069c01e895908cd00f6007878d08820dfc17a8155007a01ec1de8a6d090d00f601e852f090d01ee3c6844107560d4409281d7105901de3ee869c80df154c35b406b892218b402d88de80cf000c17a4061832a0f44237405f8b06260202ec35d0de1016e030863a80b3003c3454057841a1e2a028c2630d09012623d8486808f13ac21c83ed08ba246422d84fd0a0205d405e83b304c2180c20c4041839208f201fc59b01021724306402d812e24a2013c44110ee09c4287400782220434070840a800b0de431885988007000c0ee8007152211c40078005095201ac000802509de122a002c00308f2136400281dd000e2a44000800f0a1610d4035802713e21c2c255870c804f000c23d84d9000a142c1e582f108f211f449881dd000e2a440078001090611c4116806b004a231442d8881006606ec0e8854d0af2122c24784f1076e07b2012c35d0001001617881dd000e000c241847b08f213642708393045a013402b8967004a02e427f82f70462253415b82d30762001200cc2fb0449001e001848308f607744b38629001e0444291806b0fb61f843f1820906d21cea002c8a710f6214c45681bb00660ca40e8854d0aaa15e42bb890f068a21a40ff875c800707742438003074601f41d08019048e265c01688d5000a0004037800f045a01ac1ae8895119a216445488cf10fe094c05f83ad037608240fe876510de0124014856703a212542a688d30ac615e4033854f0af6243c183875e800b077424380190002000c1d1807d132e04c401688d500de001c10489e503fe11bc04c805d028225941388004800f077424380030746265c003846f00b9001e0ee848700060e8c4cb88d5001e001c0948523013601aa003c1dd090e000c1d18997026208b423788d5001e02740a381fd00ee031a001c02d0032001c00180270412003c0ee848705ae034c12888e105e201bc1a484bd072600fc0d4813b026e27040548217042a09b401181c50082056c2cc873d11fa0142020c13b035201041ce846712b610ac118804d03bd01061d3846501d100fe069812903ba094424382f100de0d244cb84bd001e0e4c116846908de0e7401f81030882015c18c8231009a1eb40688760807f23841788587007e13dc28284470a0e265405482150002071401180a101b620fc19a81710956189201fc0470322177c09f402783ba0064128800311c2001c243820b007e009c479849e807f077400c82510006001c01682f100de0e4c01f804100b2085c30081a280b32384028826b10420c62028c50f00ae0142020c1dd04a2238410582f100de121c1a483930082040c220805706320146118804d10ae22443d680b710d501060698041008f15940f7845480830bc42c38187032201040898a388083070c0288613038900fe00380d303ba0064128800311c2082c016848705e201bc1a484bd09b6137427b803f008204e40d489010152085413680230a2203ac220815a8083094447082f100de2914054826d0a2211040ad8132807f13dc52285648007001c00c802d05e20774128848711aa01bc1a48997097a003c1c9822d000608240fe82d3149e00fc2918775023e1f4a01fc1b70046039401f879503721e5a01fc03f03721d3c3fb87d3025a034201fc7510ff20342001c39301821e9c428888d000606e403d80b110ce14c413483b103fe149c3ad805b00560e741ef89e90ef5001e01681dd090e006446a8997001e0e4c1168007007e03043d38851111a000c0dc807b0162219c29881ff0a4e1d6c02d80d1005604a42ab80f2807f0adc0ee8997090e094446a806f001e0e4c116820903fa0b4c52781b1007e0f9c07d8093008200740db812080830b4c0d881dd132e293c178822b0206056c05081c4807f0774007822d0a46031a003c1dd090e0064128802d11aa01bc1a484bd001e0e4c11688e1007e06dc011804104120b5c0948007074e069c06b400783ba094447082f100de0e4c11683e70aae03ec04982450456040c0ad81c50142036c00380d10e8a058c3a4404191c2082c02080cb07cd01064708ab3074d00fe0ee801904a223844cb848711aa003c1c9822d007e03ec1d381a700820444094804704120302023c1a504ce03f4068874e80830774243801901f60244051825111c2) (ReplayFast.packedGroup 6 0x29ea02ec46f00a9005e00080170e5211cc02a801f001e1a7400089c709ea151435e401780ee005c02e800100062a14339405d800619fa00bc05b09ea003c00b86bb0d360a2c02e401780aa007c4e3800109ea139c00f807f002e1ad443986ae802f11cc00b407f8956007c00780990d2901de000800f00fe01dc04840998f1e1a32048c00f10021a2203fc00109ea01fc35d84ab10021a9a03fc055003e271c000805b0516205402ec7eb0cc9016e000870d00b61c2c54286e880b713d4359805b0cee1c3436c800f0d22268c0e4802f0dd1016e007869100aa13d4359828b003e1c344e3800109b20f1400183410dee1ba440a81190e15015627a84d909b6029402d8055031e02c404880b30182026450180010e3a1bc40fc805d07b627c448688cf086a0d041f38557085a10bc24380cb06fe038c5368201145e01fa060c0b300b60154058800101821c1a059c70d00b601540588729014a024404cc2110001024605284f50d6613d404c405589ea024402a86fb0e0e217c3764055800202cc386805501831c2c2fd86e880ab02cc37b870d07b2015444481f0816724341f680a50516000426c83410166205437f820f0dce222454e40b3868202941a180b30efa0f8c0de8201116102ce1f6828b0002205437840918d661abc42f86ac80b7016c4e384f509ce136404886e90dd61ab4376843710f20ffc00283411232106424380ed022e080c10081428123000427380910166149438e40b38bf61c2c10f871481231c7c20b871680b7000404888890e2e1bcc38f835d09b210dc46f837100b62342048c0910e0e1c1421b86e900aa22241ed88d10486233a048c4f5000202944e380910166145432e40b3886e27c435684c10ca5024605284f501221ada058c4d909b627dc2828992814b003c34884d9014a077424380af86822432052c00f0d3a19ac344827b0d2e269c34540998a2e192a048c4c10cc1022e28783cf0a1901f63be827b0116200426684a9132a000425783310dea01f40de82f7003e0262045c02f012201e6400803d895e0002017c77d068209ec23c808b0726265c40084cd09520ecc50b89f7007a083411c802f04f612a450b820d047226541b889c7121a173c38289b50a121094130807881171df41a0827b0116247448686f681171df413d808b1002133425488db132a007c4da82f70131024613d8091123a1c0a048c77d068209ec23c89970e1e20042548995142e27dc1b8820d0e3225f411c89e302ca19a2046c4ef0215022e1a5804880cf02f40444025804a019a023c025008d02260128548809700940254083804a022a005c02500150206012851a80ff05e409e800480fb0c8c36a406b829e0a5c1714063844e08bc206405b8a0a128201ac6670cca12b433440318682278a015c28d054e001e1ec877d068215fc05984c6800b185c31e800f00620014015800705e200c2015c0ed013a148a002c0050c7600ac02d800c806317dc002863b10da0002006c9d10001001600286230c7a003430882f101be17da006c0050c4611e400681c90efa0d0431e81190c3900162f9863d000a18d41da861c800b018c30880310aba003c00282f4806300ac31685f3029e003c49a85fc800b018c30880350c7e00ac31685f3001e17f42d0818d13d21614049807d07c200c43138371000a0fc4491846a801b003c00640638c7a018c313847905e2265c2fb8065839200f2031c5f3001e17f4027c0f903e500ae0158627001e17f428b85f2805718bc027863f00ca018c00f800f0055019603280638c4e013c31f801f0c6a003c03185fc80cb01943088479001e16841f985b300de0a8453187bb00d501be32b884a80d7013c31f800f0bfa13d42a9860880cb003c2fe8771001e17f449c800f0a45018e2f981b102220e32027c0350c220bc431e804f0c460004093861c809f18f42fb800f0bfa17cc27c862f0c4e148c20a835903920d04400877d0a6900d600785fd065a17ca015c6350c7601ac1f9899f135a22dc409859480531b9c37586f10f9a1bb2012c0290b560194031816d01da267c01240298b56171403280630baa05ac4c185dd032a05b4076898f00521742012c5d1130a0092014c46f0826103402781e708d2095412f4025801e16d200ec0910d150056037869680230084240821b094615d4253400d926617f2004c19d0a41001e2fe89390c21001617989ef000a00d41b040058006001400382f11356001c004800d13de256400281b108ce0d54282808d01860334128821b093a0d6c113840c801b26540024009800e06c4178800914f20222004c2f1000e00144f78959135618a2003c0050f2227bc0d882f105e608b410981dd00062784000895907e6007c18e8083000e02940fe82b70012020434540098ebe0034438886f037205642ac851f03a200a4017835d0e69001e17881b113de000c002821313c2007c4018479000e1e44261895901060fcc18e84b10056092a003c23f08a100160ee879113de06c417882f3002a00143df811b088622744bd8251133e08ac00e8008800b0094002807f0f2206c417882f306aa001c06680110771009600281b105e6119400384130ab62a0432f400583620014232855b069a197a002c08300fe0bc44f78791002a06c44b08005032a24b417882f3038a02c401280c10d2a14ec31640258d9e))) (q (q (ReplayFast.packedGroup 6 0x1b1400386ca822b06ac237812302ce1d32008c0c310c60042089c00f0d21044640e800081bb1bdc07c8654818b10d4062408f81ba1fec047811481e71c0407682a50bd6014c009840d08260fac26f83f701220d041a9875906ee007c03580f30da1043e33386e30e3e06f40c4410d85e2199c371872d065a1b42085c69100ee0ffa056c6890c8a021c21a80ac8087001c0e4880500861d9a084c4370159040e32680f90d8d00c615581c905e21df401886c681ff13d452c40fd8caa00ac33340b580ee02d2022c4a9008a00043c7801e81f71b74284871e81eb01c406140f38046088c55384a701d70f2440d40e9801e1a22037c06f0176030a072c995003d038e00b850c81c30ddc00f40d181a213f206fc66f00ea1b1206dc69d00e61a3206cc69f01e219a206bc0910f650356048840c81a7024403d4087810e2624065869c81a31a7c01e869c819700b4284866a810f032c05b402d8c8a08b417880950d0e1a74016868d0d12034c06a80d1092200840a780010a321a1427a85e90a160bdc25482df05c2021c26984d10919035604a869d005a1a3432282f10d0e1a2421a80ad0d2e284401040d38c8a00b4346869b01a60bc451e868681a70254322869d0d1200b4346802101a3224c34b40cd80421a5c34e84350f8500b6016869d0d12032e322869703420324231402d812a0bc434386450b6e00840a7868907e2276c21a85190d0a13d42f489e9005a0bdc1ef858e803b0f4c00e40c987b60072063c35d003900462178010818b10c400840c388660042060c383002102fe1c2801081770e1c00840b382a60042058c4430021028e225801080df0fe4008401b87f60042009c06f0026006a016c0a3005902b60d088a0812b0bc4343869f0d3a1a2417d8094814f005431b8696814b003c322409f801e1a7a04cc7070db2244c32c403784f6247400e401f801e026433f801f0dc21994395869b065a00da04cc01f0dc2199439587290002013428484e910fa065421a83d1101611b438e403b89d60c8c192850113da13fc05d827702ee00ea020c1a1008102562308000806f0bc4367401f8dc2007c04a830f13be12a439482f1100219fa00fc00f0d36199435d801f09821c2a00fc01f0e3a00dc1788094806f026433f401f8d76007c00883f10cca003c34d80950bc61ca401b86ff00b20bc433f4037919200da04cc66510161ca204ac0950e3a007c00883f10cca007c00886cf029e003c34d828d13b610d428c82df146a1aea04ac0950cca068436789c50d75025615a8664804b1a7c012869c80930d24024409187e6004203fc2231401019e21e806680fb0dc403dc42d002101de1a1801c80bb066c0788a4080b30a4403a827b136a261c284823d04b606ec0ca819f032e073423485371245015617b88c30bd101063f3854a807f003c17a4021803e004200dc0210036087201dc3bb01110096256869a8023015401d834f007e010435a87170bae01ec36d803b001e009438c801105ea229402c821d06a6041c0f18a8c80b300841118a74807f00ec32e807b00821ad414587eb0e0a1c5438b803f0df2154c37580ed081a104c1f583411156221c24987c880831b6c02c865d00f6017419686c90e2e1be403b871505e219e413d804100f901de36d80590cba01ec19686c90e2e12b417888010cf101ce1eb801c80bb00ec1a7805480b3175c01d805d0e32016403980558cba015403d407385a613d44f480bf068e033c14e844503ee02a202cc71909ea01744f486eb0e2e175c32e807b00761be41eb82d300b21b240c589390b0a03b4382840d0826138c1a080cf03ee0e6c2228073015206ac30940598dd61c5c37c83d70db60bc44728678807700ec00240118022018a01dc65d00f603c43ce865d0db6066c03d80f100ee003c094803b0df224e4364816f00ea016201dc0ad069a0e7c4cb877d000600ea03dc00f0d2901de007869502521974007855f09aa1c12032c0fd02dd017638b86db0e2219741da86ea80b30bc433c40558a2e1c12014c6d30da212b43674027814e271200ec059003a194a012c17b0049007600e8055003a00a437880270dda007c375805b87e201aa013c0290de211e400e82d90daa1bcc2e5880b0ce6016c01586e7097a009a02dc6f30daa202c33981a100521bc400e86eb0b0a05a437480ed013a016a014c01d051a12443f586e9055203b401b805d133e00a202ec01d051a1fac3748491055203b401b86e7003e103416086ea803b1b0c4df86d50de6017435682a5003a0c3c157405d8de60bc433980950e7e1bcc36a880b0dda0a2c3f586e90c52043c37383410eb21e9403e8855003e1bd202dc02b0dcd015603d86f4805f11dc23a811d0015005e0078055002e1a3402d885f0d15005e02a8017001e1a24007869d000619ac3458065005d015600b807f0efa0d0402a801f00ba271c02d88af00ed01fe02e81c900b6105403bc65510be194a02ec055002e007c4e3805b00ba001407a879d0efa0d04201405d80aa005c3e0805d0a0a12dc25c807f00ee11aa03fc01700ba015425c87c1148a0f7a02ec055002e007c27a84d90946265402e81e7090e083c100809f0a2211940e0405d802e26541b884d90946083402a805b003e13d402e822104d6144421a89250d6a1b6c47186c880bb005c4ca837d0f82015402e80778352) (ReplayFast.packedGroup 6 0x10d448c801907da00940654019810e10d434f84e90001002e00780230d2224640058019001e008c3228691005a0fb43358087086a00aa012c00f03420092015c00f10161424012c69702c2108c0104023803e008c23980008047002c00f8019002e009432c80230e0e02640d0880b05ee0c9c33b8273139a0bc424c86c70086083416d805e8047009432c800b002a00841f888ab0d66008c363805503a9008e011800a804b0fb420080f91156098c012864d011a0002012c00b002a008e16981048033003c32383dc80170114005800f0c8e2462005c0450046002c00c800f0049006604f802b05f6140c21a800f010d002e00f8019006612b400540338b0a1b4a005c0f9055600d417d83030b7e1fac3cc8291010a0a542698033092e0cac034800b0a8e15a414184d1130a054427e403589fe13443f54019803e19a4326803505f60a7c00c84cf0a0605241b880c480470114178800f008e19a42d38641006a1914011887d007627b42758509060a0c0c03384fc808f003c02280470a2e021c21a84eb01a1011e28b869e808b007c3878ac5008a0bc436c88010ced0116363800f00831b6432c832d0d2100fe00f82fb0a71007600082bd11ca02f4064801d011100ae0078686804727b4011866909da011a011c0f90081006e23c84bd018200ac4ca84a7007e008c00d80e7016601ec27281ef002e2192021c93302060aaa01fc34903320122015c06f0186006c0114015801e148c00280151232196436c805d0ced0056178893913da1b1a006c08f0021001e00a800d007e001c015843712a2007c2b580fc802b00ac0068015007e0f640078689086e117c0d08644805700ac00382d90122010c1b8807b0186028c0af40438056003401f80150122102c1a0857e807f003422b81bd0dae062432a40398efa007a015c00f001a0054015868d0d22042c05a807707d6033403e857e8057003422b8015037a00ac053801e8057001c01586f712660724057877c8057003400a802b000d00c614680d7055100560068457021d0036006800f0e3e00841f880070d3a17ac333814f127203b4029840d09b61f3c067400d802a00c40108007001e00342e6868d0caa24e40a780ed01ba103426d823312290036006801e8063005400f8001095600fa00ac039000e003c34b8939002a035c31b4015800e003c01c86970062005201fc1bd098d00e600a800f005a005401080070063016c0e24015800e0b6401f40078062037c01c8021000e1c7c33d86dd04f6005440b80a0800f00e4010810f000201141ec80071066007a003c039004200c404987ff124e12a423c80070f8226540e481e306e202ec0218a6d04f6006c07f80f0802b00e4010800f002a035c04b40458072008401887010cea1bec056865480871b8c32886dd0dae20143384039808600e401886410caa00dc32840438cce00e601880df00720c3c02185e70d021c0437183f10bd210d4022827904ea108c0a5814d000210841b9804a808b037c01c830f008617a421a803107e21a04380829b0846015c3aa404381be00e43a9830f001e00c402189e913be17a421a80590cd619c433a85af07e210842118291008a0dcc0a580ab00020af4025c4ef056e13e40418573061a1a3c02580c708350166030800f00b1018606f8039061e17a421a829b00c21b5c48a814905da14241068163130d018606f8039061e17a421a84f501160a6c15b803109f201d401b85c3122a23744a88149029605341ba801f05da0834000888b047607340e580810ae2229418580c70f51010e02180df00720c3c00780310df61b7433d86970bb201d413d83f104720c8c11e820d0376096c0e682910f4603ec0a4819700c1010e0188042807300c401c804388ae02a408780430ce2042433a404384f6010c36b40a988ae00c407080a907b202b448f40a988ae0384054883502c624f2070c6e306ae0c9a054c031099612a40548675015b202c36b40a9872e0dc41bb80e48127003c34e80ad0d1900e60078031007219ac02cc6890d1a0fc4007869d04f6021c3aa8435041a108447883710a7e007a01cc03100721abc33686a70d7a16e435b83f100b100e6007803100721c7c37d86dd0cf6176400a89b504f6268c17f83f101ee03bc17e832703960584030c19f0a6e109201cc0310f0e001403085cd0e0219d401c86d70a12154c0ca80ed08de25b4054406180c21e1c002809300620a2c06f82a901da045c20685b109b60384054409380c2003c018828b01c60bdc154805303b626d43234061801e00c414584a901260aa402981db00c2191a049c4a9022a00c43c38005148a0a2c15480ed022e16c402280930151045e07684130682274c03980f2822b00c438086750dae018643e80610a110386188850c8153103426d80cf088a0fdc52281150151010e02180e11009037e08b86c5006219bc368864d01be01cc4e9839706820dc41bb801f0a7e1df40df8994822f00c401086d10cde1b2c326880b0d8103c64d1866c806300c417886c5003e03c436586d107b2029a078c6d1001b00841bb800c814f20cc0004097801e029a01cc0dd0ed500c617880310d8a003c34385c10da2071423c84bb002601cc01c85530d4603fc0d78226807303b40788097000a0d040318395043600e2018c00f0d0e045c0818030822f008417881dd0da2)) (q (ReplayFast.packedGroup 5 0x2c4128894f13f622742374001800613e400882f11006000405c84af002e005427f40178022000c257800d05e2008c36240158022000c27c809505f6006c328400d8016004430c80098022000c27c809505e2002c00f80090726027408680ed095a0aac14a8939055213240dd86c10c9a13444d7832100c9002600f8011000613e404a82f10016002436b86c1054600c2004c011000613e417880090da21b1401480228013000c27c82fb0029001e008800305e2171c3e085c1007e17aa002c011000613e4178800b000a01c42e384530b82167c0694005801e001400383e3037a00240d88844800f000c002800b000e035400e8026800f00140de801105e2002c003834b026a005c00685610952000c27c84c70031005e0de83e3000613e421d825d11ad001e0058107020226340768011000613e404a879d090d001600880250015000e008800f000a000c00340058022002c17886690da60254015800514d2008400b402b8022025417886d301b224e2010c00b00420fac04888eb00d6007a012ca3f044e282a00bc0070e0500460078011002e009436b401d807a07aa00bc0110ce219443718393000e1b9434485c700ea002c009807313a60e5c1a08371002e02441fb828914da00e200bc00b082203b4155816d039205243be80c30512007a008c00b00560244016802f002600cc01a80db006e01cc3408667002e03cc00e832d0aa605b400286d10d7a052452e807f002100de01680330cea01e43804035806600b400380350cea1c0443e89b509f6095a01ac033005a00d40888016806b002c015809113220e6a019c02d000e1c0c34180370e5900be03680f4805b00ac00580911415009e003872d004e1c02015c025000e00ac00084ef005a1cb42a8843b09fa0dc42548995039d00b600080070d62239403987028057001c33a8683004f0fc421d84eb09fa108447884a906e20392012c09b0015008e03984c680370a34005801b055100863e3800a803b066c284805d0d39006e16880d680331cb422d871e802f1a0438080750ccd0036048800c802b0004026891a8017002c38680b7096a2462005c0150032194436c804f0015005600b85a700320054094801b0c8226d428481750039006e0e280178032145c00d802100460bc433b801706462044400402380361c3c17880790ced008600d827b05e219da00dc019054a196436389390036014417c80268037006432c82a50d8e0104387802304f619dc00581af000e24e407b80ef12660a342e985cf000213bc01283f10042006a012c02f09ad008e1918a370fde0bdc35987070bd20a64010401982260294074800f010e) (ReplayFast.packedGroup 1 0x3c006800b0022002423c8005000e004c000806303b2158410d84a701d602fc06a84b30256)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17051 : (runProg 6 (evenMask 217) (s17051,get4 s17051 0) p17051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h44 h46 h54 h58 h61 h64 h78 h84 h94 h96 h107 h108 h114 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u114 (R u84 Z2696 84) 114) 116)
  have u120 := (R u116 (R u114 (R u84 Z2705 84) 114) 116)
  have u124 := (R u116 (R u114 (R u84 Z2707 84) 114) 116)
  have u100 := (R u116 (R u114 (R u84 Z2708 84) 114) 116)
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
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s17051 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7252 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u116 (R u84 Z1011 84) 116),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z4799⟩,⟨⟨(R Z294 u78 78),Z7672,(R Z294 u78 78),(R Z294 u78 78)⟩,(R Z1205 u20 20),(R u121 Z2551 121),(R (R (R Z5310 u60 60) u120 120) u124 124)⟩,⟨Z470,Z1560,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z5750 u60 60) u120 120) u124 124)⟩,⟨(R u71 Z733 71),Z1903,Z3756,Z6919⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z7373 u44 44) u108 108),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1064,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4856 u120 120)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u121 Z1279 121),(R (R Z2766 u118 118) u125 125),Z5421⟩,⟨(R Z541 u107 107),Z1614,Z3326,(R (R Z5852 u60 60) u124 124)⟩,⟨Z774,Z1957,(R (R Z4044 u60 60) u124 124),(R (R Z6988 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7464 u44 44) u108 108),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1105,Z2430,(R (R (R Z4935 u60 60) u78 78) u124 124)⟩,⟨⟨(R u71 Z361 71),(R (R Z7793 u44 44) u108 108),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1377,(R Z2875 u120 120),(R (R (R Z5519 u60 60) u96 96) u124 124)⟩,⟨(R Z595 u108 108),Z1712,Z3422,(R (R Z6760 u44 44) u108 108)⟩,⟨(R u65 Z849 65),(R u71 Z2012 71),(R (R Z4416 u60 60) u124 124),Z7056⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z7584 u44 44) u108 108),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u7 Z1149 7),(R (R (R Z2479 u44 44) u64 64) u176 176),(R (R (R Z5040 u60 60) u78 78) u124 124)⟩,⟨(R u65 Z422 65),(R (R (R Z1471 u30 30) u61 61) u157 157),(R u121 Z2962 121),(R (R (R Z5648 u60 60) u96 96) u124 124)⟩,⟨Z653,(R (R Z1813 u100 100) u107 107),Z3506,Z6855⟩,⟨(R u114 (R u84 Z905 84) 114),Z2071,(R (R (R Z4704 u60 60) u115 115) u124 124),(R (R Z7148 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z7283 u44 44) u108 108),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u116 (R u84 Z1016 84) 116),Z2171,(R (R Z4811 u60 60) u124 124)⟩,⟨⟨(R Z298 u78 78),(R Z7690 u28 28),(R Z298 u78 78),(R Z298 u78 78)⟩,(R (R Z1232 u96 96) u120 120),Z2632,(R (R (R Z5350 u60 60) u96 96) u124 124)⟩,⟨Z482,Z1566,Z3257,(R (R (R Z5781 u60 60) u115 115) u124 124)⟩,⟨(R u71 Z742 71),Z1919,Z3866,Z6926⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7388 u44 44) u108 108),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1074,Z2334,Z4867⟩,⟨⟨(R u71 Z333 71),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u71 Z333 71),(R u71 Z333 71)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2825,(R Z5446 u100 100)⟩,⟨Z546,(R u1 Z1663 1),Z3355,(R (R (R Z5869 u60 60) u120 120) u124 124)⟩,⟨Z791,(R (R Z1975 u110 110) u118 118),(R (R (R Z4114 u60 60) u78 78) u124 124),Z7002⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z7485 u44 44) u108 108),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u94 Z1113 94),Z2441,(R Z4956 u78 78)⟩,⟨⟨(R u71 Z365 71),(R (R Z7812 u44 44) u108 108),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1390,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R Z5564 u60 60) u124 124)⟩,⟨Z599,(R u114 Z1744 114),Z3469,(R (R Z6789 u44 44) u108 108)⟩,⟨Z864,(R u71 Z2019 71),(R (R (R Z4506 u60 60) u100 100) u124 124),Z7070⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7596 u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u71 Z1167 71),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z5056 u60 60) u78 78) u124 124)⟩,⟨(R u65 Z431 65),Z1485,(R u57 Z3029 57),(R (R (R Z5670 u60 60) u100 100) u124 124)⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z1822,Z3524,(R (R Z6874 u44 44) u108 108)⟩,⟨Z917,(R (R Z2082 u100 100) u120 120),(R (R (R Z4722 u60 60) u120 120) u124 124),(R (R Z7169 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7295,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1044,(R (R Z2187 u110 110) u122 122),(R (R Z4824 u60 60) u124 124)⟩,⟨⟨(R u71 Z320 71),Z7704,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1245 57),Z2719,(R (R Z5380 u60 60) u124 124)⟩,⟨(R Z489 u78 78),Z1594,(R (R Z3261 u125 125) u128 128),(R (R Z5821 u60 60) u124 124)⟩,⟨(R u71 Z749 71),Z1923,(R Z3974 u78 78),Z6937⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7430 u44 44) u108 108),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1079,(R (R Z2345 u110 110) u125 125),(R Z4884 u115 115)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u94 Z1320 94),Z2832,Z5465⟩,⟨Z557,(R u65 Z1692 65),Z3375,Z6719⟩,⟨(R (R Z807 u78 78) u96 96),(R u7 Z1986 7),(R (R Z4248 u60 60) u124 124),(R (R Z7027 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z7527 u28 28) u44 44) u108 108),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1125 u118 118),(R Z2450 u107 107),(R (R (R (R Z4989 u60 60) u78 78) u96 96) u124 124)⟩,⟨⟨(R u71 Z370 71),(R (R Z7827 u44 44) u108 108),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1423,(R u57 Z2941 57),(R (R (R Z5584 u60 60) u120 120) u124 124)⟩,⟨Z625,(R u114 Z1757 114),Z3491,(R (R Z6814 u44 44) u108 108)⟩,⟨(R (R Z887 u20 20) u50 50),Z2030,(R (R Z4583 u60 60) u124 124),(R (R Z7078 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z7623 u44 44) u108 108),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u71 Z1175 71),Z2507,(R (R (R Z5245 u60 60) u96 96) u124 124)⟩,⟨Z452,(R u126 (R u94 Z1535 94) 126),(R u57 Z3033 57),(R (R (R Z5703 u60 60) u100 100) u124 124)⟩,⟨(R u7 Z707 7),Z1871,Z3609,(R Z6891 u28 28)⟩,⟨(R Z942 u20 20),(R u57 (R u43 Z2095 43) 57),(R (R Z4746 u78 78) u115 115),(R (R Z7198 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7355 u28 28),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1054,(R (R (R u43 Z2212 43) u44 44) u171 171),(R Z4837 u96 96)⟩,⟨⟨(R u71 Z325 71),(R (R Z7727 u44 44) u108 108),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u121 Z1271 121),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z5410 u60 60) u115 115) u124 124)⟩,⟨(R u43 Z503 43),(R Z1601 u96 96),Z3319,(R (R Z5837 u60 60) u124 124)⟩,⟨Z768,(R (R (R Z1949 u46 46) u54 54) u166 166),Z4010,Z6976⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7446 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1100 u30 30) u54 54) u150 150),(R u43 Z2407 43),(R (R (R Z4896 u60 60) u115 115) u124 124)⟩,⟨⟨(R u7 Z341 7),(R (R Z7778 u44 44) u108 108),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1358,Z2866,(R (R (R Z5501 u60 60) u115 115) u124 124)⟩,⟨Z583,(R u65 Z1700 65),Z3386,Z6737⟩,⟨(R u1 Z814 1),(R u7 Z1996 7),(R (R Z4361 u60 60) u124 124),Z7042⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z7548 u44 44) u108 108),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1141 7),Z2463,(R (R (R Z5019 u60 60) u78 78) u124 124)⟩,⟨⟨(R u1 Z398 1),(R (R Z7845 u44 44) u108 108),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1447,(R u121 Z2955 121),(R (R (R Z5615 u60 60) u96 96) u124 124)⟩,⟨(R Z647 u78 78),(R u43 Z1770 43),Z3500,(R Z6841 u28 28)⟩,⟨(R u114 Z897 114),Z2044,(R (R Z4665 u60 60) u124 124),(R (R Z7124 u44 44) u108 108)⟩⟩,⟨⟨⟨Z269,(R Z7645 u28 28),Z269,Z269⟩,Z1196,(R u121 (R u114 Z2538 114) 121),(R (R Z5290 u60 60) u124 124)⟩,⟨Z459,Z1554,Z3211,(R (R Z5730 u60 60) u124 124)⟩,⟨(R u7 Z716 7),Z1898,Z3642,Z6903⟩,⟨(R Z969 u115 115),(R u121 Z2126 121),Z4784,(R (R Z7223 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u116 (R u84 Z1012 84) 116),(R (R (R Z2160 u44 44) u58 58) u170 170),(R Z4800 u96 96)⟩,⟨⟨(R Z295 u78 78),(R (R Z7678 u44 44) u108 108),(R Z295 u78 78),(R Z295 u78 78)⟩,(R Z1207 u20 20),(R u116 (R u114 Z2589 114) 116),(R (R Z5312 u60 60) u124 124)⟩,⟨Z476,Z1562,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R Z5752 u60 60) u124 124)⟩,⟨(R u71 Z736 71),Z1905,Z3823,Z6920⟩⟩,⟨⟨⟨(R u65 Z34 65),Z7377,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1067,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z4857 u60 60) u124 124)⟩,⟨⟨(R u71 Z330 71),(R Z7740 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1280 121),(R (R Z2767 u118 118) u125 125),(R (R Z5429 u60 60) u124 124)⟩,⟨(R Z543 u107 107),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3351,(R (R (R Z5864 u60 60) u115 115) u124 124)⟩,⟨Z777,Z1963,(R Z4058 u78 78),(R Z6994 u28 28)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7470 u44 44) u108 108),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u94 Z1107 94),Z2431,(R Z4944 u78 78)⟩,⟨⟨(R u71 Z362 71),(R (R Z7799 u44 44) u108 108),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1386,(R (R Z2876 u115 115) u120 120),(R (R (R Z5530 u60 60) u100 100) u124 124)⟩,⟨(R Z596 u108 108),Z1723,Z3427,Z6773⟩,⟨(R u65 Z854 65),(R u71 Z2013 71),(R (R (R Z4461 u60 60) u96 96) u124 124),(R Z7058 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7590 u28 28),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u71 Z1158 71),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z5049 u60 60) u78 78) u115 115) u124 124)⟩,⟨(R u65 Z424 65),(R (R (R Z1472 u30 30) u61 61) u157 157),(R u121 Z2963 121),(R (R (R (R Z5650 u60 60) u96 96) u120 120) u124 124)⟩,⟨Z654,(R (R (R Z1815 u100 100) u107 107) u115 115),Z3517,(R (R Z6859 u44 44) u108 108)⟩,⟨(R u114 (R u84 Z906 84) 114),(R (R Z2077 u100 100) u120 120),(R (R Z4713 u60 60) u124 124),(R (R Z7154 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7287 u44 44) u108 108),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u84 Z1017 84),(R (R (R Z2183 u108 108) u110 110) u122 122),Z4812⟩,⟨⟨(R u7 Z317 7),(R Z7692 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u57 Z1239 57),(R (R Z2634 u52 52) u179 179),(R (R (R Z5361 u60 60) u100 100) u124 124)⟩,⟨Z486,Z1576,(R (R Z3258 u125 125) u128 128),(R (R Z5784 u60 60) u124 124)⟩,⟨(R u71 Z745 71),Z1920,Z3868,(R (R Z6928 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7407 u44 44) u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1075,Z2336,Z4876⟩,⟨⟨Z334,(R Z7751 u28 28),Z334,Z334⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2826,(R Z5447 u100 100)⟩,⟨Z547,(R u1 Z1666 1),Z3357,(R (R Z5871 u60 60) u124 124)⟩,⟨Z802,(R (R Z1976 u110 110) u118 118),(R (R (R Z4115 u60 60) u78 78) u124 124),(R (R Z7005 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z7508 u44 44) u108 108),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1114,Z2443,(R (R (R Z4964 u60 60) u78 78) u124 124)⟩,⟨⟨(R u71 Z367 71),(R (R Z7814 u44 44) u108 108),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1391,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z5570 u60 60) u124 124)⟩,⟨Z603,(R u114 Z1746 114),Z3472,Z6794⟩,⟨Z869,(R u71 Z2021 71),(R (R (R Z4508 u60 60) u100 100) u124 124),Z7071⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z7604,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u71 Z1169 71),(R (R Z2504 u110 110) u128 128),(R (R Z5206 u60 60) u124 124)⟩,⟨Z436,Z1487,(R u57 (R u43 Z3030 43) 57),(R (R (R Z5685 u60 60) u100 100) u124 124)⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z1825,Z3545,(R (R Z6878 u44 44) u108 108)⟩,⟨Z928,Z2083,(R (R (R Z4724 u60 60) u120 120) u124 124),Z7173⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7297 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1046,(R (R (R Z2188 u108 108) u110 110) u122 122),Z4825⟩,⟨⟨(R u71 Z321 71),(R (R Z7708 u44 44) u108 108),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1248 57),Z2731,Z5381⟩,⟨(R Z491 u78 78),Z1597,(R Z3263 u125 125),(R (R (R Z5830 u60 60) u115 115) u124 124)⟩,⟨(R u71 Z751 71),Z1924,Z3986,(R (R Z6942 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7438,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1082,(R (R Z2346 u110 110) u125 125),(R Z4886 u120 120)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u94 Z1326 94),Z2836,(R (R Z5471 u60 60) u124 124)⟩,⟨Z574,(R u65 Z1694 65),Z3378,Z6720⟩,⟨(R (R Z808 u78 78) u96 96),(R u7 Z1987 7),Z4274,(R (R Z7031 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7530 u28 28),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1132 7),(R Z2452 u107 107),(R (R (R (R Z5000 u60 60) u78 78) u100 100) u124 124)⟩,⟨⟨Z386,(R (R Z7829 u44 44) u108 108),Z386,Z386⟩,(R u84 Z1428 84),(R u57 Z2946 57),(R (R Z5586 u60 60) u124 124)⟩,⟨Z638,(R u114 Z1758 114),Z3495,Z6818⟩,⟨(R u84 Z891 84),Z2036,(R (R Z4584 u60 60) u124 124),(R (R Z7091 u44 44) u108 108)⟩⟩,⟨⟨⟨Z247,(R (R Z7627 u44 44) u108 108),Z247,Z247⟩,Z1182,(R u57 Z2518 57),(R (R (R Z5256 u60 60) u100 100) u124 124)⟩,⟨Z453,(R u126 (R u94 Z1544 94) 126),(R u57 (R u43 Z3034 43) 57),(R (R (R (R Z5705 u60 60) u100 100) u120 120) u124 124)⟩,⟨(R u7 Z710 7),Z1873,Z3610,Z6892⟩,⟨(R u84 Z944 84),(R u121 Z2115 121),(R (R (R Z4749 u60 60) u78 78) u124 124),Z7203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1056,(R (R u43 Z2215 43) u171 171),(R Z4841 u100 100)⟩,⟨⟨(R u71 Z326 71),(R (R Z7729 u44 44) u108 108),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u121 Z1274 121),Z2757,(R (R Z5413 u60 60) u124 124)⟩,⟨(R u43 Z512 43),(R Z1602 u96 96),Z3321,(R (R (R Z5845 u60 60) u115 115) u124 124)⟩,⟨Z770,(R (R (R Z1950 u46 46) u54 54) u166 166),Z4022,(R (R Z6978 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7448 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1101 u30 30) u54 54) u150 150),(R u43 Z2413 43),(R (R Z4899 u60 60) u124 124)⟩,⟨⟨(R u7 Z342 7),(R (R Z7787 u44 44) u108 108),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1363 u28 28) u155 155),(R (R Z2872 u115 115) u120 120),(R (R Z5504 u60 60) u124 124)⟩,⟨Z584,(R u65 Z1701 65),Z3388,(R (R Z6744 u44 44) u108 108)⟩,⟨(R u1 Z817 1),(R u7 Z1997 7),(R (R Z4364 u60 60) u124 124),(R Z7043 u28 28)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z7551,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u7 Z1143 7),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z5020 u78 78)⟩,⟨(R u65 Z415 65),Z1461,(R u121 Z2956 121),(R (R (R Z5630 u60 60) u96 96) u124 124)⟩,⟨(R Z649 u78 78),Z1771,Z3501,(R (R (R Z6844 u28 28) u44 44) u108 108)⟩,⟨(R u114 Z899 114),Z2047,(R (R Z4666 u60 60) u124 124),(R (R (R Z7133 u28 28) u44 44) u108 108)⟩⟩,⟨⟨⟨Z270,(R Z7651 u28 28),Z270,Z270⟩,Z1197,(R u121 (R u114 Z2541 114) 121),(R (R Z5296 u60 60) u124 124)⟩,⟨Z461,Z1557,Z3231,(R (R Z5736 u60 60) u124 124)⟩,⟨(R u7 Z719 7),Z1899,Z3649,Z6905⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u121 Z2128 121),Z4791,Z7227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z7268 u44 44) u108 108),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u116 (R u84 Z1014 84) 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z4801 u100 100)⟩,⟨⟨Z296,(R Z7688 u28 28),Z296,Z296⟩,(R u84 Z1209 84),(R u116 (R u114 Z2602 114) 116),(R (R Z5325 u60 60) u124 124)⟩,⟨Z480,Z1563,Z3254,(R (R Z5766 u60 60) u124 124)⟩,⟨(R u71 Z739 71),Z1911,Z3824,(R Z6922 u28 28)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z7379 u44 44) u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1070,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4860⟩,⟨⟨(R u71 Z331 71),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1288,(R (R Z2769 u118 118) u125 125),(R (R Z5431 u96 96) u100 100)⟩,⟨(R Z544 u107 107),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3352,(R (R (R (R Z5866 u60 60) u115 115) u120 120) u124 124)⟩,⟨Z780,(R (R Z1971 u110 110) u118 118),(R Z4082 u78 78),(R Z6996 u28 28)⟩⟩,⟨⟨⟨Z87,(R (R Z7479 u44 44) u108 108),Z87,Z87⟩,Z1108,Z2435,(R (R (R Z4950 u60 60) u78 78) u124 124)⟩,⟨⟨(R u71 Z363 71),Z7802,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1388,Z2888,(R (R Z5540 u60 60) u124 124)⟩,⟨(R Z597 u108 108),(R Z1735 u50 50),Z3428,(R (R Z6775 u44 44) u108 108)⟩,⟨(R u65 Z856 65),(R u71 Z2016 71),(R (R (R Z4463 u60 60) u96 96) u124 124),Z7059⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7592 u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u71 Z1163 71),Z2489,(R (R (R Z5052 u60 60) u78 78) u124 124)⟩,⟨(R u65 Z428 65),(R u94 Z1475 94),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z5652 u60 60) u96 96) u124 124)⟩,⟨Z657,(R (R (R Z1816 u100 100) u107 107) u115 115),Z3519,(R (R Z6865 u44 44) u108 108)⟩,⟨(R u114 Z909 114),(R (R Z2079 u100 100) u120 120),(R (R Z4716 u60 60) u124 124),(R (R Z7163 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7289 u44 44) u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1023,(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z4813 u96 96)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u57 Z1242 57),(R (R Z2635 u52 52) u179 179),(R (R Z5371 u60 60) u124 124)⟩,⟨(R Z487 u78 78),Z1579,(R (R Z3259 u125 125) u128 128),(R (R (R Z5786 u60 60) u120 120) u124 124)⟩,⟨(R u71 Z746 71),Z1921,Z3895,Z6934⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7419 u44 44) u108 108),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1076,(R (R Z2342 u110 110) u125 125),(R (R Z4881 u60 60) u124 124)⟩,⟨⟨(R u7 Z335 7),(R Z7753 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u94 Z1315 94),Z2827,(R (R (R Z5452 u60 60) u100 100) u124 124)⟩,⟨Z548,(R u1 Z1672 1),Z3372,(R (R (R Z5872 u60 60) u120 120) u124 124)⟩,⟨(R (R Z805 u78 78) u96 96),(R u7 Z1981 7),(R (R (R Z4116 u60 60) u78 78) u124 124),Z7008⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z7518 u44 44) u108 108),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u94 Z1116 94),(R Z2448 u107 107),(R (R (R Z4977 u60 60) u78 78) u124 124)⟩,⟨⟨(R u71 Z368 71),(R (R Z7819 u44 44) u108 108),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1392,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R Z5579 u60 60) u115 115) u124 124)⟩,⟨Z606,(R u114 Z1755 114),Z3488,Z6795⟩,⟨Z881,(R u71 Z2022 71),(R (R Z4548 u60 60) u124 124),(R Z7072 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z7608 u44 44) u108 108),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u71 Z1171 71),(R (R Z2505 u108 108) u128 128),(R (R Z5220 u60 60) u124 124)⟩,⟨Z440,(R Z1499 u125 125),(R u57 Z3031 57),(R (R (R Z5691 u60 60) u100 100) u124 124)⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z1831,Z3546,(R (R Z6880 u44 44) u108 108)⟩,⟨(R Z938 u20 20),(R u57 (R u43 Z2086 43) 57),(R Z4736 u78 78),Z7191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7298,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1050,(R u43 Z2207 43),(R (R Z4826 u96 96) u100 100)⟩,⟨⟨(R u71 Z322 71),(R (R Z7714 u44 44) u108 108),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 Z1265 121),Z2735,(R (R Z5395 u60 60) u124 124)⟩,⟨(R Z492 u78 78),Z1598,Z3317,(R (R Z5833 u60 60) u124 124)⟩,⟨Z758,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3994,(R (R Z6955 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7440 u44 44) u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1088,Z2401,(R (R Z4887 u60 60) u124 124)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z7765 u28 28) u44 44) u108 108),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1338 u122 122),Z2850,(R (R Z5486 u60 60) u124 124)⟩,⟨Z577,(R u65 Z1695 65),Z3382,Z6724⟩,⟨(R (R Z810 u78 78) u96 96),(R u7 Z1990 7),(R (R Z4307 u60 60) u124 124),(R (R Z7033 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z7535 u44 44) u108 108),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1135 7),(R Z2453 u107 107),(R (R (R Z5010 u60 60) u78 78) u124 124)⟩,⟨⟨(R u1 Z389 1),(R (R Z7837 u44 44) u108 108),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1434 84),(R u57 Z2947 57),(R (R (R (R Z5596 u60 60) u96 96) u100 100) u124 124)⟩,⟨Z644,(R Z1760 u100 100),Z3496,(R (R Z6825 u44 44) u108 108)⟩,⟨(R u84 Z892 84),Z2041,(R (R Z4643 u60 60) u124 124),(R (R Z7103 u44 44) u108 108)⟩⟩,⟨⟨⟨Z267,(R (R Z7629 u44 44) u108 108),Z267,Z267⟩,Z1184,(R u57 Z2521 57),(R (R Z5266 u60 60) u124 124)⟩,⟨Z456,(R (R u94 (R Z1547 u78 78) 94) u96 96),(R u121 Z3057 121),(R (R (R Z5707 u60 60) u100 100) u124 124)⟩,⟨(R u7 Z713 7),Z1876,Z3613,(R (R Z6897 u44 44) u108 108)⟩,⟨(R u84 Z945 84),(R u121 Z2117 121),(R Z4750 u78 78),Z7204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7366 u44 44) u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1058,Z2295,(R (R (R Z4847 u60 60) u100 100) u124 124)⟩,⟨⟨(R u71 Z327 71),(R Z7734 u28 28),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 Z1276 121),Z2758,(R (R (R Z5415 u60 60) u120 120) u124 124)⟩,⟨Z514,(R Z1603 u96 96),Z3323,(R (R Z5848 u60 60) u124 124)⟩,⟨Z771,Z1951,(R Z4030 u115 115),(R Z6982 u28 28)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1102 u30 30) u54 54) u150 150),(R u43 Z2418 43),(R (R (R Z4901 u60 60) u120 120) u124 124)⟩,⟨⟨(R u7 Z343 7),Z7790,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1364 u28 28) u155 155),(R (R Z2873 u115 115) u120 120),(R (R (R Z5506 u60 60) u120 120) u124 124)⟩,⟨Z593,(R u65 Z1703 65),Z3412,Z6753⟩,⟨(R u1 Z823 1),(R u71 Z2007 71),Z4408,(R (R Z7049 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z7557 u44 44) u108 108),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u7 Z1146 7),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R Z5034 u60 60) u78 78) u124 124)⟩,⟨(R u65 Z418 65),(R (R (R Z1469 u30 30) u61 61) u157 157),(R u121 Z2957 121),(R (R (R Z5636 u60 60) u96 96) u124 124)⟩,⟨(R Z650 u78 78),(R u43 Z1773 43),Z3503,(R Z6847 u28 28)⟩,⟨(R u114 (R u84 Z903 84) 114),Z2054,(R (R Z4667 u60 60) u124 124),(R (R Z7141 u44 44) u108 108)⟩⟩,⟨⟨⟨Z289,(R (R Z7663 u44 44) u108 108),Z289,Z289⟩,Z1202,(R u121 (R u114 Z2542 114) 121),(R (R (R Z5305 u60 60) u115 115) u124 124)⟩,⟨Z462,Z1558,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z5745 u60 60) u115 115) u124 124)⟩,⟨(R u7 Z720 7),Z1900,Z3651,Z6906⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z2131 u107 107),(R (R Z4797 u60 60) u124 124),(R (R Z7244 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7274 u44 44) u108 108),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u116 (R u84 Z1015 84) 116),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z4805⟩,⟨⟨(R Z297 u78 78),(R Z7689 u28 28),(R Z297 u78 78),(R Z297 u78 78)⟩,(R u84 Z1220 84),(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R Z5338 u60 60) u124 124)⟩,⟨Z481,Z1565,Z3256,(R (R Z5772 u60 60) u124 124)⟩,⟨(R u71 Z740 71),Z1914,Z3854,Z6923⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7383,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1073,Z2332,(R (R Z4866 u60 60) u124 124)⟩,⟨⟨(R u71 Z332 71),(R Z7747 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z2770 u118 118) u125 125),(R (R (R Z5441 u60 60) u96 96) u124 124)⟩,⟨(R Z545 u107 107),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3353,(R (R (R Z5868 u60 60) u115 115) u124 124)⟩,⟨Z783,(R (R Z1974 u110 110) u118 118),(R (R (R Z4113 u60 60) u78 78) u124 124),(R (R (R Z6997 u28 28) u44 44) u108 108)⟩⟩,⟨⟨⟨Z88,(R (R Z7483 u44 44) u108 108),Z88,Z88⟩,(R u94 Z1110 94),Z2437,(R Z4951 u78 78)⟩,⟨⟨(R u71 Z364 71),(R (R Z7808 u44 44) u108 108),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1389,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R Z5549 u60 60) u124 124)⟩,⟨(R Z598 u108 108),Z1743,Z3446,Z6782⟩,⟨Z859,(R u71 Z2018 71),(R (R (R Z4464 u60 60) u96 96) u124 124),(R (R Z7064 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u71 Z1165 71),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R (R Z5054 u60 60) u78 78) u120 120) u124 124)⟩,⟨(R u65 Z430 65),(R u94 Z1476 94),Z3018,(R (R (R Z5661 u60 60) u100 100) u124 124)⟩,⟨Z663,Z1819,Z3521,(R (R Z6870 u44 44) u108 108)⟩,⟨(R u114 Z910 114),(R (R Z2081 u100 100) u120 120),(R (R (R Z4721 u60 60) u120 120) u124 124),(R (R Z7167 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7294,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1032,(R (R Z2186 u108 108) u122 122),(R Z4814 u100 100)⟩,⟨⟨(R u71 Z319 71),(R (R Z7701 u44 44) u108 108),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1244 57),(R (R Z2636 u52 52) u179 179),Z5374⟩,⟨(R Z488 u78 78),Z1592,(R (R Z3260 u125 125) u128 128),(R (R Z5788 u60 60) u124 124)⟩,⟨(R u71 Z748 71),Z1922,Z3947,(R Z6936 u28 28)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7423,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1077,(R (R Z2344 u110 110) u125 125),Z4882⟩,⟨⟨(R u7 Z336 7),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u94 Z1319 94),Z2830,(R (R Z5462 u60 60) u124 124)⟩,⟨Z551,(R u65 Z1689 65),Z3373,Z6717⟩,⟨(R Z806 u78 78),(R u7 Z1984 7),(R (R Z4245 u60 60) u124 124),(R (R Z7018 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7524 u28 28),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u94 Z1119 94),(R Z2449 u107 107),(R (R (R Z4986 u78 78) u96 96) u115 115)⟩,⟨⟨(R u71 Z369 71),(R (R Z7823 u44 44) u108 108),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1422 84),(R u57 Z2939 57),(R (R Z5582 u60 60) u124 124)⟩,⟨Z609,Z1756,Z3489,(R (R Z6802 u44 44) u108 108)⟩,⟨(R Z885 u20 20),(R u71 Z2023 71),(R (R Z4581 u60 60) u124 124),Z7073⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z7614 u44 44) u108 108),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u71 Z1174 71),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R Z5233 u60 60) u124 124)⟩,⟨Z446,(R u126 (R u94 Z1533 94) 126),(R u57 (R u43 Z3032 43) 57),(R (R (R (R Z5700 u60 60) u100 100) u115 115) u124 124)⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z1839 u44 44) u52 52) u164 164),Z3547,Z6889⟩,⟨(R Z940 u20 20),(R u57 Z2089 57),(R (R Z4739 u78 78) u100 100),(R Z7192 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7303 u44 44) u108 108),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1053,(R (R (R u43 Z2210 43) u44 44) u171 171),(R (R (R Z4836 u60 60) u96 96) u124 124)⟩,⟨⟨(R u71 Z324 71),(R (R Z7723 u44 44) u108 108),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u121 Z1270 121),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z5401 u60 60) u124 124)⟩,⟨Z493,(R Z1600 u96 96),Z3318,(R (R (R Z5835 u60 60) u120 120) u124 124)⟩,⟨Z761,(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z4002 u100 100),(R (R Z6967 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7443,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1098 u30 30) u54 54) u150 150),(R u43 Z2402 43),Z4888⟩,⟨⟨(R u7 Z340 7),(R (R Z7772 u44 44) u108 108),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1341,Z2865,(R (R Z5492 u60 60) u124 124)⟩,⟨Z578,(R u65 Z1698 65),Z3384,(R (R Z6727 u44 44) u108 108)⟩,⟨Z811,(R u7 Z1993 7),(R (R Z4308 u60 60) u124 124),Z7037⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7538,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1139 7),Z2454,(R Z5013 u78 78)⟩,⟨⟨(R u1 Z392 1),(R (R Z7843 u44 44) u108 108),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1443 u96 96) u124 124),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R Z5606 u60 60) u96 96) u124 124)⟩,⟨(R Z646 u78 78),(R u43 Z1767 43),Z3498,(R (R Z6835 u44 44) u108 108)⟩,⟨(R u114 (R u84 Z894 84) 114),Z2042,(R (R Z4644 u60 60) u124 124),(R (R Z7114 u44 44) u108 108)⟩⟩,⟨⟨⟨Z268,(R (R Z7639 u44 44) u108 108),Z268,Z268⟩,Z1191,(R u57 Z2522 57),(R (R Z5275 u60 60) u124 124)⟩,⟨Z457,Z1553,(R (R (R Z3069 u107 107) u115 115) u124 124),(R (R Z5715 u60 60) u124 124)⟩,⟨(R u7 Z714 7),Z1879,Z3641,Z6901⟩,⟨(R u84 Z948 84),(R u121 Z2119 121),(R (R Z4782 u60 60) u124 124),(R (R Z7211 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7369,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1062,Z2310,Z4852⟩,⟨⟨(R u71 Z328 71),(R Z7736 u28 28),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1277 121),Z2761,(R (R Z5417 u60 60) u124 124)⟩,⟨Z522,(R Z1604 u96 96),Z3325,(R (R (R Z5850 u60 60) u120 120) u124 124)⟩,⟨Z772,Z1954,(R (R Z4042 u60 60) u124 124),Z6987⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7457 u44 44) u108 108),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u94 Z1104 94),Z2429,(R (R Z4903 u60 60) u124 124)⟩,⟨⟨(R u7 Z344 7),(R (R Z7791 u44 44) u108 108),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1373,(R (R Z2874 u115 115) u120 120),(R (R Z5508 u60 60) u124 124)⟩,⟨(R Z594 u108 108),(R u65 Z1704 65),Z3415,(R Z6754 u28 28)⟩,⟨(R u65 Z843 65),(R u71 Z2010 71),(R (R Z4413 u60 60) u124 124),Z7055⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z7561 u44 44) u108 108),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u7 Z1148 7),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z5037 u78 78) u115 115)⟩,⟨(R u65 Z421 65),(R (R (R Z1470 u30 30) u61 61) u157 157),(R u121 Z2961 121),(R (R (R (R Z5645 u60 60) u96 96) u115 115) u124 124)⟩,⟨Z651,Z1788,Z3505,(R (R Z6852 u44 44) u108 108)⟩,⟨(R u84 Z904 84),Z2058,(R (R (R Z4703 u60 60) u115 115) u124 124),Z7144⟩⟩,⟨⟨⟨Z292,(R (R Z7669 u44 44) u108 108),Z292,Z292⟩,(R Z1203 u20 20),(R u121 Z2550 121),(R (R Z5308 u60 60) u124 124)⟩,⟨Z469,Z1559,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R Z5748 u60 60) u124 124)⟩,⟨(R u7 Z722 7),Z1902,Z3696,(R (R Z6913 u44 44) u108 108)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z4798,(R Z7250 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17051 ok17051)
