import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s24863 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100066027552796) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 126451891093562) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 8191020978444014092300) (lf 6375989319) (lf 6375989319)) (lf 2007157)) (node (node (lf 112710479093893) (lf 7896071247040891846696) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449600047) (lf 116556286427220) (lf 7449600047) (lf 7449600047)) (node (lf 12618104422856248672326) (lf 7305793449980110340134) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3244337)) (node (node (lf 12147990677) (lf 981879284820557868) (lf 12147990677) (lf 12147990677)) (node (lf 4094124085) (lf 1103472078054785036) (lf 4094124085) (lf 4094124085)) (lf 1004422578034032798) (lf 3309935)) (node (node (lf 1302683) (lf 1008905280631341108) (lf 1302683) (lf 1302683)) (node (lf 6912860231) (lf 1103490773510832196) (lf 6912860231) (lf 6912860231)) (lf 15638249640) (lf 1008906381418037302))) (node (node (node (lf 873787397950750852) (lf 8486421093999130017820) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3288670247) (lf 8265105220901695832128) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192781) (lf 1044939576550342668) (lf 62128917192781) (lf 62128917192781)) (lf 1007707)) (node (node (lf 1695889) (lf 116559507521576) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 14362280022) (lf 1466419) (lf 1466419)) (node (lf 6510288983) (lf 999913472794427440) (lf 6510288983) (lf 6510288983)) (lf 3277119)) (node (node (lf 14429905043) (lf 8486322028001467220020) (lf 14429905043) (lf 14429905043)) (node (lf 106115691372719) (lf 134700509560858) (lf 106115691372719) (lf 106115691372719)) (lf 1013431976714764448) (lf 3219847)) (node (node (lf 10805813393) (lf 7822284278442500816950) (lf 10805813393) (lf 10805813393)) (node (lf 5436399625) (lf 134705745313866) (lf 5436399625) (lf 5436399625)) (lf 16175177933) (lf 105562445381696))) (node (node (node (lf 13221601413) (lf 1035913684256079900) (lf 13221601413) (lf 13221601413)) (node (lf 127554691563656) (lf 1080969471739166784) (lf 127554691563656) (lf 127554691563656)) (node (lf 1728595) (lf 1044953870738587668) (lf 1728595) (lf 1728595)) (lf 3260681)) (node (node (lf 5436088337) (lf 7896017206044386557996) (lf 5436088337) (lf 5436088337)) (node (lf 99517816152213) (lf 983140) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696388194831515674) (lf 7969885260326791331908) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3391821)) (node (node (lf 85232590831888008332066826) (lf 7896071253637961613364) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581246) (lf 1103496268921569316) (lf 1581246) (lf 1581246)) (lf 13134604253569890156580) (lf 981870490002604060)) (node (node (lf 15235063971) (lf 116560447045686) (lf 15235063971) (lf 15235063971)) (node (lf 14698520779) (lf 7305658325498614562824) (lf 14698520779) (lf 14698520779)) (lf 1974385) (lf 131950724448368))) (node (node (node (lf 352267) (lf 8264952085320225423400) (lf 352267) (lf 352267)) (node (lf 11068316686594672459788) (lf 13691027532) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12544308436063486623812) (lf 1044939577892519968) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3244321)) (node (node (lf 12013756563) (lf 7822284272944942678060) (lf 12013756563) (lf 12013756563)) (node (lf 3691421737) (lf 1103475376321282056) (lf 3691421737) (lf 3691421737)) (lf 14832803997) (lf 3490139)) (node (node (lf 720662262378037388) (lf 954862085102796852) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8338874188302428700867) (lf 134703328297008) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407143526599) (lf 864790093830291508)) (node (node (lf 99517145063587) (lf 954868679756480570) (lf 99517145063587) (lf 99517145063587)) (node (lf 121510062301325) (lf 8191291192222633558024) (lf 121510062301325) (lf 121510062301325)) (lf 1007699) (lf 774704904525938716)))) (node (node (node (node (lf 548899) (lf 1008892084880883740) (lf 548899) (lf 548899)) (node (lf 127005338443943) (lf 983098) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027448519) (lf 6051225687487578062860) (lf 14027448519) (lf 14027448519)) (lf 958517)) (node (node (lf 7526974222789667537028) (lf 864783495485456424) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 1080980466855444564) (lf 12819226791) (lf 12819226791)) (node (lf 135804250415303) (lf 8191291208715307974694) (lf 135804250415303) (lf 135804250415303)) (lf 3424565)) (node (node (lf 14295670933) (lf 11543543852) (lf 14295670933) (lf 14295670933)) (node (lf 4362575917) (lf 855760903269236748) (lf 4362575917) (lf 4362575917)) (lf 53332689952801) (lf 3482023)) (node (node (lf 1826975) (lf 98964100382772) (lf 1826975) (lf 1826975)) (node (lf 127007486173379) (lf 1103503967650562116) (lf 127007486173379) (lf 127007486173379)) (lf 16040960203) (lf 105562444922938))) (node (node (node (lf 2483101701) (lf 8265096193911231774748) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 963875881427320896) (lf 26940786647049) (lf 26940786647049)) (node (lf 132505178595533) (lf 5903651739295679725588) (lf 132505178595533) (lf 132505178595533)) (lf 2007261)) (node (node (lf 1433759) (lf 119858042454056) (lf 1433759) (lf 1433759)) (node (lf 12282405043) (lf 1080983765390327898) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769429) (lf 7305793463174249873470) (lf 66526963769429) (lf 66526963769429)) (lf 3162439)) (node (node (lf 1777813) (lf 864790088797077556) (lf 1777813) (lf 1777813)) (node (lf 105565935550622) (lf 1103486373048336416) (lf 105565935550622) (lf 105565935550622)) (lf 1859683) (lf 3441021)) (node (node (lf 123708011454621) (lf 8486367065097252634678) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973254153) (lf 1103503968992739416) (lf 5973254153) (lf 5973254153)) (lf 13503521126143398363182) (lf 1008922874092453972))) (node (node (node (lf 7231862348606289805445) (lf 10469965852) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994520702000933650442) (lf 8855392030659290234956) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14430150867) (lf 7453205266386399789082) (lf 14430150867) (lf 14430150867)) (lf 3244301)) (node (node (lf 14026940557) (lf 8486313016404165951532) (lf 14026940557) (lf 14026940557)) (node (lf 134152566636692) (lf 16107110512) (lf 134152566636692) (lf 134152566636692)) (node (lf 999920078253867162) (lf 1044953873959813188) (lf 999920078253867162) (lf 999920078253867162)) (lf 3211601)) (node (node (lf 8043492070650799079562) (lf 8486367063997741006900) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1597507) (lf 127554355683364) (lf 1597507) (lf 1597507)) (lf 13208400242012121219142) (lf 10470121500)) (node (node (lf 12013887651) (lf 119858981978166) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 7231979435594699227144) (lf 1679437) (lf 1679437)) (lf 202317723467824) (lf 756690503197851676))) (node (node (node (lf 1400971) (lf 810740299956912168) (lf 1400971) (lf 1400971)) (node (lf 1062944631225090188) (lf 13691191372) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530437) (lf 1044926384021225508) (lf 119311307530437) (lf 119311307530437)) (lf 3211559)) (node (node (lf 46731190509587) (lf 864785693166534700) (lf 46731190509587) (lf 46731190509587)) (node (lf 8120623145) (lf 1103490769484300296) (lf 8120623145) (lf 8120623145)) (lf 53332690034775) (lf 3408225)) (node (node (lf 990879889489035404) (lf 963869283015376948) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6778626117) (lf 134704670638128) (lf 6778626117) (lf 6778626117)) (lf 135805726941351) (lf 981883684142137396)) (node (node (lf 99517145063557) (lf 954875276826345530) (lf 99517145063557) (lf 99517145063557)) (node (lf 8707800064226900869260) (lf 5682263784414951669772) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 111830139851395718072385586) (lf 7084360458003596869660)))) (node (node (node (node (lf 1335429) (lf 10469457948) (lf 1335429) (lf 1335429)) (node (lf 1035923583082487970) (lf 8486421113790339317824) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 14966972619) (lf 7010483400919983849484) (lf 14966972619) (lf 14966972619)) (lf 8121147479)) (node (node (lf 647185) (lf 918826689671823400) (lf 647185) (lf 647185)) (node (lf 35737416605737) (lf 1008923972329013334) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967038151) (lf 972870983906361386) (lf 14967038151) (lf 14967038151)) (lf 3211577)) (node (node (lf 117110136283269) (lf 819754092120686644) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094009373) (lf 1103500665357533196) (lf 4094009373) (lf 4094009373)) (lf 1585320401457250336) (lf 3252619)) (node (node (lf 53328528777233) (lf 126455917625396) (lf 53328528777233) (lf 53328528777233)) (node (lf 126457663250626) (lf 1103492972668338246) (lf 126457663250626) (lf 126457663250626)) (lf 130857723248842) (lf 918839886428602432))) (node (node (node (lf 4630618117) (lf 8265105201110486532124) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 1008911876358930496) (lf 92919941079177) (lf 92919941079177)) (node (lf 132505178579089) (lf 8191048004439824875540) (lf 132505178579089) (lf 132505178579089)) (lf 3318163)) (node (node (lf 1187857) (lf 92367030616104) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 15033204832) (lf 12282388627) (lf 12282388627)) (node (lf 14564384981) (lf 7674737351848366751806) (lf 14564384981) (lf 14564384981)) (lf 3342663)) (node (node (lf 10805747849) (lf 1008905279020417076) (lf 10805747849) (lf 10805747849)) (node (lf 1581121) (lf 1103500666699710496) (lf 1581121) (lf 1581121)) (lf 1892579) (lf 3383707)) (node (node (lf 8265006124671624773776) (lf 7822338321638029361206) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1663051) (lf 134705745477726) (lf 1663051) (lf 1663051)) (lf 16175194343) (lf 14362435670))) (node (node (node (lf 1122313) (lf 774711502937882664) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 963882478497087564) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 7231979445490303877146) (lf 14698602707) (lf 14698602707)) (lf 3260687)) (node (node (lf 936836693155217544) (lf 819749694074175532) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12819292339) (lf 134701181263908) (lf 12819292339) (lf 12819292339)) (node (lf 15101305051) (lf 1044953874094030918) (lf 15101305051) (lf 15101305051)) (lf 3473749)) (node (node (lf 1286173) (lf 7822338320538517733428) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 1103496269055787046) (lf 13624713411) (lf 13624713411)) (lf 128108608643271) (lf 11274616843)) (node (node (lf 55528357404707) (lf 1080963973644058678) (lf 55528357404707) (lf 55528357404707)) (node (lf 1495239061920055308) (lf 7305793433487435923464) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 132507124990160) (lf 8486258964412544385052))) (node (node (node (lf 80999653353768227677749252) (lf 819747497869492264) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 963886876543598676) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406036) (lf 7674701308757696561188) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326247)) (node (node (lf 46732801122309) (lf 105564659515436) (lf 46732801122309) (lf 46732801122309)) (node (lf 8120705065) (lf 1103503963624030216) (lf 8120705065) (lf 8120705065)) (lf 123710025195735) (lf 3391845)) (node (node (lf 6375612447) (lf 117659824472116) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289221) (lf 134706147213360) (lf 117111747289221) (lf 117111747289221)) (lf 9076870068535266394278) (lf 12080021511)) (node (node (lf 810740302977712260) (lf 1035944469373550650) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1695823) (lf 6272559594774731063308) (lf 1695823) (lf 1695823)) (lf 2007219) (lf 8264952078723155656732)))) (node (node (node (node (lf 1597579) (lf 864776897073512476) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 8265096213702441074752) (lf 1384489) (lf 1384489)) (node (lf 16040845519) (lf 127552744456204) (lf 16040845519) (lf 16040845519)) (lf 16577781943)) (node (node (lf 81605370723245044590002182) (lf 7896161319033439420456) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91880723694654925561987088) (lf 1035945570093285462) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1777753) (lf 1044953872214982698) (lf 1777753) (lf 1777753)) (lf 3359035)) (node (node (lf 1499295) (lf 7896026217641687826484) (lf 1499295) (lf 1499295)) (node (lf 35738356244511) (lf 1103496267847827476) (lf 35738356244511) (lf 35738356244511)) (lf 123710025113761) (lf 3449251)) (node (node (lf 10625756967207516209168) (lf 864791188308705334) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5436399685) (lf 127556637384774) (lf 5436399685) (lf 5436399685)) (lf 130857051963562) (lf 1008911876090232839))) (node (node (node (lf 11074084997) (lf 1008892086491807772) (lf 11074084997) (lf 11074084997)) (node (lf 92919873962120) (lf 105561170149440) (lf 92919873962120) (lf 92919873962120)) (node (lf 1080978823360118928) (lf 8191210134026410508308) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3383707)) (node (node (lf 2214731785) (lf 131952670539816) (lf 2214731785) (lf 2214731785)) (node (lf 4094074917) (lf 131956428636256) (lf 4094074917) (lf 4094074917)) (node (lf 1794139) (lf 1044949475510583358) (lf 1794139) (lf 1794139)) (lf 3162443)) (node (node (lf 118757994430600) (lf 98964100038708) (lf 118757994430600) (lf 118757994430600)) (node (lf 4362575921) (lf 1103486373316771876) (lf 4362575921) (lf 4362575921)) (lf 1859747) (lf 810733704162213916)) (node (node (lf 2886000675) (lf 112162400469046) (lf 2886000675) (lf 2886000675)) (node (lf 12175256455500754599946) (lf 5903651732698609958920) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 132507192058031) (lf 123154631426144))) (node (node (node (lf 92368641532036) (lf 7527082322370501181480) (lf 92368641532036) (lf 92368641532036)) (node (lf 24741897609229) (lf 1008918474770874444) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 972865486348222496) (lf 14698569875) (lf 14698569875)) (lf 3277083)) (node (node (lf 14161191059) (lf 94564711350316) (lf 14161191059) (lf 14161191059)) (node (lf 16577454263) (lf 1103466580228128776) (lf 16577454263) (lf 16577454263)) (node (lf 15101305045) (lf 1044957173300052048) (lf 15101305045) (lf 15101305045)) (lf 3424599)) (node (node (lf 18143888187405) (lf 112162266251316) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 1103489672254357546) (lf 14161600707) (lf 14161600707)) (lf 131407277777063) (lf 864785695783780396)) (node (node (lf 55528894341157) (lf 126456051843126) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713566560397) (lf 7674737322161552801800) (lf 112713566560397) (lf 112713566560397)) (lf 1007735) (lf 7084324429206577840156))) (node (node (node (lf 95118293082253) (lf 92367030272040) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243499) (lf 1008922871475208276) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 1044949473765752868) (lf 1761367) (lf 1761367)) (lf 3326251)) (node (node (lf 14295408787) (lf 954857687056285740) (lf 14295408787) (lf 14295408787)) (node (lf 34638576050203) (lf 1103463281961631756) (lf 34638576050203) (lf 34638576050203)) (lf 8265145767599913156766) (lf 3539301)) (node (node (lf 10805829787) (lf 119858847760436) (lf 10805829787) (lf 10805829787)) (node (lf 116561454579844) (lf 1103500668712976446) (lf 116561454579844) (lf 116561454579844)) (lf 9076870067985174806694) (lf 864791193341919286)) (node (node (lf 88858040197222780681601030) (lf 119854821228602) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449747535) (lf 7305577262904345001996) (lf 7449747535) (lf 7449747535)) (lf 1859795) (lf 810733702887145500))))) (node (node (node (node (node (lf 286725) (lf 864776894657544220) (lf 286725) (lf 286725)) (node (lf 100616656707747) (lf 15435874362) (lf 100616656707747) (lf 100616656707747)) (node (lf 7449731143) (lf 1044916486805815308) (lf 7449731143) (lf 7449731143)) (lf 991349)) (node (node (lf 112711552835717) (lf 8265006128515753967656) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 14227898452) (lf 11745452199) (lf 11745452199)) (node (lf 119311441748167) (lf 7674728331454972461094) (lf 119311441748167) (lf 119311441748167)) (lf 3260721)) (node (node (lf 14295474325) (lf 1008900882584829996) (lf 14295474325) (lf 14295474325)) (node (lf 4094124077) (lf 738667312957390860) (lf 4094124077) (lf 4094124077)) (lf 1843297) (lf 3342703)) (node (node (lf 12819095707) (lf 123157382692916) (lf 12819095707) (lf 12819095707)) (node (lf 6912925767) (lf 1103496271069052996) (lf 6912925767) (lf 6912925767)) (lf 131957033582760) (lf 100064887242806))) (node (node (node (lf 1089541) (lf 918820093944234012) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 963875880085143616) (lf 26940786663433) (lf 26940786663433)) (node (lf 7584096337) (lf 1044949472155140108) (lf 7584096337) (lf 7584096337)) (lf 1007675)) (node (node (lf 1302667) (lf 8265105207707556298792) (lf 1302667) (lf 1302667)) (node (lf 3691421747) (lf 123159932829786) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 127557308121136) (lf 66526963769431) (lf 66526963769431)) (lf 3309887)) (node (node (lf 117659959279762) (lf 8855256909476329340980) (lf 117659959279762) (lf 117659959279762)) (node (lf 106115691372703) (lf 1103489671180615706) (lf 106115691372703) (lf 106115691372703)) (lf 1013431976714698912) (lf 3375485)) (node (node (lf 12953329821) (lf 7896071254737473241142) (lf 12953329821) (lf 12953329821)) (node (lf 5973270537) (lf 1103500669920936016) (lf 5973270537) (lf 5973270537)) (lf 16175177901) (lf 12885426187))) (node (node (node (lf 11074183301) (lf 126454307012636) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 131954281152576) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 1044957169273520148) (lf 5839167571) (lf 5839167571)) (lf 3293449)) (node (node (lf 5436219409) (lf 8043591158634331406380) (lf 5436219409) (lf 5436219409)) (node (lf 134152566751396) (lf 1080990362460094566) (lf 134152566751396) (lf 134152566751396)) (node (lf 122610245066907) (lf 1044943978355015748) (lf 122610245066907) (lf 122610245066907)) (lf 3457357)) (node (node (lf 85232590957989897410068490) (lf 8043645206227906461748) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953567392) (lf 936838890701586468) (lf 12953567392) (lf 12953567392)) (lf 1603345245796859940) (lf 1008892087766876188)) (node (node (lf 11476983971) (lf 963870383869182006) (lf 11476983971) (lf 11476983971)) (node (lf 13893198019) (lf 7674593206973476683784) (lf 13893198019) (lf 13893198019)) (lf 62129856716849) (lf 1138808))) (node (node (node (lf 614411) (lf 810740298614734888) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 1035940072535146572) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308436063486623764) (lf 1044949473497317408) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3277089)) (node (node (lf 14161240211) (lf 7896071249239915102252) (lf 14161240211) (lf 14161240211)) (node (lf 8120623157) (lf 134699301601288) (lf 8120623157) (lf 8120623157)) (lf 14832738461) (lf 3162463)) (node (node (lf 990879889489084564) (lf 116560312827956) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1613893) (lf 134703462531120) (lf 1613893) (lf 1613893)) (lf 131407143526567) (lf 918833289358835764)) (node (node (lf 99517413499043) (lf 105559827677242) (lf 99517413499043) (lf 99517413499043)) (node (lf 121509793800333) (lf 1044949471886704648) (lf 121509793800333) (lf 121509793800333)) (lf 1007667) (lf 774704905868115996)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85768618328092) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 7822338327135587500096) (lf 127005875314855) (lf 127005875314855)) (node (lf 14966989007) (lf 7010456379322219577356) (lf 14966989007) (lf 14966989007)) (lf 2007253)) (node (node (lf 7527046280383705464964) (lf 105564391079976) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 14228062292) (lf 16040452263) (lf 16040452263)) (node (lf 14564384967) (lf 1044949473899970598) (lf 14564384967) (lf 14564384967)) (lf 3473717)) (node (node (lf 99516339626117) (lf 1035922480349102124) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575901) (lf 1103489670241091596) (lf 4362575901) (lf 4362575901)) (lf 53332287299617) (lf 3359091)) (node (node (lf 14966841503) (lf 12080414772) (lf 14966841503) (lf 14966841503)) (node (lf 127008023044291) (lf 134705745264708) (lf 127008023044291) (lf 127008023044291)) (lf 16040878283) (lf 119856096297018))) (node (node (node (lf 4630585349) (lf 8486457122796149047324) (lf 4630585349) (lf 4630585349)) (node (lf 2751766537) (lf 117660629778496) (lf 2751766537) (lf 2751766537)) (node (lf 132506252353743) (lf 6051225691885624573972) (lf 132506252353743) (lf 132506252353743)) (lf 1941725)) (node (node (lf 1695903) (lf 8855446054063609479208) (lf 1695903) (lf 1695903)) (node (lf 12148170915) (lf 131956025983066) (lf 12148170915) (lf 12148170915)) (node (lf 8120901717) (lf 7674728344649111994430) (lf 8120901717) (lf 8120901717)) (lf 3227975)) (node (node (lf 1319049) (lf 918833285130829876) (lf 1319049) (lf 1319049)) (node (lf 105565935485086) (lf 1103489671583268896) (lf 105565935485086) (lf 105565935485086)) (lf 6913040483) (lf 3473789)) (node (node (lf 12953329809) (lf 8855301946572114755638) (lf 12953329809) (lf 12953329809)) (node (lf 5973352457) (lf 134705745428568) (lf 5973352457) (lf 5973352457)) (lf 1648379043718479918) (lf 116557561659476))) (node (node (node (lf 73735) (lf 6641602578033813061672) (lf 73735) (lf 73735)) (node (lf 11745468587) (lf 954875279242330188) (lf 11745468587) (lf 11745468587)) (node (lf 14698586323) (lf 8191075029336124031002) (lf 14698586323) (lf 14698586323)) (lf 3162383)) (node (node (lf 10805715081) (lf 8855247897879028072492) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 134699302215688) (lf 1499191) (lf 1499191)) (node (lf 999920078253801626) (lf 8781623064364780814404) (lf 999920078253801626) (lf 999920078253801626)) (lf 3375445)) (node (node (lf 981871590655615114) (lf 8855301945472603127860) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5033730115) (lf 134701314867238) (lf 5033730115) (lf 5033730115)) (lf 13208400242012121219110) (lf 92367030124551)) (node (node (lf 15235113123) (lf 1008906380142968886) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 7305766411889671651336) (lf 42336231399437) (lf 42336231399437)) (lf 132507192074449) (lf 7084306414808068325404))) (node (node (node (lf 1663115) (lf 98967321215016) (lf 1663115) (lf 1663115)) (node (lf 129753983254668) (lf 8265105231896812109908) (lf 129753983254668) (lf 129753983254668)) (node (lf 117112149942421) (lf 7969759141945038684196) (lf 117112149942421) (lf 117112149942421)) (lf 3227943)) (node (node (lf 46732801122323) (lf 8486367059599694495788) (lf 46732801122323) (lf 46732801122323)) (node (lf 4362510377) (lf 1103492968507588616) (lf 4362510377) (lf 4362510377)) (lf 12913153249393756454942) (lf 3440993)) (node (node (lf 1302559) (lf 8486466143189543338036) (lf 1302559) (lf 1302559)) (node (lf 6778691653) (lf 134705073340464) (lf 6778691653) (lf 6778691653)) (lf 131407143297191) (lf 1008905281906409524)) (node (node (lf 99517413499013) (lf 1035940071326974010) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707854109071898132620) (lf 5903624713299868942348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023669) (lf 7527082315773431414812)))) (node (node (node (node (lf 1597573) (lf 7527136358968959959068) (lf 1597573) (lf 1597573)) (node (lf 1035927981128999074) (lf 918839885153534016) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 16040714443) (lf 7969732107153134878732) (lf 16040714443) (lf 16040714443)) (lf 8121147447)) (node (node (lf 253963) (lf 8855355982071061905448) (lf 253963) (lf 253963)) (node (lf 62125695672361) (lf 123159664394326) (lf 62125695672361) (lf 62125695672361)) (node (lf 16577716439) (lf 127554757722154) (lf 16577716439) (lf 16577716439)) (lf 3227961)) (node (node (lf 7822230220957683957892) (lf 7084369478396991160372) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564735) (lf 134705744805900) (lf 1564735) (lf 1564735)) (lf 1585320401054597152) (lf 3375481)) (node (node (lf 53330676293661) (lf 1080962874669400116) (lf 53330676293661) (lf 53330676293661)) (node (lf 126458200121538) (lf 1103496271203270726) (lf 126458200121538) (lf 126458200121538)) (lf 130857723248810) (lf 954868683447631936))) (node (node (node (lf 2483200005) (lf 8486466129995403804700) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 1008911877701107776) (lf 128104447402149) (lf 128104447402149)) (node (lf 132506252353681) (lf 6051252713483388846100) (lf 132506252353681) (lf 132506252353681)) (lf 3416479)) (node (node (lf 1140957193) (lf 11275108392) (lf 1140957193) (lf 1140957193)) (node (lf 819754100241744018) (lf 1035951067651424352) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101272279) (lf 7969885257028256448574) (lf 15101272279) (lf 15101272279)) (lf 3408201)) (node (node (lf 14563942549) (lf 98962757861428) (lf 14563942549) (lf 14563942549)) (node (lf 4362592305) (lf 134705744969760) (lf 4362592305) (lf 4362592305)) (lf 15504007363) (lf 100064886702087)) (node (node (lf 1335331) (lf 918834386253217846) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 134706148212846) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175194319) (lf 119856096378970))) (node (node (node (lf 9740061023700435124228) (lf 94569274638376) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055131685) (lf 117661435084876) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134467) (lf 8191210137324945391642) (lf 14430134467) (lf 14430134467)) (lf 3293455)) (node (node (lf 1204243) (lf 7084369473998944649260) (lf 1204243) (lf 1204243)) (node (lf 12282388647) (lf 16443572347) (lf 12282388647) (lf 12282388647)) (node (lf 14832853205) (lf 1044957172628963398) (lf 14832853205) (lf 14832853205)) (lf 3490133)) (node (node (lf 18143888236565) (lf 7896125296833490157620) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 1103500667102363686) (lf 14161584323) (lf 14161584323)) (lf 128108608643239) (lf 11275427880)) (node (node (lf 29140078370853) (lf 100063612010550) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724082885) (lf 7674728314962298044424) (lf 114912724082885) (lf 114912724082885)) (lf 132507124957392) (lf 756690507358601244))) (node (node (node (lf 81000833945388945089052676) (lf 819747499211669544) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 117661971955796) (lf 4228259887) (lf 4228259887)) (node (lf 9002984002601856041108) (lf 7674728330355460833316) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3408169)) (node (node (lf 10182981059645553156100) (lf 918828890037256236) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1405158271735988264) (lf 134705744773128) (lf 1405158271735988264) (lf 1405158271735988264)) (lf 123710025162959) (lf 3424613)) (node (node (lf 4228112411) (lf 981883681524891700) (lf 4228112411) (lf 4228112411)) (node (lf 116561924366530) (lf 1103489673596534846) (lf 116561924366530) (lf 116561924366530)) (lf 8781695141208057757862) (lf 12080021515)) (node (node (lf 810742502000967812) (lf 116556286296122) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5436465227) (lf 666609713886167052) (lf 5436465227) (lf 5436465227)) (lf 2023651) (lf 810733701544968220)))) (node (node (node (node (lf 1335443) (lf 8486367050803601473564) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 8486457142587358347328) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712209) (lf 7231979437793722482700) (lf 1712209) (lf 1712209)) (lf 16577650871)) (node (node (lf 1187979) (lf 8265096200508301541416) (lf 1187979) (lf 1187979)) (node (lf 91882494649641645491191848) (lf 126458199326806) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 53332287348821) (lf 891817184522125360) (lf 53332287348821) (lf 53332287348821)) (lf 3391803)) (node (node (lf 1761439) (lf 8043600170231632674868) (lf 1761439) (lf 1761439)) (node (lf 96111964126363120197550110) (lf 1103500665894404116) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 123709890896033) (lf 3473785)) (node (node (lf 10805829789) (lf 100063611666486) (lf 10805829789) (lf 10805829789)) (node (lf 5973270597) (lf 1103512763877933126) (lf 5973270597) (lf 5973270597)) (lf 1974509) (lf 1008911876090232843))) (node (node (node (lf 13221568645) (lf 123155772080156) (lf 13221568645) (lf 13221568645)) (node (lf 127554691580068) (lf 12885721152) (lf 127554691580068) (lf 127554691580068)) (node (lf 8855446076609906966672) (lf 1044943975133790228) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3178761)) (node (node (lf 3288473609) (lf 11275272232) (lf 3288473609) (lf 3288473609)) (node (lf 4094074901) (lf 15033368672) (lf 4094074901) (lf 4094074901)) (node (lf 52232909840411) (lf 1044953873557159998) (lf 52232909840411) (lf 52232909840411)) (lf 3195211)) (node (node (lf 1269787) (lf 12080070708) (lf 1269787) (lf 1269787)) (node (lf 4362575905) (lf 1103489671851704356) (lf 4362575905) (lf 4362575905)) (lf 55531981545509) (lf 819740903416971292)) (node (node (lf 11208532131) (lf 8265096208204882935862) (lf 11208532131) (lf 11208532131)) (node (lf 13893214411) (lf 7969687068957837836296) (lf 13893214411) (lf 13893214411)) (lf 16040911055) (lf 15033524320))) (node (node (node (lf 1138699) (lf 7822230227550390878248) (lf 1138699) (lf 1138699)) (node (lf 33538393350181) (lf 123158993305676) (lf 33538393350181) (lf 33538393350181)) (node (lf 1744981) (lf 7231979448788838760480) (lf 1744981) (lf 1744981)) (lf 3391773)) (node (node (lf 1269907) (lf 94566053527596) (lf 1269907) (lf 1269907)) (node (lf 16577388711) (lf 1103469878763061256) (lf 16577388711) (lf 16577388711)) (node (lf 15101305037) (lf 1044957173836922968) (lf 15101305037) (lf 15101305037)) (lf 3490135)) (node (node (lf 33537319477261) (lf 7896161325630509187124) (lf 33537319477261) (lf 33537319477261)) (node (lf 15235342531) (lf 1103490771766001706) (lf 15235342531) (lf 15235342531)) (lf 135805324288199) (lf 819754097556504628)) (node (node (lf 55528357404677) (lf 1080963974181027894) (lf 55528357404677) (lf 55528357404677)) (node (lf 121510062301381) (lf 7969885227341442498568) (lf 121510062301381) (lf 121510062301381)) (lf 974947) (lf 7527046286976412385308))) (node (node (node (lf 112710479126669) (lf 11274764328) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468971) (lf 1008922872817385556) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 1044953871812329508) (lf 52232775721031) (lf 52232775721031)) (lf 3457325)) (node (node (lf 99516339626131) (lf 116559775957036) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558541550665754) (lf 666609718919331852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1008928926708973726) (lf 3457383)) (node (node (lf 1319071) (lf 1008905279289163828) (lf 1319071) (lf 1319071)) (node (lf 954875284410613892) (lf 972881981371777086) (lf 954875284410613892) (lf 954875284410613892)) (lf 132506789404841) (lf 918834388870463542)) (node (node (lf 88859811084653856798556166) (lf 14630469690) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 7453151215494289850380) (lf 5302214727) (lf 5302214727)) (lf 1859763) (lf 98966515908636))))) (node (node (node (node (node (lf 286731) (lf 918820090991296540) (lf 286731) (lf 286731)) (node (lf 127004935774371) (lf 131949449314362) (lf 127004935774371) (lf 127004935774371)) (node (lf 7449862223) (lf 8781316788803793485836) (lf 7449862223) (lf 7449862223)) (lf 958565)) (node (node (lf 112711552966797) (lf 864783494143279144) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 1035944470581657684) (lf 12819226795) (lf 12819226795)) (node (lf 122610110881991) (lf 7969876236634862157862) (lf 122610110881991) (lf 122610110881991)) (lf 3309873)) (node (node (lf 12147925125) (lf 123156845821996) (lf 12147925125) (lf 12147925125)) (node (lf 4094124061) (lf 1103473177566429196) (lf 4094124061) (lf 4094124061)) (lf 53332690018385) (lf 3408241)) (node (node (lf 14966579355) (lf 1035926877187637300) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 1103500669115629636) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16108036264) (lf 12214255627))) (node (node (node (lf 872488965) (lf 112160655638556) (lf 872488965) (lf 872488965)) (node (lf 2751782921) (lf 8486466149786613104704) (lf 2751782921) (lf 2751782921)) (node (lf 101553901350691461298487312) (lf 1044953870201716748) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 208915397509180)) (node (node (lf 1433739) (lf 963862687287787560) (lf 1433739) (lf 1433739)) (node (lf 3959857203) (lf 14630551642) (lf 3959857203) (lf 3959857203)) (node (lf 8120901719) (lf 127557845057584) (lf 8120901719) (lf 8120901719)) (lf 3350935)) (node (node (lf 1319061) (lf 819754096281436212) (lf 1319061) (lf 1319061)) (node (lf 864796144030826654) (lf 1103472079396962336) (lf 864796144030826654) (lf 864796144030826654)) (lf 1013431976446263456) (lf 3391869)) (node (node (lf 15100813469) (lf 8043645207327418089526) (lf 15100813469) (lf 15100813469)) (node (lf 5973352517) (lf 134705745363024) (lf 5973352517) (lf 5973352517)) (lf 15906480301) (lf 12886040640))) (node (node (node (lf 13221666949) (lf 1080949680529866780) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 12885884992) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 6051252716781923729434) (lf 6107603027) (lf 6107603027)) (lf 3178765)) (node (node (lf 9731940489) (lf 8264952087519248678956) (lf 9731940489) (lf 9731940489)) (node (lf 134152566751380) (lf 131956831289446) (lf 134152566751380) (lf 134152566751380)) (node (lf 122610245001371) (lf 7969930296323065118788) (lf 122610245001371) (lf 122610245001371)) (lf 3490125)) (node (node (lf 120407194837147) (lf 8265006135112823734324) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953567392) (lf 1103500666968145956) (lf 12953567392) (lf 12953567392)) (lf 1892455) (lf 85771235917852)) (node (node (lf 12013854883) (lf 117659958689846) (lf 12013854883) (lf 12013854883)) (node (lf 14698504387) (lf 1044926382142177288) (lf 14698504387) (lf 14698504387)) (lf 202317723713616) (lf 6346436651858344083484))) (node (node (node (lf 1155211) (lf 8486313014205142695976) (lf 1155211) (lf 1155211)) (node (lf 129753983303844) (lf 126457528238156) (lf 129753983303844) (lf 129753983303844)) (node (lf 12544308434414017740820) (lf 1044953871543894048) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3195173)) (node (node (lf 1220629) (lf 8043645201829859950636) (lf 1220629) (lf 1220629)) (node (lf 4362526761) (lf 1103486371437723656) (lf 4362526761) (lf 4362526761)) (lf 8265136760400524181660) (lf 3277151)) (node (node (lf 990879889489084556) (lf 8043744285419708792884) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042021443) (lf 134703730999344) (lf 55531042021443) (lf 55531042021443)) (lf 127008828350631) (lf 954862086377865268)) (node (node (lf 99517413531813) (lf 105561169854522) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707854109071898132676) (lf 1044953869933281288) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 811091) (lf 6715425576528734748700)))) (node (node (node (node (lf 1138821) (lf 1080949679992553500) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 7896125303430559924288) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040730831) (lf 7969687071156861091852) (lf 16040730831) (lf 16040730831)) (lf 2007221)) (node (node (lf 7527046286980775231620) (lf 7822338313941447966760) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040583343) (lf 981902374564741206) (lf 16040583343) (lf 16040583343)) (node (lf 14430134471) (lf 1044953871946547238) (lf 14430134471) (lf 14430134471)) (lf 3522869)) (node (node (lf 117108525670533) (lf 1080958476622889004) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074925) (lf 1103490769752735756) (lf 4094074925) (lf 4094074925)) (lf 1585320401457315920) (lf 3391859)) (node (node (lf 1318945) (lf 8855473082258443518004) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 127556503167044) (lf 127008023109831) (lf 127008023109831)) (lf 16040878251) (lf 9329115194))) (node (node (node (lf 1409392645) (lf 954848890963263516) (lf 1409392645) (lf 1409392645)) (node (lf 3288670217) (lf 981890279936835648) (lf 3288670217) (lf 3288670217)) (node (lf 132506252353741) (lf 7010456383720266088468) (lf 132506252353741) (lf 132506252353741)) (lf 16376496348)) (node (node (lf 1695919) (lf 1008898683561574440) (lf 1695919) (lf 1695919)) (node (lf 12148170899) (lf 14630715482) (lf 12148170899) (lf 12148170899)) (node (lf 8120967257) (lf 7969876249829001691198) (lf 8120967257) (lf 8120967257)) (lf 3260743)) (node (node (lf 1777825) (lf 954862082686664756) (lf 1777825) (lf 1777825)) (node (lf 864796144030826654) (lf 1103490771094913056) (lf 864796144030826654) (lf 864796144030826654)) (lf 6778806339) (lf 3506557)) (node (node (lf 15100813457) (lf 864791192066850870) (lf 15100813457) (lf 15100813457)) (node (lf 1477229061658427460) (lf 127557845344344) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 13503521126143398363182) (lf 1008923973604081750))) (node (node (node (lf 319495) (lf 7084324435803647606824) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 116561923440716) (lf 11611234467) (lf 11611234467)) (node (lf 14295916739) (lf 7969741122048971030554) (lf 14295916739) (lf 14295916739)) (lf 3211535)) (node (node (lf 14026940553) (lf 810742498980167724) (lf 14026940553) (lf 14026940553)) (node (lf 4228309031) (lf 134700107522068) (lf 4228309031) (lf 4228309031)) (node (lf 990912328639266970) (lf 7969930297422576746566) (lf 990912328639266970) (lf 990912328639266970)) (lf 3391829)) (node (node (lf 981870491076804746) (lf 864790092555223092) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5033746499) (lf 1103489671985922086) (lf 5033746499) (lf 5033746499)) (lf 13208400238163494748198) (lf 92367030124555)) (node (node (lf 8338730055520019054755) (lf 123157516910646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 7674701293364533772296) (lf 44535388872717) (lf 44535388872717)) (lf 132507057856721) (lf 7895963154052764991516))) (node (node (node (lf 1155085) (lf 7084369471799921393704) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 963886875201421396) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 972867685371478052) (lf 121510330671253) (lf 121510330671253)) (lf 3260711)) (node (node (lf 46731190509573) (lf 8855301941074556616748) (lf 46731190509573) (lf 46731190509573)) (node (lf 8120705077) (lf 1103496267042521096) (lf 8120705077) (lf 8120705077)) (lf 12913153249393488019486) (lf 3490145)) (node (node (lf 2214846491) (lf 8855401024664405458996) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 16443572272) (lf 55531042086981) (lf 55531042086981)) (lf 135805189808295) (lf 98964099989515)) (node (node (lf 810742502202319010) (lf 112158239719482) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8707854107422429315212) (lf 6051198665889813790732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007267) (lf 7822230220953321111580)))) (node (node (node (node (lf 1204363) (lf 7822284264148849655836) (lf 1204363) (lf 1204363)) (node (lf 1035927981531660455) (lf 112163071557696) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14966972615) (lf 7969759128750899150860) (lf 14966972615) (lf 14966972615)) (lf 7986798679)) (node (node (lf 647199) (lf 918826691014000680) (lf 647199) (lf 647199)) (node (lf 62126769446957) (lf 117655798054998) (lf 62126769446957) (lf 62126769446957)) (node (lf 16577650887) (lf 1044939578563608618) (lf 16577650887) (lf 16577650887)) (lf 3277113)) (node (node (lf 1499283) (lf 7527091336166825705524) (lf 1499283) (lf 1499283)) (node (lf 35738356244535) (lf 1103489670777962516) (lf 35738356244535) (lf 35738356244535)) (lf 123710025179345) (lf 3408249)) (node (node (lf 10625612834976808796176) (lf 131953475846196) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 126458200178887) (lf 1103500669249847366) (lf 126458200178887) (lf 126458200178887)) (lf 130857723052202) (lf 963875882702389312))) (node (node (node (lf 4630683653) (lf 963856090218020892) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402121) (lf 123158187999296) (lf 128104447402121) (lf 128104447402121)) (node (lf 1080987069898670284) (lf 7010483405318030360596) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3482023)) (node (node (lf 3288473613) (lf 126455112319016) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 126458870415456) (lf 1482805) (lf 1482805)) (node (lf 15101272277) (lf 7969930293024530235454) (lf 15101272277) (lf 15101272277)) (lf 3457353)) (node (node (lf 14563844233) (lf 1035926877187293236) (lf 14563844233) (lf 14563844233)) (node (lf 4362592289) (lf 1103473179177041956) (lf 4362592289) (lf 4362592289)) (lf 15504007331) (lf 756690508633669660)) (node (node (lf 2617548835) (lf 8486421108292781178934) (lf 2617548835) (lf 2617548835)) (node (lf 12175202411205714526218) (lf 5460866824533992112136) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16175194287) (lf 119856096542810))) (node (node (node (lf 11342520453) (lf 6715425583125804515368) (lf 11342520453) (lf 11342520453)) (node (lf 33538393350187) (lf 981896877006602316) (lf 33538393350187) (lf 33538393350187)) (node (lf 14430134419) (lf 1044949473094664218) (lf 14430134419) (lf 14430134419)) (lf 3326223)) (node (node (lf 1220755) (lf 819749698234925100) (lf 1220755) (lf 1220755)) (node (lf 12819292327) (lf 1103458883646619656) (lf 12819292327) (lf 12819292327)) (node (lf 14832853197) (lf 1044949476315889738) (lf 14832853197) (lf 14832853197)) (lf 3359063)) (node (node (lf 18143888236557) (lf 8486421107193269551156) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 134705745018918) (lf 15235326147) (lf 15235326147)) (lf 135805726957799) (lf 810742500255236140)) (node (node (lf 55528357437477) (lf 12214632502) (lf 55528357437477) (lf 55528357437477)) (node (lf 121510062301387) (lf 7969876220142187741192) (lf 121510062301387) (lf 121510062301387)) (lf 132506990739664) (lf 6641602571436743295004))) (node (node (node (lf 81000834017446539126980612) (lf 100066832859176) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 8486484175180238897236) (lf 7449485359) (lf 7449485359)) (node (lf 9003002017000365523092) (lf 1044943976207532068) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162411)) (node (node (lf 10537312403) (lf 112161729380396) (lf 10537312403) (lf 10537312403)) (node (lf 1405189058061565992) (lf 1103512759717183496) (lf 1405189058061565992) (lf 1405189058061565992)) (lf 123710025162911) (lf 3457381)) (node (node (lf 6375596059) (lf 8486484157588052852788) (lf 6375596059) (lf 6375596059)) (node (lf 954875284410613892) (lf 1103490773108179006) (lf 954875284410613892) (lf 954875284410613892)) (lf 9076843046387410583718) (lf 12080734260)) (node (node (lf 810742502202318980) (lf 14227767354) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5436465223) (lf 7010429357724455305228) (lf 5436465223) (lf 5436465223)) (lf 2023635) (lf 8486313007608072929308)))) (node (node (node (node (lf 1597587) (lf 864776898415689756) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 954868682172563520) (lf 2751782949) (lf 2751782949)) (node (lf 6510223437) (lf 7674701295563557027852) (lf 6510223437) (lf 6510223437)) (lf 135805122822326)) (node (node (lf 1302673) (lf 954855486690852904) (lf 1302673) (lf 1302673)) (node (lf 91882494582086001678942224) (lf 1080981566367072342) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5973401685) (lf 972881979022753840) (lf 5973401685) (lf 5973401685)) (lf 3522875)) (node (node (lf 1761463) (lf 8264961099116549947444) (lf 1761463) (lf 1761463)) (node (lf 11732417495893935505438) (lf 134705744871444) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 123709622460577) (lf 3506553)) (node (node (lf 12953329823) (lf 12214288438) (lf 12953329823) (lf 12953329823)) (node (lf 4765294601) (lf 1103496271471706186) (lf 4765294601) (lf 4765294601)) (lf 1941709) (lf 1008911878976176192))) (node (node (node (lf 10000375941) (lf 85769960849436) (lf 10000375941) (lf 10000375941)) (node (lf 1044928033423917192) (lf 1035933475465379904) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1080987069898670224) (lf 8191291198819703324692) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3211529)) (node (node (lf 5435957257) (lf 7084360466799689891884) (lf 5435957257) (lf 5435957257)) (node (lf 3557072917) (lf 126451891093604) (lf 3557072917) (lf 3557072917)) (node (lf 12765696389844703002698) (lf 1044957172092092478) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3244363)) (node (node (lf 50031738724379) (lf 7527136372163099492404) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362477601) (lf 1103490771363348516) (lf 4362477601) (lf 4362477601)) (lf 1603345245797105732) (lf 864776899690758172)) (node (node (lf 11476967587) (lf 8486457137089800208438) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 1044925282630533128) (lf 120410282221763) (lf 120410282221763)) (lf 16040911023) (lf 9329115236))) (node (node (node (lf 106507) (lf 7896017203845363302440) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 1035940071327170636) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734814781461) (lf 7305766425083811184672) (lf 46734814781461) (lf 46734814781461)) (lf 3490077)) (node (node (lf 1466515) (lf 11543199788) (lf 1466515) (lf 1466515)) (node (lf 1107989974220161190) (lf 1103472077786349576) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101304989) (lf 1071984269159415896) (lf 15101304989) (lf 15101304989)) (lf 3359067)) (node (node (lf 10478020867438799962132) (lf 8265096207105371308084) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 14161633475) (lf 1103496269324222506) (lf 14161633475) (lf 14161633475)) (lf 135805324288167) (lf 98965375107124)) (node (node (lf 88253503491431971867082756) (lf 12214796342) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130306155323589) (lf 1044943974328483848) (lf 130306155323589) (lf 130306155323589)) (lf 974931) (lf 7822194192156302082076))) (node (node (node (lf 112711552868493) (lf 7527136365566029725736) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 123159530176596) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 1044957170347261988) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178801)) (node (node (lf 117110136283283) (lf 963864886311043116) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178115550791936065562) (lf 1103466580496564236) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1008928926708908190) (lf 3260783)) (node (node (lf 12819112095) (lf 8486511179185817124916) (lf 12819112095) (lf 12819112095)) (node (lf 116561924366468) (lf 134705745215550) (lf 116561924366468) (lf 116561924366468)) (lf 16108036326) (lf 954863185889493046)) (node (node (lf 88859811120682653817520134) (lf 15033172026) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6375989323) (lf 7674512144379207122956) (lf 6375989323) (lf 6375989323)) (lf 1728691) (lf 819740897981153308))))) (node (node (node (node (node (lf 548875) (lf 954848888547131420) (lf 548875) (lf 548875)) (node (lf 100617059377319) (lf 16107044922) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027448523) (lf 5903651734897633214476) (lf 14027448523) (lf 14027448523)) (lf 958549)) (node (node (lf 6346382602072256233604) (lf 8486367057400671240232) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 126458065109076) (lf 16040452267) (lf 16040452267)) (node (lf 14967054551) (lf 7674737338654227218470) (lf 14967054551) (lf 14967054551)) (lf 3375413)) (node (node (lf 14295408773) (lf 94566053871660) (lf 14295408773) (lf 14295408773)) (node (lf 4362575925) (lf 134699570036748) (lf 4362575925) (lf 4362575925)) (lf 53332690018337) (lf 3457393)) (node (node (lf 1564831) (lf 1080962874132430900) (lf 1564831) (lf 1564831)) (node (lf 118211393151171) (lf 972885279906660420) (lf 118211393151171) (lf 118211393151171)) (lf 16040960227) (lf 12214951990))) (node (node (node (lf 1409359877) (lf 7896161312436369653788) (lf 1409359877) (lf 1409359877)) (node (lf 3288670245) (lf 8855401031261475225664) (lf 3288670245) (lf 3288670245)) (node (lf 123709085573325) (lf 1044957168736649228) (lf 123709085573325) (lf 123709085573325)) (lf 2007277)) (node (node (lf 1695883) (lf 117659019165736) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 1035947769116541018) (lf 3959873587) (lf 3959873587)) (node (lf 6510288981) (lf 127558247759920) (lf 6510288981) (lf 6510288981)) (lf 3547567)) (node (node (lf 1220745) (lf 100067638165556) (lf 1220745) (lf 1220745)) (node (lf 105565935550638) (lf 134700912214048) (lf 105565935550638) (lf 105565935550638)) (lf 1013430876934635680) (lf 3416479)) (node (node (lf 106113677893777) (lf 864791190724673590) (lf 106113677893777) (lf 106113677893777)) (node (lf 5436383241) (lf 1103512764549021776) (lf 5436383241) (lf 5436383241)) (lf 1957999) (lf 963886877818667092))) (node (node (node (lf 13221798021) (lf 131951865233436) (lf 13221798021) (lf 13221798021)) (node (lf 10994466657705893576714) (lf 8486457149184428113996) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6107619411) (lf 7010483408616565243930) (lf 6107619411) (lf 6107619411)) (lf 3195149)) (node (node (lf 10805715085) (lf 810742497637990444) (lf 10805715085) (lf 10805715085)) (node (lf 1098977826827436180) (lf 15436021862) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 999920078253867210) (lf 1044949475913236548) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178833)) (node (node (lf 711654513434574986) (lf 864790091213045812) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1581216) (lf 134705745002532) (lf 1581216) (lf 1581216)) (lf 61029808136231) (lf 85771236081692)) (node (node (lf 15235080355) (lf 981884782378696758) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 127552476020744) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 202317723713584) (lf 6641584557038233780252))) (node (node (node (lf 1269899) (lf 8855247895680004816936) (lf 1269899) (lf 1269899)) (node (lf 129753983303820) (lf 1080976068808933452) (lf 129753983303820) (lf 129753983303820)) (node (lf 12544308436063486509076) (lf 1044957170078826528) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3162407)) (node (node (lf 29139004465171) (lf 8265006130714777223212) (lf 29139004465171) (lf 29139004465171)) (node (lf 8120705079) (lf 1103489669972656136) (lf 8120705079) (lf 8120705079)) (lf 1826911) (lf 3318163)) (node (node (lf 990878240020267148) (lf 8265105214304626065460) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5704884293) (lf 134704133701680) (lf 5704884293) (lf 5704884293)) (lf 135805726941383) (lf 963869285632622644)) (node (node (lf 95119098552453) (lf 12885426234) (lf 95119098552453) (lf 95119098552453)) (node (lf 8117504253868195217548) (lf 1044957168468213768) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 811059) (lf 810733698726395932)))) (node (node (node (node (lf 1204357) (lf 85769960505372) (lf 1204357) (lf 1204357)) (node (lf 819750800968704162) (lf 918839883811356736) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 13893198023) (lf 6051252709085342334988) (lf 13893198023) (lf 13893198023)) (lf 8121147495)) (node (node (lf 253969) (lf 8265060171711282511912) (lf 253969) (lf 253969)) (node (lf 1071961176664260774) (lf 1008923970986836054) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804653068487) (lf 1044957170481479718) (lf 135804653068487) (lf 135804653068487)) (lf 3178809)) (node (node (lf 117110136348821) (lf 11543707692) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074909) (lf 1103496267310956556) (lf 4094074909) (lf 4094074909)) (lf 1585320401457315872) (lf 3506547)) (node (node (lf 53328528793629) (lf 1035926878395613236) (lf 53328528793629) (lf 53328528793629)) (node (lf 117661570228418) (lf 1103512763743715396) (lf 117661570228418) (lf 117661570228418)) (lf 16040681643) (lf 475147))) (node (node (node (lf 2483134469) (lf 116558702215196) (lf 2483134469) (lf 2483134469)) (node (lf 10920688686960707141640) (lf 119859653066816) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 123709085556881) (lf 7969687075554907602964) (lf 123709085556881) (lf 123709085556881)) (lf 3195139)) (node (node (lf 927837191354318986) (lf 123156577386536) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12282388643) (lf 123153356193888) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509781) (lf 1044942878440718398) (lf 123709622509781) (lf 123709622509781)) (lf 3293511)) (node (node (lf 1777801) (lf 963869282075623476) (lf 1777801) (lf 1777801)) (node (lf 105015575691422) (lf 1103496268653133856) (lf 105015575691422) (lf 105015575691422)) (lf 6778806307) (lf 3539325)) (node (node (lf 15101075617) (lf 105565330604086) (lf 15101075617) (lf 15101075617)) (node (lf 1477229061658411016) (lf 1103512765085892696) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 1648378493358686254) (lf 117657073287254))) (node (node (node (lf 581639) (lf 8043555127638289121320) (lf 581639) (lf 581639)) (node (lf 783720904639398026) (lf 963882477154910284) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916691) (lf 127553683980314) (lf 14295916691) (lf 14295916691)) (lf 3244303)) (node (node (lf 14027071633) (lf 98967589650476) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841255) (lf 134700912828448) (lf 105015642841255) (lf 105015642841255)) (node (lf 999919527894007962) (lf 1044949476047454278) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424597)) (node (node (lf 981871590588432522) (lf 105565196386356) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13356277955) (lf 1103490771497566246) (lf 13356277955) (lf 13356277955)) (lf 131407277777123) (lf 92368305848360)) (node (node (lf 1351717) (lf 1035927976699265078) (lf 1351717) (lf 1351717)) (node (lf 1495239061920104516) (lf 7969849198544423469064) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 132507124990184) (lf 756690506016423964))) (node (node (node (lf 42334217805837) (lf 8264961092519480180776) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 8486466160781729382484) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406084) (lf 127554355068964) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3309863)) (node (node (lf 46732801187861) (lf 864785694508711980) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120606761) (lf 1103500665089097736) (lf 8120606761) (lf 8120606761)) (lf 12913148743045081579550) (lf 3514795)) (node (node (lf 4228128799) (lf 963869284357554228) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289283) (lf 15570264112) (lf 117111747289283) (lf 117111747289283)) (lf 9076870068535266394310) (lf 98965375615028)) (node (node (lf 774711505958748292) (lf 13690830906) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8707854109071898083468) (lf 6124985642184786214924) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007251) (lf 7896017197248293535772)))) (node (node (node (node (lf 1335435) (lf 7896071240443822080028) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652258) (lf 7896161332227578953792) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16040714439) (lf 972854491231944716) (lf 16040714439) (lf 16040714439)) (lf 16577781975)) (node (node (lf 647215) (lf 112161460944936) (lf 647215) (lf 647215)) (node (lf 62126769446953) (lf 14362116182) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002144061571270) (lf 8191291210914331230250) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309881)) (node (node (lf 1761427) (lf 7822239241346715402292) (lf 1761427) (lf 1761427)) (node (lf 35738356244527) (lf 1103490770289606676) (lf 35738356244527) (lf 35738356244527)) (lf 123710025179297) (lf 3424633)) (node (node (lf 10625756967207516225552) (lf 12080578612) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1035945575865442498) (lf 134705745281094) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 129757540335786) (lf 981890281211904064))) (node (node (node (lf 9463472261) (lf 117658213859356) (lf 9463472261) (lf 9463472261)) (node (lf 128104447385737) (lf 1035933474257403968) (lf 128104447385737) (lf 128104447385737)) (node (lf 1008921229322190992) (lf 127553281327124) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3514795)) (node (node (lf 5435957261) (lf 1080956277599633448) (lf 5435957261) (lf 5435957261)) (node (lf 3557187621) (lf 1080987063925211232) (lf 3557187621) (lf 3557187621)) (node (lf 123159866687700) (lf 8191291221909447508030) (lf 123159866687700) (lf 123159866687700)) (lf 3490121)) (node (node (lf 14563942537) (lf 1080962874132086836) (lf 14563942537) (lf 14563942537)) (node (lf 35738356162593) (lf 134701180649508) (lf 35738356162593) (lf 35738356162593)) (lf 1859779) (lf 774704907143184412)) (node (node (lf 2885984291) (lf 918834387595395126) (lf 2885984291) (lf 2885984291)) (node (lf 12175256455500821782538) (lf 1044916486537379848) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 132507192058063) (lf 14630871130))) (node (node (node (lf 11342585993) (lf 7084360464600666636328) (lf 11342585993) (lf 11342585993)) (node (lf 26941055131661) (lf 1008918473428697164) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 891800691847594016) (lf 14698569923) (lf 14698569923)) (lf 3195157)) (node (node (lf 10403094675) (lf 864785690750566444) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 1103463281693196296) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832853149) (lf 1044953874765119568) (lf 14832853149) (lf 14832853149)) (lf 3408215)) (node (node (lf 15944730714125) (lf 918833288083767348) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 1103512761730449446) (lf 13624729795) (lf 13624729795)) (lf 131407277777095) (lf 94567328596012)) (node (node (lf 55528894308389) (lf 1035927977907241014) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912724082829) (lf 1044942874816839688) (lf 114912724082829) (lf 114912724082829)) (lf 974965) (lf 774704901707366428))) (node (node (node (lf 81000834017453136398098442) (lf 864783491727310888) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3154468903) (lf 981901275053113428) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834291348) (lf 8191291207615796346916) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195179)) (node (node (lf 12147925139) (lf 8265096202707324796972) (lf 12147925139) (lf 12147925139)) (node (lf 1405189058732671016) (lf 666609718516678668) (lf 1405189058732671016) (lf 1405189058732671016)) (lf 1008928926708973774) (lf 3506533)) (node (node (lf 6375858207) (lf 981883682867068980) (lf 6375858207) (lf 6375858207)) (node (lf 112163408068740) (lf 1103496270666399806) (lf 112163408068740) (lf 112163408068740)) (lf 9076870068535266164902) (lf 100064886734902)) (node (node (lf 1368103) (lf 14362001466) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 7231790286609372577804) (lf 6376005711) (lf 6376005711)) (lf 2023603) (lf 8855247889082935050268)))) (node (node (node (node (lf 1597603) (lf 105563585773596) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 116561118134336) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965261) (lf 8191210129628363997196) (lf 7583965261) (lf 7583965261)) (lf 1693419988264583256)) (node (node (lf 1433745) (lf 954855488033030184) (lf 1433745) (lf 1433745)) (node (lf 91882494649641645491159056) (lf 131955757547606) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526426882133) (lf 127556100014128) (lf 66526426882133) (lf 66526426882133)) (lf 3244351)) (node (node (lf 12282224787) (lf 819754094939258932) (lf 12282224787) (lf 12282224787)) (node (lf 11732417495893667069982) (lf 1103469879971020826) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1013431976714764496) (lf 3187075)) (node (node (lf 15100813471) (lf 7527136373262611120182) (lf 15100813471) (lf 15100813471)) (node (lf 5973352519) (lf 1103500669518282826) (lf 5973352519) (lf 5973352519)) (lf 1941677) (lf 105561169854475))) (node (node (node (lf 11074117765) (lf 10469802012) (lf 11074117765) (lf 11074117765)) (node (lf 127554691580040) (lf 126456722931776) (lf 127554691580040) (lf 127554691580040)) (node (lf 1080987069898653840) (lf 1044949472692011028) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3227913)) (node (node (lf 3288604689) (lf 7822230229749414133804) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025196665124454420) (lf 131949449314404) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12765696389844703002650) (lf 7674737355146901635140) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3342667)) (node (node (lf 50031738740763) (lf 7822284277342989189172) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953567392) (lf 1103492970386636836) (lf 12953567392) (lf 12953567392)) (lf 1603345245797105700) (lf 954848892238331932)) (node (node (lf 12013838499) (lf 954863184614424630) (lf 12013838499) (lf 12013838499)) (node (lf 13758980291) (lf 7231871349203642138632) (lf 13758980291) (lf 13758980291)) (lf 1080995317645164718) (lf 1138788))) (node (node (node (lf 221195) (lf 8043591156435308150824) (lf 221195) (lf 221195)) (node (lf 11068316686594672508964) (lf 1080976068271964236) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 48933972254741) (lf 7969849211738563002400) (lf 48933972254741) (lf 48933972254741)) (lf 3178785)) (node (node (lf 1728659) (lf 7527136367765052981292) (lf 1728659) (lf 1728659)) (node (lf 4362526773) (lf 1103473177297993736) (lf 4362526773) (lf 4362526773)) (node (lf 14832804045) (lf 1071984269562069086) (lf 14832804045) (lf 14832804045)) (lf 3391835)) (node (node (lf 86322065875085) (lf 8486457135990288580660) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 134702925594672) (lf 15235375299) (lf 15235375299)) (lf 128108608413863) (lf 864790088797028359)) (node (node (lf 95119098552483) (lf 918839882200645690) (lf 95119098552483) (lf 95119098552483)) (node (lf 114912724033677) (lf 7969930263337716285448) (lf 114912724033677) (lf 114912724033677)) (lf 1007715) (lf 8264916049926136627228))) (node (node (node (lf 95118293049477) (lf 7822284270745919422504) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 1080980466318475348) (lf 7449468967) (lf 7449468967)) (node (lf 12618104422856315822162) (lf 127554489286694) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3211569)) (node (node (lf 10537312389) (lf 117659287601196) (lf 10537312389) (lf 10537312389)) (node (lf 4362575931) (lf 1103469879031496716) (lf 4362575931) (lf 4362575931)) (lf 1008928926440472734) (lf 3285391)) (node (node (lf 14966595743) (lf 8855446060660679245876) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 127556100513854) (lf 1630279) (lf 1630279)) (lf 131957033582760) (lf 981884783653765174)) (node (node (lf 88859811120685952419553286) (lf 819258) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731147) (lf 7969660049559096819724) (lf 7449731147) (lf 7449731147)) (lf 1108019663920054450) (lf 819740902141902876))))))
set_option maxRecDepth 524288 in
private def p24863 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe16027838483fb01340fe4201809a08020fdc04d03f507fe02681fe8767018c1d943b780c60eda039c05d00e501de02e8076857f182415f44678c0e119a232c60708c9118e30384628493018412443b980c60ee2260c621098112fe31084be85fb188c17e42fb8c460bea230c60708c1150e30285428a7b181429e453f8c0a14fa36cc7190db11b0638c86f28d731c9c360465b8e4e196a349c7110d25192e38f864a8d4f1c7c35c469d8d4e1a72346c6a70d191bb637786ec8dc31bbc37046db8dde1b6a369c6ef0da51b1637786c48d6f1bbc35b465d8dde197237dc7090df51b0e38486c28d6b1c2435a46f58e121bd2317c7310c5d1a9635287028dcf1b9c38046978dce1a5a372c6ff0dc91a5637f86948cc71bfc331400b8e42002a332c7210cc9189639786248e1f1cb4312470b8e5618922f4c70f0bd118be38585e8801718bc0054da98172012c6d44dc1809a370269ac4e11a6936862048da09b4b18846d24d3180d234c2681c0cd1a05344e0678d12878f01ac1e3408d80ca0232045c06501150b1e30682c6849f01a41274cf580d233d2238c60b08e102260328088810f019404344778c1611da239c60b08e511be305846e88eb182c23a42c58c1a0b12164c60d059105260338148828f019c0a3414d80ce053268ec3571a39375e0668d0c8ceb19d41234da99b52014a6eac5370041374e2ce862c8cf71c2433d4d69817635a233fc273017e0cdc14c46778cfe19da6e8c01f03e5373e28e843c9ab705fc28046a389fa13fc34fc451099919ae37386a2863709f402681730636356c33587110d3d1afe35286be92030074007837891cb230c48082ed11c937360bd80ae9b9706ec0f74dc9846a01626b1cd63049136fe0268dbe8ca300dc2bd80588133194404c4dc7881602ba6bfcd7f00e9371610c80589a5b012c6964dc3869e122c1c746858d0a02626e0c2771ab51aee39086ba9b7f0b341004dbd8966149a6ddc1af068936e620585008d43009403a431d8132194437f86a106660c726dbc50309d934b6111829f1a5a356a32ac6550131192e325809883eb07d40fd470d8e4e1c342f44db58096087c014805286370be418d4db38c7e1a026d8c337053d36be08081688d0b1a140ff4dad83e236ae0de82668d631a943584d7f9afe0262326c64d013136a633081949b4f18fc324424585f209126d2c44709d212fa6d1c06104891a6e393869a9b43157c1ca4d9f835e149a6cec12d092d34ae09283428c6f18dc36946df8e4e1b7a38bc7190e2d194e32980988d9b1c9c36646758cea34ac14c4d9b840e0b726ccc20b05b9365e21685d09b2b060c1974d9386260d0234cc1a302d118e617d86390d313646095823e9b1f10340574d8d883213f26b1c0991ac619da6a8c0371aa1362e388866a8cc3198431fc7110c7d35a602682231ad1362639886989aaf02ac19746478e42191a14ecd570539361e690853e8e531ca43124d858e4219da342c6850cd5360e0d483469aef01346bb4d8186d2348a6bfc64b0e3e19126bec12b068d35ee05a825d0539193e32780988d571c443554d7984c607ca6bbc1b903f535d60128d7381663552686c0391a1935c603882991adf191c33fc7210cfd35b60358407015d35ae05f833d1ab11a16388864e8c6318c43424d5580a602646aa863a8cb31bfc32c4d5d83460d1a333cd5d0ccd35a601380529acf0cf414c4d658e3e199a354c71f0d51358e390864c9abf02fc6af4d61809a088419e81f9032a199c38f865e9abf065404c8d550cbd052e033814a9abb1c7c31d46578e42195a0eec2bd00660772337c6310cdd07d633780990c62194a0f6c1ed002207d20a7c067029d356e0dc81f8829f036c0a74d598532355e04c867d1aab1c7c3254d53813e0cba383c2890376083a31ac6350e0d340601d8d009aa3031402c432980ce053a193c32901520c9a6a7c1af068d35360e281c70bfd01ee271807a8c6f18dc38e4d4b8c1618b26a4c60f0c3d351e30f86031a8b18cc38a4d43820234ee3068d3a9a83033c0d846398c721c8e39186249a7f1c942864d3d8c2a0e0c23e4d3b85520b1269cc50f0e4b1ba4319c6330e4a189269bc03f03dd34d60d0810302c534ce30584490962138408184708d9f1c6436746dd819e0d1a36ac7310db91a2639886d4834f1c64344407b834e01ec0b24d31850a093a375c59d09aa0f041f2443f8c3e143438b87190dd510d621a80a1087d34be303849d08861182684c3571a110b0e30682c29a5b199c695c71f0cf934a61cf8bdc9a4f0e4430b838e8ab715442ad85fe9a4b029c0104d238c0a150c690c6250de61c643944d1f837e07042ff4d1d881e0e3a68dc419015d346626d83ea884b0fcc2124d17803a0d4c1aa8113058217fa371c71f0dc534562d2862c9a271464688c40b0879343e05481b09a1b08dc02c4d0b81ee078c0104d0980d6103c1e34d078a3618b267dc06b06a233ea682c40909f70d3c1c844f789f602ac27b4d03881210f2680c0cd00b133fe0bf851919fb102c27e4cfb87a6101c1e34cf988120e3a67bc4e30c5933d60e1824e99e71c54378c7270de133c6312867b0e121caa677c4db0c5933b62b58ce699d71134227802099d30a542e44ce783860a0c10b4ce1894210746704ce5894a12b4510461f8c06187a671c41f08462962670c3830759) (q (ReplayFast.packedGroup 6 0x19c31c84b3025204b439b82a7064a016c18b86cb027a197218bc0670e761de43c0813d0326311a02dc2a70e6e00540518639025a04bc0948123096212cc243862f0eee01ac032805b00ce3ab41a1873b0e661df43bc813d03260c5c18c8c29180e31246258bb905e203b41fe8d7286871e0c153c62f0e921ddc31c8129054e1cdc0968623060a04f41a183130e7d0a9e15082a7054a0b143ad473f85f61a7430186248e6f00540518639024604a424c869f0c5e1ddc3bf8741060a184c171876905921ecc0e78ea68c7318e4051801502461a7c3db47358f1230d40ab8c108c7318e434bc7830f0d18e66a786388cbb30b462346398662028c00a81230cba3954317877700ca019c1a3812b0e6a04f431c877d1d6630bc6068bbb01de03b4059873705e6014c34b86428e6f029400b8067043208941078c4c8c73005405181231caa1cd4153813d060a180c3118d930c711cd639d87430e7e12a430982e305d21ce439a82c9039e07943a2873706063a9a32ec0a3014a0cbc32e4797887a0faa32ec1250686197408487608cbb028c00a81230d3e1cf409280e50c0618bc3bb86230f061cec3be8779060a04f4222870f0cba1b840ae84bf0326139c29087808f070b9c3d2473d8efe0b9c3cb46cb85ce1cf234fc06b00ce1a7a317c7831d6a3abc75a87830c06005405181231a661ddc31180a500ca019c19281a31d6205840b280e50202135c317877d0eb61e043bf8445060212a4724462f8c06188c0358069054e184c17187650ed61da422284a908c61b2c31785290b2d3abe7578eb783460d0a75ac06500ce18ac0b2812502cd3abe03580690ec204047574eb38efa12a43c04eb180ca019c26e81a502c91d863b0877905da1d6a3b0c2e705c61d82756c79d062a1e023c1c06500ce3ab40d1812502ce18ac3c187a100d601a416f876f1d5f0b142fd85969d5b0194033816102021e0c3b782df068e1e82755c63708c51dde05180a5065e1dda724ce490e513aa672f84609d4f180c30f87151d4b1bc431985df0a7d1dde1a08776985b30b40ac8c0a8f13054c0aa8bf48eef1e343c482e70eed3a8e14181c304212276020808a911b22741b4888c839307240e585fe9d43018413786529d3f06ec119821098b70ffc1a685470709314662d815518a13a7603183fd0c953a6e08282c89d3314142764e978306051a74ac17d015d3a4e20b83949d233a445e3822518fd3a46110822d17893a3e1b58d22891f114c247835b0bfd3a3606780c717f901c66d380709d1701a414280ae9d1316742c94e87808e00826d1c5330c3217fa33bc26f053219dc6d1424784de06dc12982469d0b170c14f4e838302036c0914e81890a39fe20a83949cd3103c7344e7d89c602140b44e7b861e2042403c8070616278273cc52b0a7d39de221849b08c539d608082c49b1313846c44e7382120b12738c4d908dd39be06b81469cdb112c2374e6b8b3618b2734c35707210df6022837686e70dcc009837c9ccf1c2c31a85c89ccb03240454e63808239861ec835106e9397e369870e9cbb134c22584709cb71b34378853d0bca118272cc44b08e9395e22484729cab11242384e5385520b1a728c60d0c59393e27384c89c9b13541e084c69c971ba42864e498d9e118a723c285065539160f28e109c87043423a4e418896131a71fc5eb0c5938f608782c69b13040c23842fd8e460a946c482fc898311142604d95850a3652002c04d0d5e1aac337864f000a07ea71dc06307fe192a03dc4e300f602bc03281649c7313542664e3780820222702c0cf1c0938d60bf80cf1b8d38ce30681f09c6314c42c84e2f89ba05a2716c037011138ae0c080db028d38a62d283ec9c4f03840a34e25866e05bc6d44e2388a2134427884c69c43048c24381389bab07b40f782ab0589052e0a3814b01c6131a2b3c5391ba915862b085670bfd352e26f8d4a9c3f13843164e1d86b60d642ff4d6380c209e417c8d629c3710241c84e1989c2059270bc44908dd38560be832a9b6b06d46da866703f1384e20b83909c230aa41614e0f882a0e5a706c187015d382e6d380729c1316742cb4e07859a3702702c5190361380e26f862c9a37062c68d4e018b7e37fe29885969bfb16cc0574dfb81aa048a6fcc02700a537de2a283909beb00e402c4df386a60de26f4c4151bd137c61a7838e9bdf0b6416885fe9a370a3468d4deb882a37aa6f6c59b0b2d37ae24883949bd30d3c6f04de785960cba6f2c3cd00e5378e26f84709bc312441c74ddf881210da6eec5cd0c59376e1a783749bb3007c1bb4dd19a3e07ba6d8c28d0b7d35fe2cb853903e535c668f81f29ac3105c27d4d2d851a02ba36dc28d064917a636d85e89a530cc41924d1781920f7c0454d0b869e0de233ac06104a606dc33a473185960cb21a9c35506a617fa397c63f00a51cb61f0862c8e5700946d4471f84e21c7a388c0b5005e097438847278cde190c0294721819e10da38fc0bf1ac119d613786748e33004c6e8471180ba35c2384c05d1afd07d602681f48d0b01343424703808a345a380c2711a591bfe0828d0a848b018412246f384e636c2277c40509dd1a8602e86a08ddf0eac69440538096014a25ec62109791506302854083f301340fc407580ba01d2123c061048d050602f81408287017c0a1407180ba01c21dac0630769) (ReplayFast.packedGroup 6 0x1a2c15f4f8985be272a441c2ef11053dc61768f709f0f03240444f858da6119a7c1c611145526de16f89b69f030ba442b4f7f848238b41354f7d85d622527bdc2ed142121f6177887c90b30bc442c4f2d880e3cb27bcc6c117753dde187883e9eeb177c29e4e5f9cbe119a7b9c2df137d3dc617588ac938f0b7c4e34f6f90d20b944924f6b9ed6258a7b6c49f10613dae50f82ed15153da614685d09ecf185c2bc4f658c22184c4e24e4389be0dc472149d185c627427b1c6030c0a26227b0c1830655392e36f8e4a90b70bc442d4f5f85da0bbc4454f5d802607c24d0c2ed05c626827adc2ed145d269617189a49eb3114c0104f5788ce118415e845c9eab0bb451d4f5385ce252248bc93f05ce245a79fcf3f1289246e173891a9ea3066c0574e7b860239ea7a7c617092d3d362328f4b8da61bda7a4c61905b93d1e3fa830b12913d161768a1a9e870b7c4ed4f41819e10f279fc2e712393cf6187830710393cee3fc830b12993ce618788489e6f12cc24b4f358a5618e2421c30f10853cce38285c488ab11542ff4f3186d6396c38a4f2f808e0de269cc1931a713cb620985d085fb182417e4f2b8c3e18444b84f2986d634ba793c4a712cd3c961c785789e47106c2e849d394720b7c4e94f2185da288a78fca3b05da2b02518c84501de2a2249bc2ed14612026180830f10111c960c987248fef1fdc18289369e271c5430f49299e2624a418287e88fdb1fb4187830710291fb63f6830b127d05760c9815c9e3b035c08949239296248c17389929e37011c13542fd8602188c17e4f1986020c3c18388029e2f184c4934f158952126c4b74f1386160bfc3f34ed185ce249a767cb2b0a122e22710c1891c41358e0b98d629ae709cc6b94e8581863a1274cc3f71d31359e05f8d668e0302ec3804bc788362f1a03ac02f00e93b360268ed09bcb3b34767414382ea050a3c4c4d50f1102de05b8de4848b09e412246f3817e1bca277c17709dd3b560c28ed487df138c1f7475b89b61d6a36dc18b0db538160bf8e048ca3031432846a181661a82071c18501c533d61418cf49e2300fc0f94f0f8af60e42786c37708dd3c2e20c8f09850e02ba783c4210a193c1625a851e9e07182431183010e153c060d785209dff006c00781f09dfb06ec1094dfb8bf615d2393c72703fd19fe6fd8138843b094c33f41f9836a08740fc4efb8832062c27e42018372080277cc0430225201e40382ff060a205277bc30f0622233277ac4d908e13b4e30a8611158d3b2630d861907252f1e1d08ed28ddf2f1c5f186ef17c92f1e7648bc69de70da453244c3950a0db45314071804a01c2071c0e309853bc60da827d03f138b60628e2c9ddf06f40f74eed88961322775c5ff06a63ba629a80209dcf0d3c67c4ee58aae384a771c27d059a1a12038c0b300e2014a770c0b900a51f3e2ce8537077e16423e3c7c70f9e1f540eb87e08f9f074c0ea87f28f8f1f143e781d90f8d3b0e26e8ec29dbf009c05d80529dbb06ec10b4edb8082021a624c54718913b6627181689daf137c23a4ec1836a3b02392c7250a253b5626281489da7330c1d38cce9da3017413880b50ca901d612e80748c6f18dc30f4ecf99860ea46684ecd873a0e8c6644ecb97260e9c5c04ec987460e8466b4ec7837207d26bbc2771aed36d610f8db49d8b2f741cd8bd69d87168c3164ec18436353275fc60b06f12f1e66783ab19a12f165e38bc48aef0ebc35b871c8ae715dc2f985729d7b001c1c24ebb878216421f7c5a5010a0fba75cc34d07653ad609983469d6714ac29e4eaf89aa3942756c44308c1337e669854719bd2f1e10d8bc69bff1edc72545e98c2a17a469e4d938022083a6b9c33304420a7a6a6c27103e931362fc85fd0399312e26b8168989309fc0fd4c478026006400f8ceb08e530d62af8e9e985f16ec298856e8987130c1944c2d9a9a083a0a1c4bb02850d7e1af85fe840309dc1004c298c1a3452608c2ed12d930361088017015d302e38a86f10a79301e226837697770da429e4bb982fa3a2a3dbc4a70f670dac72d445d8bca11742a0478386221e0a3c4c3c107d91e1e36286f68f0701bc361c70b0d860f423c0c5a5010a099a3bfc4b51cb91df6020808c8ef701ac0348dfe8ef304c41a347778ede03bc3a34761883e1712399c4db0e651d6e0358065003200342ce873a8e930db429e4745839e348a3a1c6d308c11d0627183ea8e7f165c2cc859b0b7d1cf62d885ce8e671684399473b86f20fb2345c6f50d15197603280690cb906a6032806703511cde26c84af1ca91cd6619815517d91cce0358065085a0faa0d4c4dd03520592365c06b00ce134c22584cc8d3b0094029454f8a9e17fa02dc05b0f851a5e38586350b8919762d182668c731c2c317c6f50a79016e02d831306821a5a260c1d51cf10f2e700859486870194034826680b7016c192c0a3014a0cbc1a042a783ca09a202dc7770146029419287830c5e1cec3b083050c06188c00a8123013601ac38786250d3a016c18c82c503620a8471182fb027a1cf202dc6e10da61ddc02d80a3014a0c943c1862f0e761de43b08015024601ac032806701ca049409481090efa0d0c71184db0e7a1dec09e844509820a9c60543439d661e040c98c5e8633019403383178e6a1972153c3cb08c9016e3178777002a028c09180a500ca))) (q (q (ReplayFast.packedGroup 6 0x1332834cde517c93f0630c820b1fa13df616f8996818b03140454c9d826e05a262fcf7d1439316662c8c9d067a317a79fcfc11e7d419e02b903ea0cb0b9c1768926a0c7080c0e6506182320caa2b4c5690bfd417e2228464a05f04d411f502d880e10da7f6c6190ae926ee4dd8feca02f112c22783289feb13840818fd89fe7405c5224ed388a60d8230dc61b1fe521b6769886c9efb12745144cbd9efa255a43ec87d127932461548da298db16d42e84c6b895640ba430c4ad10c1305e1c18aa093f7188431189fa982b16c42c944558c2e11522b9ccf50ae5304e035905e84b3304c6488c1704b231b2609cc1304a6097460a4c139826095c6354cb9881613fa2b9c573205a3472351c6a30995318604e8ff4816f318465c8509197900c601880b68307060c194505f86a2008282ec0ad049d40ee81d8a68a0b717f416249bb895a26ea80cc09d203141662168e649fcb3f942665057882a0e4280bca09062a277243ac2f105ce21d2546d017151a29da81fc5d5207e173a456c89f094e22b282ac8ad083a2252829c3030612279a828c619056217fa827c34f2089229645282eb1451413642e894110ff0bbc440485b90fe216c49f504b81be17fa824c09f013a0caa823c5970b6a093a07dc0fb0041411615582ad00410ac615782b09a2f010468b50439206129c47c504188a2135a81fc40d086d0ac61588020a07b102c21b485d85da21727b8c41d0a253dbe21b85d09107220c7b74f5f9ee23d7c45d82eb1489066e7f482ed1fd5059e0b4816703360ca2818d03114fb12ac53e503b86ce2a2a81cc0850e8140de08082c8a06b17f416e50339fd23fac17682df1fdb3fb44df4feb9fd628742538a329fd712ac7f550319516129c55d4f99948a12ac50f4c5986660cd462c4145828a13327a8c1a11ea13dc67cc89969c53138c71444d789ae131a441cf71110628ca7b7c98110c20bc44a24d638372358a54dc41d1edd21b63078a9a90ab21544364f6f86ce129c66248738b3e18b2436c8731edd215643688549e873d0c50f4f5b9eb625e2817c4a5142d40b630b85709f07187c1768f82a0573a0c0b1501fa03e265a814c4dd0c59409e0ec81d710a140962c2856ea0470d3c1c94a4394860bb44ca50219ffe0b0a80fc1d9121d407648681d91325406e280842b0a4d3ea62168fa89a5f34bc39150198142140280bc445088e29c280ac42f084e02ba69bc1bd1a6d404e176898a9eab3d544c550118c222a5a807ca3b05ce2752806c5f9089a3f42805c6170bfe3ba62998ee8840b14d41028574a0133e240105007894a259a802c36f08e9400e0238377003e07ba800c0e506c611da7ffc1e103d200827eec86b05c621d2768ced105c60bb44d74fd59faa3f727a1c2ed12c528b61738a1e936f265c52282df13b925ee4db8a12926f24dc4bd49a5945a260248dc9a505da246a4d2c9a51285235647788d51199271e7a18992936f26dc4ab4977938e25da322c6a70c893f0e344871290a707644294fb99f863ee276cc0811db1213e0eb884e9bff129c6ff485390a6233a54fcaab1b4a2a7a6ffc4231bfd3cce21187b71e653ff670e83969ff7107c1e74ff9851630b27fbc0a109fd3fd605584369fe7114c2ff4d2f8daa12fa31bc6110c6e34ba7f8c3671a5d3fbe16f8a289f7b058c0b380c701153e062ee8ea892273ef44a683091199215642a82e71f01215642a82f1122526f6309860f137929f62568a7c84bf0a4c12f4fed894e272a7f5c4ad14313fa67f48981094e25827f4c4ad095625724ddc4ab137521ce43982df05c22222436c2ed05de0b8c436487f85da0bbc43f4fe5882213fa3cbc06500d6026c053879695232a4425384ad1fc9319666b8c650a12336a548cfe909562a427f4ca6b094a29ea7f3c38f0ae52a4624e8a909fcb12845384d358c26183c4ec489d89c2040c69a889d02cd392e6d284e91c953f8e461830912853f86460830912813f7e4bc84e912e13dbe7b7894c9fbb253c18488ce9fb7215c184884a9f333e644a74fd980ce01940b34fd7884633a2439c87305d626b27e1c3071f853f561838fd3861a23c234cc1030d31366630c8d989fa315d42b88417071d3f3e17189c89f9b0b8c4e64fcb83b20c346914f9b8c423e6a7e4c06f1605356613a8d589f8f178c15f4fc5861a23aa7e1c30d11cd3f064e682df1469179e0d385e7057d3efe18687e29f7b0c1c18688ee9f13186429a85fe945b3e2451949c7938e28b242ec2f110b93eee4a4830911913ee6462830912893b46768894e90e30b8c17788709f6f138408184749f6b12b429f8fb399e6187a427c1d9109d3de67bc87289f5b134c2258fac9f630b8c4dc48d585be23527d7c6170bfd3eb62378e5d06a20df2775c6191dd53eae269844b008e010c23a4fa98b4217427d3c5a30ba11d0e3a186f6951b110c5464f8b83b2075c42647e99f161f5418487e89f4b0c1c187830d0fb13e8e17189d49f430db47544f9f894e0dac2304f9d86a23cba7cdc4451d51247e1b68e5a90c7218c174891e9f330bc44354f978bd617b42b74f9189b63e427c2cf850ded214e0eb88528a931c6c37d85489d53181c7544f9585c620027c9c42d0a453e46216851e9f1f00fc046435f86ba0d7a7c6c311119d3e2e188830b11793dce01f80889343245c4b08f731439245e4d089168d17) (ReplayFast.packedGroup 6 0x18342ba812b1f322ccc0b484ab02b23cec41e8f3510812bf657e905917152bf601680570c1618346868b5915fa0af449f84ab12992d6682c8b3a95fb2d6415e8afc96b3182c306811d16b2117c4d04b5996c20cf40958b2a8d5f0ea41d58b8283f709fc1388b70811f06d413881fa805b1abc27a802d0432126407286290c16183409c90591f32129c88184ab07561ddc04790f31bd2011c5ac851f16820af47f44b59a1e6011c09c817b0812033c68280af041208e2047cb8b170615f42af85570812344c0678545169a2e3c5c4840516b219b46b286e50c76014c04784ec96b3436c6bb8b7317722d62881c219005a1abc82c91030c16014c1d583a301662e4c5c08d791619440e82c86af220644161d18b80a20718f432380e5093213d401686af1f3204e42f5860b0bde0dcc1e484ab07560e8c5c983df1a262c3424b80b300e605443f750dd8c76014a82cc45f1f31363e03e826a8d5f182c3578add15e613d424c80e50c1a04e415e8fe9035a2bf408e805b02f615f46c78f678abe08e26c7c5ed0bd617bc24b84f3015e16f41048f6695fb1834882896e8d5f13d4579857d0a8a086424c80e50c5217b42f5860b0c4e08cc09c8adf15c605ec1388f9908be2b9c1b980471a160de4574857906920d4457583fb070a1abc3378d7715fa2b846c783ea9f33182c30689a1023a44145384d7987be0dca57ec03f0c1a07ec6bb81b31af22b82016c60b0046009c016803515ce2b541b98d0b07be2ba41cf8aec94d70f7c71b483d8c1a2624077883c93a7085c11c49c78c1a271a48bc60d13a626223f7c60d221113d68788d4f21e229ac24c860b0c1a1fbc82c910321ba13d40578afd122e3e441b989a108be2d845b983331f3113d6314819f09ea148286ec62909e610ac28f4917a0b243c43f780e515fa437448b88490c1618344cb910d81de2a2a86ec4f109ea06940a790dc922f182c3068916a037406c29051058c1631ac30682ed0956256a82cc60b1542366e2558a7295fb17ac2f88d9a90670bb43b347ef893229ac8788327023a442c30586270656391c144828d0b9e17442bd8115085a43641b987ef034a04ac88288328fdf0394313860d02720154686826520b238bc877814715fa20d417687eea20f10642e85105a20a441c2a38adf07522d3248bc4ab122d442e314819f03161482884c96f0c1629c40778834a20f0e6c5c7510595d20ea45c05103823a016a71ac17b0bd617bc71a80ae94d712648818629086629aa881d0fb0c161834880ca91023a40ca87fc60d0c163fa482181d921fb2a042538aaea1ef12ac87b50fb83560d1a87cc417092d43de2568a78a1eb00ec68550f38c16342a878c60b20611dde07286290c1618347ec87770f55081e103823e94d706b429348338c161834419896b01de29ba418c60b0c1a20c44b380ef14d543be305860d142e250407788169c3f182c70f50ed890a3472616c289185943ae3028d209cb7396c78950e98b4e1a5a6ecc0111bb1439e01e808c9dd71c841a34411883210447184c7f85623baa5e2cc7f178a2ef263fcc7f0446087c6374c7f98d208a463f4711866e09cc38850c3a18208a48614fa58c163e9221fc61109d210fa062c62b04cd00de01b80c4a1cb1cdc26c84af21c701142374c158a623052870c4e108e9437e2d88e30a1b70b3486d4d8f80d20a1c6c750dd8c52058a86dc27d03fd40d62fa9034a1b310241ca50d7841608ea86ac4df08ed2c7e28f80cf0a412bf686a8b1f02b22bf286ac15702a62bfa869c0cd19f200640578321067d43465fb839b17f1433e458886903b221420e9c1d303aa2622860c02921810e0602783810c95433600c8376a197072412750c98ab20842863c4b90291431612b826f0531430e6d982988cc3198402950c18452014a85fc663032d42f60ec9098a17702740558438a173051c859c00f216542de0c281468cef0b5419f41b7836e094c33b50b597e62fb433a8bf0a16700741bb50b1803e00741598352a15f15140da81fa99fb062467e50ad83860a0c10750ab881e0d5c1cb50a98552010c16250a7800e00240fa50a5880a0fe428650a3880a16ba4cfc5a304c924f61e08e38922b24f44cf82ed122924f617382e3127942862d98d2ca13f0a2c76e509d808e07ca84dd045004203dc16250998c0a3a9c2ed85d91b0d32463068c90a12f0424164509586420d02849c36b09563ece7d98542a12314c42b8508f82560cfa846cf2d0b661642191c19d06460cfa845c3c5098d42260238c1293af275c51e82df131d38d671a8409092d421e2af84faa10b03346e3c18b1b8d420e0348283015d072e12781cb0b214206066851520793bb62698eeca0ff188c1828d469c071684701507d876216426d2c13d1b490bee152830105f53e96269862c9ec7110c755ceab0c3d3cf62d185ce9e3334ec0f849299e3224a20aec30b02b93cee79e8f3a9d0b09d47424c158b363052714c0851c511fa67d287e880eb02d403a47898b3a1e22736c4d31cd90fa63048f6287cf0fa431583e69de30b34778507b8cda190483cc053000607ea83bc6050c653a963028ea4a0eb07941614375808a0dd2839c123055a0b126c7c0cf1b1d3bd625a8ef49e03188c18286328a1f12d478041938326143a838c041008a0582837c59319ea15e2836c06500d60fb2835c06700d6)) (q (ReplayFast.packedGroup 6 0x1d663aa82ed0eb11e76176879c8f5301ac0348dec8f4f1e9c24f84a90f591e9e3d384a30f5121fe21085128f270bb43c944438886127c23142a780ca01a4153478b80ca019c70c47578c42188c3c546a386020c343ab44cf80d601a403386a3099e18ac2fc85968d47029c051806b00ce1a8a3bdc59f0ef521762d28cf690ab17dc2fd856e906f082c11f47358e6a30aa3f7cc0f188a055c61944bf888e12fa3e6c5f71bf51cfe05380a500d601a439f473188a2133a36dc01f003a0aca330c1e5206d131600e84571c7242dc26342f58346040c73e419983ca0992078c5791a3a1642065c4c505ea0bbc17680cb068e03c442a888081e3032c0728629068e131417a82ed005a0aec15e82e30db643bc0b4860b142e03bc0788a2305de0dac39887cd17162cac5b080bf170a08dc25b8ae70a0619840cc47cd8c5205a401f860b0c1a0dcc1bc8e7d003e3c42398cb4516822cec02090f3167a0e840978adc8db70d1c08e9099134d0bd626282bd0576032c07286290c16189c30682f5068e28a451c8a1d10ba03bc519881d02d221541b5811d0db600fc3988b831cc60de400f8f1120720dca398c62902d200fc3058347143a28e41b586270c1a10742118a13148239f42ea8f11046e006c00f8e2106f23b3a36dc60b143a28e41b58ad11a450bd617a84c5057a032c3e686db005a20dc07286290c1604745388a950fde05a41b5803f025e06841d08731067a2cac6858b2c8e63182c5b08d0b16c51b6e59b833d16490bd626282df06620af415d80cb0c16189c30689c31342245c42e89cb06d60bd43e6842313b6174436d8acf1a45131639884c490bb18a46de46db867a14245af86db16d520de5b4833d16611cc639880cb023a0d1c3068f99129d1f36597833d16cd1dde57988a517491cc6306897085eb0cd41998b2683432b6c19e8ae281db104c6d840cb81961f3441b802d0c1613140768a8901de21140d18a411b22271a076c12d005a20dc3e6885d098a0af43bb8ba316d205ec5a285c3175e03b40d082f5068204745bc8855135a0b341198b528343182c0d081ab143a03bc40e40ed90ba05ec0168837098a1ddc19882df01da31b417a80ef03422b4a350cda70d41131630689968197217441b87770c4e174406583410356067417ac28d1a3602bc20b8f26819700b441b87cd10ba21fc065860d129a0bd441b885d0c4e17442d3877702fa0a346f480ae819718344a680cb05eb04b4076cb6906662de2065c60b0c1a25840d087f901da06b406380cb0162028404e809f1312189c2e8836b10aa08642bd84c500a6190434a873105e91316314860b0c4e2b54573815706e613ec56c83eb1e4e131477d487f906e21fc31385d10eee22fc636c85d0c16183408e89a090ff03bc31385d110ba20dc3bb887f117e207416f8ad3823a1ffa45fc34103560674850487f8c4e17442d98f510c4e31b242ec8370eee17b431387ef10ba31b48468f5090bb20dc306896f10fe28a416f89c30f9a00b46c847cd906e183442e896f152a0aec15e87cd10fe28a416f89c3117e33cc54c48bf8c0239e45698d2090bb189c2ea8837005a217415e8bab026e22fa42ec60d10b920de69688371d0a18344a74f998c1a41926c8c5850afa04b45d18b6901863642742cd2d0c1a25c4306811d20c934b617682e3106e34b4511811d134d34b601682bb057a426241bc837023a04ac3138d2d0b4e174401683311f32161410c812d17462da457780c31d093e665d58b6d174a04dc0618af3045a3a166fc8db31d093c9e2f585ef1b3934b641b834102fa34b4052832e9a5b00b41a081ab02fa37a40968d2d175d37a601685eb0bde04b45d78d1b21f129ce2bc857c906f068c305860d12e229cc077883692db108c4b64d918a8a0864165820b16a609c40ff812b1aca2bbc31d8df899e7082c6c84afd99e639e245fcba5168e2bcc27ac3a1074e13d45cb48a587422e5a42ec99317562e9421184b313011f366f4885d01de21fc17781a30f9921fe0d187ee90bb2294176887e90630e745c2445f87422e52016c02d08be21744188f27023a182c3068fe915fa22fa42ac60d10a93c9e30681a310a920c642e845f005a18346f48f271062068c44184a9114920c60168de910ba20c2793c60b0c1a3c9c4ad4831906212a43f74e2f817a02ec5b34b599b660a7a42ec45f035e00b4306885d10ab047442a485d88be06940d7802d0c1a1fbc42e90ee88bf1264072845f02711e1e1e887870a85117e22f8b589bd3182c306889914e20bbc4ad4b59868e3e6245fc9bb05c20b8c44f445f805a1264072862908be35440b48afd0a4e3404595845f0932039431486270c1a354441e816915fa149c6808b3b117e2c2a57ec60b0c1a3fa407784a7095620e245fc15904d61f1a41ec60d007207c40de81ed0c4e354413343d787ae03242038438805b00b46be849901ca04e40d790f089eb2e2c02390f289e72cf41d08b40805b17b42f5802d107a08d402a8afd21e613d42be857900ae182c1bc8019093218342f788bf02562d6408e8497023640cc2798b718b7a02ba5acc60b06e61264072862915221fbc29383df1c5d22fe2558f98907b00b402a8afd21e6182c1b983630c4e18345cb839f174a0f7c589883d04622d1c5b6826b057a097445f84ab119920f65898ad301ca18a42f685eb0c02) (ReplayFast.packedGroup 6 0x340c2d084d507d9047e20a8de0818303040c48c00818319345fe8245176a04ac5f5850907ee02f408f8bef009a05ac0c3818117ea2fa413e805f0132198c06042458c9a2ff46c98bf901560eac1d38bff1b862fda060c335032d02f605e80c10489364e3268bfd1b263e62819c5450b7d364e097864d20662ff2326cc030c9a2ed40958beb023e2fbc5f98271017e062460089cb1b26017c0c08be8939710044e58bf89b2719345da8dd717da047c5f7804d02d6194c337811f17de061c5fa82cd03f11936326818717e9272e20283fd180a272c5fd4d679d2e2fba326c64d17e5272e1ab8ee48c9b05ec5f580b903022fa402f81891802300c08f8bef02d602ac04e8223066e19340cb8503087a047c5f7827d009a05ac2e085cb0de630144e5867c8c9b05ec5f580b903022fa402f81891802047c5f7827d009a05ac32f86630c9641ec200854517f20ff4842411f823e2fca2d6c0ab013a10f22aec0bf017609165f5812b1769047e122811f030e2fd410e8bb5042a2fb2140c26f04a6359a122c679023d08ae05d90c0843b08cc601421581760ccc13990c304a2094c67a8bf0823f047c5da81190455047e08f817b17d602e40c38bf5042a02a402986430c62046410790ad03762fc45f6821d17e5047e05480a315f200a40158bed17ee06ec108820f0c320b4c08f8e84845702740548d92842b027405482190456046410a812f17fe300c4c4855f21a108ae0548bb5180608ac74f90c88457300c5da804b02d602a42a285590abe15746028bf90806061c0c0817b17ea2fa45f5828100be02e41ce864d0ca62fdc6c286e70b5a08ac10790ad03662fc4122829317e508ae0518af9041a08ac169811f1d0a2fb287cc27517e51ab637286aca1bb02ec5f941f583ea000e325800321b943c602c8bb4a1df105c1cb50d3830e048a864c22b17d942de0968beaa1430e845fc50918a3213fa842ce6917f537d61468ee5082e00640574b79980a170c056838b16f1353603081b91d8235345f68219044637d45da506587562ed282cc5c10b8610f45fe504b85aa2fd2819c39f17fd3fa616a812301ba412a7d7c3a117f934a613782531a52430a7ccc3a117693c7e23c81229e1f2fac13dc27b1d193b1e6738da78ab2300a62fc3a517fd2f561d083a317fa14545ff431b82de09cc325405197e608b40c6805101a204e4058809f1dc24304011800317da34b46a68bef037608cc78c820e812f0c6c5da809717fe2f541d18bf897ab04741f88395023a0c6c62f8bfd176a2f5460283ff1b4e2fea04bc31b176a0fc408e809717fa0fd45fc8c2b9be21c9e1d38bf6812f0c6c5da8091012e0fc408e8119044a2fe42008c2b180108961658af91be243641c78bf70a8a186470e802b05a62fbc1128726863704bc18d4da7823a3b1c6008da700a20fc408e81191daa30ac09c4ed5825a3b3e1d18bfe9d8f10046d34e9784e22fca743c40d1857145427f431b823a2be40958e8717fa0c6c5fa82d105b23a5c5fc840318560a346024e979c3a33e2743c11d18bf0fd41f98bf91a3a2fea18dc31b0e3f033409c431b82722fac08e811502320b2c04a83f117fe0cd46238bf907f610042018bfb1802301403580af05160a1c5f78bf117e606e4110871f0636054476a8be8988f434c67c8ee7188e31ac62f4e8586a63a1a731c2d517dd37ee6fd8c009cc309b4137827104ea2fc45f78c05038608d48644e19867a065a6fdc47b188930ae2008c2b180137a61cf8bfc9b7b09ec5fe431f97ea0ccc18f4db787362fdc6808679846a300a13dc3a1073e2ed409b8bfe848f091c33c86a504f5364e6c980589b4f34745fc4d9180c23b1a696c16b02e230042058515090e13fa0cad07b0cc606540a88001059a2fd4696805f17d2036c74b4d2d8c9607d431d80031dc100060ff86851aca000486e4d219bae300a67bc21b0446300c5f68bb519e6375c5fe4cf387422ed4636c39f188b04bc5ff4c338316102c0668e8b051a346c0358c030b9638042ce843898570fec1fa8bfb17fa01ac8424c0f87a62fda14ec271009a07d414e81b3037209446988bf097bf124468e4bd58aae300a1c0c05f0276061c5ea8bb5025e04ac5ff8beb073e0e6c0b68bfd17ee300c0668dd71a02102c7458bed043208d45f98bf104a62fbc13880bf1ace35dc1c0867c97ab061c02883a3073a0e845ff8bf717fa04b4243840b0a2a388427c800f003a037c1bb83d31c712de614083f9071e0e4423c8491091615146008bff02ee16b474c86e50df9155623c84911e1e300421e840502ee36da2a7c5550a9d2d7e2388d891cdd2d4e5a98bd5074233125a9c399073a2f7a51fcf1f131506662d1819893b328fc501831513b112264ea8a3b062a27fa241c489090617fa56ccad904292c9e571833715c92b6676e824095a7287440e80ef12992b4624a85fe959f138c1f24a3989862af222fc45f1745288e08e84b69397101432549c7807a044a4d6c0410c1639824d3c04502252686305842b1521262601d8058922f044c56b48f1808243ca45fc35106f109ee13d85aa8e4b0c2c39248a58b62424228dc51b0e4122160ec88f0910327044fa8315143d215e42b8f8b11091e0e30487828f270e841cc8bd68f23007c1bc476588923eba3b1c76305da1e423aac7930ec91a8e351875d06061d523d6c1011fb1)))) (q (q (ReplayFast.packedGroup 6 0x45c1c74091803a02441fc84030ad90246026855d0132002406d8be900be037c06e8563003a194c337809117ea026406d8be900be0024056801d1bc22fe42a38ee2812302b41428bf1037231240488bf88133002405680db17d2037c06e801d02ea05b46008beb02562ed40488ed517f1024657c84911806156c1cb400981b62fa400e809101a62fe400481751bc23002004c01501820244057814117d63a3404c8c0517e6170c1fc80b9016200245fa81c717de036c5f4805f02860a720a0c099180a19e40a0414381a62fe4048801d1bed050606d8be902da02440698bf9003a37dc0e38bef01b62fa402f8563002a030404880af016202e4004814117e9034e04c8c05002a030404880af0162071c5f7804d01b62fa402f85630a8e100c13d8beb02da16ba04cc0b9002a030404880af016200245fa81c717de013406d8be900be037c06e8563003a2be40b98bfb028602640c885ff0b1a0cbc5f882cb024206e46e086691b16361435d864f049204fc06940998182002404c8bf482872be406080dd01be00245fa817317f615142b0814317f105ce2c580990bfd050e05c80150182024405780b100122fd40e38bef01b62fa42b183fb028630040b9816d1e1d05ce026805f0d0a194c165866f0701050e02f81750283379c34240d38a620ee4877834d17f102e60e38bef04422fca04cc2d9065d024604880bd17fa10245fc8099176a02e476a8bea813304ac13e8bea8123036c5f4809102ea05b46008beb082a102c6de8bf881230244207840717f233cc5fe409181b62fa402f856307e2071c5f7804d0caa1afc0488bfb180a0fc402f8563009a195435f86530dce026425d8c01082a102c5fc8bfd0a8e0d342d4841f076902661f8801d001e0ee41db834b07920ddc5fb409187e2105c20c841317f230040698bfa8013071c5f7804d01b62fa402f856302e60024048809907e2105c20c84130caa2fe46008bfb0d7e034e25d834d0771026600480df01ba2be404c854f1805026600a80c1015e002404880db17d2071c5f780df01ba00740c8809907fe2fea04cc01d001202640a08bf90122036c5f4805f0ac605cc0e38bef009a037406f8015018202bc0c886550d7e0d3402680c115f20ee425c80d30bfe16341fe40d38926140204cc0090122036c5f4805f0ac605cc0e38bef009a007406e80df002a030405781910caa1afc04c865901a62be460084eb17f612ec0a182f917e216342ff83b9069a2fe424a90ee89d72fa41ffc04d0b1e0ff66b18bf083232be40c88c0108020ff45fc8bfb21de162c568419181822be40a08bf907ea2ff40c883fb17f506462df84330b1617fc24984fe8283124487740998012024406d8be902e6071c5f7804d00be037c06e8563003a2be404c8191180205041fa83f317f22fec24885612155050600e80dd01be002406d8be902e6017c2b181c717de01340488099002a03041f880af0d0619b45fe8e8d019a2fac5f98bb5066e088c14f85c102822fe41fd8bfb0b7e15146bb858f17e1050657c814083232be42008bf9028315847094091802a030405880bd015e10345fe400981b62fa40b981c717de158c06980150182301400480b1017a02bc5fe84090816101c5fc8c0117f6151c25d83ff08f62ffc04886fd2145024605e8bfd081630042038bfb0976024432c86e5028213ac0c890b687ff316c35684ee8013301406d8be902e6071c5f7804d00be158c61983ff0ca60264327866f0dca1aac62f84791a022fe42a38385001236fa680c47901b62fa40b9801d0922122c6008bff1d32386c5fe4c5f81b62fa402f856302e6071c5f7804d07fe194c373801d18be3004680854707262fe2680c5632145317e0e38bef01b62fa402f817307fe00747078bf90a8e3b8c67b8bf287ff101420183ff18022fe45fd8491215530ce60281c717de013406d801d1866185c62f83f908062ff467c8bf898bf15146028be902e6017c2b185af8ca61b9c2d74c3381be037457c85310bfd19e600e840507f2100c600856d97fa2fe42488cf8838f045406f80dd00362be410b81c717f215a62b2856d0bfd071e06f80dd0036085c10780db17d2158c2b48679176a43740e381751802102c7d741c795f2071c33c8bb5180a100c027821900be30ca2b4c01b041e15a433c8bb48ad3005406080af01622be406f80dd0036085c0e38c050806013c107821901b62fa402f85630ad230ce6aa8029180608cc5f64569802a0304057816d17d60e84746456384da43e4602801b1ace158c6d382168ac7359c5f982732095071e2b18568838b30cc57c81c5038e120c5ff801f00220e4405083ab1b922ed2619c01f07251ac60268e628c9b2fac096850987562ffa140cbef036a2fe462486711b161ac41408dfb048a2ff427ccc45073e2fe2140c40304fe151c0268385000e0a04600824518da2ff2140c12b17d605c4327827d817e2fca122cc4518062fcc6eb8bed019a102c08f8bf902562fac05f8e61048a340410c823517de0cf413e8c051866172c5fa843d02de3bc428190bf0cd909f60958beb067a06d405f80c1189219b46c586630d020a0414f8bf120b23a2c2818bf502de065a122d0d1023f04ac5f580c1082a047c00e834f06ae2fcc13e824517fe0cf42488c47024509f61a78bf717fa04bc62f4245882a121428a908109f2) (q (ReplayFast.packedGroup 6 0x262031c02317f6018c0ca8bf3023e2fbc138855d00462fec031804d176a012c04a800917f2088c2a28d0517ee00ac6aa4195812a2fcc08f8bef04e201345da82230aba012c0fa417597ea1024060817702de30045f584912121008e0048bf91cd2151408f80c100122fe46b68c0502ea0a3c1ab806b0812000c57c8d1d1a4e12340e480210046300c0ba8bf500122fe468e809517e6157408f8bef04e21244600817706ae10240268bb50446012c6aa907b0ea21b942aa417580122fe41ab8409009a2ed40608e8b19f239a40ca8bf70752122c5ff409580122fe400180c1012e048c2488c0107ee10140ba8bfc8013000c06081b7012a002423c8097024506de6798bfd009a2ed40db83a317fe34b485b41b7823e2fbc6798bfd02e62fcc138804d176a088c2ae80030182002423c8123059600020b9c54702e9002600483fb08022fec0b98c00801333cc5fe8bf3023e2fbc138855d001205d608b8c0482e733cc5fe840b009a2ed41ce8bd5181e10da08fc04d176a05cc5fe90a102e62ff408f80ad009a2ed460190870e4d05ce601811f05060a245fa8bf315f205cc5fc855f1b42386c1ad817504663bf4169861a82eb2fc42ae804d176a2fb411483330ce905ce08f828917ea0a0c5f9855d02e608641198333216905ce08f828317e20a2c60281b702ea100c1448bf5015a2fcc2ae8173038a2fb485a8247066e170410041c58376011c78c8efc836f01341108bb482eb047c1458283015a01345da855302ea2fec1108195982a084a0bac3b10b3105ce026822d1769047e060811f17fa35b45fd817502e62fe20bac11f17fa030420480af0032300c2af8e1a82e7047c5fe80c1076205cc600840b210605d4205804d176a2f5421e4175822e300c2e6859482e7047c5fe8bf3009a2ed41d18c03022e2ffc60281b704ea0d341fd80630aba01345da804b0006030432786530d5619ac0b983851e3e0b54165831e82e709d42ae804d176a012c71d863b0a8a3a7c8608bec823f300c08f8bf30aba01345da804b0abe30d40b98bed180200a411483f7032a30140e28275042e05d47348bfb00c635520cac55f0182105c0ca4221873a2fda109c3d3087108065f5804d176a0e8c21e851d17fd071e6c58200836f05c485b4195815e00641c8411f99e62fe205ecfe917e901366018c45009a2ff408b8c05017a09146008405023e11e40958beb0a0e2fcc0ca865f0dc613b20cac55d1c31047e0958beb02e20914600404d817a04ac5f5804d02e2300424884f8817b04bc5ff80bd023e37a45fc411f817a2fe40978bff1bae045c5f68c0517e6089c6db8280817b000c0608123025e2ffc0958beb023e30040b8804d17fa1024623833d17e501365f981951cc204ac5f580bd0836000c0608c6d17f20cf4097811f032e3004292865f07ee013468e812317f63a74358833f0f3101360958beb15f20cf40cb865f1cc2047424a848d036e192c026879917de0cfc11a8c2c836f018402f879b17e22fa46ca833e832b04ac5f5850b188906460b88bea82eb05dc82541739d0214220b6cd2917e1050e2ab857c8283033c2e5840d1b9d045e5f98c030b96103420d80c1022e026c04f8e8d019a2fac5da814317de05b40b98bf1028205d40b88c01090e3a1a0bac2cb04e208b419e855d0b4e2bdc57d817517ee00ac7708da90c82190c34a863105e60a7c187869682eb09c42ae82cb1b6a2fb40de822d0006011c609802117f60d3c5fc83fb206600020a0cbf317d62ed45f78271045a012c19e855d000605020b9cbf30836300c08b8e8d17d603345da840d0b96050c5f78271045a012c19e855d000605cc16581419c4230044e58171028206520b9cbf304e208b419e855d0b4e106c57b8afb1b821c046c586810532095434b416d822e106c746871e8287027c0b6411797e6172c20680c1022e2ffc0b980af00d22fc40a18bef02db15642df414384422ffc0b985cb081a05d40b6833d17d604ac0a14175a06635da0b6c22104e215740b641738aba09b4146828705162fd45f88bef059a0ccc1108dc102db362c340829904a62fb46eb8143976a0ea41d18bf717f204861a78ee4822f172c206843d17e6145428e8c0117d6272c0b8833d02422fbc08b81418a8a15f2090cbf30aba03041458559181a420c11982192169045e2ae80c11a9a2fc40348f0881bf10e426d843c81a7012c6738edd17e22fb403082790052355205cc59f04d502661948be88123151475e40098a8e33dc002c005214e0e12001c009000630145f9828b17de08841468bf5050e2fc47038009000630141458bef01b62fa41468bf5050e2fc417c81b90ac619a46c2824880072fcc00480ad01be037400e801b15f2000c5f7809117f202642b483970242084a04cc09117f2000c5f78009015a007410483908123036c5f4800900062fbc1448bf505062fc417c80990aba017c2b18091176a012c201831c8123036c5f4800900062fbc1448bf505062fc417c809f001e37145fa812b17d60cdc2ae81b717da08c419f88768007002404f800f0006086411190f08007157404c8009015a036c5f4805f0ac600740488c01080a000c5da80b917f237dc2ae8d9117e20a147718bf4817315742a38ec117da33cc6908bfc8007026402680db17d2017c2b186530cde02e45fc8003189102e600480ad003a) (ReplayFast.packedGroup 6 0x22362de8e3090fb011c685487783be079c0104859816a0a6234ec0b30d39214e2248e70908f2b2445d82971489203643e82ed10b1202621685d49007292c07788228fef24544bd47d9930e274455f479b8276393a3ccc7f706020c3c4064791895a24723b2c30f060a24ba06ec0dd21a51cbe404872f0fe10c7618e84cc8e5f202418289308e4f03840a6471f860218ca23ec611088e13a430f8fc308f91c063058e028dfb03e408380208dcf045463f4569819e15a2372c60b0ec913161de84c48dc702d486246bd8b364232358c3fb1d7109de2f682768d5b098c69b46ab89be4012354c4d31c811a962cd90de8d0b1124872414f8302053a341c0c914d519e62cd90468ceb168c1354671856a214a337c2af1f1119b61a7835908e919ae68e8ee707d5105e2c88597082e3c2232fc0c71c6d196648d89768cab136c2934407808607ca109c407042503060608b5307460e7c1cd8bd28183030432a83a9074a2f6232accbf07562f42060c0c1198109de2f985fb04ed194e1b684a91cb5193e08480968c9b180c3948d470d82176c5dd464b8de2180c5dd85df0c65143628684bd08360ec456745cd8c6a08821fcc5a307f209aa2e2cd470c3e177c60545af841a07322d5c5290a7916a608181388b1712d46c4456d827a34ba2b4c40d0011158630285608ac70e4c66845618a563de22aecf4b0a79143e26c850e8ab7136c7c940c1818233322aacb1f0872147a2a9c0470f2207ca2a7c37306f2010468c4549955604f44234509924614244d582ed13b5142616f82e3148113e676889b689df01740258d748323064484d44ed943e03bc40f44eb862201bc67882608983165c2c882870b7d125626f846e891b04942904405854a0c0415f44018512085a1ffcd3b1c2204146e543fd894e0dac7ab43f983da07c42d18daa87ef159c6f643b986d60da452443b7894213a469f4385870a1f6417f87d6870b0c24181880287030c4418288da8697181c72f431d828e05340c284c685a70b4c18e8890863f38741c7431d86ce223216cc0451be50b4e1b5888c858f02ec770833d16b10a761148e24851f026c05181b085173dd43944283874e2f9206cc0d91eb10a0625283830a92352213ec2a91922402213dc5a31f4909e601e8f86811300f404442779c3a0e4a137cf3f134909564b6896684a7167475d4249803e093c14387ce848f14e4048424589224102112c01b001e07ba110c4210b8908762d08cee842b168c0f3826a840325cc42f88c3098225d20fac449089a3f020e2c5a30ba906e62da8dfc836f17ec163419586e23b5a0c8d0a91c2105d61548105058d05ce2ee85d91c9105b62d2826a827f1364293411f921a240c21088f2822f33642e18ca681a7061419440c196a60e9c5ed40bd8a6215f204cc2771b21025e2588e54812b17dc73a4093861241da048c3c11c11021e0108ceb06de4382028c0c9010d01362d29038804717ec2f982dc80130a3474a400782b21c42002c3bb0b3a38c2001c1bb1d090006000800317f2122c0114003809a2ed45f9800317de000423c80051802121c767400584e201345da82230012100400281711e1d001600480b1009a2ed4028800480070004004804d176a000c5fc848b17fe0eac04a4003800204745f980090162027c0268bb5000618ec8608bed037608741074003800204745f9847900063004003827504de30147638bf0800f01345da8bf3045a0024058809f018202445fa80070a8a2b6474f8ce702da2fb2003c4010d520024058804d176a012c1c283a1000e3a340c8864a8123100435480090162027c0268bb5009605dc325809101a5000e004804d000609ec71040018012026c0268bb50006030457c812301322fe45f9800117de0b5416d82d317ea024c5f681bb1d0a0882049c04d042a2ed2000c09917f201345da800100a305cc7d7400197e609c40268bb5044602645fc80030182048c04b82cb001202c40ff8001074235940498c031d1a18ec0288bea813300240268023025a034400180c10246002405880a1009a2ed457c822517e633e486c8e9704e614cc30c80bd17dd008e004804d00460256746813880c7128c2548a1680472ffc0269064801301345da800917f2008c5fe8063012a105460081710c99025604a802317fa00245fc804d18562ed204ac02317fa00245fc804d176a122c284406380462ff40268bb50e4e00245fc834f00c62fc4034802317fa00245fc8bf3018202541c88e8b015e0e3c5fa828716f102560268bb500962fcc2ae811f17de09c40048bf9081e2fec111841518023a7433e802317fa105c60285c3053e0cc40318bf1018202547238bf4812b2fcc08f8bef04e215740268bb5009600245fc840f17f610546008e9d0cfa008c5fe8417180a170c6b9406380462ff404a800917f22fcc08f8bef04e201345da82230aba012c6c88ea10a8a1b9c1d38bf7069e384c60285c30b55008e08b800917f201345da8bf3023e2fbc111855d013215146828bf70056008c39786bc804700245fc8409013215141c8834921b2008c5fd80631806025457c83b5079210e46ef85cd092230040b88d0717d502660118bfb180a00245fc84090182018c0ba8e8b17e2047c5f781b9012a2fcc138804d176a088c0018d770cd219c46c286bb0d4a09242d485c108720f241db84b9027e))) (q (q (ReplayFast.packedGroup 6 0x205641484a90946209a409c8e1062220523edc7db10260c4446f47db86120c2c3ed4805900a277c1828812900b0c2c17f880493d316946c749e386d626c24e7c36b06d227a2040c08100911a7e0938238852f029414b44518d3e114480549bd894a366a4dac10920b63bd207ec0fd1ffe0b224ccd045133121367ed830d060e21324b5c96b1f8a3eea4d4c10309c2058a405c9a910160c2c4f149a985fe0c1440c49a3a1f6022a4ccd09b00364082499c1090e6d1f9e0f48e9a8fab3e343ea83030fcd2486254849f12cd206e7a3830f060e206a474c07f042923662d18d37133d21562f888548fc32b6411f45dd8bba184c30789bd136a3e844e747cb8fc223a440c47c59ae61f2c18487c491a7234c1718f5291a726a417689208217090411f8edd05120d0207dc10b03d2078407d410b85860b240859044918f23644998303118d03ee82280fb05892346469830905fe2342469c9990606234a448c2ed134521d643a88908d0b1a141a08d270ba9352e69b8264940f031c13340d781ae3972476c5a51a95232e4768309060e232a476c8ed061a252a2a4c549140d35ee2708d330206068c8154d758962112426f8bff0dfa025a648d04501fa0b12474c31111d1303e25a8c0e937732444dd44618bc211826b9c311061621326b3c51b068d358e188830d0fcd353625284ab14d9297e1b38a5e91b30c0418688d89a833ba42b842118376084269fc03702d134e603e83ea914700fc0218168913333ac51046dd9146226221dc6dd0875288637e8ef49433136420c8f04885710cc2158e0c80c7018c510849f143120a67b6882898c331846a04d379ee6099a0e2cf3d038a34be2b483409a5b10c421480ae99e3028405581b08fc30c2418587e092d70c1c7dd48d785da25aa1c2c38519e20c1418888d69a53007c00981ee8397072c2ca4d278ad20d1a09fc4b5035e04fa42fcbf321723bb206bc44b09a60c7406b84cc909f213c42f4d21813a028427e4d19813a3fda687c60b089617fa683c8b311370bbc4c548999132128c44d492d85fe24b2088c6270ba903f608880fc9a03137c6808d0388e211bc1b786fc9a03137c2268ceb0dfa0dc423b4cf38a6a33ca67bc4ff030a1332679c5f90a661bf42384c7f84ca31fc1334cf186160e12429d0e308e11a1631585ce895f1a14257837710a5148e096852299df0c2c69c4c4582063112608c44b19dd16a60d285a8944f304451340fd81fa00820bac1150c1a05d413e4cef8c163eac6b849699e4225a24a3c30b061e251a666c1cf01ca10120bac1e902e928de1548d3b0dfe0b0a4c2ca3705da261265fc42d17e201347ce83ee81b3036407b900a88a7114c80548098b42202265ec42d0ca931261b18744986b30d40428c4899230b9c7f5414f89ba06940a781629907136c6144b718b762dc2617c5bb185e103c7184c7f807e07c231cc6050c7131b60238cea98cf0d8c0728e5698bf04247294c5b821234ea2d5c5ab0bfd06560ca80209897027c6874c4989c23974238844f02cd311e2b38598986b138472e847108ee113c2268c34988b390c043466d8cda1f3261ac3770082059a0fac5f903e925b62fc85fd12d9038e270858b020612d40d2852101c6058a0a5c14b099530ce1b68c3318550c7e30682a9063d194e1b686531867176c2ee87430a7930ae48f8f12981f10b426d8d9e981b14c48374c0b8c1639aa604c45921160082602c5670bfd300e2588e5c980313546e94bff86de125207dc10b01f52ff61ce8c8297f717642f08eaa97f30d8c6914bf7821e38f42fe84708437086c56f4bf58b4239425f9c4d31cb12f162bf8bc497e302140b6462f8a5618ba5f7c10f20b643825f6c4d11cd52fae24f8eac97d3181479a4bdd8afa08fa5edc62b17a92de61b48b788fdf0c0c18287e281bb042469d8e730fde12c406e834090ab17ec2fb85fd0aea3fe442a4bd38b0a15d23f7c1091a760c9408482c91ce617f42398471055a34ec3f7908917a52f661198a7297ab16442cb828721952f4e31585fb0b22165c0048341050a355a5e8c28d065d2f1e1b48fb28f272f445e3879317b92f465f18cc7073a333a5dac5b10b012de620e806f0f0d2d660e790988fdf0aac739473589c211da0a9c7350fde05640a98c0896a73f7c4c14b1f8c162a445d5450b98ce142c66c4afb999233441cc8cd6846340642924059846200e40dd8059024e3c6257cc69305e50a5e051832a85230a4414b890c950318143038a8095ef33ac23a4a138dfa11ca22cc45908ae00821aec35d192122de65e8a129147127c25488a2911322dc428829511112b46293817f0a3d2b3e44684c0957f0c1418087f89557015c0d680d094d7188c5044a5d99ce08e2524c1e50591291e0348f0a93b7291c1b58a5c80130d041a381ab0011274629b85390df9083e4e88c630a0a319202cc059013e083a4e8c50718c91f5e18087d6939721ac0ea81d7119d26de16a8400935f127455049ab92e2127c4b1416182c2312c0a749a586da3e143a4497b87d63b6c1f249778a562eea4b9c24d0a72418a4b6c31f0af117a6250844709d217a20e6c24d0a720732498c6051e011cf62bd873c925f039404b49238842172248ec0751ade35ea48dc00d21991c962118724878f104c1e349159ed20caa18cc3190e8d230e00e8013022522464d782e91115) (ReplayFast.packedGroup 6 0x2f3c1d08cb28dff165c446824e8ddf42ec21c80ad049e311a2d6c3691365092682282490b5916c63028d8687230e447098e69015a072a2b9c57b182a14c435285b10ae519e62cd86790b211b8e29b83610e620f0c21b46ad803a134c1e2831c8d570e5482e8d528d0b188431189f88b5b17ec6f090448b331e9c3d587b909361eba2b2c9fb06962a2a2a8c6e315f21a02264c5370b2a34942df44538a6e16621edca7b14b22abc4d28ab2871b3f9426443818c4627fa197cabb155a13a455040c79afa357406342099ac21bba085ca5f14fd037e53c836714ad031e6a780c681bb00641bc80d980ca1e5c035809b014e037c1f340c79b92037435585a117ea0c9434282090b0203741a386ab01b20f6c1048e69018e0c941a0817d02161f9c4cc8df50f9d031e21880c707cd0a7e3f78381101d082635580dd06820d1c0be8bf5065e027c64340dd81b203743558325071a39a46eb820905920b142fd8c6d07ce00fc6e78dd50d5a16942cb42098412160c14f80431a16114a14fc2090b060c9414f82c3055631b4082909b070e366c229ceb505050e3619280d9053e0e341c5845305920b141568c6d1ffe16142a88dda88a70a7c06c838d01ba15940218d0b1b360b0402184530716183437f858503de070424182828acb0a7c1c58bd68aa33d045e044538c1a100402182c103c2114c2a88565047d10067b3824081b31aac14f80d90b423abc1a383411b3a168477d8cff0ba1036619280d9053e10042c188550b5a011c45f87928b5b0a7c2d688bf868e344c6ce45ad81ba0c9406c84010b0621542d686ab058a411415581ef0b4a17ec3c988bf053e1f3c26084191b3a0d1a5e9cd351f6516b619280d908022f4c2d68d2a97a7160c75a86ee90ab36dc1644401864a0364104c2091b4e0b0a104c2ab0801036614f86ab04121684757885517a60b1416180430e0e036400d8d950b6e00225e9c29f0c2e17ec1a38125033a367416487071b1a15e242ac347068215ec0be823f05120cba104c29f0c2e08246ef8855058a010c06c81c103762f4a42ac85504130a7c355820903c207a406c82c50bf641140f28de5849237861df8e0881b3183416080d884130a7c30b82c9058617f40928dbd04720cfc104818b065d377e42a82c29bb7122c14146ab8d56372608e829e97af0b0c082904494cf0dcc3c948ab99c6299c20e8ab68d572f5c06e86ab115637246e7cda70591372621a83730afa1f8411f8289067e04cc14148ab8d560c9406e8bd7086a0a7c30b8db705920b1452481e90bf60dcc7c7904507163b4c3c980c117b2104c0968dc88d5722ac162860d17ae03743554dc9867e0344616c28d1c191aae2fb85fd0b0a1aac6168e908d5710d41b982d30d56331a455c0dd17ae10d40828585068e04cc4554dbd8252125a6d3c1e1080315f420048558b0a21526cec125058a17f42fb8d9c9b2b185c774857898db36f48274bd7853e04741a383411aae1c840be832f051a166c2e848ab8dde376c14148939b4e41a2398c7311b920e741d38cb08e6332ac5e483a1195111566ca873088a711542298020911f14c437242838506223c1d483a517c5223e5eb83ab198d0f6e2d08e5107b6175409085d08d571aac20e842311251aae455841f111d043e6e783731236376408786ab18da11c26ebc4091b350a0e664828319ad373e27084e306e534be6978346981b16c46064dc997960e645e64c919b7a01ac1a88c909b8b156411c45898b1215e26a9cd1d1aa507160e28346985b30b41a04dc3a0b611ca6dfc4df07d936ce03583bf1331311e21c840d1ada029c6234d539d26166264ccce314ce2a2454d8ab6990f166c2d886a507aa17424f1ceef0b2926ce4f189b299030a1c12745958b261654035856697fb01141bc41c58cba07121eac3d520590a7e1a3819d1b6e34ec8394053853e36cc0294bc39d260d825dfcbfd177d2f062d6833e8e0f1c1c1a045ad9aae16b46a9843c8c7f02ec13882990d0218fc6c590788dc7309464c86e319492efe5e18bbf07322f025fecbfd074e0e846404bfd97fa321a000c027004a0002200c23f08020d026dec045008e0b226dbc125068d36d634e8df90001369e6f28ec499bb337465285c319ad36862fd83609b373d041a34d57815a355a303c6070e161bd41b58d938a7a179475449a58a5626922c5c1030b15364626282b09b1f368c6c2cee920a135ce30786111449358e0b98d469abf18442518d4695b3069426e8ad89aab0d8c3cd45dd8bba351a69bc42119d10a2e38a87170de20a2a693c53d0bca1192603c421044221fc78385c9214a09d40b88d5e92bb01a4032826892b7137c327479b8962112424a41938cbe04e20aecbf301ca064c3cd815c924324844ad84a312b92fde1b18bf296bf1364084905b08e12b66080902a8b17069426e816900fe39f42c584b51503301c39a49df839e2fc245ec4e90a1901361f78c130099215e7c5885703aa22f23eec30b06121f722d4c4b50b51194e254865288fb128c23e443f894610fa4ebc3031ac51aae2708bf6898b135426245d78c062a022b6c44d0d550ede311856c85171814145431b8c420eda163c04b1aa905ce2eb817284fb183413e422d845a0b1a14ec029053902fe05f831a91ef405c5af48df8176430a469c0cf1c6920a646989d6904f410c25584ad11ed)) (q (ReplayFast.packedGroup 6 0x2dc0f2859f017a06647bf826b0af638b452e40bd8fce02dc2cf82a71332079484b90750bf6167c72884e5078a165c2c88a490bfa0dcc1b0814319da049c11f40b7817a02dc306821d016e02f43068e6b01be031c07e89b509a20e144fd8ac1150612ac16c40fd818e02dc05e860d1cd6037c3f3808d136a13442eb838513f61ca436080fd06e60c9c08589a51d66306c531890b00de2102085c9fb05b212ac2b289c081fb27ec07e40df8ae602f605b80bd136a1f9c6d9875b01be26640f08537062d02f605e80c7201e2b0205ec0b7136a0dcc05e810b0fce02340638385064e15f416481cf0ba60f6c2418caf0b6211141b5852b14350b2605e857d059209de0938240821702dc4da84b3017a042c2be87e70bf614dc13b82c5133203dc09a80690136028c0528c4714cd02f605b831516be14c43f3860d06e60c640f0846509a2133c16280f708a202f44cc8d2501360e3c377852702620302222cd23088a16b2267c5fd0bee0ab426745d384ae188c4e78b8688cb073c063838513f63a3c2e944459a460b9c4d24319818e0c5405b8b5f0c0a14c41c287e705920b0c07280f70bfa17dc26789fb0e521b3c18c85d309560dac23284451559174e4e080c70acb28b454543db9fe612ac440431986e60e1419387db1fe6269465643158a62042e06380b7096a12641c2810b039e095c31185d914d6273c7d9425786322694691410b818e02dc25a8499070a1f9c16482c301ca03dc2fe85f7099e1f6c4d2856481fb12244ec90eb0629037e16482c3020a17f42fb85fb1025036630287290d82348c73c8ef2817b14dc00e8019078a116405e861d07b502f600e8531078a116418e862b0dfd02de06c80bd016e07a40f080df1b6619e429b87c32135037e06c8a6b018e3fcc07e80bd016e07a40f081cf070a0c9c06f810b04ad037e05b80fd06e602f42b9859b018e03647f981e903c20c9c06f85fb0a6e0b1484d8391026a026c05384370e61037e06c8a6b018e0e1407e80b70bae1ca43608f8f06e602f42b98ff303d207840e783270c1a19e43d48e69133200741e283c3029a139456080df134a39e43988c1b108204dc62840d9817a02dc0f481e101b236cc2e9867881b302f40638573016e07a40f081cf01fa0e1419380d90bba095c2e9c53700b6426a12bcf8f06e615cc0f481e10c1a19e43d48e6913320f141e184e501be1cc411b85d30b1e2bec12b88268bbb031c19380b71f1e0e1407e81cf017a15cc06c848309320b62241c623161220444f7806f11b90b6669a8d4681bf10dc6ee809f00ae1f8206ccd35091240c475340bd818e02f47f980b701fa0c9c06c8373086a037c64c8cb51956269487e40df81fa02dc05e80d9086a0dcc06f84b6821714a429b85b10f7a426a06fc0b7018e3fcc07e832715821fbc4d28237195d02f606380b7039e03f41c283270dc6036405e80df20622dea06fc43506e626ec6568cb50632042c21180de81b307a40f0860d1b66167418b85fb0be614dc16282d901b2426a18bc59d1c1232042c840bd81fa12dc24c80c7070a02dc0e786e3064e0dcc21a8317017a14c45bf85dc862f031c193860d062e0b1424181350e610c5e05b8f8f093203f406381e9070a0c9c2fe85f7055a0b0426789fb0e4e0c643f78137062e20fa3f7c48b0e611b8e2449031213102de05b82c3055617ec2fb85fd0592041407b80fd0dc61fbc0638ff3020a03dc19386791026133c6848c13158226946548cad0746049c5e449a586d20dac52547ef818e0e142b984cf1a6a27ec4dd8d468dc702dc16185fb0bee17f4164810501ee039407e86e3018e175c5358ff3070a0c9c4098373086a02345608c990c6631c465a8c1d19561c14413825d0b920ee2371c0c7070a204c26789bb0fb5133e30683db00d60f144cc43db97b60c7205bc2c30bf617dc2fe82c9020a204c07e80c705920b0c2fe85f70bf60aac25b80b707b63fcc09a832706e6041433c85730f5239a44cc8dbd0dc60f1469043db826a126408280f701ca031c1c283270cf215cc40987a91cd2304c4cc8dbd078a34843f786e2816f03f416480e501ee041416185fd0bee17ec1558135099e031c7f98327102612dc1648133026a12640728373086a1cc42428401086a15f405b83da899f204c21a80c7096e12641c2832706e61f6c3f78731090a133c4cc8c0907160d5c1c3862b09811fbe24487ef06311f6e4fd87da902718346d9859d17a91f6e30186330e2a0c6430f817315050c663268607149903f606383270212425c16281e103d217f42fb82ad0fb63fcc18c80fd0ada1ab47c78727134a12c404b8dc30c56413c24b811b19fa36342e88812934b0cbc27b8c531872307c0ab884890271f6c08482c5055a17f484b81e1018e0c9c7f9831901fa15b4356881309622692409c32f0e4e13dc629881318710c661478318902710d47c78cb7183e338c0ab88448fb7042416282ad0bfa425c0f080c71026269424c84b10fb526c611b90668fb70e143ed49a5858a17ec2fb85fd0c1a11c46e1862b19222f52409c6cb0d5a03f23edcf6513f6351a3e5c7cb0fb630cc3eec7dd10251f3602c87cc86130c44184881c917f2fec6b1488d8bf21cfc6754257992a327c12b8c2090ab1ea40dc8594900b30cc40247ef97f6220218ac52b0a7a25dc1b589cf13620c5450547a7996a) (ReplayFast.packedGroup 6 0x27bc67089fc8b2b26444b8895919c2260a2c6c11d1521161e18783010ff9160e2c382ef05c6160a2c3c86105d21e422c1c4ad10dd1596290833f031614022a8c62310f5152e256854b0fbe0c343f8454b86220c3c46244d79f9a260a268c41f14b5133e713838c899312b4803414b8782094c26a84c1083202ac0a544b38d421a720d6cc6b05da26aa0cfc19f035a06e224dc13902f6048a247c3c104a613041558483881a25ea230c4610c6511c601e84679142127c4534465818e117601e887488b3166c606445385ca2912222c16b1d990a46148888884fb116413e43e3807a18346e843598962395a078c53101e10a461488a4105220d621dec4b70b0632921c4c0f7020a0082038cbe500e230921acc29311dd027e2d1809f050a352c13383e10ba10b2647e806f14a1078670285d482eb33ac77a408b844a278a01ec08b023a00f4063860d01160aa430c820b1e92046414b832b02ea02b4146896c82bf0f8c40e830513c905162718459077a38e426b814502be32e43a0403d888a0b240458e45007a07841ac42c9807a16740458e45071203dc08280b70e7e37944cc403d859200f21c2cf611c2a0592164cd43011500f601e808b1c8a111453580c7070a0d640e782c888a329a42b08ac68593175c38582c90dea28e473c8ac0888b04241c4443795322a1424d8ab287c70c2c17f880e807b00f4722808a851f00341f141e9824e08f20f0c1e903c2031c1478d3b01ee36cc1ed8679052e008a209c1b90b250a3e08e8d4303d2078416580c704320ad41198cf5101234ec07b83db00ca0a5c2cc828f025231642a843e380320de483643db8ace379401043c38232140201ec08b18b600f4045811d13790e2e508836d14350e2669d808a86b7188c2f089ef058627d201ec08b18b600f21acce11011500f60458d4300790d5e2ed85b0865314ac2a5431f8832130201ec08b0552031c01e861904163d2408e82972092061c2988b71065615e4056831e807b00f44fd80c7070a022c6a3811d10d900f6063838501160474436861f0e2a180c319862313fe27d401e8c2b13dd06de02883e4807b187c1e08ea70516073c1b186eb0f120144008803d036e0c5a18cc9e7060a207a184cfad01ad0666184819911dd0b6673486a920ae123c73f419986120662161c36d1e9a1d22160c36d1e690ab620c8500854f201c402880a84af11c472a85f520190926012822c848b007c15340b78a7202da0f2c3d31f59053e0c4867e8203317419e8c9a81f7223423a40b78ace095c0348594813b015411c40959c3a34947fe408b816e39d404a80b715b202dc08085fb0e7e03ec00985f70bfa025426e814f206e0b040f282ad02ce09247de808b013a0ca2080c101016e2b6404a4101816e39d430b8095016e17f4080814f89ba41ac71184f101f60d5c79b41018202053a0b0ca9f1571025605b809501f601a4006801502c21eb43158594812b02540b080b70cc20912127d053121d0916009801d003e1f3c2cd82a70b2a0f0c127809f1edd02560b087cf058602541ad80b707b6004c00e801f02c21644229862b0b3e093c355809f0116091416c42c3812a0d6c05b83db02c20e2c1c48013003a006400f859108a618ac2cf824f013e02a404582d909fe3022087c5fd1b41025600981610a6e0b0c2c8859f08a633d400f824f0c5602dc04f808b012a15f411d823f021e04dc6d74095812a15e2161c35102c202dc1618bef086a15f4533812f02150b0e1a8853717de0c64161856e86332fbc1618bd9206d0b0e2fb8617058612dc0874161816e05841ed835909c61eb407d834f06310d6605b835900b603ea1acc0b702c20f6c00f835b06b2198433c4359816e040400986610c1a05841ed835b06b239d42fb8bd50c563ef400f801d07c60aac355808b048a059a1f1c38b1d050f6e035835701f50c9e385834b1d521bd422e43198b3a138c8368e2901f60c5629b8de482c302dc0b084e30c1a374a16cc10102cd0aae04f80a10b7d095e2b3858d0b0e02942644161816e39d42fd866102c20aac33c80b7206e095c087c435021e09e2164ca6b1a462b0212bc499016e40dc3308e7502c20b2412b42cd806e327212bc5fb0bfa0d8412b873f01f50b261b98d331d06227212bc0c717de095a153c5370cf1058605b9037020201ac07d83510826058413c84370e42015c09c41618932031c05b9037039e39d4080866100d603ec1a88bef0026104c19382a70ae60b2409787311cca1c840b042c989123fcc440836b17a50a9e24c843504ae15f40978a6684af10d40e78327054e08dc39884891fe622041b58fb30bb2095a153c7cd14cd095e0e783270ab208dc3988bbf09120b34468825684f3030411b810a84ef43dc87e419986161f8a085cafb0216331c1cf8cc282170e941cd8cce81bf04d43c940bd826a08e205bc0b7017a320c06f40fd9b8a090206fc0b720ea0aac0f280df0b4606647bf826b049615ec71689d281bf031c05b81e5212e292407280df06e60c9c2cf80fd0afa09da07ec26b1c5a09e42008730817b02dc05e80fd033207943f39075055629246d9824b0d4a085c34f40fd816e07943f380bd20ea30a42d282a7133217ec2fe8db31bc21f3c07e83e304d503f61b0814319da08ea06fc4891fe622041ed836b08ce1b4436986f50e3a187c2ed853c817b))))) (q (q (q (ReplayFast.packedGroup 6 0x187c38a86f10db50c46436861f0e2a1bc41ad82b91cf20c423d4cd4721320af45fd477585721ca23b2c2b90ec10c1630f87150de239e475287f5060a24d23b0c6cd0de239e429f8ea50bca0c3c15d846310551b6e73c881b2131180e01e86031cf61dd2301c72f102a128c3b242c1807a24a436d860305da0b02031c06305da2482399cd230e4f18847ad469b89c6019c00c80a5014e1a6c836471f83e606f46bf469b8d360de218fc31f0b211b76496893e895b0c1c25689e08bcf1ca42f385b08d431a843c8830d0f51184e6ae818e81ff03fc76c45b58dba0bbc490458790622e52276c01f1eb912b6311871e86230c44532418f831e070a171cafd1a91070e13b8874831f031c0c782e30386353c3d641c3831e0b8c309893b20fe1fea0c7cd4f031e12b44e6418f89da070c6a7818f124e27344ce86231e06357c6a386f5138a176c6aa853c89db070c4938801133a270431180ef1ac5117632e8341068e05f40c681ab03723c8c289435f946a287c2768e7714550c6639985a509aa0f0460085ef0bda131c71c8253030a16d40dc8d2d1a710c2e4b18f2912e108861af83608387161c0e1418f831e088422e42ff86320c2c17f881086232ad43298a86850b208478089ea8443031c0c7c221031e3ec2110c959031f3b44142818f05c60c3c6a787611399063e39387c91a9e086406c81cf1e2e1dcc3b889830ba61f344ca87ad0622187c38d871d0c6a1bb4110892310fe429413a818e8f9b1aac4c8852b1f691f266a780d9039e1eb484c47bd9bb24272355c57b03890a167ca87fa81b30364355803d050a0bc445946ab850a404c06c441f928e0c1c3f940d981b228ec142c2851c22036449486ab083d1e4e1b5846089571e4c1768a0b095628323c9c9510956254a20fc0d9083e1b6e50a82ed12b1193654885d8893f25146af8940883f0a1424f811d0c9a0bb462f841f12e11a7e81a8e708c9b0364142811d083e28aa24fc49f050a0364708869f10b5180e4b189ab0c99127e14280d9007a04740d685d8858300f4160841f142d0b06301864d093e250440b82c114491aae70882848ce314c4828446589723422142c0d9050a21d220fc4a50bb10b9e17382e311210b9e4a082e712310a1606c8277807a13e206cc2851c2209dc44d80d9116609de1428277083e38441778793050a384420f82ef0ff5107e142827701b21ad4708886a84ef0a1470886db05de25643b08d4f01b20a1470886db05de09dc338897f0c06161421a841f1cce089c63c4277850a119435582768db7036444b86db0ec312b42ec46db9a9e036445746ab8cba135e1a38341035605f419080af0a621af2232c0d9050a384423282ef09ae19c6311893a89af180c39486c10db51196435846509a3188c3554465912e158445a4413915e0bbc4c1427781b2353c14282771c22260c25689cb21310a1606c84650e4d09de1778671095a22ba054c59b01520a1420941c392220c143f240d99a9e036441f803d13160c3c55882e313aa27fc3118d5f023a2a5a06cc7611a9e070c06c84d6838700f43d6830f095a20ea06cc1c301b2353c3b0849904ee180c2568ab909a20da405c830913f601b436141c39a9e1d8424c8277007a1eb42568905038607642ef8d808a9707647e441c390760c3c48281d900de16c458186210efa39b455140d98386353c3b0803d0a96036226bc4ad14b503666a787610f7a12b401e890503b2135c0a780d913f91ef601e87ad895a260a0e1c6751c5a267c1a081c5047215ec0e189b6831f063c6b547618ec239ec3b0803d0ff61e4e182893a8e7b166c39e47619a9e1d842ec87930c4627ba3c9ca5b05c6357c4dc811d14a51d8601e85d912b10b0e2cf8f7e84ef0b0c6a7827705861d847bb8761058620fc54180ef117d1d86161803d13150b0e6a78a7d0ec10b0629582c101de0b0a34cc59f0d311d863c987ad061e1d8441247ada132176452682bd117d19361b684608bb30da4145861f0bb219323d4d09903b21a823c9c03d1a9e1e464c189630ca625623bac03d12c630cc4ac4761986620ba3a9cf2b0ff624ec49887148ce319c484c435b9a8e42642ef82bd06b512ae1b584aa829f15ec86b40cd819a053a3a4c87110c51d067e38d228587178416140cd819a10e2393c7271fb91cc63a982ef0ee91c9e17782e9124d036631180d88d5b112c35645af8a6a16ba390c5371bc11bfe2268bfe8ddf2f642c243e387c635c22f4c6210bd10ede18283b68dc7203445b420f89ce083a140c61105011b6e4ac89771321173638a871b0b9a1fac780892a8d6b0c3c18087c88d570bbc43d46a99d462f12350c90511ea194c47d465f8526248a31bc6db06bd12ae25586368463197c71b868304611a7e255836708c11a767a2895e8d3700347a890708d331d847fd85a720f919fe44382ef1291132667282ed099119e637e8bf28cc311242588a1288c3180c23087150c3e17647c044618d9a1182276c4ed129d1666308860f11ae35ca2cac06305e21b720b0c54902c1133e22584d30b29059e2568598821b112c26984cf1a1d003e270800f021a059a2fdc4e10d31177630882ef114d175e51181388ba71f544eb830f0fad16be15785ae89ff13fc65c9106859b04d416645ad8cee08e22ccc4a51525165647b838c85f71c5438d869b0d6a165417d89f71406) (q (ReplayFast.packedGroup 6 0x138c042879703c212dc58f885c83c3138c30c81f51f6e3114335820483bb06d400c80790be21864105811503ea3fd408184e11f6e37640ee84ad0479077630588770cda3a120dac019041604542a2807904a20b2c26481e1096e1ce46468219047a31ec02a81b5022607f462086690cca07720f0c1e10cde00620f0c0190caa0c62031c0d900c632f200cc11d0031018e0f08f908033018c00c807910120e140d280e31d860dcc5998b8b16da0cf42ad438580c601e400c88090b3203640e78385035a15e21c2c0630f5a0062160c12702e9006603180190b160b044ef83848583018c00c858b035a166426e873b0e2a1bc475985dd18561a7200cc59900c601e400c904d094a187c38a86cd058210e41c1856310b60dac5f54563896a1bfc2b144398cfe0bb41788864858303640e786da80331664031807904a2086400c83c90b4a136c160806500d60a3c83683eb096a0d8c20d8397094a309430f84b30aed0e5e4198794858300642cc82c1035a1cec38a86f1072e0dac7a143979d66206c2e243858b32424c7a1435f885e0d7a160c2c106b7079c02442c180f2018c25a86ff113209e610181df0475006603180d903be079c16084b506b6006404d80a712360e5c21c827886b703640e78063096a1364399424b826a0902031c11d00c63d7a03bc69b01b1018e03c835b0e421f243c0808509c60f240a88063043209441258385096e32946128cbb016a0ccc13982991ade01da3e4c35b00c601e425b837309ba3322390c35b00c601e4302873b0e2a24a431984b717590d6e1ad86dd89c2182c43946db8c3e1c543788e79178e177234fc72720ed0abe15781cd8406077c0e6435b91da0d6a024c05500911a6e0e786da8bbb3dec4aa442ba12a02ba03cc5dd0ef610ac2ee80790c9b28dc1aec35d0d4911c663582f108e1135e3088a2b05e2229a03cc0790856177432e84d71ebd177603c85808b7b0d1c0d588d8885701e42c242a78ea617746a341f1802e00340f840c5854e4262041cd5d01b2079c06e4079823a020c03c84e30b4a02142158d831d6e068c17a826b018a39f407f816503be04540a2c183028a0082215c079010600f421581ad046e32fc03c80830b4a10ac34d803d035a08dc2be8619041616f211bc42b046e02141e4821904a212dc42e8b1109662bba11bc23717e110ae0818ff50ada1f545f8407981063574041803d00f210ac1c7c58b035a1cec38a811904161864378803d071e073c11c8057033d0e3e29f85db071d10ae21585f1807a132439d87150956247c7a1455b86d60da450544dd86d212aa215c079007a13241058083020613847fa842b047212b6081812f186910ae01e81cf03be079c57b83630a861bd438d873a80f3020c2be85a3095a10ac119826504d601e42d190290bda1af408c9082885723a432e84dd0b4638fc08a8e6b0ace17c416e8119122a10cc054842a895b156c01e81ad0b32181430f8715095630ac256864c871f06b430f87150c0a12ac1c78c2b095b12b436e455b810615f42708c0a85a308e40978734833f167c3bd8b7101e1020e0418d4f033e1694168869f018a082c30c8115064600f4078855b16e208e40d585d79df2175a34fc083033e0c8c1688619041604546a786ab0b4a137c3cb86038b4a03c45b889e90e4221da168c5a5064615f41a0865d21f60c8469681b90ba1067e0418d4f01b2073c0cf8a910c0642620cfc0d90466079c06e857d022a167c305861901b2079c0ef83230ef603c443b8ceb16e2368c0d582d1067d037619183410cba43ec19080af0d7a04542b340838106067c30c820b01ba0c2c2d284db051e16f608c85a501e216f42dd869e8f4b1c9c319473b9f063caa34fd015015e0d7e03e8aaa861700f40d680d9039e12ac185838e81bb020c0cf857b007a0c642d280dd04161864078835f0472156e02b811916e10d7e01e8083035a1a7a06ec00d01b90c660d682db09560c2e61987ec833f020c2be85a30f4a03141858d97063216cc0cf83c30ab50c2e01e8083035a166430f87150d9a0d7c176830a818b01a4006801900ca01ac062873a8f4b00f42cc8083035a03640e7857989560e3c61587ec871f06b484c4083807a020c30c857b041619542d2866f096a1bfc3ae806900d6028c05280a71c020cac1c780230af11d7625a86ff09be082c30c8cf30eba1da68308767815a0a34792475d8416366481a82af144119be2d2892909be1e5c2648115032a1c9c3a986051a8a3e0a0cac60b0896131433786fd03291ce601e869f92522d6232ac20b007a195426c84b50e72028c052891b06561a7a39cc0d903ce077c0e7803d0e6733ac237836312520c24399465592520b6e06c81cf09924262041c57d0b461f24041842d1b2e12d47c886551432356c092877e81071f242be803d0b32132416d861f0e2a1b7c39c875d0466020a3aec7d70f991ce636587670e721dac3ae8da50ed10b6e17687c90f4a1f6c3ef8083846a080c16d80498106041c1b8804885b70b6c3f043bf86de1f3c1df8bc28fc30454675860b004230141b787cf077e3a4c08747df85da1e943e6c23900aa1f3415781cc8f9b33ac09787cc8fb70bb43d287c90afa1f5e2d187210fab045443b472189be1c841b783bf04c60fb23e6c4df1a051f262be803d06b61eb626c8c0a86b7132406c81cf0b32) (ReplayFast.packedGroup 6 0x24c11381f98992166430f871b0df61c54378825712922504179852b07060a04347854d04fe35940fc425783b223ac2958eb317ee095a049c0e30992166430f871d0dda1c4c3448715052e0bb407184c902060d8c7db8bf308821b7c2d082a705361884286809309d2230214dc967053625f2153c96512ea0a6e5a98d3c852f187c38a86f11d6625ac2e24285820615b42bd81f51f82045429a8c44840b08147af425585da0bc44338fd71095081607184c9003209542cc861f0e2a1bc41028227a13239e44b542119cf2021a102c2550032038c0818211040a0d8c29d8bf304ae25144a08943044e252a12bc60503b20adc47588e311ce17a4472421184aa166430f87130d121c6c31a80e302060bb410283631f6e2fcc220821084ab006401b80e30c3201dc0e78c1104aa0bb47e9909884ab42647dc88cb1fc23f8c113c423087d08865b88e88842300641068b531a7a021a106ca2705da095467488c0840b00dc00c81cf00ee166430f87150e361bc431a8eb3010e23ac0ec8948810f0bb44be88c91fae263203bc1030ada01741b88115010e0ac46cc81191c8e16ba01bc019006e01dc6a1847101b2073c3e5909880ef00dc00c81ad09563f542ec4037803200dc25a84d900ee00f462f8109200611da03bc037003201dc06c811783da136425a87bd1ce211dc736844d0dfa06ec81a8119024a049c80d8e71089a17e42fa8bdd00f31d9c195407789b206940818d3f0b5100de62d80370992006403c860b01b21384735407189c2040c2bd820b047a0b3412b405d8416040c1684037803201c42648077022e00dc441904d0c22017201bc20b047213840818037025605a208bc019099201e60e78fd5213101de3f482da80e300642cc857d0992187c38a86f100ee1b6c0e7807100ba220a038c4e10206090402a82cd1502362200cc019018e01c43bd801900e20a5c0528e11007a0844011873e80e300643068071012a01e2062c03d09ad025626d887280f3006406380191a7638440f1811d01ee350c03c81cf008600f404a827d13f60bfc0628c6b05e20b4c6914095807a21b4238861f0e2a1bc42a182d305c60bc41c5407980e226d400c40718032031c2cf8343003200f469d810901ee38440218567146e0aa4306861b0b2a350c0e782ff2131006600c8d4f0032357408e809500e2006403c81170b6a081406c84b718f6169430c854506620944191826b04ca329403e8d51044e2f9431f8c8d185e420a102c071012a006427683410c3201e416a85311fa1045e04a801900f2045c06c85a512ba056c191826b04ca01f41068619185e3a2a0adc6ff02b5045e03c809500e213b40f8811702b6186400c8323041a08140d585310cee3f42106c12d067d081603c809500e207c4102801882b7137c30c815a822f01c403c8019038a10d477f81cf012a18141918221093242641428d19028e08343cc872f1dda3cac2e68fdf022d0a1619181f10682081630c83210409088600c832300e201e426789fb09ee059c66d82a7041a2d4a102c0af0b3e30ba04ac11d012a0a141028079012a01c400c81c5066203642d28a91096e31ec12883bd04d609946a88ea317ca323413888de812b08140e7822115220252142c071040a16d45f883110f2108866ae8018812b0b8c04a4205823a00646ae825100f20064198820500e203642d2826b1aa2099475181c50d5221b40b3861f0e2a1bc4110801901b201e40e285a504d6354413286a9050a0ae44354285854e13443a9422198de2ef46348e790c7d081603884ed00320c8c10282f5034613844d488a306ee405c7db420580e2059c43681cf05c60c141029098841b0bbc35a420585de0c3c3e84071803201e403888370416015c30c8323023a067a038c11d00e1025684c8843132101c603c8019012a071410c833104a21814165886d152212dc30f8ca5175a1c6c38b86fb00e2081411d8c7b03ee2b14194827505361a04349877505e508160388079003202540e281cf10da2a4430f87150de239e4562407180f2006410285a5012a21b4548861f0e361bec38a8717096e2eb45d58071039e08ec1358bf103ee083419485a70e5a3372106c6050e521d944c8407180f20064102886d012a2a4430f87150de212dc191821904a2150c1b1820d02a23adc0428e2907de0c8403880571ad9083630f87150ec20c12102c095152212dc0e2843506e633241dc8cdd1d26042a04ac1c5023a08142d284df0f2e21b413c8d010932187c38a86f104f2340426f860b012a012411d824119d604d409b8475067e0d8c16b82cf0b55025613c8d010c16073c0f3853f0a8633ac29483631dae04cc81780f90dfa0cfc16b82cf012a0882102c11d10da09e410281a30bf63adc08184e10f16058c03f831315ee04ec61a836309320bec30f4205823a03640e7886d0c0a059c30f87150de239e45e3828483c31b4c7cf41b589b6186425a86ff02b733cc7e8820d1a01006600c8f5e80bb187c38e86ed0e3618d438a86b90dc6192c20e8f7106d22f1c15c83d102b60cec02e894b0ebe301a00cc019036a01e430c820b1149077608c80ae836b047400c820b022a01e40da81dd034a3ac42c581e101fe3ba47f68d1d1a1638a20f0c019036a0e3c0eec1b50032082c30c81dd06be04640cf41dd8caa0c2a0dac019022a01e40da81dd0b4a))) (q (q (ReplayFast.packedGroup 6 0x3c01e81d109a604740c141db83b214ec5dd895680c7018c47741d18416045401e809702e6060e3f486050d0a1c8c36a832f09ee10d4487899703b231dc6718845156e2a745028da5155105ce30c844b1f4a14c418e8d1d0b110576302870b0dea182c1b1853d0a5237bc234899702ba243a062c44b07190206270860b1a29003e36e8d5d001d01de5538a631532107418d400f801e006600b890e801f005c00c80c500ee0204227803d1faa040c27081730e6a003c1019035025a060c0b141b58bfa17e42fa820b0ed236620b9c9fb1891003e788800f19d5000e2ce844f0bfa17e42fa860b06e24274001871f037a40d41dd8e89209230b2040c9fb007a3f540e7810317f23b5a03bc08100ee047c6754081820601541b8808080ef34cc03b82850d0a00f448981031dae0d8c02e40779a6600f403b80d8823f080c62681191c8e40d206cc4f7065e15f463e81d9132d031608180191a6600f400b8bf306c6093c53580c5050a0172062c103002e0064535824f17e60d8c3a2810317e60dc42258077018a17cc2ce8e4d07820c7a062c1030ada0ac469980718c1617fc29c87e080c7240c479811f121a144419e892280bb18147e58f35131d006600b805d0032243a02ec1031a6600f40e7891300ba0cbc3428ea50b62348c36b85db0bca0d8c39a8499006d017608187bd17e500de23f8aa08033040c270803d002e181400c849908ee39741b1803712261a1402e40378206397400b8d3309ee00f4489832f0d0a41dc01b8705132626044a68d3712ad006601e80170032018c34289970c0a00f4489870b0dea3f2c0ec8e7900e2021e1b48a6280c700f448981030c0a2fcc1b18a6b00bb3cd47e58071131d0066699803d003213dc489832f0d0a41dc3748037132626047838956806f3f2c0ec836318fa01742be4019820618145f98363122629ac7e58993129a0a546718e66802f006401b8063001a005c0f78e110e61018e0438d4f00c5021e0438a7d010e00dc00c803d00c60cc410c82cb018a00f403380a7014a028c0d1807b0d41021e01b8019023a1b2c3ab803d0d461eec6af87b080c7006401b800d002e00f40f98063010e003400b81f31d621d6c06c4087823a019425a803d0eb201a412c84a5072d018e01e803703b605cc3aa84a9007a05cc00c81b500c6021a0dac037007a076c0b987550ca61d8c0da84e30c22187c38a86cd088603947ec4173806e076c3658ff502e61c540e884a30369076e3ce876a83a3187c30881b5823a0e5a0b9c0190fd21a7a0aec1d91f9640040cd415b98ce066a01bc037018e00dc6a7815a80a306bc2908d9f081604740ae401187821bac3c48317002201420aec1af0ac9035e09f84b51cda079406b40e983b2066a062c5d3213203144b187730ee2233c17987fb127611840ed81d10d22188c1b2800b01d2358a062d099018a057415e817311f5057606287a911f5056e0ad811d02cd056e0ad8019023a174c0ae85d3018a241447f8d5f035b188c46e419b8c0a179a0aec98312e224ec3118d5e82b7357401b40c5861a42f205ec619041615ec6a04093807a0ffa043c0190336021a031c19b05da1fa403140879faa426444280638f26258a01bc11d006e018c0628d43010e31ac01e80190c3e1c54049888a810f00dc01e8063010e0bc42334087803200dc01e8d4305e21f1406280868127024c0ea90990f661f72049c7b311c1021e2a88d4680c7316c01bc037035a1cec7988f42806f006405e81ed006e021c2d0809309be056c25a842d1a023e440318ad1003616040ca84110a01056e05e904d0c22129430f87150de2024c01b80191106056c21c838308fa057410082ed1f1639e20aec4df089610e4441871d0dda1c5432d86f103ee39e41b187c702ba215a0adc0bd209a184400c80930fd200dc302815b036a187a0adc115032902f60438037017a04d6305821c817b056c2cc84c90c3e1c5400c80930fd218140fb83630f4a024c01b801917e6041c0fc80bd026a07ca0fcc203098a19e205ece6d017a2fca0fbc7e90515056e043801901261fa401b86050af604540ad819509321cec0dac7a50e29021e043904d0c22024c01b80190b0a12940fb81b50ac60e0c21c41f78c3e1c6c31a87e91106095442b9098810f00dc04384b51a02080c3ae857d03ee08ec01b84b51a0206f40e08205096a00dc0fc90351d1238241dd81251ce20aac1e182130a4908166f1903503f33a2470483bb1b6107de2be8203047604d60de8246810f132410285990c3e1c54378857d0432006404987e90c0a021c11387a50032024c3f4860b006e0b2c0fc81071b220b640fb81d91292251409a894083ef23ac47188e7026b0e0c5cc8d5e810f13242cc861f0e3618d437d87150de200643f48605041a08440e787a50afa021c2958eb307060d8c2a68e6d17e607dc09a823c840b132400c80930fd200dc08a8195040a095c85e8727093d095e47188e711ca18846af4205899200643f486050e4e1c2c6a386350c220832049c0370032040c2b68205012607b4826825710ae09fc21c858107260e0c63a427f8c321a9468e845884af038c264904d05e2213484c86110c3e1c7437687150dbe038c44185a10206095c1b18fb717e6110445e884e84af21342e24093806e081407184c9020600641658219050a166430f87150de2) (ReplayFast.packedGroup 6 0xf42e983231cde047403b805989a60312024c0210046005c007804900b2053419180f90c32082c08e860280b30c8c198810f0d5a047419784f700b210d4455808d8afa336202cc2510432151430c820b033e10d4455805717c2322431f8ca0809300840078017009203943028059023a07d401e85d301b101662ce80f9020e182c08e81d1032a29ac14f8315030a0cbc391867107621b5422084bd155901260078021020e0234011801700920162038c03d036e08e202cc03d01be174c0434049823a079421a88ab009100ce01e820b029e15ec08e8115047e01540f98ee9003e3f02010c023002e003c01e80210e7a0474019827b0e0201dc01bcabf141100ce2cd873d0e0200f42e98323023a13fc42f8076804300cc2b6803706b6008201bc023002e00cc26f80970b3a15b410c82cb06620bdc34a86410d1e3594007803d006e15f41c9807109ee0cbc62181f718fa02c45f3805500b2423c38f8ca7191e03b41388cdf03fd02c676f8ca680e3167426f844b1c9a0f0468c8d1112f500de26f80970b3a00f430c820b03ca0464078829f0d0a0cbc5b881ab00ae0cfc2d6815d006d00ce011800f0066094400b821905960cc417b86950c821a4c3408435115601c42be8c3f0586328c76f8be300b238b46458c2304e22162038c32304320b2c19882f70d2a190430c820b0a620474086832f033e13dc61e80b100ae37e45f040338046003c21a8017115600cc024811d0afa0cbc27b8cd880930864165833105ee1a3c6b285450416047419784f71912436c6e081fd196e325c0d98d308067005c455843504320b2c19882f70d22195c22d803d18062fcc3de81e50afa05cc61f8c791dee0aec01980f28047008c0248071029a047a0c1c6fd040607a20a6c11d13a2043c0a1c44d077d047e00b800f00460124038810f023a00f449486ad00ed043e07c81070dfa21dc158897280e3082c30c80710af62292038c00f002e008c024860500e200f479d811d0b3e082c0f286850e52069c30c80f101f2041c072860b03de265c3388d8f05420afc0e782650b1e043c0a1823a80e3182c2368872809305342b6802300e2047c024837100430ac40e6802082c315b4010c115004105360118071023e0474007803d002e3cec0a68bf300ef181403b86850c0a1c8c36a85610305053601e8f3b06c642cc6ec814d00421ab4535860503f105360208214823f168c105857b022a08ec41b887700ae15b481f40fb83be047a038c023029a15b426f809702c201c4024c56d09be3b5c2fe844f10ee01244b980fa80e3005c011814d09be29ac2b6809702c215f4007803d1e760d8c1b882b100e213dc1978c43029718146918f35057a263a038c5a50896052c2f9807082c3182c08a8877009207bc6c2414d801e053408e803d002e10d43028f3b0afa05841b18bf309ee1a14197807719b2310c2958ce30b620af44c941f99e6a01da0b0c60514d63cd4563414d83f2005c007803d1e760474302814d03de1a1439186d502c1053608e800f002e00f479d860503f21a1438586f5065e13dc08a843506c605344cb8543057a30f46188ce30a9107e6007811d03cb1864298811902190746083860b06de11ac37341b7839e018a0c2c4df036e36fa011c1d10e02008a048ce4d04a6024449e8d19030a291a0e8c023002e003c0e8811d007a1fa40f281f901ca03663428063039e036448741f9802e003c01181e503a2047401e84f70fd21814342832f0afa01743858c4306c61bd486a849903ee39e44208ab319de28f20fbc1cf057a036446641e583a207940fac4df13a2167424741e58896047401e87e90ada3b5c1c983630afa01745cc81db982e2b1a0e8c115032a00f43f481d101ca1a1448780e9132d074608a8195023a074201bc1cf006d07462b6803d0fd21814342870b0dea06d448789971dae07641b185428307294452c89ed1046369452a40638c0a1c2c37a8e790336263a011c00f002e00f4031802321ce07440c180df81be212455d890f14d2073c5bc41838fd2021e02e8183010d074607c8107007a04742bd8ee91f82007c0f990d68047018c00b800f007a1fa40118173023a1fa4302868500ee060e302870b0dea017473c81db06d223ca03bc077156505ce5f983630f7a1df402e80df9092265c487854b14d1008e01e87e90c161864105811d0af607d406f832f21ae073c3de80370c5626c41f1820700263f04830802281bf1864105857b007a304411d4063801e005c01e87e903a203940b9857d01be1a1402e811d0c0a1a1438786ed0e1618d437a843509ee0cbc0318cd903b6338c0cd899281bf15f40838435007a060c3de81f3182239b400f8ec901bd060e2be803d0fd2079402e8363049639b20b9c0f901ca00f43f4820b023a05cc3428183039e066c4cb4183807a082c0c1817389a605ca0e8c435001e005c01e87e90c0a07440e787bd1f1e0d645f984f7065e1a1438586f503ee15f42a18cd9184e39e41e68a6283ef00f43f4860517e61a1439186d503ed00de3028bf30d0a1ca436c835908ea11dc220849906ae00da0fbcbf306b218140f7816188e61264342816110922aec3928a4483df11340da41d1801e005c01e87e90c0a07442be81e50e161c3c02e86350dda0d8c1ac8bf3065e036403141e5a03e2d2202ec60500ba3cd448541d1802e)) (q (ReplayFast.packedGroup 6 0x1a1c3da811d09ce1b5409e84bf0f5d004600b800300161dbc3a782eb0f4207c43b7874f03ae00d432e80670f1a0c0405380a50146019400881a30bf6163403d87ab20760172008c7b90cba1dbc3c683010c461d3c0eb8019002100d63dc80a701361f042c2843d084631e2005c0031ebe353c0018f5f002e265c6ae800b0006005c01a834703560c8c21580f1038900d655d8035002329ac08e9027152209fc0084035820e409c5358019813a041c81381ed121e03a413f85808017005c4cb80350016006403f801700ee0c045044077802e000c0d18a6b00ee075c691819b01ca39f481d40778c0a227c43c83010c4a01dc346836d112a2fc46668e7c80ff068c2fd89a905ea01fc07381030006005c87085851bb222ac21a8f19187e0af463c40e78302405a04ec4b101d900d60018f5e8033005c00c8a6b0c0a00dc39486cf0e161bd401a883907fa20b201ac017006e000c45d81d7221a066a00cc01714d6005c00c8f390c0a066c2d88d2301ca17941b1884906b22fcc197803194120edc55640198006005c0eb88ba8017002c00b89968017005c00181ed204e03fc07980e7013a005c53583310006409c16580191d4a0544302819b0e1616c469180350cf614b4297852b00162b2438286730526097c2e4826100620e9c32481c7045d002e17b874b0e9a227c34880eb0015039e07980170662000c16580e6820f3bdc7df40fb81de227a073d0270c0a02c4535819b01ce16c4294810714621c2c31a867b04be0a4c07d82430b8e169c7448802820f23e407787e281e7005c079899681ff0a442c28c6e81e7005c058800303da03cc48740fb8526197c275883881e7409c2c280e9969203a47e580e506c62fcc1ac84f7065e31f2073d02705ee1d2c3a6885110f21f4c34886231f96066c2d8803501ce14b4297800a81e3168c79686a50b0103b60ad8d2280bb181402e80ed03aa06b2076cea90bca18e2071c07d01a100462e98605001e16c4691870f0a5214ac1b186e10c0e20ac53789f11b4a004453a409d802e0272007cd230b6214ac00740df81420eec24181ca81bb1a2c73c40d78b3602bc0dc8f2d039503162ce80a10776109c4bd40bd9bc60ddc23940038006012600b87c2800701246a78017007a035c00140778c0a348c39482bd0d821b3c6934003802e000c08e8a8b14d626bc3034049809201dc00b803d1aba00da058c09d119a0c0c49c409d861a0c0446d4077823a01da043c1a301fd01de00b800314d62a443038a8a80c70dac03b4023886a0dcc25b80228093047400b803d000602c4024808700c602f4368862f013902c606280171576005c0018049151602f40588ac6817b15ec41b811500aa015c05e85b70b72077206cc4e3010a08dc0388cd0816300f40588996810f0dac04340d7932e0c1c522404980920316001801706d62a2a048c877047501de30280d70e521b3c38586f50a7a17947cf40719a3a19ac1f64049800600f400b804900ee021c038809080c7024404380c500c63ab44b740c585760c1c73b8a28812326041838a3280e300f4489825104320244183876d00e102463cf807080bb0c9c2ef85e10e861502024c003007a005c02480911576035c253805c8123005c5454049818a0124001801701222aec001860501ae1c2c37a858d1b25035e2ef85e10aba3e7a048ca7b0846047453d860514e20c6c53b85310122115c0da40b1894e02c475985e103c21bda062c017159102c6302834b057a0c9a04eca3d060e263a043ca1d060e258203bca41060e264a038c4231bfe1edc79984a70d661ba438290a5075e144c2e4804b01760cec0b88d588093005c0018a230091018e4c08f1512c10176302870b0e521bd43678eb3150a3d5c4c74051971a348a024c43506e60474011d03b152222ac662400f86d2276a001c00f09b212d400180219b06035c0284003801e000c09a800f000600f400b80e31e76008c010820b14d61142010c02104f208fc02a82c0804301240938ef5089e0082024c57b01c629ac01e8f3b0472077c0f3807102e9008e00b800f00060124105802280930474024805d096a13642258119024a406a02ec049024e12d4738803d0f7a08e2024c03d01c63cec25a84d91dea1dfc23b844d0d0a1ef41bb8055047a15ec0434003801e000c02484b50dfe340408e81df0eba15f407d81831de9012600b800f0006012425a803d0c0a162c08e857d1e76017408380630dfa33ac738836306aa01dc342870f0c663cd4362870514c61a645614077896a0c22031c01f03be060a02ec4b509b200f477a877f08ee1134342836320460ddc0a58c3b00aa31041d18bb6809312d401e811d0b163cec1848a6b03de39c41b182311a4600ce0e780b8804312d426c8ef508ee113443b809d06ed000e00780170042038c01984b51a02080c00180e5007a244c2be823b039e07d43428062806704743ae4021802e003c010802381c600f448984b506121a1404340218006049c01e820b023a045c11c4003896a136423b87371dea00f40108d010eba15f41018003047500863bf8685096a136423b8363007a244c02e8ef5089a12d426c8477041600f41bb87bd0139003e00b800f00460084083804901ba01dc2d080330646041c07c89d10d7a02c402b908f1d162152058c3db040600f42e98a6b00e3039403840778066) (ReplayFast.packedGroup 6 0xaac005840d04262b3a066c1af0a1e12d409f840b0199051e45d8011828e031c0084077a0060d62008c01105d2114a008c21900ee052c10c80108297031c03f4011802201ac03b4147843201fc0a382e1132d051e10c807f00ed05160d189a8826b05144548003139204d41708978826b051445480c702690516556803d12f2000c7e7413585ca28ba08fc58f07cd04762458d1c823308fc74888bb018e08fc74881c51a9e000c1a3818d0b06104c30788b90c3e1c7437684230a2503ee07d8868822f28fc1b58f6a814b02a46e3407b818e0062030c9570ff201bc466405f80c201ec3b9803d0ea2017c17287a280f7018402f82df0f450186001878480bf031c3c7877300be018417e406b80f603da034c06900d6029405383ca817b23b400cc11d003100fe1a7837c80331cdc6998003089212c46018359003204e401d80bd069e045c690803f1311045e24b8f4f0bee0b1400780d9006227ec2b08a3e803304ac39b8d33189633c463083591bb2246c60184b10232000c224811b065a13f408b80bd069e125c7a785f7058a003c06c803113f615842448018823334cc71684b10232047608480fe8233064c1ac41178962112400988530cc218ac78d41159b5609aa007cf3b031e003a089c44b1b71043e02380bc821b0dcc1bc804102d9041e1e98590820b0f7421a4015802a42ca06ec1d901b9040e02383e280372b1c00186130061005600d80151a022402070c0e1056502a605280a881ff000c27c4093819e024a073c60f01cd01fe03f8f5e81ef000c0e140a38146264a002c5bb000903d60018658813f0a3404f40b78a6202da079c2230c7d03c6001826e81df0b2441a40ed95e603ae5cb839d171503a61568db90ba101ce039892481cf185455040d980061fda062c6170b01028e4c3809d80f6290a04dc0030a110256107850b18c9024e28c903c81231bcc05f867c811733dc27b4087897233ea041c25d0965020658e862c80ff000c309874880f7000c30940799462264a03bc00313b90176104828280331e9c02e801880e71ffc07789be80e3000c173896f1fde270a033c64500e5019600187d880bb0eac1d18cb080b312e427b4051a19e01440e990271199014645881d3120d012600181228087019403583ea807f000c13b40358506386c4494031800620a2011cd1d21b2408c1f240218aae3a4a00ccbcb073e2f32005c40d0b7d000e00580030f7d004645980211581002e0058019007a000c459801100430bc451d4019818e002a00bca071a95002e001800b1a0e2b02005c11d0015003e4a3841f1031002e0018a3f1a9e000c51f80110016003c041800b001e1aac008886d0b4623b4548861f0e3a005c376845c8017000c01080190016000c21a8a91004612dc01886110c3e1c543668a831fe22982018c373151e29b454d8a4e803300640018d5d147d00660018a3f064604540a380590031002e00580030043353c51f400b8006003c00580350b4a138c0428071004200c42508237007e12dc0218619041615d408a85330121010e0018031004212842d280d90706261455e403f8102003a01ac4e3010a16940d18eb7010e09ac73e816503be03d40a2400b8006002c51f403192d22a52010c937155d002e00780210646000c0058619041604540cf89e90356015c2eb400b95222b0454b800b150621b47b140218042003a00cc00315822ac40b38a970c220062010c3230042186410581150c050086157835b029a0582007c00300223d5408e80030022003c0108d4d118e0e048088d468043136425a80208033187c38a86df152e20fc4ff8da51549003e007801780062ac2008c0031581003e001898b023a000c54b8909061a2b041c08d5e801b103c20b400b907e262c0778a828007012408e800b001e006451b835d0006002c006800f0032005c64180c71a8628dc0af8d431a76042470881cf0c32183438180108033003c0058003006a34a406382a90126064408c81c10c3201e416e40118b0a40ec028400f8016003400b8011006a006469d8109039e350c306809514d6057c0074019806a00440058d43001a183400180171a5201dc08281090712070477782251a52073c00c859b17da08741fb83c7011500660cc857f05222dbc01884db018a3a246d885b1003214ac50040319a4616c429584c2801b0474005803f006219340058e111a76039400880171a8604240e78a6b001900fe08e803104fe002c6a18017002200d40e78a6b03320172018c11d0016350c0058017007e34ec70881eb03c6010c07b810904fa2a34197860500622122021c00b1c22073c69d80110006005c2bf8109108e03945b7800d82be003201fc00b00220aa40018017033200d40e7822500ce186401f80430212024c7778ee905ba061c53590491a4608844d2403f8022000c01a80671a5200fc16a8187065602b414685851fcd00fe00582a90022005c0018291006a019c30c82dd1c56372c67a803f0b0a306461b8c93193e313c17c8157101d01de69d800a80cf000c01a81cf0022005c14881990afe2dbc02ec5b10a562b1a01ace110015006664f8c9305f238ac6274011818e002a006c6050b621ca42f2852b0d9e2a1421b84628017000c00b800b00ce003400a80650e9e1dbc0f881d705d61e843c68011035206bc3a3815301ca044c20286cb0a1e)))) (q (q (q (ReplayFast.packedGroup 6 0xe845b08b6316da21f4090857d166e07ec8574071874e2d8430583a116c60d3c4788bfd1b69006e003801b00e201d42c28ba480eb161427a401b803601c62c28af28037001c0408585174a057400d404f809e01c456e8223166901c6114821a809f2b8c59b821f169500a6313860d0052013c2bf8ea300e22d1c132815e80e3189c30681bb00e1013e02780290afa0902027c003005217b43138ce7213e164a014c0070c16189c3068029009e01d404e8af315da157c2ac823315d22bd41358add0732170c57380a30136240402082bd1aba245a04ec07504a2013c01480070c16189c306809d0abe1564119826b09e602cc5d38b9304ea100c1ce83a311be2e0c115833106720dcc08689ad0c763dac1e48349173a1a9c7cd83b2816718341d08b9b04ea170c46f833101350276003804f00522e9404e8bb30ad61dda04ec2190bda17ac2d3809d0add01d602782190052001c05980750abe15ac5d28bb3013b027427a8b46813b170c13a860b074e2e2c1b988f1079224745894075800e02cc02780290eee156411984f300ea2e6c1d08ba680eb17b43058627013a2e4c1ce8b8304560dcc31e83c90c8e01d458789ad0b210276306809c8167013c01480070c1a2bcc576855904662bd456e809d8b860194047c09d2039020600385850eed013e0408029000e157c2b58ba5009e2eca040c007010215643bb40818bda17ac812404f8b86004445c4029800e2db45b38ae30abe0e845b1401b968e189c306826b02bd001e003801b005e00a42be85850a8a08640278aef01022b9c1cd840115d1020656e8aef15c618a4305862706e60f7c1e4828f04d62b540408075084e10bc324910b1b1602bc047828915bd013e00d802f005216142be84010432182c06780ed16d202d45ca402995e62d1c5d5802901d900be0968023868e0592003c02f025a00bc0038af30b0a006c56e8499004608e41a2860b15b62c9c50f8ae502de2b8c10c827315e62b2c30685590abe2bd45748403009e28fc0a5825b0c0d001e306800706823d7a022cb6316ea2cb43888b0c800f0864022802f0046006c2f68627025a04a420080fd020e001c1eb8590800f02cc6da86430c62001c1ce8b6316ea0404586827302b5001e5b98b61162a2cac0038b0a820f17b4305862701e7041c1b94045805e008c00d860b166e2d1c59c858504e608642008b3d073a2cec1b983d307be2cfc58083fb025a13bc0b78b24805f011400d860b019e00bc5778b69172a08a405ac39d170a0dcc1ef83c901062c42017c60b01da2b8c5728ae904e6013c1cd8ae706e60f4c1ef83c915d62b541fd802f016a0974384816f02ee2b6c6898af081db182c1d483a317022d8c1b983df04520f240418b0c819f2b7459e83a316890116011801b008a10042c240818c1629f487f404595e62eac014c4090c52189c0b98df121e611e4022802d0101008e076857d15e62df4067802317560e8c0b98d05172d008e31486270a3a00a4245802280532bcc00d8029168d033e00d80ed0afa2bcc5a38b7d16da033c28e834516660cdc0798029972e00a407540f38c16287c6828b8b06ce156c50740cf819e03b42be8af30c522eac1d18b9708121552076c4350036189c079826b01920f7c21e857d081203b2079c0f30bda189c260831507a615f41c880ec816702ec0598b0681e70f24067801b07e210242be816d15e62db45a38b7d1762009405a825d009609cc0bb8708819f15f457980cf171603ac1d48e811755033e682857d00362d1c5be8b971a2600a6579802916da08a413986290c16189c599816f019e0fec5d089ad06a20f4c5898375000e0202067caf316da02ec0a6407198fe07b200dc1cf0836033c00d80f315ce04541bf8409030618a4305860d147e3dac2a186f70d6e1b4c1d6849922021274038802d162a417c07a84f1091904565b080bb0c1a00442f685eb0c1603ac5c082330afa1bbc1d18b4d0a8a169c5c28271028241ec1a38b2b0cc6026c51f8f6b067a3ccc07881970a2a05c45c440f38c16183402390f301e62ba408b871904a20dcc00883c902e903ce0798047022a2bac1a683fb15c643cc00d86290bda17ac30586270c1a0dcc79783c9051e0f7c38c826715aa2bcc11986ef15be169c6978287013628fc7b58f3301e20ed480a86bf088903ce30583730c1a006c08b871904a2011c87980110bda17ac1e483df09662c1c1d18b13162208cc2be86ef02822c142a28aff067a03ca08bc0471d7d0456305835107a60dea06cc0470c16189c30681ed09da38cc1bd83df0229033e067801b8c1a07b40f885ed0bd6000c0088f5f00fe1c1c69788b10b0a04642b8801a819f182c3068117068e0d040be80cf01b2000c1928185046606ec14482171f2e1024057418581b217b42f5823f0306102437741839a9e366a06cc3630c52189c20680d9030241b469741818c16183408b40d981b2353c21d40d98c16183451f8f6b06da03620bac3df09662c320b9c3a9171505b65898d1701d90576478815c80a301445a241678c1a03c20b2c60d01fd058630688d482bf01fc028415d874e2e2a0adc0b504ba0a62086cf2f021904060808333066a315a08fc5cb023d054e6a88674829f129c30341038c16347c081840708e502462f68a7280bf017c04840bf80be02fa0a6c05f058d052e02f8d6a8017) (ReplayFast.packedGroup 6 0x18346a8883d00fe09ac4568050800f000430590f4800300040038021004a006c00f83a307520eac0038027085a2e4a012c01b003e0e8c00080470c162a44306849100562c5a00fc01b000e182c306801f004a10b40238ad7005736dc880402580360004003860b06e62b9c1cd8ae9004337ac5ef86a4803f006c003862702221744576839f074a2ba40908ae680370004305801b15de0084574801f15ce0e640128aec803f006c57780010c1624040c484870091006e000860b003e1054015802116d22e141b988f1069e13ec1e48b111e5e006c0418b44804300040038627090a012c28a811100421742015c01f0002182c1d3804500562da42428515096d00ae00f83a7008a00040158491000e00042168629082a17bc68e808a8097182c24284b6808b00040038627022217445d18485004100ae0158001003e001c2e0809300962eac59885cb008a2eba025c4150c5217bc87684850a2a022a00fc001000e1704305801f06e603ac01383a700560e745c98b630126172c5968b9b008b09d411640278c160dcc01380eb0002001c2e0804d16c2024c28a903d0b962cac0648b8f161609d4124401f803e01141ce8b63000e03ac1d38b930b962e6c13a85c100220e745b1802b00a60cc40c04045804e182c000804d004b1454027401f8792182c306801f172a2d8c01283df161a0114259825104ba154c59e404596c6086411480d9167900963058001009e001c31385d116c6182c314828f0002145c596802517220d444d68bfd1e5e03445868b1709e6346c0ac8229008900960008517165a140c5c980070c4e2d8c05d860b0792012c2e083b107e610942a786c90d8e0d2435d80bf07662dd425c818b090e03a200fc60b1202189c314828f0096000400383a1004a016c21685171f5201942a78b9d06920fec00f80671681007e00f8b2f16ce000400385c10c1a13b484e821901c6017c68d8b7680cf2d9c1e4822b0c761a9c1da4065965e2d9c000860b06a226b45fe8f2f161e034458c8b411a36056414e8b7680b7182c48083a1004a0004027c487096d00961e48001000e18a42f78ba316d210b41e983df01762e7c588802519fa12e418e86b102a2019a013c5870752441200dc229009e157c5a3400180ca006c00385c10c4e000c008805b00ea00041988d4f1b6e0d1c0d18d2f025a173c038857b0132009c0238baf16d209d402940998c162c5458d8d051e4e2a42038c0110c16183403f87d3115a03ec58d40018c1a182c7b580070036019403a800106e601c4040c12d024a01e65c28b15005b1274016407196c22e24314860b0c1a2cac0b8833d00e22c54094852122022e12038c60d147e0044001860b004e36a40a880708003001c00d806500ea18a4305860d0bde10b4880800116d62d845b4812912020f4c1ef812d096e131c5b28169023603d40a484bb16410006305860d0036001c21691010862019403a801100f2000406a8129170a2ea459883df134e05c419e8b1102a21caa000c01b00ca0044306800700ea10c4216860b220201e4001805b027212dc08d8d2d0102009c00083df162902061368431002217042f6822d00a60ccc0548b2880f302ec1e4812d02f604945c28b1b03620f7c0138edf02a2382c5884075830200ac001805b002217041988347035634bc096807500a609b413a8dcd11a626845d7407587522da2029c0bb00a50196578801b0c5218340328aef00ea11e40168ad71b6e049456d85210a0e03c203ac01b15e201d456b8db702c901d60328aef00060394016849b08f6007467c8ae880cb04a4096834700c901c60c78ad280cb183451f860b1ed6068456b862900d60dac5698ae71af205a200dc01b00ca11e40388aef019604a456b407180ca11e400d8071174604a40658b1880e3001c08886270ba2019423c801b0bd617bc1d083a700e204846de80cb162d01c65c2848b0099019600d80070c4e174408886290c160084038806515dd01c6314860b08be019629184b6809b2e045c183a115cd00a62ab85808037006c31484990a3e001c3058aed009a00a458c404d8c52126428f86270ba204442f5860b0bde2a4435781211b79006e31484990a3e0eac578801b008e36dc56b40478c1600a601684791521006e2828166800f006c01482390c1601d40328ae712020dcc038800715da030c0148adf0036086431486270c1a3cbc023801f069e0d4438c8ae907d6013413183f5138e2b845798ad70afa151400180cb013211e40b5812280cb001c03a8aed00e2182c306839915d22bcc2be855715ea170c001809b00ca35741b5818f151101d6003807900ea2e0c357839d17462e4c5d2857d0aae17b4313811d0b2101d6003802900f22d44717801b043218a430586270c1a0dcc4808ba50afa151403a8f2f008e007c1a8871907d6013413189a716ba2c646bb86671bf101e6038801b043200a430583a7074201e45aa8b4d169e0dcc478887d02420f245828b3516ae09d42e1891c80f30e841d583a700e2006c10c80070c16183403a84f50afa15140408ecb170a000c2ab8b8f0b86026c0328d5d068e063c099807916290206314860b0c4e18341b989011e5e011c43e801f06a21c641f5804d04c6230c5ad8b171aee199c6b44075803600a411c40718036086401480070c162d9c5718b4b1c5e01c431d8d65074e)) (q (ReplayFast.packedGroup 6 0xbfc1ac83630081008e4ad89330869005600c84490046137c02484b10f36214c00a83d307ba00ec2138069016e35d42cb84c10c2e0092024c701004500ee3cd84df012e1e5c6ba803b0039008e00c8003004610d407f8d7b006300c400380710122001c0408d23009208640af404997d2012439e809a8083001c04b835900fa18840438be90165008e6a780fe8033006426f879b012e008c2d2895d007f35d401dc5a512ba09344e8826907b2165a015c79b06c6020400380911a462fa40af85730135008e00c84df0c9e00763cd8363000e02440408d230056001a00cc01d1a66008c1ac802d01ca0424315807d0c4200642e9803a803334cc00c826b21f6022201dc0070c0a1c3c362804106d20f3c639803b007e0ec404790e91c610106033819b00e900fe639803b0af6057a011c01d004600f403d8585018a160401f8458804734cc01b8363003a008c020857d006200ea020c03f0151008e1b180072166376400180230c422fa404d82b3111d008e6ec84b1000601f404b809f00e6124c0708022807f00fc09080970c5601f42328e308077001c04d8be9168600ae0258044803b007403e84b1012e00b466b803f199e0e8c0938be2803b007423284b1199e335c08583a306a20ddc01d8be2803b00ac66a80630962335c6998041003a31e40038369198e0d3c66783a317c638b405c8d330962335c66783a317c638b4611800700c2076403580c9024e30fa020c4b1013e001c0208cc700e30da403140419a66335c257846d21660ddc61f803b00822f8c61183a3199e032403880990922025204cc09918aa12ec66c841502fe02d2064c15902ae318c62a809982f2431a024c0990091030e2f1804701ba011205fc0c70089027e22488531e19020e2508e4a80e7020c04f80b0809b01942108056801b02ac05080a70019012e0ec8046801f143c39b813f1dea003c089402f80fa00ba024c04d009601243c180728177015c274805a81671a9404d401f803e02bc05940b5897213f2059c4cb026902c62668134815f0f0409a409f878a04d2041c457026901f626981348037167400d40798a6e050a029c2a50546014a033c07503b201e2018c021003100a601580fe8023004403340219a9e357404185a3015e00a42d18083004207142c086a51e5a359a014c5a3010602c4018807d0052027c2d183e1004102c605180c70b46043400983f90d0602be2e88bb50ba900c606385a30062054a03ec0a3096e020c32e85a3004202c41f0807d0ba217542c085b90b6e046c05740b18b46099c05885d1023e1752058c5a3013f099c218842906822ee41a340298ba2175401480c08107168c1a0834702fa000c0418bd10ba1020e05880030d56026c1a0834702fa43ec6ae80a30cba168c2b48021013e0f540578d2d081216f4041837309ca339c22a8a91096e33046428547199502c687d8d5d068219742d18d1b1f4e371c04f80208147000c05140a9889212c47a740a38682168c1a380a31f4e00844768d570a35028e1a3819d035619740dc4007800e2b02015c007005501860038060813b001c077409b800e2b1a04cc00720a9024e00381da8123001c0584037800e00da042c0071155020e003903a8103001c535407f800e1f0a03cc00711e501d6003895680e7001c3e94071800e20e2035c0070fc5019e00388ba80cb001c5644063800e29a202fc0071411016e0038aa080af001c55d4055800e2a2a029c0071335014600389f2809f001c424404d800e2252025c00710a101260038868808f001c4874045800e265a01cc44b026900c66a880391b59000630e8000800f000c003402f898e04d2016c4b11c2d00ae01e81468047008c1be4001800218da013c0012161009600081c8804700041a94021800218b200fc4d50269001e00380f6803702b406f400f8312143a003c0070c263e8a003c0c70c26262a000c01f0002182c306800f000e00840c08f6b005a0092007c001001e006c6be8180801f0004007860b00760dcc3e783788037003c000860d17022e2c00d80231a9e3d7c11a857b169a00c42a38b8e8047007c000860b0c1a011c88087791629007e000812f001e189c00f80010ba2182c2f6812b068e06040798b84803f000400f801b000e04ac097834703022e1200dc00f0035007e0008023026e2eaa00dc0010bd6161411a8090801f006c6a780f70002049c000812f0036003c0d2862902c6000c2908e8301b613c4069400f800204ac305860d0036353c001800f15a601cc3068f7c801f182c000860d0036353c0138901134e007c001800f025e2b34306801b1a9e169c31486010a4e32f420d86970135009e00d860d0c16353c7b5800103022d840408b2b067a2b4c012c1271629007e000860d0c163dac0c083731c5a2c2c00f8b2b026e04c403c401f96c200043068f5f00aa182c19e8ad3103a2c540aa8f1d1645006e01780010c16183400d8d7d2201006e306801b00d6008451f401b8c16169c306801f004203c451f8f6b0036244c03140219afa000200dc00100360154305860d030203c451f8f6b170a3ccc1b9837911e2026c04283df172a230c0888b1b0ca2032c1c18ac6803f000400d80570c4e2c44010801f04d500865b48003000218340108b4504ba23340b082bd068e04c458d40218002007e6868baa80370044000860b0c4e) (ReplayFast.packedGroup 4 0x11341b080130136166c2cf8105010a15f44d18c23199e17ec00e400d802a002c73f839521b2006400680bb0b36007a010c0010a6e0054226800b00420d8423783950c560032010c003002a031c005861d004d007e042808c80030054063800b0006000200ec3830139006601c802e802b00a405f801f002a27f4028801d056a00dc0408018803f00a46a78057000e0c04311814f00a900766ae80288033053c0034017815e167400f80b10bf20c7a00acd4f0051002603f80088017006405e84b1003a0064699801508920084005802301f2009424a802d086a18ac1a0834706861de487d817d002e21dc06083871d15009600a802306c6039406380451a66073c00385430df21a3401b87408047031c0228d33002a073c003835906c6020473d8d228017031c2588015089213b4005810f06b1002e00a80c709da07c400c80210b0a12c437e81c1037e06f43728779006a0df42d285930016017200ec0191a9e02f200cc015003200f44ad810900ed006600a81cf000e112404884b10206185c04d852b0b621884061807d125d005684b80ff002a106c09f8019002a021420d84df003a1694021879b007e025a00ed09701fe006400a841b027e00740424019a12e03fc00a841b027e34cc84b8031004200aa00ac019002a031c0118d330212))) (q (q (ReplayFast.packedGroup 3 0x1c2958081018e0fa407380530e1a1b5c240400f89be002c01c80af0116003a00bc003002a00246a7800b00020e4c2be80150016005c05d80590031005e00a84df00163a0c00b40198126334a007c0af0031002600a800b0012003c00180cc801f00240074013802a002c02d400f810a10d400a800b00020e4c2be800d8126333a004c0150012000c09f850f001e36ec192843313a20292004c0150146002405380ad014202ac06b40099dd600242e84001802a002c29b8001004212d403c800d0b22004c26080a30489004e00a800b081a16cc20c80850afa006405d8cd8801b005401080010a6e12d40058079001a) (ReplayFast.packedGroup 2 0x18c04283690d86348c0368032801b23b400a4005800a003a004c0070006031c0228063008e013402781d900de0da43c3400380221cf4000c001002a002c1c980030b3a166c6a7857d086a02140064003802a002400b8c0f0006031c02280150012005c05184df1c3e006c0078013088e026c1c1800b0176)) (q (ReplayFast.packedGroup 1 0x16c02f80150002000c02b80650846020c09d813d028a013a000c001002a00146ae8009018e0114003830100bd001e00380c7008a18240408003001a) (ReplayFast.packedGroup 0 0xa46a780150016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24863 : (runProg 6 (evenMask 217) (s24863,get4 s24863 0) p24863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h75 h76 h88 h93 h94 h100 h114 h117 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s24863 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4965 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,(R (R Z5579 u93 93) u124 124),Z943,Z943⟩,⟨(R u7 Z1995 7),Z6898,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2965⟩,⟨⟨Z291,Z5118,Z291,Z291⟩,⟨(R u7 Z1149 7),(R (R Z5777 u114 114) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2215 u11 11),Z7605,(R Z2215 u11 11),(R Z2215 u11 11)⟩,Z3547⟩,⟨⟨(R u76 Z478 76),(R Z5290 u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u62 Z1507 62),Z6046,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R Z2453 u127 127),Z3824⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z5401 u124 124),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u36 Z1771 36),Z6602,(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R (R (R Z2716 u100 100) u114 114) u124 124),Z4344⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z5007,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u28 Z975 28),Z5618,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2044,(R Z7007 u52 52),Z2044,Z2044⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z322 71),(R (R Z5156 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,(R (R (R Z5816 u63 63) u124 124) u127 127),Z1235,Z1235⟩,⟨(R u36 Z2247 36),(R Z7724 u88 88),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3610⟩,⟨⟨(R u75 Z535 75),Z5322,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨Z1584,(R Z6250 u88 88),Z1584,Z1584⟩,(R Z2503 u128 128),Z3868⟩,⟨⟨(R u76 Z795 76),Z5433,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u36 Z1825 36),(R Z6666 u52 52),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u126 Z2812 126),(R Z4464 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5049 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z5650 u124 124),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2083,(R Z7168 u52 52),Z2083,Z2083⟩,Z3355⟩,⟨⟨(R u7 Z343 7),Z5199,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1322,(R (R (R (R Z5862 u63 63) u114 114) u124 124) u127 127),Z1322,Z1322⟩,⟨(R Z2320 u46 46),Z7799,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3672⟩,⟨⟨Z621,Z5343,Z621,Z621⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),Z6382,(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,(R Z2585 u54 54),Z4092⟩,⟨⟨(R u65 Z847 65),(R (R Z5472 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1905 117),Z6811,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2878,(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5081,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1102 u54 54),(R (R (R Z5742 u63 63) u114 114) u127 127),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R Z2157 u46 46),(R Z7459 u52 52),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3471⟩,⟨⟨(R u65 Z430 65),Z5237,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1396 28),Z5982,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u126 Z2393 126),Z3739⟩,⟨⟨(R Z699 u94 94),(R Z5380 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1706,(R Z6502 u88 88),Z1706,Z1706⟩,Z2651,Z4264⟩,⟨⟨Z892,(R Z5511 u93 93),Z892,Z892⟩,⟨Z1965,Z6875,Z1965,Z1965⟩,(R u57 Z2943 57),(R Z4931 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4972 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z950,(R (R (R (R Z5586 u63 63) u93 93) u124 124) u127 127),Z950,Z950⟩,⟨(R u71 Z2010 71),Z6918,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z295,(R Z5125 u124 124),Z295,Z295⟩,⟨(R u71 Z1172 71),(R Z5786 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2223,Z7624,Z2223,Z2223⟩,Z3566⟩,⟨⟨(R u76 Z482 76),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u62 Z1515 62),Z6067,(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2463,Z3830⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z5406 u114 114) u124 124),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1803,Z6618,Z1803,Z1803⟩,(R u117 Z2748 117),(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5014,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,(R Z5623 u124 124),Z982,Z982⟩,⟨Z2059,Z7053,Z2059,Z2059⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z330 71),(R (R Z5171 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1265 121),(R Z5835 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2254,Z7769,Z2254,Z2254⟩,Z3642⟩,⟨⟨(R u76 (R u75 Z576 75) 76),(R Z5327 u93 93),(R u76 (R u75 Z576 75) 76),(R u76 (R u75 Z576 75) 76)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6314,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z2507,Z3876⟩,⟨⟨Z800,Z5438,Z800,Z800⟩,⟨(R u36 Z1833 36),Z6690,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R Z2848 u53 53),Z4564⟩⟩,⟨⟨⟨Z87,(R (R (R Z5056 u63 63) u124 124) u127 127),Z87,Z87⟩,⟨(R Z1049 u53 53),Z5714,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2112 121),Z7301,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3375⟩,⟨⟨(R u71 Z364 71),Z5203,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R Z5872 u63 63) u124 124) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2344 u125 125),(R Z7813 u52 52),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3690⟩,⟨⟨Z647,Z5347,Z647,Z647⟩,⟨Z1659,(R Z6395 u52 52),Z1659,Z1659⟩,(R Z2634 u52 52),(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R u65 Z854 65),(R (R Z5487 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,Z6848,Z1924,Z1924⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4907 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5086 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u94 94),(R (R (R Z5752 u63 63) u124 124) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2164,(R Z7499 u52 52),Z2164,Z2164⟩,Z3500⟩,⟨⟨Z447,(R Z5241 u114 114),Z447,Z447⟩,⟨(R u28 Z1403 28),Z6002,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2402,Z3759⟩,⟨⟨(R Z704 u94 94),(R Z5384 u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u36 Z1724 36),(R Z6518 u88 88),(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2657,Z4284⟩,⟨⟨Z904,(R Z5532 u93 93),Z904,Z904⟩,⟨Z1973,Z6885,Z1973,Z1973⟩,(R u57 Z2948 57),Z4939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u67 67),Z5603,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u71 Z2018 71),Z6937,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z306 7),(R Z5142 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1193,(R Z5800 u124 124),Z1193,Z1193⟩,⟨(R u75 Z2233 75),(R Z7639 u88 88),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3582⟩,⟨⟨Z486,(R Z5313 u93 93),Z486,Z486⟩,⟨(R u62 Z1520 62),Z6086,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R Z2478 u46 46) u64 64),Z3854⟩,⟨⟨Z773,(R (R Z5411 u63 63) u127 127),Z773,Z773⟩,⟨(R (R Z1814 u67 67) u100 100),Z6630,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R (R u117 Z2766 117) u125 125),Z4428⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5022,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z999,(R Z5632 u114 114),Z999,Z999⟩,⟨Z2072,Z7065,Z2072,Z2072⟩,Z3326⟩,⟨⟨Z334,(R (R Z5181 u114 114) u124 124),Z334,Z334⟩,⟨(R u121 Z1277 121),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2272 76),Z7777,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3651⟩,⟨⟨(R u76 Z583 76),(R Z5333 u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1606,Z6334,Z1606,Z1606⟩,(R u121 (R u117 Z2544 117) 121),Z3881⟩,⟨⟨Z808,Z5454,Z808,Z808⟩,⟨Z1871,(R Z6702 u52 52),Z1871,Z1871⟩,(R u117 Z2852 117),(R (R Z4620 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5071 u124 124),Z141,Z141⟩,⟨Z1076,(R Z5723 u124 124),Z1076,Z1076⟩,⟨(R u121 Z2121 121),Z7362,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3386⟩,⟨⟨(R Z386 u88 88),(R Z5208 u93 93),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u75 Z1379 75),Z5899,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u126 Z2377 126),(R Z7828 u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3712⟩,⟨⟨Z652,Z5363,Z652,Z652⟩,⟨(R u65 Z1692 65),Z6430,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2642,(R (R Z4187 u63 63) u127 127)⟩,⟨⟨Z871,(R Z5496 u114 114),Z871,Z871⟩,⟨(R (R Z1950 u46 46) u54 54),Z6856,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R Z2928 u88 88) u128 128),Z4916⟩⟩,⟨⟨⟨Z268,(R Z5096 u114 114),Z268,Z268⟩,⟨(R u7 Z1135 7),(R Z5759 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2185,Z7534,Z2185,Z2185⟩,Z3506⟩,⟨⟨Z460,(R (R Z5246 u63 63) u127 127),Z460,Z460⟩,⟨(R u28 Z1412 28),Z6018,(R u28 Z1412 28),(R u28 Z1412 28)⟩,Z2428,Z3776⟩,⟨⟨(R u7 Z714 7),(R (R Z5389 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1756,(R Z6530 u88 88),Z1756,Z1756⟩,Z2661,(R (R Z4309 u63 63) u127 127)⟩,⟨⟨(R Z914 u114 114),(R Z5546 u93 93),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1977,Z6889,Z1977,Z1977⟩,(R u121 Z2953 121),Z4945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4985 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,Z5610,Z970,Z970⟩,⟨(R u71 Z2023 71),(R (R Z6990 u52 52) u88 88),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z317 7),Z5148,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1203,(R Z5809 u124 124),Z1203,Z1203⟩,⟨Z2242,(R Z7683 u52 52),Z2242,Z2242⟩,Z3589⟩,⟨⟨(R u76 (R u75 Z525 75) 76),Z5318,(R u76 (R u75 Z525 75) 76),(R u76 (R u75 Z525 75) 76)⟩,⟨Z1556,Z6150,Z1556,Z1556⟩,Z2489,Z3861⟩,⟨⟨(R Z784 u12 12),(R Z5418 u93 93),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u36 Z1819 36),(R Z6647 u52 52),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R u117 Z2771 117) u125 125),Z4441⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5040 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R Z5641 u114 114) u124 124),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R Z2079 u100 100),Z7142,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3341⟩,⟨⟨(R u7 Z339 7),(R (R Z5191 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1299 28),(R (R Z5851 u63 63) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2295,(R Z7789 u52 52),Z2295,Z2295⟩,Z3661⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z5338 u93 93) u124 124),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 Z1617 28),Z6366,(R u28 Z1617 28),(R u28 Z1617 28)⟩,(R u121 (R u117 Z2551 117) 121),Z4060⟩,⟨⟨(R u1 Z823 1),(R (R Z5463 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1897 u53 53),Z6764,(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z2858,(R Z4668 u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z5077,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨Z1082,(R Z5736 u124 124),Z1082,Z1082⟩,⟨(R u121 Z2128 121),(R Z7440 u88 88),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3446⟩,⟨⟨(R u65 Z422 65),(R (R Z5229 u93 93) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u75 Z1386 75),Z5966,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u126 Z2386 126),(R Z7846 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3719⟩,⟨⟨Z663,(R (R Z5372 u63 63) u127 127),Z663,Z663⟩,⟨(R u65 Z1700 65),Z6462,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2646,Z4204⟩,⟨⟨Z882,(R (R Z5502 u63 63) u127 127),Z882,Z882⟩,⟨Z1957,Z6864,Z1957,Z1957⟩,(R u57 Z2938 57),Z4924⟩⟩,⟨⟨⟨Z287,(R (R Z5113 u93 93) u124 124),Z287,Z287⟩,⟨(R u7 Z1143 7),(R Z5768 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,(R Z7559 u52 52),Z2189,Z2189⟩,Z3525⟩,⟨⟨(R u76 Z470 76),(R Z5275 u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1461,Z6030,Z1461,Z1461⟩,Z2449,Z3783⟩,⟨⟨(R u71 Z733 71),(R (R Z5396 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6586,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2665,Z4320⟩,⟨⟨Z938,(R (R Z5564 u93 93) u124 124),Z938,Z938⟩,⟨(R u7 Z1987 7),Z6894,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2961 121),(R Z4950 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4966 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z945,(R (R (R Z5580 u63 63) u93 93) u127 127),Z945,Z945⟩,⟨(R u7 Z1996 7),(R Z6899 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z292,Z5120,Z292,Z292⟩,⟨(R u71 Z1167 71),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2217,Z7607,Z2217,Z2217⟩,Z3548⟩,⟨⟨(R u76 Z479 76),(R Z5296 u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u62 Z1509 62),Z6047,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2454,Z3825⟩,⟨⟨(R u71 Z745 71),(R (R Z5402 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1773 36),Z6610,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R Z2717 u100 100) u124 124),(R Z4364 u124 124)⟩⟩,⟨⟨⟨Z35,(R Z5010 u124 124),Z35,Z35⟩,⟨Z976,(R Z5619 u114 114),Z976,Z976⟩,⟨(R u36 Z2047 36),(R Z7029 u52 52),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z324 71),Z5158,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1239 57),(R (R Z5822 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,(R (R Z7725 u52 52) u88 88),Z2248,Z2248⟩,Z3611⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z5324,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1585,Z6262,Z1585,Z1585⟩,(R Z2504 u128 128),Z3873⟩,⟨⟨(R u76 Z796 76),Z5434,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u36 Z1827 36),Z6674,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u126 Z2813 126),(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5050 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R (R Z5651 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u57 Z2086 57),(R Z7170 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3357⟩,⟨⟨(R u7 Z344 7),Z5200,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5866 u124 124),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2334,(R Z7801 u52 52),Z2334,Z2334⟩,Z3675⟩,⟨⟨Z625,Z5344,Z625,Z625⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6383,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R (R Z2586 u52 52) u54 54),Z4096⟩,⟨⟨(R u65 Z849 65),(R Z5479 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1909 117),Z6813,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2888,(R (R (R Z4732 u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5082 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R Z5745 u124 124),Z1108,Z1108⟩,⟨(R Z2159 u46 46),(R Z7481 u52 52),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3472⟩,⟨⟨(R u65 Z431 65),Z5238,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1398 28),(R Z5986 u88 88),(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u126 Z2394 126),Z3750⟩,⟨⟨(R Z701 u94 94),(R (R Z5381 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1712,(R Z6506 u88 88),Z1712,Z1712⟩,Z2652,Z4272⟩,⟨⟨Z895,(R (R Z5515 u93 93) u114 114),Z895,Z895⟩,⟨Z1968,(R Z6876 u52 52),Z1968,Z1968⟩,(R u57 Z2944 57),(R Z4935 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4973 u93 93) u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z952,Z5598,Z952,Z952⟩,⟨(R u71 Z2012 71),Z6923,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z296,(R (R Z5126 u63 63) u127 127),Z296,Z296⟩,⟨(R u71 Z1174 71),(R (R (R Z5788 u63 63) u124 124) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u75 Z2224 75),(R Z7625 u52 52),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3568⟩,⟨⟨Z483,(R Z5305 u124 124),Z483,Z483⟩,⟨(R u62 Z1516 62),Z6070,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2472,Z3833⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5407 u63 63) u114 114) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1805,(R Z6622 u52 52),Z1805,Z1805⟩,(R u117 Z2757 117),(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5016,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z984 28),(R (R Z5624 u63 63) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2064,Z7054,Z2064,Z2064⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z331 71),Z5175,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1270 121),(R (R Z5836 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2256 36),Z7771,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3645⟩,⟨⟨(R u76 (R u75 Z577 75) 76),(R Z5329 u93 93),(R u76 (R u75 Z577 75) 76),(R u76 (R u75 Z577 75) 76)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6318,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u57 Z2509 57),Z3877⟩,⟨⟨(R u76 Z801 76),Z5440,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u36 Z1836 36),(R Z6694 u52 52),(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R (R Z2849 u53 53) u63 63),(R Z4584 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5057,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1053 117),(R Z5715 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2115 121),Z7304,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3382⟩,⟨⟨(R u71 Z365 71),Z5205,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,Z5875,Z1341,Z1341⟩,⟨(R Z2345 u125 125),Z7814,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3707⟩,⟨⟨(R Z649 u93 93),Z5349,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1666 1),(R Z6406 u88 88),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2635 u52 52),(R Z4181 u124 124)⟩,⟨⟨(R u65 Z856 65),(R Z5492 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,Z6849,Z1931,Z1931⟩,Z2910,Z4908⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5087 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5754,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2171,Z7508,Z2171,Z2171⟩,Z3501⟩,⟨⟨Z450,Z5242,Z450,Z450⟩,⟨(R u28 Z1405 28),Z6006,(R u28 Z1405 28),(R u28 Z1405 28)⟩,(R Z2425 u63 63),Z3760⟩,⟨⟨Z705,Z5385,Z705,Z705⟩,⟨(R u36 Z1726 36),(R Z6522 u88 88),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2658,Z4288⟩,⟨⟨Z907,(R Z5537 u93 93),Z907,Z907⟩,⟨Z1974,Z6886,Z1974,Z1974⟩,(R u121 Z2949 121),Z4941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4980,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u67 67),(R Z5606 u124 124),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u71 Z2019 71),Z6955,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z308 7),Z5145,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1195,(R (R Z5801 u63 63) u127 127),Z1195,Z1195⟩,⟨(R u75 Z2234 75),(R (R Z7641 u52 52) u88 88),(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3583⟩,⟨⟨Z491,Z5314,Z491,Z491⟩,⟨Z1553,(R Z6094 u52 52),Z1553,Z1553⟩,(R (R Z2480 u46 46) u64 64),Z3858⟩,⟨⟨Z774,(R Z5415 u124 124),Z774,Z774⟩,⟨(R (R Z1815 u67 67) u100 100),Z6634,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R (R u117 Z2767 117) u125 125),Z4432⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5024,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1000,(R Z5636 u124 124),Z1000,Z1000⟩,⟨Z2076,Z7068,Z2076,Z2076⟩,Z3331⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5182 u63 63) u114 114) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1282 u93 93),(R Z5845 u124 124),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u76 Z2275 76),Z7778,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3653⟩,⟨⟨(R u76 Z585 76),(R (R Z5334 u93 93) u114 114),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1611 28),(R Z6342 u52 52),(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u121 Z2547 121),Z3914⟩,⟨⟨Z811,(R Z5458 u114 114),Z811,Z811⟩,⟨Z1893,(R Z6710 u52 52),Z1893,Z1893⟩,(R u117 Z2854 117),(R Z4628 u114 114)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5072 u63 63) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1077,(R (R Z5724 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u121 Z2123 121),Z7367,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3388⟩,⟨⟨Z387,Z5209,Z387,Z387⟩,⟨(R u75 Z1381 75),(R Z5947 u52 52),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u126 Z2380 126),(R Z7830 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3713⟩,⟨⟨Z653,Z5364,Z653,Z653⟩,⟨(R u65 Z1694 65),Z6434,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2643,(R (R Z4188 u63 63) u127 127)⟩,⟨⟨Z875,(R (R Z5497 u114 114) u124 124),Z875,Z875⟩,⟨Z1951,Z6858,Z1951,Z1951⟩,(R (R Z2929 u88 88) u128 128),(R Z4919 u124 124)⟩⟩,⟨⟨⟨Z269,(R Z5100 u124 124),Z269,Z269⟩,⟨(R u7 Z1137 7),(R (R Z5760 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2186,Z7541,Z2186,Z2186⟩,Z3509⟩,⟨⟨(R Z466 u12 12),(R Z5266 u124 124),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z6022 u52 52),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,Z2432,Z3778⟩,⟨⟨(R u7 Z719 7),(R Z5391 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6570,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z2662,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨(R Z915 u114 114),(R (R Z5549 u93 93) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u7 Z1981 7),(R Z6890 u88 88),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2955 121),(R Z4946 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4986,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,Z5612,Z971,Z971⟩,⟨Z2030,Z7001,Z2030,Z2030⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z318 71),Z5150,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1204,(R (R Z5810 u63 63) u127 127),Z1204,Z1204⟩,⟨Z2243,(R Z7698 u88 88),Z2243,Z2243⟩,Z3591⟩,⟨⟨(R u76 (R u75 Z526 75) 76),Z5319,(R u76 (R u75 Z526 75) 76),(R u76 (R u75 Z526 75) 76)⟩,⟨Z1574,Z6154,Z1574,Z1574⟩,Z2495,Z3862⟩,⟨⟨(R u76 Z785 76),(R (R Z5429 u93 93) u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u36 Z1820 36),Z6650,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u126 (R u117 Z2800 117) 126),Z4443⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5041 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R (R Z5642 u63 63) u114 114) u127 127),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2080,(R Z7156 u52 52),Z2080,Z2080⟩,Z3351⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5192 u63 63) u124 124) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1300 28),(R (R (R Z5852 u63 63) u124 124) u127 127),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2310,(R Z7792 u52 52),Z2310,Z2310⟩,Z3663⟩,⟨⟨Z599,(R (R (R Z5339 u63 63) u93 93) u127 127),Z599,Z599⟩,⟨(R u28 Z1618 28),Z6370,(R u28 Z1618 28),(R u28 Z1618 28)⟩,Z2570,Z4064⟩,⟨⟨(R u65 Z840 65),Z5466,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1900 117),Z6775,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2863 117),(R (R Z4672 u63 63) u127 127)⟩⟩,⟨⟨⟨Z194,Z5078,Z194,Z194⟩,⟨Z1087,(R (R Z5737 u63 63) u127 127),Z1087,Z1087⟩,⟨Z2136,Z7453,Z2136,Z2136⟩,Z3452⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z5233 u93 93) u124 124),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u75 Z1387 75),Z5970,(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R u126 Z2388 126),(R Z7849 u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3722⟩,⟨⟨Z666,Z5373,Z666,Z666⟩,⟨(R u65 Z1701 65),Z6466,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2647,Z4256⟩,⟨⟨Z883,(R Z5506 u124 124),Z883,Z883⟩,⟨Z1961,Z6865,Z1961,Z1961⟩,(R u57 Z2939 57),Z4926⟩⟩,⟨⟨⟨Z288,(R (R (R Z5114 u63 63) u93 93) u127 127),Z288,Z288⟩,⟨(R u7 Z1145 7),(R Z5772 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,(R Z7562 u52 52),Z2194,Z2194⟩,Z3531⟩,⟨⟨Z472,(R (R Z5276 u63 63) u127 127),Z472,Z472⟩,⟨Z1470,Z6031,Z1470,Z1470⟩,(R Z2450 u127 127),Z3789⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z5397 u114 114),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R Z1763 u114 114),Z6587,(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2699,Z4328⟩,⟨⟨Z940,(R (R (R Z5565 u63 63) u93 93) u127 127),Z940,Z940⟩,⟨(R u7 Z1990 7),Z6895,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2962 121),(R (R Z4951 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4968 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z947,(R (R Z5584 u93 93) u124 124),Z947,Z947⟩,⟨(R u7 Z1997 7),Z6900,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z293,(R Z5121 u114 114),Z293,Z293⟩,⟨(R u71 Z1169 71),(R Z5781 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2220,Z7608,Z2220,Z2220⟩,Z3550⟩,⟨⟨(R u76 Z480 76),(R (R Z5297 u63 63) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u62 Z1510 62),Z6050,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2459,Z3827⟩,⟨⟨(R u71 Z746 71),(R Z5403 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1791,Z6614,Z1791,Z1791⟩,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5011 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z978 28),Z5620,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2054,(R Z7032 u52 52),Z2054,Z2054⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u71 Z325 71),(R Z5163 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5827 u63 63) u114 114) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2250 36),(R (R Z7728 u52 52) u88 88),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3613⟩,⟨⟨(R u76 (R u75 Z573 75) 76),(R Z5325 u124 124),(R u76 (R u75 Z573 75) 76),(R u76 (R u75 Z573 75) 76)⟩,⟨(R Z1600 u93 93),Z6294,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R Z2505 u128 128),Z3874⟩,⟨⟨(R u76 Z797 76),Z5435,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u36 Z1829 36),(R Z6682 u52 52),(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u126 Z2818 126),(R (R Z4468 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5054 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,(R (R (R Z5652 u63 63) u124 124) u127 127),Z1044,Z1044⟩,⟨(R u57 Z2089 57),Z7293,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3372⟩,⟨⟨(R u71 Z361 71),Z5201,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5867 u63 63) u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2336,Z7808,Z2336,Z2336⟩,Z3677⟩,⟨⟨Z629,Z5345,Z629,Z629⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z6386,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,Z2613,(R Z4100 u114 114)⟩,⟨⟨(R u65 Z851 65),(R (R Z5480 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1914 117),(R Z6816 u52 52),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4904⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5083,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z5746 u63 63) u127 127),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R Z2161 u46 46),(R Z7484 u52 52),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3489⟩,⟨⟨Z440,Z5239,Z440,Z440⟩,⟨(R u28 Z1399 28),Z5994,(R u28 Z1399 28),(R u28 Z1399 28)⟩,Z2396,Z3754⟩,⟨⟨(R Z702 u94 94),Z5382,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1720,(R Z6510 u88 88),Z1720,Z1720⟩,Z2655,Z4276⟩,⟨⟨Z901,(R (R Z5519 u93 93) u124 124),Z901,Z901⟩,⟨Z1971,(R Z6879 u52 52),Z1971,Z1971⟩,(R u57 Z2945 57),Z4937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4976 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,Z5599,Z958,Z958⟩,⟨(R u71 Z2013 71),Z6928,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z298,Z5138,Z298,Z298⟩,⟨(R u71 Z1175 71),(R Z5794 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u75 Z2230 75),(R Z7628 u52 52),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3570⟩,⟨⟨Z484,(R Z5310 u124 124),Z484,Z484⟩,⟨(R u62 Z1518 62),Z6074,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R (R Z2475 u46 46) u64 64),Z3835⟩,⟨⟨Z758,Z5409,Z758,Z758⟩,⟨Z1808,(R Z6623 u52 52),Z1808,Z1808⟩,(R u117 Z2758 117),(R (R Z4416 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5019 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z987 28),(R Z5630 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2070,Z7059,Z2070,Z2070⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z332 71),(R Z5176 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1271 121),(R (R (R Z5837 u63 63) u124 124) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2259 36),Z7772,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3647⟩,⟨⟨(R u76 (R u75 Z579 75) 76),(R Z5330 u93 93),(R u76 (R u75 Z579 75) 76),(R u76 (R u75 Z579 75) 76)⟩,⟨(R Z1604 u127 127),Z6322,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u57 Z2515 57),Z3878⟩,⟨⟨(R u76 Z802 76),(R Z5441 u124 124),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z6695 u52 52),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,(R Z2850 u63 63),Z4596⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5060,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z5716 u63 63) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2117 121),Z7328,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3384⟩,⟨⟨(R u71 Z367 71),(R Z5206 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1346 28),Z5883,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2346 u125 125),Z7823,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3708⟩,⟨⟨(R Z650 u93 93),(R Z5350 u124 124),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1672 1),Z6418,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2637 u52 52),(R Z4183 u124 124)⟩,⟨⟨Z859,(R (R Z5493 u63 63) u127 127),Z859,Z859⟩,⟨Z1937,Z6851,Z1937,Z1937⟩,Z2916,Z4912⟩⟩,⟨⟨⟨Z247,Z5089,Z247,Z247⟩,⟨Z1129,(R Z5755 u114 114),Z1129,Z1129⟩,⟨Z2180,(R Z7518 u88 88),Z2180,Z2180⟩,Z3503⟩,⟨⟨Z458,Z5244,Z458,Z458⟩,⟨(R u28 Z1407 28),Z6010,(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R Z2426 u63 63),Z3762⟩,⟨⟨(R u7 Z707 7),Z5387,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R (R Z6526 u52 52) u88 88),Z1729,Z1729⟩,Z2659,(R Z4307 u124 124)⟩,⟨⟨(R Z912 u114 114),(R (R Z5540 u93 93) u124 124),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1975,Z6887,Z1975,Z1975⟩,(R u121 Z2951 121),Z4942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4981,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z968 u67 67),(R (R Z5607 u63 63) u127 127),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R u71 Z2021 71),Z6978,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z315 7),(R Z5146 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1197,(R (R Z5805 u114 114) u124 124),Z1197,Z1197⟩,⟨(R u75 Z2235 75),(R Z7658 u52 52),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3585⟩,⟨⟨(R u76 (R u75 Z522 75) 76),Z5316,(R u76 (R u75 Z522 75) 76),(R u76 (R u75 Z522 75) 76)⟩,⟨Z1554,Z6138,Z1554,Z1554⟩,Z2485,Z3859⟩,⟨⟨(R Z779 u12 12),(R (R Z5416 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1816 u67 67) u100 100),Z6638,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,(R (R u117 Z2769 117) u125 125),Z4436⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5027 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1006,(R (R Z5637 u63 63) u127 127),Z1006,Z1006⟩,⟨(R Z2077 u100 100),Z7073,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3335⟩,⟨⟨(R u7 Z337 7),(R (R Z5186 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1288,(R (R Z5846 u63 63) u127 127),Z1288,Z1288⟩,⟨(R u76 Z2281 76),Z7787,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3656⟩,⟨⟨(R u76 Z587 76),(R Z5335 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1612 28),Z6350,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u121 Z2548 121),Z4052⟩,⟨⟨(R u1 Z814 1),Z5459,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1894 u53 53),Z6713,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u117 Z2855 117),(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5073,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1078,(R Z5730 u124 124),Z1078,Z1078⟩,⟨(R u121 Z2125 121),(R Z7390 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3390⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z5220 u124 124),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u75 Z1384 75),Z5954,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u126 Z2382 126),(R Z7835 u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3716⟩,⟨⟨Z654,Z5368,Z654,Z654⟩,⟨(R u65 Z1695 65),(R Z6442 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2644,Z4192⟩,⟨⟨Z877,(R (R (R Z5498 u63 63) u114 114) u127 127),Z877,Z877⟩,⟨Z1952,Z6859,Z1952,Z1952⟩,(R (R Z2930 u88 88) u128 128),Z4921⟩⟩,⟨⟨⟨Z270,(R (R Z5101 u63 63) u127 127),Z270,Z270⟩,⟨(R u7 Z1139 7),Z5763,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2187,(R Z7550 u52 52),Z2187,Z2187⟩,Z3517⟩,⟨⟨(R u76 Z467 76),(R (R Z5267 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 (R Z1418 u12 12) 28),Z6026,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,Z2434,Z3780⟩,⟨⟨(R u7 Z720 7),Z5392,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1760 u100 100),Z6574,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2663,(R (R Z4312 u63 63) u127 127)⟩,⟨⟨(R Z916 u114 114),(R (R (R Z5550 u63 63) u93 93) u127 127),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u7 Z1984 7),Z6892,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2956 121),Z4947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4989 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z972 28),(R Z5615 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z2041 36),Z7004,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨(R u71 Z320 71),(R Z5151 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1205,(R Z5814 u124 124),Z1205,Z1205⟩,⟨(R u36 Z2244 36),(R Z7701 u88 88),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3596⟩,⟨⟨(R u76 (R u75 Z529 75) 76),Z5320,(R u76 (R u75 Z529 75) 76),(R u76 (R u75 Z529 75) 76)⟩,⟨(R Z1577 u63 63),(R Z6162 u52 52),(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2498,Z3863⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u36 Z1822 36),Z6654,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u126 (R u117 Z2806 117) 126),Z4444⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5045 u114 114) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1020 u92 92),(R Z5645 u124 124),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R Z2081 u100 100),Z7164,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3352⟩,⟨⟨(R u7 Z341 7),Z5195,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1302 28),(R (R Z5855 u114 114) u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2316 u46 46),(R Z7794 u52 52),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3665⟩,⟨⟨Z609,Z5341,Z609,Z609⟩,⟨(R u28 Z1623 28),Z6374,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R (R Z2581 u52 52) u54 54),Z4072⟩,⟨⟨(R u65 Z843 65),Z5468,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,(R Z6804 u52 52),Z1902,Z1902⟩,(R u117 Z2864 117),(R (R Z4688 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5079,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z5738 u114 114),Z1088,Z1088⟩,⟨Z2145,Z7454,Z2145,Z2145⟩,Z3456⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R Z1389 u92 92),Z5974,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2390 126),(R Z7851 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3733⟩,⟨⟨(R Z675 u46 46),Z5375,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1703 65),Z6474,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2648,(R Z4260 u93 93)⟩,⟨⟨Z885,(R (R (R Z5508 u63 63) u124 124) u127 127),Z885,Z885⟩,⟨Z1962,(R Z6867 u52 52),Z1962,Z1962⟩,(R u57 Z2940 57),Z4927⟩⟩,⟨⟨⟨Z289,Z5116,Z289,Z289⟩,⟨(R u7 Z1146 7),(R (R Z5773 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,(R Z7564 u52 52),Z2210,Z2210⟩,Z3545⟩,⟨⟨Z476,(R Z5283 u124 124),Z476,Z476⟩,⟨Z1472,Z6038,Z1472,Z1472⟩,(R Z2451 u127 127),Z3822⟩,⟨⟨(R u71 Z739 71),Z5398,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6594 u52 52),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R (R (R Z2713 u100 100) u114 114) u124 124),Z4332⟩,⟨⟨Z941,(R (R (R Z5571 u63 63) u93 93) u127 127),Z941,Z941⟩,⟨(R u7 Z1992 7),Z6896,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2963 121),(R Z4952 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4969 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z948,(R (R (R Z5585 u63 63) u93 93) u127 127),Z948,Z948⟩,⟨(R u71 Z2007 71),Z6917,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z294,Z5122,Z294,Z294⟩,⟨(R u71 Z1171 71),(R (R Z5782 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u75 Z2222 75),Z7613,(R u75 Z2222 75),(R u75 Z2222 75)⟩,Z3563⟩,⟨⟨(R u76 Z481 76),(R (R Z5301 u114 114) u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u62 Z1513 62),(R Z6058 u88 88),(R u62 Z1513 62),(R u62 Z1513 62)⟩,Z2461,Z3829⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z5405 u114 114),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1802,Z6615,Z1802,Z1802⟩,(R u117 Z2746 117),(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5012,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z981 28),Z5622,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2058,(R Z7034 u52 52),Z2058,Z2058⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z326 71),(R (R Z5164 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R Z5830 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2253 36),(R (R Z7730 u52 52) u88 88),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3620⟩,⟨⟨(R u76 (R u75 Z574 75) 76),(R (R Z5326 u63 63) u127 127),(R u76 (R u75 Z574 75) 76),(R u76 (R u75 Z574 75) 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6306 u88 88),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R Z2506 u128 128),Z3875⟩,⟨⟨Z798,(R Z5437 u114 114),Z798,Z798⟩,⟨(R u36 Z1831 36),Z6686,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2825,Z4556⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5055 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1046 u53 53),Z5712,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u57 Z2095 57),Z7298,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3373⟩,⟨⟨(R u71 Z362 71),(R Z5202 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1339 u94 94),(R (R (R Z5868 u63 63) u124 124) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2342 u125 125),(R Z7810 u52 52),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3689⟩,⟨⟨(R Z646 u93 93),(R Z5346 u114 114),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R Z6394 u52 52),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,Z2632,(R Z4116 u124 124)⟩,⟨⟨(R u65 Z853 65),(R Z5486 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,(R (R Z6837 u52 52) u88 88),Z1919,Z1919⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4905⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5085,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5750 u124 124),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2162 u46 46),(R Z7486 u52 52),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3498⟩,⟨⟨Z446,Z5240,Z446,Z446⟩,⟨(R u28 Z1401 28),Z5998,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2401,Z3756⟩,⟨⟨(R Z703 u94 94),Z5383,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1723 36),(R Z6514 u88 88),(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2656,Z4280⟩,⟨⟨Z902,(R (R (R Z5520 u63 63) u93 93) u127 127),Z902,Z902⟩,⟨Z1972,(R Z6881 u52 52),Z1972,Z1972⟩,(R u57 Z2946 57),(R Z4938 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4977 u93 93) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u67 67),(R Z5602 u114 114),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R u71 Z2016 71),Z6932,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z304 7),Z5141,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1177 u88 88),(R Z5796 u114 114),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2232,(R Z7630 u52 52),Z2232,Z2232⟩,Z3581⟩,⟨⟨Z485,(R (R (R Z5312 u63 63) u124 124) u127 127),Z485,Z485⟩,⟨(R u62 Z1519 62),Z6082,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R (R Z2477 u46 46) u64 64),Z3840⟩,⟨⟨Z762,(R Z5410 u124 124),Z762,Z762⟩,⟨(R (R Z1813 u67 67) u100 100),Z6626,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,(R u117 Z2761 117),(R (R (R Z4419 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5020 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z993 u52 52),(R (R Z5631 u63 63) u127 127),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z2071,Z7064,Z2071,Z2071⟩,Z3319⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5177 u63 63) u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5841 u114 114) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2269,(R Z7774 u52 52),Z2269,Z2269⟩,Z3649⟩,⟨⟨(R u76 (R u75 Z581 75) 76),(R Z5331 u93 93),(R u76 (R u75 Z581 75) 76),(R u76 (R u75 Z581 75) 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6330,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u57 Z2516 57),Z3879⟩,⟨⟨(R u76 Z803 76),(R (R Z5442 u63 63) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6698,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,(R (R Z2851 u53 53) u63 63),(R Z4616 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5065,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5719 u114 114),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2119 121),(R (R Z7351 u52 52) u88 88),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3385⟩,⟨⟨(R u71 Z369 71),(R (R Z5207 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1378,Z5895,Z1378,Z1378⟩,⟨(R Z2347 u125 125),(R Z7825 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3710⟩,⟨⟨(R Z651 u93 93),(R (R Z5351 u63 63) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1689 65),Z6422,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2640,(R Z4184 u124 124)⟩,⟨⟨Z864,(R Z5494 u114 114),Z864,Z864⟩,⟨(R (R Z1945 u46 46) u54 54),Z6852,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R Z2926 u88 88) u128 128),(R Z4915 u114 114)⟩⟩,⟨⟨⟨Z267,Z5095,Z267,Z267⟩,⟨(R u7 Z1132 7),Z5756,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2183,(R (R Z7520 u52 52) u88 88),Z2183,Z2183⟩,Z3505⟩,⟨⟨Z459,(R Z5245 u124 124),Z459,Z459⟩,⟨(R u28 Z1409 28),Z6014,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R Z2427 u63 63),Z3763⟩,⟨⟨(R u7 Z713 7),(R Z5388 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1743,(R (R Z6527 u52 52) u88 88),Z1743,Z1743⟩,Z2660,(R Z4308 u124 124)⟩,⟨⟨(R Z913 u114 114),(R (R (R Z5541 u63 63) u93 93) u127 127),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1976,Z6888,Z1976,Z1976⟩,(R u121 Z2952 121),Z4943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4982,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z969 u67 67),Z5608,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u71 Z2022 71),(R Z6988 u88 88),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z316 7),(R (R Z5147 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1200,(R (R (R Z5806 u63 63) u114 114) u127 127),Z1200,Z1200⟩,⟨Z2236,Z7679,Z2236,Z2236⟩,Z3586⟩,⟨⟨(R u76 (R u75 Z523 75) 76),Z5317,(R u76 (R u75 Z523 75) 76),(R u76 (R u75 Z523 75) 76)⟩,⟨Z1555,Z6142,Z1555,Z1555⟩,Z2487,Z3860⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5417 u63 63) u124 124) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1817 u67 67),(R Z6646 u52 52),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R (R u117 Z2770 117) u125 125),Z4440⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5028 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1012,(R Z5638 u114 114),Z1012,Z1012⟩,⟨(R Z2078 u100 100),(R (R Z7126 u52 52) u88 88),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3337⟩,⟨⟨(R u7 Z338 7),(R Z5190 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1290 28),(R Z5850 u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7788,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3658⟩,⟨⟨(R u76 Z590 76),(R Z5337 u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1614,(R Z6358 u88 88),Z1614,Z1614⟩,(R u121 (R u117 Z2550 117) 121),Z4056⟩,⟨⟨(R u1 Z817 1),(R Z5462 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1895 u53 53),(R Z6746 u52 52),(R Z1895 u53 53),(R Z1895 u53 53)⟩,Z2857,(R (R Z4648 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5075,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1079,(R Z5732 u114 114),Z1079,Z1079⟩,⟨(R u121 Z2126 121),(R Z7437 u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3413⟩,⟨⟨(R u65 Z418 65),(R Z5222 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1385,Z5958,Z1385,Z1385⟩,⟨(R u126 Z2384 126),(R Z7844 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3718⟩,⟨⟨Z657,(R Z5371 u124 124),Z657,Z657⟩,⟨(R u65 Z1698 65),Z6446,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2645,(R Z4200 u93 93)⟩,⟨⟨Z879,(R Z5501 u124 124),Z879,Z879⟩,⟨Z1954,(R Z6861 u52 52),Z1954,Z1954⟩,(R u57 Z2933 57),(R Z4923 u93 93)⟩⟩,⟨⟨⟨Z271,(R Z5102 u93 93),Z271,Z271⟩,⟨(R u7 Z1141 7),(R Z5766 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2188,Z7558,Z2188,Z2188⟩,Z3519⟩,⟨⟨(R u76 Z469 76),Z5270,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z6029,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,(R Z2448 u127 127),Z3782⟩,⟨⟨(R u7 Z725 7),(R Z5395 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6582,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z2664,(R Z4316 u93 93)⟩,⟨⟨Z917,(R (R (R Z5558 u63 63) u93 93) u127 127),Z917,Z917⟩,⟨(R u7 Z1986 7),Z6893,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2957 121),Z4949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4990 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z973,(R (R Z5616 u63 63) u127 127),Z973,Z973⟩,⟨(R u36 Z2042 36),Z7006,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u71 Z321 71),(R Z5155 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1207,(R (R Z5815 u63 63) u127 127),Z1207,Z1207⟩,⟨Z2245,(R (R Z7703 u52 52) u88 88),Z2245,Z2245⟩,Z3609⟩,⟨⟨(R u75 Z531 75),(R Z5321 u114 114),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R Z1578 u63 63),Z6234,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R Z2501 u128 128),Z3866⟩,⟨⟨(R u76 Z791 76),Z5432,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u36 Z1823 36),Z6658,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u126 (R u117 Z2807 117) 126),(R Z4463 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z5646 u63 63) u127 127),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R Z2082 u100 100),(R Z7165 u52 52),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3353⟩,⟨⟨(R u7 Z342 7),Z5198,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1313,(R (R Z5860 u114 114) u124 124),Z1313,Z1313⟩,⟨(R Z2318 u46 46),Z7798,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3670⟩,⟨⟨Z615,Z5342,Z615,Z615⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z6378,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,(R (R Z2582 u52 52) u54 54),Z4084⟩,⟨⟨(R u65 Z845 65),(R Z5471 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1903 117),Z6810,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R Z2876 u127 127),(R (R (R Z4692 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5080,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1098 u54 54),(R Z5740 u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2151,Z7457,Z2151,Z2151⟩,Z3469⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z5236,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u28 Z1395 28),Z5978,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u126 Z2391 126),(R Z7852 u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3735⟩,⟨⟨Z683,Z5377,Z683,Z683⟩,⟨(R u65 Z1704 65),(R Z6498 u88 88),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2649,Z4261⟩,⟨⟨Z891,(R Z5510 u93 93),Z891,Z891⟩,⟨Z1963,Z6874,Z1963,Z1963⟩,(R u57 Z2942 57),Z4930⟩⟩,⟨⟨⟨Z290,Z5117,Z290,Z290⟩,⟨(R u7 Z1148 7),(R Z5776 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2212 u11 11),(R (R Z7586 u52 52) u88 88),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3546⟩,⟨⟨(R u76 Z477 76),(R (R Z5284 u63 63) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u62 Z1504 62),Z6042,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R Z2452 u127 127),Z3823⟩,⟨⟨(R u71 Z740 71),Z5400,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1765,(R Z6595 u52 52),Z1765,Z1765⟩,(R (R Z2714 u114 114) u124 124),Z4340⟩,⟨⟨Z942,(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),Z942,Z942⟩,⟨(R u7 Z1993 7),Z6897,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u121 Z2964 121) u125 125),(R Z4964 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24863 ok24863)
